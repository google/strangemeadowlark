// Copyright 2026 the strangemeadowlark authors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//      http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! StrangeMeadowlark build-system driver (CLI).
//!
//! Subcommands:
//! - `build <package-dir> [--mode dbg|fastbuild|opt] [--ext <component.wasm>]`
//! - `query <package-dir> <datalog-program> <query-pred>`
//! - `info` — lists registered rules and their attribute schemas.

use anyhow::{Context, Result, bail};
use mangle_common::Value as MangleValue;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use strangemeadowlark_mangle::BuildGraphStore;
use strangemeadowlark_runtime::LocalSpawnRunner;
use strangemeadowlark_runtime::builtin_rules::{CcRulesExtension, RustRulesExtension};
use strangemeadowlark_runtime::extension::{
    BuildConfig, ExtensionRegistry, WasmComponentExtension,
};
use strangemeadowlark_runtime::pipeline::{analyze_targets, build_package, load_build_file};

fn default_registry(extra_wasm_exts: &[PathBuf]) -> Result<ExtensionRegistry> {
    let mut registry = ExtensionRegistry::new();
    registry.register(Arc::new(RustRulesExtension))?;
    registry.register(Arc::new(CcRulesExtension))?;
    for path in extra_wasm_exts {
        let ext = WasmComponentExtension::from_file(path)?;
        registry.register(Arc::new(ext))?;
    }
    Ok(registry)
}

fn default_config(mode: &str) -> BuildConfig {
    BuildConfig {
        target_cpu: std::env::consts::ARCH.to_string(),
        mode: mode.to_string(),
    }
}

fn format_mangle_value(v: &MangleValue) -> String {
    match v {
        MangleValue::String(s) => s.clone(),
        MangleValue::Number(n) => n.to_string(),
        MangleValue::Float(f) => f.to_string(),
        other => format!("{other:?}"),
    }
}

fn usage() {
    eprintln!(
        "Usage:
  strangemeadowlark-driver build <dir> [--mode dbg|fastbuild|opt] [--ext <file.wasm>]...
  strangemeadowlark-driver query <dir> <datalog-program> <query-predicate> [--ext <file.wasm>]...
  strangemeadowlark-driver info [--ext <file.wasm>]..."
    );
}

fn main() -> Result<()> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help") {
        usage();
        return Ok(());
    }

    let mut mode = "fastbuild".to_string();
    let mut wasm_exts: Vec<PathBuf> = Vec::new();
    let mut positional: Vec<String> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--mode" => {
                i += 1;
                let Some(m) = args.get(i) else {
                    bail!("--mode requires a value (dbg|fastbuild|opt)");
                };
                mode = m.clone();
            }
            "--ext" => {
                i += 1;
                let Some(p) = args.get(i) else {
                    bail!("--ext requires a path to a .wasm component");
                };
                wasm_exts.push(PathBuf::from(p));
            }
            other => positional.push(other.to_string()),
        }
        i += 1;
    }

    let Some(cmd) = positional.first().map(String::as_str) else {
        usage();
        return Ok(());
    };

    let registry = default_registry(&wasm_exts)?;
    let config = default_config(&mode);

    match cmd {
        "info" => {
            let mut names = registry.rule_names();
            names.sort();
            println!("Registered rules ({}):", names.len());
            for name in names {
                let schema = registry.schema(name).unwrap();
                let attrs: Vec<String> = schema
                    .attrs
                    .iter()
                    .map(|a| {
                        let req = if a.required { " (required)" } else { "" };
                        format!("{}: {:?}{}", a.name, a.ty, req)
                    })
                    .collect();
                println!("  {name}: {}", attrs.join(", "));
            }
        }
        "build" => {
            let dir = positional
                .get(1)
                .map(Path::new)
                .context("build requires <dir>")?;
            let build_path = dir.join("BUILD");
            let build_src = std::fs::read_to_string(&build_path)
                .with_context(|| format!("read {}", build_path.display()))?;
            let runner = LocalSpawnRunner;
            let (_store, results) =
                build_package(&build_src, "", &registry, &config, &runner, dir)?;
            for r in &results {
                let status = if r.stderr == "[cached]" {
                    "cached"
                } else {
                    "built"
                };
                println!("[{status}] {}", r.action_id);
            }
        }
        "query" => {
            let dir = positional
                .get(1)
                .map(Path::new)
                .context("query requires <dir>")?;
            let program = positional
                .get(2)
                .context("query requires <datalog-program>")?;
            let pred = positional
                .get(3)
                .context("query requires <query-predicate>")?;
            let build_path = dir.join("BUILD");
            let build_src = std::fs::read_to_string(&build_path)
                .with_context(|| format!("read {}", build_path.display()))?;
            let mut store = BuildGraphStore::new();
            let targets = load_build_file(&build_src, "", &registry, &mut store)?;
            let _actions = analyze_targets(&targets, &registry, &config, dir, &mut store)?;
            let rows = store.query(program, pred)?;
            for row in rows {
                let cols: Vec<String> = row.iter().map(format_mangle_value).collect();
                println!("{}", cols.join("\t"));
            }
        }
        other => {
            usage();
            bail!("unknown subcommand '{other}'");
        }
    }

    Ok(())
}
