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

//! StrangeMeadowlark build-system CLI (`smlk`).
//!
//! Supports both single-package directories (`smlk build examples/rust`) and
//! multi-package / multi-module workspaces (`smlk build //app:app --registry ./registry`).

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
use strangemeadowlark_runtime::pipeline::{
    analyze_targets, build_package, build_workspace, load_build_file, load_workspace_targets,
};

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

fn make_config(mode: &str, out_dir: String) -> BuildConfig {
    BuildConfig {
        target_cpu: std::env::consts::ARCH.to_string(),
        mode: mode.to_string(),
        out_dir,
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

fn is_target_label(s: &str) -> bool {
    s.starts_with("//") || s.starts_with('@') || s.starts_with(':')
}

fn resolve_registry_arg(explicit: Option<PathBuf>, workspace_root: &Path) -> Option<PathBuf> {
    if let Some(p) = explicit {
        return Some(p);
    }
    if let Ok(env_p) = std::env::var("SMLK_REGISTRY")
        && !env_p.is_empty()
    {
        return Some(PathBuf::from(env_p));
    }
    let local = workspace_root.join("registry");
    if local.is_dir() {
        return Some(local);
    }
    None
}

fn usage() {
    eprintln!(
        "Usage:
  smlk build <dir | //pkg:target...> [options]
  smlk query <dir | //pkg:target> <datalog-program> <query-predicate> [options]
  smlk info [--ext <file.wasm>]...

Options:
  --workspace <dir>         Workspace root for label builds (default: current directory)
  --registry <dir>          Local module registry directory (or SMLK_REGISTRY env var)
  --mode dbg|fastbuild|opt  Compilation mode (default: fastbuild)
  --out-dir <dir>           Output root (default: smlk-out/<mode> for label builds)
  --ext <file.wasm>         Load a WASM Component rule extension (repeatable)"
    );
}

fn main() -> Result<()> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help") {
        usage();
        return Ok(());
    }

    let mut mode = "fastbuild".to_string();
    let mut workspace: Option<PathBuf> = None;
    let mut registry_dir: Option<PathBuf> = None;
    let mut out_dir_flag: Option<String> = None;
    let mut wasm_exts: Vec<PathBuf> = Vec::new();
    let mut positional: Vec<String> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--mode" => {
                i += 1;
                mode = args
                    .get(i)
                    .context("--mode requires a value (dbg|fastbuild|opt)")?
                    .clone();
            }
            "--workspace" => {
                i += 1;
                workspace = Some(PathBuf::from(
                    args.get(i).context("--workspace requires a directory")?,
                ));
            }
            "--registry" => {
                i += 1;
                registry_dir = Some(PathBuf::from(
                    args.get(i).context("--registry requires a directory")?,
                ));
            }
            "--out-dir" => {
                i += 1;
                out_dir_flag = Some(
                    args.get(i)
                        .context("--out-dir requires a directory path")?
                        .clone(),
                );
            }
            "--ext" => {
                i += 1;
                wasm_exts.push(PathBuf::from(
                    args.get(i)
                        .context("--ext requires a path to a .wasm component")?,
                ));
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
            let first = positional
                .get(1)
                .context("build requires <dir> or <//pkg:target...>")?;
            let runner = LocalSpawnRunner;

            let results = if is_target_label(first) {
                let ws_root = workspace
                    .unwrap_or_else(|| std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")));
                let reg = resolve_registry_arg(registry_dir, &ws_root);
                let out_dir = out_dir_flag.unwrap_or_else(|| format!("smlk-out/{mode}"));
                let config = make_config(&mode, out_dir);
                let labels: Vec<String> = positional[1..].to_vec();
                let (_store, res) = build_workspace(
                    &ws_root,
                    &labels,
                    reg.as_deref(),
                    &registry,
                    &config,
                    &runner,
                )?;
                res
            } else {
                let dir = Path::new(first);
                let build_path = dir.join("BUILD");
                let build_src = std::fs::read_to_string(&build_path)
                    .with_context(|| format!("read {}", build_path.display()))?;
                let config = make_config(&mode, out_dir_flag.unwrap_or_default());
                let (_store, res) =
                    build_package(&build_src, "", &registry, &config, &runner, dir)?;
                res
            };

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
            let target_or_dir = positional
                .get(1)
                .context("query requires <dir | //pkg:target>")?;
            let program = positional
                .get(2)
                .context("query requires <datalog-program>")?;
            let pred = positional
                .get(3)
                .context("query requires <query-predicate>")?;

            let mut store = BuildGraphStore::new();
            if is_target_label(target_or_dir) {
                let ws_root = workspace
                    .unwrap_or_else(|| std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")));
                let reg = resolve_registry_arg(registry_dir, &ws_root);
                let out_dir = out_dir_flag.unwrap_or_else(|| format!("smlk-out/{mode}"));
                let config = make_config(&mode, out_dir);
                let (_mg, targets) = load_workspace_targets(
                    &ws_root,
                    std::slice::from_ref(target_or_dir),
                    reg.as_deref(),
                    &registry,
                    &mut store,
                )?;
                let _actions =
                    analyze_targets(&targets, &registry, &config, &ws_root, &mut store)?;
            } else {
                let dir = Path::new(target_or_dir);
                let build_path = dir.join("BUILD");
                let build_src = std::fs::read_to_string(&build_path)
                    .with_context(|| format!("read {}", build_path.display()))?;
                let config = make_config(&mode, out_dir_flag.unwrap_or_default());
                let targets = load_build_file(&build_src, "", &registry, &mut store)?;
                let _actions = analyze_targets(&targets, &registry, &config, dir, &mut store)?;
            }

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
