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

//! Bzlmod-style module system (`MODULE.smlk`) with a local registry and
//! Minimal Version Selection (MVS).
//!
//! ## `MODULE.smlk` directives
//!
//! ```python
//! module(name = "my_app", version = "0.1.0")
//! smlk_dep(name = "mathlib", version = "0.2.0")
//! smlk_dep(name = "zlib", version = "1.3.1", repo_name = "z")
//! local_path_override(module_name = "mathlib", path = "../mathlib")
//! ```
//!
//! ## Local registry layout
//!
//! ```text
//! <registry>/
//!   modules/
//!     <name>/
//!       <version>/
//!         MODULE.smlk      # module's own metadata & transitive smlk_dep(...)
//!         source.json      # {"type": "local_path", "path": "..."}
//!         BUILD            # optional overlay BUILD file for the module root
//! ```

use crate::pipeline::execute_sml_calls;
use anyhow::{Context, Result, anyhow, bail};
use serde::Deserialize;
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet, VecDeque};
use std::path::{Path, PathBuf};
use strangemeadowlark::Value as SmValue;
use strangemeadowlark_mangle::BuildGraphStore;

/// Parsed contents of a single `MODULE.smlk` file.
#[derive(Debug, Clone)]
pub struct ModuleFile {
    pub name: String,
    pub version: String,
    pub deps: Vec<ModuleDep>,
    pub local_overrides: HashMap<String, PathBuf>,
}

/// A `smlk_dep(...)` entry inside `MODULE.smlk`.
#[derive(Debug, Clone)]
pub struct ModuleDep {
    pub name: String,
    pub version: String,
    /// Repository name visible in labels (defaults to `name`).
    pub repo_name: String,
}

/// A resolved module in the workspace module graph.
#[derive(Debug, Clone)]
pub struct ResolvedModule {
    pub name: String,
    pub version: String,
    pub root_dir: PathBuf,
    /// Optional overlay `BUILD` file from the registry (used when the module's
    /// `root_dir` has no root `BUILD` file).
    pub overlay_build: Option<PathBuf>,
    /// Mapping from apparent `repo_name` (used in `@repo_name//...` labels
    /// inside this module) → canonical module `name`.
    pub repo_mapping: HashMap<String, String>,
    pub deps: Vec<(String, String)>,
}

/// Complete resolved module graph produced by Minimal Version Selection (MVS).
#[derive(Debug, Clone)]
pub struct ModuleGraph {
    pub root_name: String,
    pub modules: HashMap<String, ResolvedModule>,
}

impl ModuleGraph {
    /// Creates a minimal single-module graph for directories without a
    /// `MODULE.smlk` file.
    pub fn single_root(root_dir: &Path) -> Self {
        let mut modules = HashMap::new();
        modules.insert(
            String::new(),
            ResolvedModule {
                name: String::new(),
                version: "0.0.0".into(),
                root_dir: root_dir.to_path_buf(),
                overlay_build: None,
                repo_mapping: HashMap::new(),
                deps: vec![],
            },
        );
        Self {
            root_name: String::new(),
            modules,
        }
    }

    pub fn root(&self) -> &ResolvedModule {
        &self.modules[&self.root_name]
    }

    /// Resolves an apparent repository name (from `@apparent//...`) referenced
    /// inside `from_module` to its canonical module name.
    pub fn resolve_repo<'a>(&'a self, from_module: &str, apparent_repo: &str) -> Result<&'a str> {
        let m = self
            .modules
            .get(from_module)
            .ok_or_else(|| anyhow!("unknown module '{from_module}'"))?;
        let canonical = m.repo_mapping.get(apparent_repo).ok_or_else(|| {
            anyhow!(
                "module '{}' does not declare a dependency on '@{apparent_repo}' (add smlk_dep(...) in MODULE.smlk)",
                if from_module.is_empty() {
                    "<root>"
                } else {
                    from_module
                }
            )
        })?;
        Ok(canonical.as_str())
    }

    /// Records `module/3` and `module_dep/3` facts into `graph_store`.
    pub fn emit_facts(&self, graph_store: &mut BuildGraphStore) -> Result<()> {
        for m in self.modules.values() {
            let name = if m.name.is_empty() { "<root>" } else { &m.name };
            graph_store.add_module(name, &m.version, &m.root_dir.to_string_lossy())?;
            for (dep_name, dep_ver) in &m.deps {
                graph_store.add_module_dep(name, dep_name, dep_ver)?;
            }
        }
        graph_store.commit();
        Ok(())
    }
}

/// `source.json` schema inside `<registry>/modules/<name>/<version>/source.json`.
#[derive(Debug, Deserialize)]
#[serde(tag = "type")]
enum SourceSpec {
    #[serde(rename = "local_path")]
    LocalPath { path: String },
}

/// Compares dotted numeric version strings (e.g. `"1.2.10"` > `"1.2.3"`),
/// falling back to lexical order on non-numeric segments.
pub fn compare_versions(a: &str, b: &str) -> Ordering {
    let mut as_it = a.split('.');
    let mut bs_it = b.split('.');
    loop {
        match (as_it.next(), bs_it.next()) {
            (None, None) => return Ordering::Equal,
            (Some(sa), Some(sb)) => {
                let ord = match (sa.parse::<u64>(), sb.parse::<u64>()) {
                    (Ok(na), Ok(nb)) => na.cmp(&nb),
                    _ => sa.cmp(sb),
                };
                if ord != Ordering::Equal {
                    return ord;
                }
            }
            (Some(sa), None) => {
                if sa.parse::<u64>().ok() != Some(0) {
                    return Ordering::Greater;
                }
            }
            (None, Some(sb)) => {
                if sb.parse::<u64>().ok() != Some(0) {
                    return Ordering::Less;
                }
            }
        }
    }
}

fn find_str_kw(attrs: &[(String, SmValue)], key: &str) -> Option<String> {
    attrs.iter().find(|(k, _)| k == key).and_then(|(_, v)| {
        if let SmValue::String(s) = v {
            Some(s.clone())
        } else {
            None
        }
    })
}

/// Parses a `MODULE.smlk` file by compiling & running it through the SML WASM
/// loader with predeclared directives (`module`, `smlk_dep`,
/// `local_path_override`).
pub fn parse_module_file(src: &str, base_dir: &Path) -> Result<ModuleFile> {
    let known: HashSet<String> = ["module", "smlk_dep", "local_path_override"]
        .into_iter()
        .map(str::to_string)
        .collect();
    let calls = execute_sml_calls(src, &known)?;

    let mut name = String::new();
    let mut version = "0.0.0".to_string();
    let mut deps = Vec::new();
    let mut local_overrides = HashMap::new();

    for call in calls {
        match call.func_name.as_str() {
            "module" => {
                if !call.name_attr.is_empty() {
                    name = call.name_attr;
                }
                if let Some(v) = find_str_kw(&call.attrs, "version") {
                    version = v;
                }
            }
            "smlk_dep" => {
                let dep_name = call.name_attr;
                if dep_name.is_empty() {
                    bail!("smlk_dep() missing required 'name' attribute");
                }
                let dep_ver = find_str_kw(&call.attrs, "version")
                    .ok_or_else(|| anyhow!("smlk_dep('{dep_name}') missing required 'version'"))?;
                let repo_name = find_str_kw(&call.attrs, "repo_name")
                    .filter(|s| !s.is_empty())
                    .unwrap_or_else(|| dep_name.clone());
                deps.push(ModuleDep {
                    name: dep_name,
                    version: dep_ver,
                    repo_name,
                });
            }
            "local_path_override" => {
                let mod_name = find_str_kw(&call.attrs, "module_name")
                    .ok_or_else(|| anyhow!("local_path_override() missing 'module_name'"))?;
                let raw_path = find_str_kw(&call.attrs, "path")
                    .ok_or_else(|| anyhow!("local_path_override('{mod_name}') missing 'path'"))?;
                let resolved = if Path::new(&raw_path).is_absolute() {
                    PathBuf::from(raw_path)
                } else {
                    base_dir.join(raw_path)
                };
                local_overrides.insert(mod_name, resolved);
            }
            other => bail!("unknown MODULE.smlk directive '{other}'"),
        }
    }

    if name.is_empty() {
        bail!("MODULE.smlk missing module(name = ...) declaration");
    }

    Ok(ModuleFile {
        name,
        version,
        deps,
        local_overrides,
    })
}

/// Resolves the module graph rooted at `workspace_root` using Minimal Version
/// Selection (MVS) against an optional local `registry_dir`.
///
/// If `workspace_root/MODULE.smlk` does not exist, returns
/// [`ModuleGraph::single_root`].
pub fn resolve_module_graph(
    workspace_root: &Path,
    registry_dir: Option<&Path>,
) -> Result<ModuleGraph> {
    let root_module_path = workspace_root.join("MODULE.smlk");
    if !root_module_path.exists() {
        return Ok(ModuleGraph::single_root(workspace_root));
    }

    let root_src = std::fs::read_to_string(&root_module_path)
        .with_context(|| format!("read {}", root_module_path.display()))?;
    let root_mod = parse_module_file(&root_src, workspace_root)?;
    let root_name = root_mod.name.clone();
    let local_overrides = root_mod.local_overrides.clone();

    // MVS pass: discover transitive dependencies and keep the highest requested
    // version for every module name.
    let mut selected_version: HashMap<String, String> = HashMap::new();
    let mut loaded_files: HashMap<String, (ModuleFile, PathBuf, Option<PathBuf>)> = HashMap::new();
    selected_version.insert(root_name.clone(), root_mod.version.clone());

    let mut queue: VecDeque<String> = VecDeque::new();
    for d in &root_mod.deps {
        selected_version.insert(d.name.clone(), d.version.clone());
        queue.push_back(d.name.clone());
    }
    loaded_files.insert(
        root_name.clone(),
        (root_mod, workspace_root.to_path_buf(), None),
    );

    while let Some(mod_name) = queue.pop_front() {
        let ver = selected_version[&mod_name].clone();
        if let Some((existing, _, _)) = loaded_files.get(&mod_name)
            && existing.version == ver
        {
            continue;
        }

        let (mf, mod_root, overlay) =
            load_external_module(&mod_name, &ver, &local_overrides, registry_dir)?;

        for d in &mf.deps {
            let needs_update = match selected_version.get(&d.name) {
                None => true,
                Some(cur) => compare_versions(&d.version, cur) == Ordering::Greater,
            };
            if needs_update {
                selected_version.insert(d.name.clone(), d.version.clone());
                queue.push_back(d.name.clone());
            }
        }

        loaded_files.insert(mod_name, (mf, mod_root, overlay));
    }

    // Build final ModuleGraph with strict per-module repo_mapping.
    let mut modules = HashMap::new();
    for (name, (mf, root_dir, overlay_build)) in loaded_files {
        let mut repo_mapping = HashMap::new();
        let mut deps = Vec::new();
        for d in &mf.deps {
            let final_ver = selected_version
                .get(&d.name)
                .cloned()
                .unwrap_or_else(|| d.version.clone());
            repo_mapping.insert(d.repo_name.clone(), d.name.clone());
            deps.push((d.name.clone(), final_ver));
        }
        modules.insert(
            name.clone(),
            ResolvedModule {
                name,
                version: mf.version,
                root_dir,
                overlay_build,
                repo_mapping,
                deps,
            },
        );
    }

    Ok(ModuleGraph { root_name, modules })
}

fn load_external_module(
    mod_name: &str,
    version: &str,
    local_overrides: &HashMap<String, PathBuf>,
    registry_dir: Option<&Path>,
) -> Result<(ModuleFile, PathBuf, Option<PathBuf>)> {
    // 1. Check root module's local_path_override first.
    if let Some(override_root) = local_overrides.get(mod_name) {
        let mod_file_path = override_root.join("MODULE.smlk");
        let mf = if mod_file_path.exists() {
            let src = std::fs::read_to_string(&mod_file_path)
                .with_context(|| format!("read {}", mod_file_path.display()))?;
            parse_module_file(&src, override_root)?
        } else {
            ModuleFile {
                name: mod_name.to_string(),
                version: version.to_string(),
                deps: vec![],
                local_overrides: HashMap::new(),
            }
        };
        return Ok((mf, override_root.clone(), None));
    }

    // 2. Otherwise resolve from the local registry.
    let reg = registry_dir.ok_or_else(|| {
        anyhow!(
            "module '{mod_name}@{version}' requires a registry (pass --registry <dir> or set SMLK_REGISTRY, or add local_path_override in MODULE.smlk)"
        )
    })?;
    let entry_dir = reg.join("modules").join(mod_name).join(version);
    if !entry_dir.exists() {
        bail!(
            "module '{mod_name}@{version}' not found in registry at {}",
            entry_dir.display()
        );
    }

    let mod_file_path = entry_dir.join("MODULE.smlk");
    let mf = if mod_file_path.exists() {
        let src = std::fs::read_to_string(&mod_file_path)
            .with_context(|| format!("read {}", mod_file_path.display()))?;
        parse_module_file(&src, &entry_dir)?
    } else {
        ModuleFile {
            name: mod_name.to_string(),
            version: version.to_string(),
            deps: vec![],
            local_overrides: HashMap::new(),
        }
    };

    let source_json_path = entry_dir.join("source.json");
    let root_dir = if source_json_path.exists() {
        let raw = std::fs::read_to_string(&source_json_path)
            .with_context(|| format!("read {}", source_json_path.display()))?;
        let spec: SourceSpec = serde_json::from_str(&raw)
            .with_context(|| format!("parse {}", source_json_path.display()))?;
        match spec {
            SourceSpec::LocalPath { path } => {
                if Path::new(&path).is_absolute() {
                    PathBuf::from(path)
                } else {
                    entry_dir.join(path)
                }
            }
        }
    } else {
        entry_dir.clone()
    };

    let overlay = entry_dir.join("BUILD");
    let overlay_build = if overlay.exists() {
        Some(overlay)
    } else {
        None
    };

    Ok((mf, root_dir, overlay_build))
}
