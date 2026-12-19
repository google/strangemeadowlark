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

//! End-to-end build pipeline:
//!
//! 1. **Loading**: compiles a declarative `BUILD` file to WASM (`run_load()`),
//!    executes it in wasmtime, validates each rule call against the
//!    [`ExtensionRegistry`]'s [`RuleSchema`], and records `target/2`,
//!    `target_attr/3`, and `depends_on/2` facts in [`BuildGraphStore`].
//! 2. **Analysis**: topologically orders targets by `depends_on`, dispatches
//!    each target to its registered [`RuleExtension`] (native Rust or WASM
//!    Component), and records `action/4`, `action_input/2`, `action_output/2`,
//!    and `provider/4` facts in [`BuildGraphStore`].
//! 3. **Execution**: builds an [`ActionGraph`] from the analyzed actions and
//!    runs them via a [`SpawnRunner`].

use crate::extension::{
    AnalysisContext, AttrValue, BuildConfig, DepProviders, ExtensionRegistry, Provider,
    attr_value_to_mangle, validate_attrs,
};
use crate::module::{ModuleGraph, resolve_module_graph};
use crate::{Action, ActionGraph, SpawnResult, SpawnRunner, execute_graph};
use anyhow::{Context, Result, anyhow, bail};
use std::collections::{HashMap, HashSet, VecDeque};
use std::path::{Path, PathBuf};
use strangemeadowlark::{
    Arena, FileUnitWithModule, Lowered, Value as SmValue, parse, resolve_file,
};
use strangemeadowlark_codegen::{CompiledModule, compile_file};
use strangemeadowlark_mangle::BuildGraphStore;
use wasmtime::{Engine, ExternRef, Linker, Module, Rooted, Store};

/// A parsed top-level declarative call captured from a `BUILD` or `MODULE.smlk`
/// file executed via WASM.
#[derive(Debug, Clone)]
pub struct SmlCall {
    pub func_name: String,
    pub name_attr: String,
    pub attrs: Vec<(String, SmValue)>,
}

/// Canonical target label across modules and packages:
/// - Root module: `//pkg:target` (or `//:target` for root package)
/// - External module: `@mod_name//pkg:target` (or `@mod_name//:target`)
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CanonicalLabel {
    /// Empty string for the root module; canonical module name for external modules.
    pub module_name: String,
    /// Package path relative to the module root (empty string for module root).
    pub package: String,
    pub target: String,
}

impl CanonicalLabel {
    pub fn format(&self) -> String {
        if self.module_name.is_empty() {
            format!("//{}:{}", self.package, self.target)
        } else {
            format!("@{}//{}:{}", self.module_name, self.package, self.target)
        }
    }

    /// Parses an already-canonical label string (`//pkg:t` or `@mod//pkg:t`)
    /// without re-applying apparent-repo mapping.
    pub fn parse_canonical(s: &str) -> Result<Self> {
        let (module_name, rest) = if let Some(after_at) = s.strip_prefix('@') {
            let (m, r) = after_at
                .split_once("//")
                .ok_or_else(|| anyhow!("malformed canonical label '{s}'"))?;
            (m.to_string(), r)
        } else if let Some(r) = s.strip_prefix("//") {
            (String::new(), r)
        } else {
            bail!("malformed canonical label '{s}'");
        };
        let (package, target) = rest
            .split_once(':')
            .ok_or_else(|| anyhow!("malformed canonical label '{s}'"))?;
        Ok(Self {
            module_name,
            package: package.to_string(),
            target: target.to_string(),
        })
    }
}

/// Parses a target label written inside `(current_module, current_pkg)` and
/// canonicalizes any `@apparent_repo//...` prefix via `module_graph`.
pub fn parse_canonical_label(
    raw: &str,
    current_module: &str,
    current_pkg: &str,
    module_graph: &ModuleGraph,
) -> Result<CanonicalLabel> {
    let (target_mod, rest) = if let Some(after_at) = raw.strip_prefix('@') {
        let (apparent, remainder) = if let Some((r, p)) = after_at.split_once("//") {
            (r, format!("//{p}"))
        } else {
            // Shorthand `@repo` → `@repo//:repo`
            (after_at, format!("//:{after_at}"))
        };
        let canonical_mod = module_graph.resolve_repo(current_module, apparent)?;
        (canonical_mod.to_string(), remainder)
    } else {
        (current_module.to_string(), raw.to_string())
    };

    let (pkg, target) = if let Some(after_slashes) = rest.strip_prefix("//") {
        if let Some((p, t)) = after_slashes.split_once(':') {
            (p.to_string(), t.to_string())
        } else {
            // Shorthand `//a/b` → `//a/b:b`
            let t = after_slashes
                .rsplit_once('/')
                .map(|(_, last)| last)
                .unwrap_or(after_slashes);
            if t.is_empty() {
                bail!("invalid label '{raw}'");
            }
            (after_slashes.to_string(), t.to_string())
        }
    } else if let Some(t) = rest.strip_prefix(':') {
        (current_pkg.to_string(), t.to_string())
    } else {
        (current_pkg.to_string(), rest)
    };

    if target.is_empty() {
        bail!("invalid label '{raw}': empty target name");
    }

    let is_root = target_mod == module_graph.root_name;
    Ok(CanonicalLabel {
        module_name: if is_root { String::new() } else { target_mod },
        package: pkg,
        target,
    })
}

/// A validated target produced during BUILD file loading.
#[derive(Debug, Clone)]
pub struct LoadedTarget {
    pub label: String,
    /// Directory path passed to `AnalysisContext.package_dir` (for resolving
    /// `srcs`/`hdrs`/`includes` relative to `workdir`).
    pub package_dir: String,
    pub rule_name: String,
    pub attrs: Vec<(String, AttrValue)>,
    pub deps: Vec<String>,
}

/// Normalizes a label written inside `package_dir` (e.g. `":util"` → `"//pkg:util"`
/// or `"//:util"` when `package_dir` is empty).
pub fn normalize_label(package_dir: &str, raw: &str) -> String {
    if raw.starts_with("//") {
        raw.to_string()
    } else if let Some(rest) = raw.strip_prefix(':') {
        format!("//{package_dir}:{rest}")
    } else {
        format!("//{package_dir}:{raw}")
    }
}

// ── Loading (BUILD file → WASM → LoadedTarget + Mangle facts) ────────────

struct LoadHost {
    slab: Vec<SmValue>,
    compound_stack: Vec<(i32, Vec<u32>)>,
    strings: Vec<String>,
    known_rules: HashSet<String>,
    raw_targets: Vec<SmlCall>,
}

impl LoadHost {
    fn new(strings: Vec<String>, known_rules: HashSet<String>) -> Self {
        Self {
            slab: vec![SmValue::None],
            compound_stack: Vec::new(),
            strings,
            known_rules,
            raw_targets: Vec::new(),
        }
    }

    fn alloc(&mut self, v: SmValue) -> u32 {
        let i = self.slab.len() as u32;
        self.slab.push(v);
        i
    }

    fn get(&self, idx: u32) -> &SmValue {
        &self.slab[idx as usize]
    }

    fn str_by_id(&self, id: i32) -> &str {
        &self.strings[(id - 1) as usize]
    }
}

fn idx_of<T>(val: &Option<Rooted<ExternRef>>, caller: &wasmtime::Caller<'_, T>) -> u32 {
    val.as_ref()
        .and_then(|r| r.data(caller).ok())
        .flatten()
        .and_then(|d| d.downcast_ref::<u32>().copied())
        .unwrap_or(0)
}

fn ref_of(
    c: &mut wasmtime::Caller<'_, LoadHost>,
    v: SmValue,
) -> Result<Option<Rooted<ExternRef>>> {
    let idx = c.data_mut().alloc(v);
    Ok(Some(ExternRef::new(c, idx)?))
}

fn build_load_linker(engine: &Engine) -> Result<Linker<LoadHost>> {
    let mut linker = Linker::new(engine);

    // Constants
    linker.func_wrap(
        "env",
        "const_i64",
        |mut c: wasmtime::Caller<'_, LoadHost>, n: i64| ref_of(&mut c, SmValue::Int(n)),
    )?;
    linker.func_wrap(
        "env",
        "const_f64",
        |mut c: wasmtime::Caller<'_, LoadHost>, f: f64| ref_of(&mut c, SmValue::Float(f)),
    )?;
    linker.func_wrap(
        "env",
        "const_bool",
        |mut c: wasmtime::Caller<'_, LoadHost>, b: i32| ref_of(&mut c, SmValue::Bool(b != 0)),
    )?;
    linker.func_wrap(
        "env",
        "const_none",
        |mut c: wasmtime::Caller<'_, LoadHost>| ref_of(&mut c, SmValue::None),
    )?;
    linker.func_wrap(
        "env",
        "const_str",
        |mut c: wasmtime::Caller<'_, LoadHost>, id: i32| {
            let s = c.data().str_by_id(id).to_string();
            ref_of(&mut c, SmValue::String(s))
        },
    )?;
    linker.func_wrap(
        "env",
        "const_bytes",
        |mut c: wasmtime::Caller<'_, LoadHost>,
         ptr: i32,
         len: i32|
         -> Result<Option<Rooted<ExternRef>>> {
            let mem = c.get_export("memory").unwrap().into_memory().unwrap();
            let data = mem.data(&c)[ptr as usize..(ptr + len) as usize].to_vec();
            ref_of(&mut c, SmValue::Bytes(data.into_boxed_slice()))
        },
    )?;
    linker.func_wrap(
        "env",
        "const_func_ref",
        |mut c: wasmtime::Caller<'_, LoadHost>, idx: i32| {
            ref_of(&mut c, SmValue::FuncRef(idx as usize))
        },
    )?;

    // Arithmetic & comparison
    linker.func_wrap(
        "env",
        "binary_op",
        |mut c: wasmtime::Caller<'_, LoadHost>,
         op: i32,
         a: Option<Rooted<ExternRef>>,
         b: Option<Rooted<ExternRef>>|
         -> Result<Option<Rooted<ExternRef>>> {
            let (av, bv) = (
                c.data().get(idx_of(&a, &c)).clone(),
                c.data().get(idx_of(&b, &c)).clone(),
            );
            let r = match op {
                0 => SmValue::plus(&av, &bv),
                1 => SmValue::minus(&av, &bv),
                2 => SmValue::times(&av, &bv),
                15 => SmValue::equals(&av, &bv),
                16 => SmValue::not_equals(&av, &bv),
                _ => SmValue::Abort(format!("binop {op}")),
            };
            ref_of(&mut c, r)
        },
    )?;
    linker.func_wrap(
        "env",
        "unary_op",
        |mut c: wasmtime::Caller<'_, LoadHost>,
         op: i32,
         a: Option<Rooted<ExternRef>>|
         -> Result<Option<Rooted<ExternRef>>> {
            let av = c.data().get(idx_of(&a, &c)).clone();
            let r = match op {
                2 => SmValue::len(&av),
                _ => SmValue::Abort(format!("unop {op}")),
            };
            ref_of(&mut c, r)
        },
    )?;
    linker.func_wrap(
        "env",
        "is_truthy",
        |c: wasmtime::Caller<'_, LoadHost>, a: Option<Rooted<ExternRef>>| -> i32 {
            c.data().get(idx_of(&a, &c)).truthy() as i32
        },
    )?;

    // Compound protocol
    linker.func_wrap(
        "env",
        "compound_begin",
        |mut c: wasmtime::Caller<'_, LoadHost>, kind: i32| {
            c.data_mut().compound_stack.push((kind, Vec::new()));
        },
    )?;
    linker.func_wrap(
        "env",
        "compound_push",
        |mut c: wasmtime::Caller<'_, LoadHost>, v: Option<Rooted<ExternRef>>| {
            let vi = idx_of(&v, &c);
            c.data_mut().compound_stack.last_mut().unwrap().1.push(vi);
        },
    )?;
    linker.func_wrap(
        "env",
        "compound_end",
        |mut c: wasmtime::Caller<'_, LoadHost>| -> Result<Option<Rooted<ExternRef>>> {
            let (kind, elems) = c.data_mut().compound_stack.pop().unwrap();
            let r = match kind {
                0 => {
                    let vs = elems
                        .iter()
                        .map(|&i| c.data().get(i).clone())
                        .collect::<Vec<_>>();
                    SmValue::List(vs.into_boxed_slice())
                }
                1 => {
                    let vs = elems
                        .iter()
                        .map(|&i| c.data().get(i).clone())
                        .collect::<Vec<_>>();
                    SmValue::Tuple(vs.into_boxed_slice())
                }
                2 => {
                    let mut map = HashMap::new();
                    for pair in elems.chunks_exact(2) {
                        let k = c.data().get(pair[0]).clone();
                        let v = c.data().get(pair[1]).clone();
                        map.insert(k, v);
                    }
                    SmValue::Dict(map)
                }
                _ => SmValue::None,
            };
            ref_of(&mut c, r)
        },
    )?;

    // Cells
    linker.func_wrap(
        "env",
        "make_cell",
        |mut c: wasmtime::Caller<'_, LoadHost>, v: Option<Rooted<ExternRef>>| {
            let inner = c.data().get(idx_of(&v, &c)).clone();
            ref_of(
                &mut c,
                SmValue::Cell(std::rc::Rc::new(std::sync::Mutex::new(inner))),
            )
        },
    )?;
    linker.func_wrap(
        "env",
        "cell_get",
        |mut c: wasmtime::Caller<'_, LoadHost>, cell: Option<Rooted<ExternRef>>| {
            let v = match c.data().get(idx_of(&cell, &c)) {
                SmValue::Cell(rc) => rc.lock().unwrap().clone(),
                other => other.clone(),
            };
            ref_of(&mut c, v)
        },
    )?;
    linker.func_wrap(
        "env",
        "cell_set",
        |c: wasmtime::Caller<'_, LoadHost>,
         cell: Option<Rooted<ExternRef>>,
         val: Option<Rooted<ExternRef>>| {
            let new_v = c.data().get(idx_of(&val, &c)).clone();
            if let SmValue::Cell(rc) = c.data().get(idx_of(&cell, &c)) {
                *rc.lock().unwrap() = new_v;
            }
        },
    )?;

    // Indexing
    linker.func_wrap(
        "env",
        "index_get",
        |mut c: wasmtime::Caller<'_, LoadHost>,
         cont: Option<Rooted<ExternRef>>,
         key: Option<Rooted<ExternRef>>|
         -> Result<Option<Rooted<ExternRef>>> {
            let cv = c.data().get(idx_of(&cont, &c)).clone();
            let kv = c.data().get(idx_of(&key, &c)).clone();
            let r = match (&cv, &kv) {
                (SmValue::List(b), SmValue::Int(i)) => b[*i as usize].clone(),
                (SmValue::Tuple(b), SmValue::Int(i)) => b[*i as usize].clone(),
                _ => SmValue::None,
            };
            ref_of(&mut c, r)
        },
    )?;
    linker.func_wrap(
        "env",
        "field_get",
        |mut c: wasmtime::Caller<'_, LoadHost>,
         _obj: Option<Rooted<ExternRef>>,
         _field_id: i32|
         -> Result<Option<Rooted<ExternRef>>> { ref_of(&mut c, SmValue::None) },
    )?;
    linker.func_wrap(
        "env",
        "slice",
        |mut c: wasmtime::Caller<'_, LoadHost>,
         _x: Option<Rooted<ExternRef>>,
         _lo: Option<Rooted<ExternRef>>,
         _hi: Option<Rooted<ExternRef>>,
         _step: Option<Rooted<ExternRef>>|
         -> Result<Option<Rooted<ExternRef>>> { ref_of(&mut c, SmValue::None) },
    )?;

    // Closures
    linker.func_wrap(
        "env",
        "tuple_get",
        |mut c: wasmtime::Caller<'_, LoadHost>,
         t: Option<Rooted<ExternRef>>,
         i: i32|
         -> Result<Option<Rooted<ExternRef>>> {
            let v = match c.data().get(idx_of(&t, &c)) {
                SmValue::Tuple(b) => b[i as usize].clone(),
                _ => SmValue::None,
            };
            ref_of(&mut c, v)
        },
    )?;
    linker.func_wrap(
        "env",
        "closure_func_idx",
        |c: wasmtime::Caller<'_, LoadHost>, cl: Option<Rooted<ExternRef>>| -> i32 {
            match c.data().get(idx_of(&cl, &c)) {
                SmValue::Tuple(b) => match b[0] {
                    SmValue::FuncRef(idx) => idx as i32,
                    _ => -1,
                },
                _ => -1,
            }
        },
    )?;
    linker.func_wrap(
        "env",
        "closure_env",
        |mut c: wasmtime::Caller<'_, LoadHost>,
         cl: Option<Rooted<ExternRef>>|
         -> Result<Option<Rooted<ExternRef>>> {
            let env = match c.data().get(idx_of(&cl, &c)) {
                SmValue::Tuple(b) => b[1].clone(),
                _ => SmValue::None,
            };
            ref_of(&mut c, env)
        },
    )?;

    // Rule calls & builtins
    linker.func_wrap(
        "env",
        "call_builtin",
        |mut c: wasmtime::Caller<'_, LoadHost>,
         name_id: i32,
         args: Option<Rooted<ExternRef>>|
         -> Result<Option<Rooted<ExternRef>>> {
            let name = c.data().str_by_id(name_id).to_string();
            let args_val = c.data().get(idx_of(&args, &c)).clone();
            let elems: Vec<SmValue> = match args_val {
                SmValue::Tuple(b) => b.into_vec(),
                _ => vec![],
            };

            if c.data().known_rules.contains(&name) {
                let mut target_name = String::new();
                let mut attrs = Vec::new();
                for elem in elems {
                    if let SmValue::Tuple(kv) = elem
                        && kv.len() == 2
                        && let SmValue::String(k) = &kv[0]
                    {
                        if k == "name" {
                            if let SmValue::String(n) = &kv[1] {
                                target_name = n.clone();
                            }
                        } else {
                            attrs.push((k.clone(), kv[1].clone()));
                        }
                    }
                }
                c.data_mut().raw_targets.push(SmlCall {
                    func_name: name,
                    name_attr: target_name,
                    attrs,
                });
                return ref_of(&mut c, SmValue::None);
            }

            let res = match (name.as_str(), elems.first()) {
                ("len", Some(v)) => SmValue::len(v),
                ("str", Some(SmValue::String(s))) => SmValue::String(s.clone()),
                ("str", Some(SmValue::Int(i))) => SmValue::String(i.to_string()),
                ("str", Some(v)) => SmValue::String(format!("{v:?}")),
                _ => SmValue::Abort(format!("unknown builtin or rule '{name}'")),
            };
            ref_of(&mut c, res)
        },
    )?;

    Ok(linker)
}

/// Compiles a declarative StrangeMeadowlark file (`BUILD` or `MODULE.smlk`) to
/// WASM, executes `run_load()` in wasmtime, and returns all captured calls to
/// `known_funcs`.
pub fn execute_sml_calls(src: &str, known_funcs: &HashSet<String>) -> Result<Vec<SmlCall>> {
    let arena = Arena::new();
    let file = parse(&arena, src).map_err(|e| anyhow!("parse SML: {e}"))?;
    let FileUnitWithModule { module, .. } = resolve_file(
        &file,
        &arena,
        |s| known_funcs.contains(s) || matches!(s, "len" | "str"),
        |s| matches!(s, "None" | "True" | "False"),
    )
    .map_err(|e| anyhow!("resolve SML: {e:?}"))?;

    let lowered = Lowered::build_file(&arena, &module, file.stmts);
    let compiled: CompiledModule = compile_file(&lowered, 0)?;

    let engine = Engine::default();
    let wasm_module = Module::new(&engine, &compiled.wasm)?;
    let linker = build_load_linker(&engine)?;
    let mut store = Store::new(
        &engine,
        LoadHost::new(compiled.strings, known_funcs.clone()),
    );
    let instance = linker.instantiate(&mut store, &wasm_module)?;
    let run_load =
        instance.get_typed_func::<(), Option<Rooted<ExternRef>>>(&mut store, "run_load")?;
    let _ = run_load.call(&mut store, ())?;

    Ok(store.into_data().raw_targets)
}

/// Compiles and executes a single declarative BUILD file, validates all rule
/// calls against `registry`, and records loading facts (`target/2`,
/// `target_attr/3`, `depends_on/2`) in `graph_store`.
pub fn load_build_file(
    build_src: &str,
    package_dir: &str,
    registry: &ExtensionRegistry,
    graph_store: &mut BuildGraphStore,
) -> Result<Vec<LoadedTarget>> {
    let known_rules: HashSet<String> = registry
        .rule_names()
        .into_iter()
        .map(str::to_string)
        .collect();
    let calls = execute_sml_calls(build_src, &known_rules)?;

    let mut targets = Vec::new();
    for SmlCall {
        func_name: rule_name,
        name_attr: name,
        attrs: raw_attrs,
    } in calls
    {
        if name.is_empty() {
            bail!("rule '{rule_name}' call missing required 'name' attribute");
        }
        let schema = registry
            .schema(&rule_name)
            .ok_or_else(|| anyhow!("unknown rule '{rule_name}'"))?;
        let typed_attrs = validate_attrs(schema, &raw_attrs)
            .with_context(|| format!("validating target '//{package_dir}:{name}'"))?;

        let label = format!("//{package_dir}:{name}");
        graph_store.add_target(&label, &rule_name)?;

        let mut deps = Vec::new();
        for (attr_name, attr_val) in &typed_attrs {
            graph_store.add_target_attr(&label, attr_name, attr_value_to_mangle(attr_val))?;
            match attr_val {
                AttrValue::LabelVal(d) => {
                    let norm = normalize_label(package_dir, d);
                    graph_store.add_depends_on(&label, &norm)?;
                    deps.push(norm);
                }
                AttrValue::LabelList(ds) => {
                    for d in ds {
                        let norm = normalize_label(package_dir, d);
                        graph_store.add_depends_on(&label, &norm)?;
                        deps.push(norm);
                    }
                }
                _ => {}
            }
        }

        targets.push(LoadedTarget {
            label,
            package_dir: package_dir.to_string(),
            rule_name,
            attrs: typed_attrs,
            deps,
        });
    }

    graph_store.commit();
    Ok(targets)
}

// ── Multi-package & multi-module workspace loading ───────────────────────

/// Resolves the filesystem path of a package's `BUILD` file and its source
/// directory (as a path usable from `workspace_root`).
fn resolve_package_paths(
    workspace_root: &Path,
    module_graph: &ModuleGraph,
    module_name: &str,
    package: &str,
) -> Result<(PathBuf, String)> {
    let lookup_key = if module_name.is_empty() {
        &module_graph.root_name
    } else {
        module_name
    };
    let resolved_mod = module_graph
        .modules
        .get(lookup_key)
        .ok_or_else(|| anyhow!("unknown module '{module_name}'"))?;

    let pkg_fs_dir = if package.is_empty() {
        resolved_mod.root_dir.clone()
    } else {
        resolved_mod.root_dir.join(package)
    };

    let build_in_dir = pkg_fs_dir.join("BUILD");
    let build_path = if build_in_dir.exists() {
        build_in_dir
    } else if package.is_empty()
        && let Some(overlay) = &resolved_mod.overlay_build
    {
        overlay.clone()
    } else {
        bail!(
            "BUILD file not found for package '{}//{}' (looked at {})",
            if module_name.is_empty() {
                String::new()
            } else {
                format!("@{module_name}")
            },
            package,
            build_in_dir.display()
        );
    };

    // For root-module packages, use a clean relative path from workspace_root;
    // for external modules, use the canonical/absolute filesystem path so
    // compilers find sources & headers regardless of working_dir.
    let pkg_dir_str = if module_name.is_empty() {
        package.to_string()
    } else {
        let abs = pkg_fs_dir
            .canonicalize()
            .unwrap_or_else(|_| workspace_root.join(&pkg_fs_dir));
        abs.to_string_lossy().to_string()
    };

    Ok((build_path, pkg_dir_str))
}

/// Loads all packages reachable from `root_labels` across the workspace and
/// its resolved external modules (`MODULE.smlk` + local registry), emitting
/// module and target facts into `graph_store`.
///
/// Returns the transitive closure of [`LoadedTarget`]s needed to build
/// `root_labels`.
pub fn load_workspace_targets(
    workspace_root: &Path,
    root_labels: &[String],
    registry_dir: Option<&Path>,
    registry: &ExtensionRegistry,
    graph_store: &mut BuildGraphStore,
) -> Result<(ModuleGraph, Vec<LoadedTarget>)> {
    let module_graph = resolve_module_graph(workspace_root, registry_dir)?;
    module_graph.emit_facts(graph_store)?;

    let known_rules: HashSet<String> = registry
        .rule_names()
        .into_iter()
        .map(str::to_string)
        .collect();

    let mut loaded_packages: HashSet<(String, String)> = HashSet::new();
    let mut all_targets: HashMap<String, LoadedTarget> = HashMap::new();
    let mut target_queue: VecDeque<CanonicalLabel> = VecDeque::new();
    let mut reachable: HashSet<String> = HashSet::new();

    for raw in root_labels {
        let parsed = parse_canonical_label(raw, &module_graph.root_name, "", &module_graph)?;
        target_queue.push_back(parsed);
    }

    while let Some(lbl) = target_queue.pop_front() {
        let lbl_str = lbl.format();
        if !reachable.insert(lbl_str.clone()) {
            continue;
        }

        let pkg_key = (lbl.module_name.clone(), lbl.package.clone());
        if loaded_packages.insert(pkg_key) {
            let (build_path, pkg_dir_str) = resolve_package_paths(
                workspace_root,
                &module_graph,
                &lbl.module_name,
                &lbl.package,
            )?;
            let build_src = std::fs::read_to_string(&build_path)
                .with_context(|| format!("read {}", build_path.display()))?;
            let calls = execute_sml_calls(&build_src, &known_rules)
                .with_context(|| format!("loading {}", build_path.display()))?;

            let current_mod = if lbl.module_name.is_empty() {
                module_graph.root_name.as_str()
            } else {
                lbl.module_name.as_str()
            };

            for SmlCall {
                func_name: rule_name,
                name_attr: name,
                attrs: raw_attrs,
            } in calls
            {
                if name.is_empty() {
                    bail!(
                        "{}: rule '{rule_name}' missing required 'name' attribute",
                        build_path.display()
                    );
                }
                let schema = registry
                    .schema(&rule_name)
                    .ok_or_else(|| anyhow!("unknown rule '{rule_name}'"))?;
                let target_canon = CanonicalLabel {
                    module_name: lbl.module_name.clone(),
                    package: lbl.package.clone(),
                    target: name,
                };
                let target_label = target_canon.format();
                let typed_attrs = validate_attrs(schema, &raw_attrs)
                    .with_context(|| format!("validating target '{target_label}'"))?;

                graph_store.add_target(&target_label, &rule_name)?;

                let mut deps = Vec::new();
                for (attr_name, attr_val) in &typed_attrs {
                    graph_store.add_target_attr(
                        &target_label,
                        attr_name,
                        attr_value_to_mangle(attr_val),
                    )?;
                    match attr_val {
                        AttrValue::LabelVal(d) => {
                            let dep_lbl = parse_canonical_label(
                                d,
                                current_mod,
                                &lbl.package,
                                &module_graph,
                            )?;
                            let dep_str = dep_lbl.format();
                            graph_store.add_depends_on(&target_label, &dep_str)?;
                            deps.push(dep_str);
                        }
                        AttrValue::LabelList(ds) => {
                            for d in ds {
                                let dep_lbl = parse_canonical_label(
                                    d,
                                    current_mod,
                                    &lbl.package,
                                    &module_graph,
                                )?;
                                let dep_str = dep_lbl.format();
                                graph_store.add_depends_on(&target_label, &dep_str)?;
                                deps.push(dep_str);
                            }
                        }
                        _ => {}
                    }
                }

                all_targets.insert(
                    target_label.clone(),
                    LoadedTarget {
                        label: target_label,
                        package_dir: pkg_dir_str.clone(),
                        rule_name,
                        attrs: typed_attrs,
                        deps,
                    },
                );
            }
        }

        let loaded = all_targets
            .get(&lbl_str)
            .ok_or_else(|| anyhow!("target '{lbl_str}' not found"))?;
        for dep_str in &loaded.deps {
            let dep_canon = CanonicalLabel::parse_canonical(dep_str)?;
            target_queue.push_back(dep_canon);
        }
    }

    graph_store.commit();
    let targets: Vec<LoadedTarget> = reachable
        .into_iter()
        .filter_map(|k| all_targets.remove(&k))
        .collect();
    Ok((module_graph, targets))
}

/// End-to-end workspace build: resolves `MODULE.smlk` (if present) + local
/// registry, loads all packages reachable from `root_labels`, analyzes targets,
/// and executes the action graph.
pub fn build_workspace(
    workspace_root: &Path,
    root_labels: &[String],
    registry_dir: Option<&Path>,
    registry: &ExtensionRegistry,
    config: &BuildConfig,
    runner: &dyn SpawnRunner,
) -> Result<(BuildGraphStore, Vec<SpawnResult>)> {
    let mut graph_store = BuildGraphStore::new();
    let (_mod_graph, targets) = load_workspace_targets(
        workspace_root,
        root_labels,
        registry_dir,
        registry,
        &mut graph_store,
    )?;
    let actions = analyze_targets(&targets, registry, config, workspace_root, &mut graph_store)?;
    let action_graph = ActionGraph::new(actions);
    let results = execute_graph(&action_graph, runner, workspace_root)?;
    Ok((graph_store, results))
}

// ── Analysis (LoadedTarget[] → ExtensionRegistry → Actions + Mangle facts) ─

/// Topologically orders targets (dependencies first) and analyzes each via its
/// registered [`RuleExtension`]. Emits `action/4`, `action_input/2`,
/// `action_output/2`, and `provider/4` facts into `graph_store`, and returns
/// the executable [`Action`]s.
pub fn analyze_targets(
    targets: &[LoadedTarget],
    registry: &ExtensionRegistry,
    config: &BuildConfig,
    workdir: &Path,
    graph_store: &mut BuildGraphStore,
) -> Result<Vec<Action>> {
    let by_label: HashMap<&str, usize> = targets
        .iter()
        .enumerate()
        .map(|(i, t)| (t.label.as_str(), i))
        .collect();

    // Topological sort (Kahn's algorithm) so dependency providers are ready first.
    let n = targets.len();
    let mut in_degree = vec![0usize; n];
    let mut rev_deps: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (i, t) in targets.iter().enumerate() {
        for dep in &t.deps {
            let &j = by_label
                .get(dep.as_str())
                .ok_or_else(|| anyhow!("target '{}' depends on unknown target '{dep}'", t.label))?;
            in_degree[i] += 1;
            rev_deps[j].push(i);
        }
    }

    let mut queue: Vec<usize> = (0..n).filter(|&i| in_degree[i] == 0).collect();
    let mut order = Vec::with_capacity(n);
    while let Some(i) = queue.pop() {
        order.push(i);
        for &dependent in &rev_deps[i] {
            in_degree[dependent] -= 1;
            if in_degree[dependent] == 0 {
                queue.push(dependent);
            }
        }
    }
    if order.len() != n {
        bail!("cycle detected in target dependency graph");
    }

    let mut providers_by_label: HashMap<String, Vec<Provider>> = HashMap::new();
    let mut actions = Vec::new();

    for idx in order {
        let target = &targets[idx];
        let dep_providers: Vec<DepProviders> = target
            .deps
            .iter()
            .map(|dep_label| DepProviders {
                label: dep_label.clone(),
                providers: providers_by_label
                    .get(dep_label)
                    .cloned()
                    .unwrap_or_default(),
            })
            .collect();

        let ctx = AnalysisContext {
            label: target.label.clone(),
            package_dir: target.package_dir.clone(),
            rule_name: target.rule_name.clone(),
            attrs: target.attrs.clone(),
            deps: dep_providers,
            config: config.clone(),
        };

        let result = registry
            .analyze(&ctx)
            .with_context(|| format!("analyzing target '{}'", target.label))?;

        for spec in &result.actions {
            graph_store.add_action(
                &spec.id,
                &target.label,
                &spec.mnemonic,
                &spec.argv,
                &spec.inputs,
                &spec.outputs,
            )?;
            actions.push(Action {
                id: spec.id.clone(),
                target: target.label.clone(),
                inputs: spec.inputs.clone(),
                outputs: spec.outputs.clone(),
                command: spec.argv.clone(),
                working_dir: PathBuf::from(workdir),
            });
        }

        for prov in &result.providers {
            for (field, val) in &prov.fields {
                graph_store.add_provider_field(
                    &target.label,
                    &prov.key,
                    field,
                    attr_value_to_mangle(val),
                )?;
            }
        }

        providers_by_label.insert(target.label.clone(), result.providers);
    }

    graph_store.commit();
    Ok(actions)
}

/// Convenience wrapper: load a BUILD file, analyze all targets, and execute the
/// resulting action graph.
pub fn build_package(
    build_src: &str,
    package_dir: &str,
    registry: &ExtensionRegistry,
    config: &BuildConfig,
    runner: &dyn SpawnRunner,
    workdir: &Path,
) -> Result<(BuildGraphStore, Vec<SpawnResult>)> {
    let mut graph_store = BuildGraphStore::new();
    let targets = load_build_file(build_src, package_dir, registry, &mut graph_store)?;
    let actions = analyze_targets(&targets, registry, config, workdir, &mut graph_store)?;
    let action_graph = ActionGraph::new(actions);
    let results = execute_graph(&action_graph, runner, workdir)?;
    Ok((graph_store, results))
}
