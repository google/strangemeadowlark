// Copyright 2026 Google LLC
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

//! M4: Analysis phase — rule implementation execution + safe action interface.
//!
//! Compile a .bzl file with a rule implementation function, run `run_load` to
//! register the rule, then call the impl function directly (exported as
//! `impl_<idx>`) with a `ctx` handle. The impl calls `call_builtin` for
//! action-related operations (declare_action, create_artifact,
//! register_provider), which the host intercepts to emit Mangle facts.

use anyhow::Result;
use mangle_common::{Store as MangleStore, Value as MangleValue};
use mangle_interpreter::MemStore;
use std::collections::HashMap;
use strangemeadowlark::{
    Arena, FileUnitWithModule, Lowered, StmtData, Value as SmValue, parse, resolve_file,
};
use strangemeadowlark_codegen::{CompiledModule, compile_module};
use wasmtime::{Engine, ExternRef, Linker, Module, Rooted, Store};

struct AnalysisHost {
    slab: Vec<SmValue>,
    compound_stack: Vec<(i32, Vec<u32>)>,
    strings: Vec<String>,
    /// Collected actions: (target, inputs, outputs, command).
    actions: Vec<(String, Vec<String>, Vec<String>, String)>,
    /// Collected providers: (target, provider_key, provider_value).
    providers: Vec<(String, String, SmValue)>,
    /// Current target being analyzed (set by the driver before calling impl).
    current_target: String,
}

impl AnalysisHost {
    fn new(strings: Vec<String>) -> Self {
        AnalysisHost {
            slab: vec![SmValue::None],
            compound_stack: Vec::new(),
            strings,
            actions: Vec::new(),
            providers: Vec::new(),
            current_target: String::new(),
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
    c: &mut wasmtime::Caller<'_, AnalysisHost>,
    v: SmValue,
) -> Result<Option<Rooted<ExternRef>>> {
    let idx = c.data_mut().alloc(v);
    Ok(Some(ExternRef::new(c, idx)?))
}

fn build_linker(engine: &Engine) -> Result<Linker<AnalysisHost>> {
    let mut linker = Linker::new(engine);

    // Constants
    linker.func_wrap(
        "env",
        "const_i64",
        |mut c: wasmtime::Caller<'_, AnalysisHost>, n: i64| ref_of(&mut c, SmValue::Int(n)),
    )?;
    linker.func_wrap(
        "env",
        "const_f64",
        |mut c: wasmtime::Caller<'_, AnalysisHost>, f: f64| ref_of(&mut c, SmValue::Float(f)),
    )?;
    linker.func_wrap(
        "env",
        "const_bool",
        |mut c: wasmtime::Caller<'_, AnalysisHost>, b: i32| ref_of(&mut c, SmValue::Bool(b != 0)),
    )?;
    linker.func_wrap(
        "env",
        "const_none",
        |mut c: wasmtime::Caller<'_, AnalysisHost>| ref_of(&mut c, SmValue::None),
    )?;
    linker.func_wrap(
        "env",
        "const_str",
        |mut c: wasmtime::Caller<'_, AnalysisHost>, id: i32| {
            let s = c.data().str_by_id(id).to_string();
            ref_of(&mut c, SmValue::String(s))
        },
    )?;
    linker.func_wrap(
        "env",
        "const_bytes",
        |mut c: wasmtime::Caller<'_, AnalysisHost>, _ptr: i32, _len: i32| {
            ref_of(&mut c, SmValue::None)
        },
    )?;
    linker.func_wrap(
        "env",
        "const_func_ref",
        |mut c: wasmtime::Caller<'_, AnalysisHost>, idx: i32| {
            ref_of(&mut c, SmValue::FuncRef(idx as usize))
        },
    )?;

    // Ops
    linker.func_wrap(
        "env",
        "binary_op",
        |mut c: wasmtime::Caller<'_, AnalysisHost>,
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
        |mut c: wasmtime::Caller<'_, AnalysisHost>,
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
        |c: wasmtime::Caller<'_, AnalysisHost>, a: Option<Rooted<ExternRef>>| -> i32 {
            c.data().get(idx_of(&a, &c)).truthy() as i32
        },
    )?;

    // Compound protocol
    linker.func_wrap(
        "env",
        "compound_begin",
        |mut c: wasmtime::Caller<'_, AnalysisHost>, kind: i32| {
            c.data_mut().compound_stack.push((kind, Vec::new()));
        },
    )?;
    linker.func_wrap(
        "env",
        "compound_push",
        |mut c: wasmtime::Caller<'_, AnalysisHost>, v: Option<Rooted<ExternRef>>| {
            let vi = idx_of(&v, &c);
            c.data_mut().compound_stack.last_mut().unwrap().1.push(vi);
        },
    )?;
    linker.func_wrap(
        "env",
        "compound_end",
        |mut c: wasmtime::Caller<'_, AnalysisHost>| -> Result<Option<Rooted<ExternRef>>> {
            let (kind, elems) = c.data_mut().compound_stack.pop().unwrap();
            let r = match kind {
                0 => {
                    let v: Vec<SmValue> = elems.iter().map(|&i| c.data().get(i).clone()).collect();
                    SmValue::List(v.into_boxed_slice())
                }
                1 => {
                    let v: Vec<SmValue> = elems.iter().map(|&i| c.data().get(i).clone()).collect();
                    SmValue::Tuple(v.into_boxed_slice())
                }
                2 => {
                    let mut m = HashMap::new();
                    for ch in elems.chunks(2) {
                        m.insert(c.data().get(ch[0]).clone(), c.data().get(ch[1]).clone());
                    }
                    SmValue::Dict(m)
                }
                _ => SmValue::Abort(format!("kind {kind}")),
            };
            ref_of(&mut c, r)
        },
    )?;

    // Indexing
    linker.func_wrap(
        "env",
        "index_get",
        |mut c: wasmtime::Caller<'_, AnalysisHost>,
         a: Option<Rooted<ExternRef>>,
         b: Option<Rooted<ExternRef>>|
         -> Result<Option<Rooted<ExternRef>>> {
            let (av, bv) = (
                c.data().get(idx_of(&a, &c)).clone(),
                c.data().get(idx_of(&b, &c)).clone(),
            );
            ref_of(&mut c, av.index_get(&bv))
        },
    )?;
    linker.func_wrap(
        "env",
        "field_get",
        |mut c: wasmtime::Caller<'_, AnalysisHost>,
         a: Option<Rooted<ExternRef>>,
         name_id: i32|
         -> Result<Option<Rooted<ExternRef>>> {
            let av = c.data().get(idx_of(&a, &c)).clone();
            let name = c.data().str_by_id(name_id).to_string();
            // ctx field access: return a dict with the target for the host to use.
            // For M4, ctx is a dict with "label", "attrs", etc.
            ref_of(&mut c, av.field_get(&name))
        },
    )?;
    linker.func_wrap(
        "env",
        "slice",
        |mut c: wasmtime::Caller<'_, AnalysisHost>,
         x: Option<Rooted<ExternRef>>,
         lo: Option<Rooted<ExternRef>>,
         hi: Option<Rooted<ExternRef>>,
         step: Option<Rooted<ExternRef>>|
         -> Result<Option<Rooted<ExternRef>>> {
            let xv = c.data().get(idx_of(&x, &c)).clone();
            let lo_v = if idx_of(&lo, &c) == 0 {
                None
            } else {
                Some(c.data().get(idx_of(&lo, &c)).clone())
            };
            let hi_v = if idx_of(&hi, &c) == 0 {
                None
            } else {
                Some(c.data().get(idx_of(&hi, &c)).clone())
            };
            let step_v = if idx_of(&step, &c) == 0 {
                None
            } else {
                Some(c.data().get(idx_of(&step, &c)).clone())
            };
            ref_of(
                &mut c,
                xv.slice(lo_v.as_ref(), hi_v.as_ref(), step_v.as_ref()),
            )
        },
    )?;

    // Cells
    linker.func_wrap(
        "env",
        "make_cell",
        |mut c: wasmtime::Caller<'_, AnalysisHost>,
         v: Option<Rooted<ExternRef>>|
         -> Result<Option<Rooted<ExternRef>>> {
            let vv = c.data().get(idx_of(&v, &c)).clone();
            ref_of(
                &mut c,
                SmValue::Cell(std::rc::Rc::new(std::sync::Mutex::new(vv))),
            )
        },
    )?;
    linker.func_wrap(
        "env",
        "cell_get",
        |mut c: wasmtime::Caller<'_, AnalysisHost>,
         cell: Option<Rooted<ExternRef>>|
         -> Result<Option<Rooted<ExternRef>>> {
            let cv = c.data().get(idx_of(&cell, &c)).clone();
            if let SmValue::Cell(rc) = &cv {
                ref_of(&mut c, SmValue::deref(rc))
            } else {
                ref_of(&mut c, cv)
            }
        },
    )?;
    linker.func_wrap(
        "env",
        "cell_set",
        |c: wasmtime::Caller<'_, AnalysisHost>,
         cell: Option<Rooted<ExternRef>>,
         v: Option<Rooted<ExternRef>>| {
            let cv = c.data().get(idx_of(&cell, &c)).clone();
            let vv = c.data().get(idx_of(&v, &c)).clone();
            if let SmValue::Cell(rc) = &cv {
                *rc.lock().unwrap() = vv;
            }
        },
    )?;

    // Closures
    linker.func_wrap(
        "env",
        "tuple_get",
        |mut c: wasmtime::Caller<'_, AnalysisHost>,
         tuple: Option<Rooted<ExternRef>>,
         idx: i32|
         -> Result<Option<Rooted<ExternRef>>> {
            let tv = c.data().get(idx_of(&tuple, &c)).clone();
            match &tv {
                SmValue::Tuple(e) | SmValue::List(e) => {
                    let i = idx as usize;
                    if i < e.len() {
                        ref_of(&mut c, e[i].clone())
                    } else {
                        ref_of(&mut c, SmValue::None)
                    }
                }
                _ => ref_of(&mut c, SmValue::None),
            }
        },
    )?;
    linker.func_wrap(
        "env",
        "closure_func_idx",
        |_c: wasmtime::Caller<'_, AnalysisHost>, _cl: Option<Rooted<ExternRef>>| -> i32 { -1 },
    )?;
    linker.func_wrap(
        "env",
        "closure_env",
        |mut c: wasmtime::Caller<'_, AnalysisHost>, _cl: Option<Rooted<ExternRef>>| {
            ref_of(&mut c, SmValue::None)
        },
    )?;

    // ★ call_builtin — intercepts rule calls (loading) AND action-related
    // builtins (analysis). During analysis, the impl function calls builtins
    // like declare_action, create_artifact, register_provider.
    linker.func_wrap(
        "env",
        "call_builtin",
        |mut c: wasmtime::Caller<'_, AnalysisHost>,
         name_id: i32,
         args: Option<Rooted<ExternRef>>|
         -> Result<Option<Rooted<ExternRef>>> {
            let name = c.data().str_by_id(name_id).to_string();
            let args_v = c.data().get(idx_of(&args, &c)).clone();
            let target = c.data().current_target.clone();

            let r = match name.as_str() {
                "declare_action" => {
                    // args = tuple of (inputs, outputs, command) sub-tuples
                    let (inputs, outputs, command) = unpack_action_args(&args_v);
                    c.data_mut()
                        .actions
                        .push((target, inputs, outputs, command));
                    SmValue::None
                }
                "create_artifact" => {
                    // args = tuple of (path,) → return a string handle
                    if let SmValue::Tuple(elems) = &args_v {
                        if !elems.is_empty() {
                            elems[0].clone()
                        } else {
                            SmValue::None
                        }
                    } else {
                        SmValue::None
                    }
                }
                "register_provider" => {
                    // args = tuple of (provider_key, provider_value)
                    if let SmValue::Tuple(elems) = &args_v {
                        if elems.len() >= 2 {
                            let key = if let SmValue::String(s) = &elems[0] {
                                s.clone()
                            } else {
                                "unknown".to_string()
                            };
                            c.data_mut().providers.push((target, key, elems[1].clone()));
                        }
                    }
                    SmValue::None
                }
                "declare_file" => {
                    // args = tuple of (path,) → return a string artifact handle
                    if let SmValue::Tuple(elems) = &args_v {
                        if !elems.is_empty() {
                            elems[0].clone()
                        } else {
                            SmValue::None
                        }
                    } else {
                        SmValue::None
                    }
                }
                "len" => match &args_v {
                    SmValue::Tuple(e) | SmValue::List(e) => SmValue::Int(e.len() as i64),
                    SmValue::String(s) => SmValue::Int(s.len() as i64),
                    _ => SmValue::None,
                },
                "str" => match &args_v {
                    SmValue::Int(i) => SmValue::String(i.to_string()),
                    SmValue::String(s) => SmValue::String(s.clone()),
                    _ => SmValue::None,
                },
                _ => SmValue::None,
            };
            ref_of(&mut c, r)
        },
    )?;

    // host_call (for future use — not needed in M4 since call_builtin suffices)
    linker.func_wrap(
        "env",
        "host_call",
        |mut c: wasmtime::Caller<'_, AnalysisHost>,
         _method: i32,
         _args: Option<Rooted<ExternRef>>|
         -> Result<Option<Rooted<ExternRef>>> { ref_of(&mut c, SmValue::None) },
    )?;

    Ok(linker)
}

/// Unpack action args from a tuple of (inputs, outputs, command).
fn unpack_action_args(args: &SmValue) -> (Vec<String>, Vec<String>, String) {
    if let SmValue::Tuple(elems) = args {
        if elems.len() >= 3 {
            let inputs = extract_string_list(&elems[0]);
            let outputs = extract_string_list(&elems[1]);
            let command = if let SmValue::String(s) = &elems[2] {
                s.clone()
            } else {
                String::new()
            };
            return (inputs, outputs, command);
        }
    }
    (Vec::new(), Vec::new(), String::new())
}

fn extract_string_list(v: &SmValue) -> Vec<String> {
    match v {
        SmValue::List(elems) | SmValue::Tuple(elems) => elems
            .iter()
            .filter_map(|e| {
                if let SmValue::String(s) = e {
                    Some(s.clone())
                } else {
                    None
                }
            })
            .collect(),
        SmValue::String(s) => vec![s.clone()],
        _ => Vec::new(),
    }
}

fn sm_to_mangle(v: &SmValue) -> MangleValue {
    match v {
        SmValue::None => MangleValue::Null,
        SmValue::Bool(b) => MangleValue::Number(*b as i64),
        SmValue::Int(i) => MangleValue::Number(*i),
        SmValue::Float(f) => MangleValue::Float(*f),
        SmValue::String(s) => MangleValue::String(s.clone()),
        SmValue::List(elems) | SmValue::Tuple(elems) => MangleValue::Compound(
            mangle_common::CompoundKind::List,
            elems.iter().map(sm_to_mangle).collect(),
        ),
        _ => MangleValue::Null,
    }
}

/// Compile a .bzl file to a WASM module with run_load + impl exports.
fn compile_bzl(src: &str) -> Result<(CompiledModule, Vec<(String, usize)>)> {
    let arena = Arena::new();
    let file = parse(&arena, src)?;
    let FileUnitWithModule { module, .. } = resolve_file(
        &file,
        &arena,
        |s| {
            matches!(
                s,
                "declare_action"
                    | "register_provider"
                    | "create_artifact"
                    | "declare_file"
                    | "get_provider"
                    | "resolve_label"
            )
        },
        |s| s == "None" || s == "True" || s == "False",
    )
    .map_err(|e| anyhow::anyhow!("{e:?}"))?;

    // Find all top-level def functions and their indices.
    let mut impl_indices = Vec::new();
    let mut impl_names = Vec::new();
    for stmt in file.stmts.iter() {
        if let StmtData::DefStmt { name, function, .. } = &stmt.data {
            let idx = function.borrow().unwrap();
            impl_indices.push(idx);
            impl_names.push((name.name.to_string(), idx));
        }
    }

    let lowered = Lowered::build_file(&arena, &module, file.stmts);
    let compiled = compile_module(&lowered, 0, &impl_indices)?;
    Ok((compiled, impl_names))
}

/// Run analysis: call the impl function with a ctx handle.
fn run_analysis(
    compiled: &CompiledModule,
    impl_func_index: usize,
    target: &str,
    ctx_attrs: Vec<(&str, SmValue)>,
) -> Result<AnalysisHost> {
    let engine = Engine::default();
    let module = Module::new(&engine, &compiled.wasm)?;
    let mut store = Store::new(&engine, AnalysisHost::new(compiled.strings.clone()));
    store.data_mut().current_target = target.to_string();
    let linker = build_linker(&engine)?;
    let instance = linker.instantiate(&mut store, &module)?;

    // Build the ctx dict with the target's attributes.
    let mut ctx_map = HashMap::new();
    ctx_map.insert(
        SmValue::String("label".to_string()),
        SmValue::String(target.to_string()),
    );
    let attrs_map: HashMap<SmValue, SmValue> = ctx_attrs
        .into_iter()
        .map(|(k, v)| (SmValue::String(k.to_string()), v))
        .collect();
    ctx_map.insert(
        SmValue::String("attrs".to_string()),
        SmValue::Dict(attrs_map),
    );
    let ctx = SmValue::Dict(ctx_map);
    let ctx_idx = store.data_mut().alloc(ctx);
    let ctx_ref = ExternRef::new(&mut store, ctx_idx)?;

    // Call the impl function (exported as impl_<func_index>).
    let export_name = format!("impl_{}", impl_func_index);
    let func = instance.get_typed_func::<(Option<Rooted<ExternRef>>,), Option<Rooted<ExternRef>>>(
        &mut store,
        &export_name,
    )?;
    let _ = func.call(&mut store, (Some(ctx_ref),))?;

    Ok(store.into_data())
}

#[test]
fn rule_impl_declares_action() -> Result<()> {
    // A simple rule impl that declares a compile action.
    let src = r#"
def _impl(ctx):
    src = "main.c"
    out = "main.o"
    declare_action([src], [out], "gcc -c main.c -o main.o")
    register_provider("CcInfo", out)
    return None
"#;
    let (compiled, impl_names) = compile_bzl(src)?;
    assert_eq!(impl_names.len(), 1);
    let (name, idx) = &impl_names[0];
    assert_eq!(name, "_impl");

    let host = run_analysis(
        &compiled,
        *idx,
        "//src:mylib",
        vec![(
            "srcs",
            SmValue::List(vec![SmValue::String("main.c".into())].into_boxed_slice()),
        )],
    )?;

    // Verify: one action declared.
    assert_eq!(
        host.actions.len(),
        1,
        "expected 1 action, got {:?}",
        host.actions
    );
    let (target, inputs, outputs, cmd) = &host.actions[0];
    assert_eq!(target, "//src:mylib");
    assert_eq!(inputs, &vec!["main.c".to_string()]);
    assert_eq!(outputs, &vec!["main.o".to_string()]);
    assert_eq!(cmd, "gcc -c main.c -o main.o");

    // Verify: one provider registered.
    assert_eq!(host.providers.len(), 1);
    let (pt, pk, pv) = &host.providers[0];
    assert_eq!(pt, "//src:mylib");
    assert_eq!(pk, "CcInfo");
    assert_eq!(pv, &SmValue::String("main.o".to_string()));

    Ok(())
}

#[test]
fn rule_impl_emits_mangle_facts() -> Result<()> {
    let src = r#"
def _impl(ctx):
    declare_action(["a.c"], ["a.o"], "gcc -c a.c")
    register_provider("CcInfo", "a.o")
    return None
"#;
    let (compiled, impl_names) = compile_bzl(src)?;
    let host = run_analysis(&compiled, impl_names[0].1, "//lib:foo", vec![])?;

    // Convert to Mangle facts.
    let mut store: MemStore = MemStore::new();
    store.create_relation("action");
    store.create_relation("action_input");
    store.create_relation("action_output");
    store.create_relation("provider");

    for (target, inputs, outputs, cmd) in &host.actions {
        let action_id = format!("{}_0", target);
        store.insert(
            "action",
            vec![
                MangleValue::String(action_id.clone()),
                MangleValue::String(target.clone()),
                MangleValue::String("compile".to_string()),
                MangleValue::String(cmd.clone()),
            ],
        )?;
        for inp in inputs {
            store.insert(
                "action_input",
                vec![
                    MangleValue::String(action_id.clone()),
                    MangleValue::String(inp.clone()),
                ],
            )?;
        }
        for out in outputs {
            store.insert(
                "action_output",
                vec![
                    MangleValue::String(action_id.clone()),
                    MangleValue::String(out.clone()),
                ],
            )?;
        }
    }
    for (target, key, val) in &host.providers {
        store.insert(
            "provider",
            vec![
                MangleValue::String(target.clone()),
                MangleValue::String(key.clone()),
                sm_to_mangle(val),
            ],
        )?;
    }
    store.merge_deltas();

    // Verify action facts.
    let actions: Vec<_> = store.scan("action")?.collect();
    assert_eq!(actions.len(), 1);
    assert_eq!(actions[0][1], MangleValue::String("//lib:foo".to_string()));

    let inputs: Vec<_> = store.scan("action_input")?.collect();
    assert_eq!(inputs.len(), 1);
    assert_eq!(inputs[0][1], MangleValue::String("a.c".to_string()));

    let outputs: Vec<_> = store.scan("action_output")?.collect();
    assert_eq!(outputs.len(), 1);
    assert_eq!(outputs[0][1], MangleValue::String("a.o".to_string()));

    let providers: Vec<_> = store.scan("provider")?.collect();
    assert_eq!(providers.len(), 1);
    assert_eq!(
        providers[0][0],
        MangleValue::String("//lib:foo".to_string())
    );
    assert_eq!(providers[0][1], MangleValue::String("CcInfo".to_string()));

    Ok(())
}
