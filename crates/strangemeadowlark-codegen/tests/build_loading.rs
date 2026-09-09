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

//! M3: BUILD file loading → Mangle facts.
//!
//! Compile a BUILD file's top-level statements to WASM, execute `run_load` in
//! wasmtime, and verify that rule calls (`cc_library`, etc.) emit the expected
//! Mangle facts (`target`, `target_attr`) into the fact store.

use anyhow::Result;
use mangle_common::{Store as MangleStore, Value as MangleValue};
use mangle_interpreter::MemStore;
use std::collections::HashMap;
use strangemeadowlark::{
    Arena, FileUnitWithModule, Lowered, Value as SmValue, parse, resolve_file,
};
use strangemeadowlark_codegen::{CompiledModule, compile_file};
use wasmtime::{Engine, ExternRef, Linker, Module, Rooted, Store};

/// Host for BUILD loading: a value slab + a Mangle fact store + the list of
/// predeclared rule names. Rule calls arrive as `call_builtin(name_id, args)`.
struct BuildHost {
    slab: Vec<SmValue>,
    compound_stack: Vec<(i32, Vec<u32>)>,
    strings: Vec<String>,
    /// Predeclared rule names (e.g. "cc_library", "cc_binary").
    rules: HashMap<String, String>,
    /// Collected targets: (rule_class, name, attrs).
    targets: Vec<(String, String, Vec<(String, SmValue)>)>,
}

impl BuildHost {
    fn new(strings: Vec<String>) -> Self {
        let rules = [
            ("cc_library", "cc_library"),
            ("cc_binary", "cc_binary"),
            ("filegroup", "filegroup"),
        ]
        .iter()
        .map(|(k, v)| (k.to_string(), v.to_string()))
        .collect();
        BuildHost {
            slab: vec![SmValue::None], // slab[0] = None for null externrefs
            compound_stack: Vec::new(),
            strings,
            rules,
            targets: Vec::new(),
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
    c: &mut wasmtime::Caller<'_, BuildHost>,
    v: SmValue,
) -> Result<Option<Rooted<ExternRef>>> {
    let idx = c.data_mut().alloc(v);
    Ok(Some(ExternRef::new(c, idx)?))
}

fn build_linker(engine: &Engine) -> Result<Linker<BuildHost>> {
    let mut linker = Linker::new(engine);

    // Constants
    linker.func_wrap(
        "env",
        "const_i64",
        |mut c: wasmtime::Caller<'_, BuildHost>, n: i64| ref_of(&mut c, SmValue::Int(n)),
    )?;
    linker.func_wrap(
        "env",
        "const_f64",
        |mut c: wasmtime::Caller<'_, BuildHost>, f: f64| ref_of(&mut c, SmValue::Float(f)),
    )?;
    linker.func_wrap(
        "env",
        "const_bool",
        |mut c: wasmtime::Caller<'_, BuildHost>, b: i32| ref_of(&mut c, SmValue::Bool(b != 0)),
    )?;
    linker.func_wrap(
        "env",
        "const_none",
        |mut c: wasmtime::Caller<'_, BuildHost>| ref_of(&mut c, SmValue::None),
    )?;
    linker.func_wrap(
        "env",
        "const_str",
        |mut c: wasmtime::Caller<'_, BuildHost>, id: i32| {
            let s = c.data().str_by_id(id).to_string();
            ref_of(&mut c, SmValue::String(s))
        },
    )?;
    linker.func_wrap(
        "env",
        "const_bytes",
        |mut c: wasmtime::Caller<'_, BuildHost>,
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
        |mut c: wasmtime::Caller<'_, BuildHost>, idx: i32| {
            ref_of(&mut c, SmValue::FuncRef(idx as usize))
        },
    )?;

    // Binary/unary ops (minimal — BUILD files rarely use arithmetic)
    linker.func_wrap(
        "env",
        "binary_op",
        |mut c: wasmtime::Caller<'_, BuildHost>,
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
        |mut c: wasmtime::Caller<'_, BuildHost>,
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
        |c: wasmtime::Caller<'_, BuildHost>, a: Option<Rooted<ExternRef>>| -> i32 {
            c.data().get(idx_of(&a, &c)).truthy() as i32
        },
    )?;

    // Compound protocol
    linker.func_wrap(
        "env",
        "compound_begin",
        |mut c: wasmtime::Caller<'_, BuildHost>, kind: i32| {
            c.data_mut().compound_stack.push((kind, Vec::new()));
        },
    )?;
    linker.func_wrap(
        "env",
        "compound_push",
        |mut c: wasmtime::Caller<'_, BuildHost>, v: Option<Rooted<ExternRef>>| {
            let vi = idx_of(&v, &c);
            c.data_mut().compound_stack.last_mut().unwrap().1.push(vi);
        },
    )?;
    linker.func_wrap(
        "env",
        "compound_end",
        |mut c: wasmtime::Caller<'_, BuildHost>| -> Result<Option<Rooted<ExternRef>>> {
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

    // Indexing (for glob etc. — not needed for basic rule calls)
    linker.func_wrap(
        "env",
        "index_get",
        |mut c: wasmtime::Caller<'_, BuildHost>,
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
        |mut c: wasmtime::Caller<'_, BuildHost>,
         a: Option<Rooted<ExternRef>>,
         name_id: i32|
         -> Result<Option<Rooted<ExternRef>>> {
            let av = c.data().get(idx_of(&a, &c)).clone();
            let name = c.data().str_by_id(name_id).to_string();
            ref_of(&mut c, av.field_get(&name))
        },
    )?;
    linker.func_wrap(
        "env",
        "slice",
        |mut c: wasmtime::Caller<'_, BuildHost>,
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

    // Cells (not used in file-level code, but needed for completeness)
    linker.func_wrap(
        "env",
        "make_cell",
        |mut c: wasmtime::Caller<'_, BuildHost>,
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
        |mut c: wasmtime::Caller<'_, BuildHost>,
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
        |c: wasmtime::Caller<'_, BuildHost>,
         cell: Option<Rooted<ExternRef>>,
         v: Option<Rooted<ExternRef>>| {
            let cv = c.data().get(idx_of(&cell, &c)).clone();
            let vv = c.data().get(idx_of(&v, &c)).clone();
            if let SmValue::Cell(rc) = &cv {
                *rc.lock().unwrap() = vv;
            }
        },
    )?;

    // tuple_get / closure_func_idx / closure_env (not used at file level)
    linker.func_wrap(
        "env",
        "tuple_get",
        |mut c: wasmtime::Caller<'_, BuildHost>,
         tuple: Option<Rooted<ExternRef>>,
         idx: i32|
         -> Result<Option<Rooted<ExternRef>>> {
            let tv = c.data().get(idx_of(&tuple, &c)).clone();
            match &tv {
                SmValue::Tuple(elems) | SmValue::List(elems) => {
                    let i = idx as usize;
                    if i < elems.len() {
                        ref_of(&mut c, elems[i].clone())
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
        |_c: wasmtime::Caller<'_, BuildHost>, _closure: Option<Rooted<ExternRef>>| -> i32 { -1 },
    )?;
    linker.func_wrap(
        "env",
        "closure_env",
        |mut c: wasmtime::Caller<'_, BuildHost>, _closure: Option<Rooted<ExternRef>>| {
            ref_of(&mut c, SmValue::None)
        },
    )?;

    // ★ The key import: call_builtin. For rule names, it records a target.
    linker.func_wrap(
        "env",
        "call_builtin",
        |mut c: wasmtime::Caller<'_, BuildHost>,
         name_id: i32,
         args: Option<Rooted<ExternRef>>|
         -> Result<Option<Rooted<ExternRef>>> {
            let name = c.data().str_by_id(name_id).to_string();
            let args_v = c.data().get(idx_of(&args, &c)).clone();
            // If this is a rule call, the args are a tuple of (name, value) pairs
            // (from keyword arguments). Extract target name + attributes.
            if c.data().rules.contains_key(&name) {
                let mut attrs = Vec::new();
                let mut target_name = String::new();
                if let SmValue::Tuple(elems) = &args_v {
                    for elem in elems.iter() {
                        if let SmValue::Tuple(pair) = elem {
                            if pair.len() == 2 {
                                let key = pair[0].clone();
                                let val = pair[1].clone();
                                if let SmValue::String(k) = &key {
                                    if k == "name" {
                                        if let SmValue::String(v) = &val {
                                            target_name = v.clone();
                                        }
                                    }
                                    attrs.push((k.clone(), val));
                                }
                            }
                        }
                    }
                }
                c.data_mut().targets.push((name, target_name, attrs));
                return ref_of(&mut c, SmValue::None);
            }
            // Non-rule builtins (len, str, etc.)
            let r = match (name.as_str(), &args_v) {
                ("len", SmValue::Tuple(e)) | ("len", SmValue::List(e)) => {
                    SmValue::Int(e.len() as i64)
                }
                ("len", SmValue::String(s)) => SmValue::Int(s.len() as i64),
                ("str", SmValue::Int(i)) => SmValue::String(i.to_string()),
                ("str", SmValue::String(s)) => SmValue::String(s.clone()),
                _ => SmValue::None,
            };
            ref_of(&mut c, r)
        },
    )?;

    // host_call (not used in loading, but required by the module).
    linker.func_wrap(
        "env",
        "host_call",
        |mut c: wasmtime::Caller<'_, BuildHost>,
         _m: i32,
         _a: Option<Rooted<ExternRef>>|
         -> Result<Option<Rooted<ExternRef>>> { ref_of(&mut c, SmValue::None) },
    )?;

    Ok(linker)
}

/// Convert a StrangeMeadowlark Value to a Mangle Value for fact insertion.
fn sm_to_mangle(v: &SmValue) -> MangleValue {
    match v {
        SmValue::None => MangleValue::Null,
        SmValue::Bool(b) => MangleValue::Number(*b as i64),
        SmValue::Int(i) => MangleValue::Number(*i),
        SmValue::Float(f) => MangleValue::Float(*f),
        SmValue::String(s) => MangleValue::String(s.clone()),
        SmValue::List(elems) => MangleValue::Compound(
            mangle_common::CompoundKind::List,
            elems.iter().map(sm_to_mangle).collect(),
        ),
        SmValue::Tuple(elems) => MangleValue::Compound(
            mangle_common::CompoundKind::List,
            elems.iter().map(sm_to_mangle).collect(),
        ),
        _ => MangleValue::Null,
    }
}

fn run_build_load(compiled: &CompiledModule, _rule_names: &[&str]) -> Result<BuildHost> {
    let engine = Engine::default();
    let module = Module::new(&engine, &compiled.wasm)?;
    let mut store = Store::new(&engine, BuildHost::new(compiled.strings.clone()));
    let linker = build_linker(&engine)?;
    let instance = linker.instantiate(&mut store, &module)?;
    let run_load =
        instance.get_typed_func::<(), Option<Rooted<ExternRef>>>(&mut store, "run_load")?;
    let _ = run_load.call(&mut store, ())?;
    Ok(store.into_data())
}

/// Parse + resolve + compile a BUILD file to WASM.
fn compile_build_file(src: &str, _rule_names: &[&str]) -> Result<CompiledModule> {
    let arena = Arena::new();
    let file = parse(&arena, src)?;
    // resolve_file requires `fn(&str)->bool`, not a closure. Build a static
    // predicate from a fixed set of known rule names for the test.
    let pred: fn(&str) -> bool = |s| {
        // This is a fn (not a closure) so it can't capture; use a match.
        matches!(s, "cc_library" | "cc_binary" | "filegroup")
    };
    let FileUnitWithModule { module, .. } =
        resolve_file(&file, &arena, pred, |_| false).map_err(|e| anyhow::anyhow!("{e:?}"))?;
    let lowered = Lowered::build_file(&arena, &module, file.stmts);
    let compiled = compile_file(&lowered, 0)?;
    Ok(compiled)
}

#[test]
fn load_simple_cc_library() -> Result<()> {
    let src = r#"
cc_library(
    name = "foo",
    srcs = ["a.c", "b.c"],
    deps = ["//lib:util"],
)
"#;
    let rules = ["cc_library"];
    let compiled = compile_build_file(src, &rules)?;
    let host = run_build_load(&compiled, &rules)?;

    assert_eq!(
        host.targets.len(),
        1,
        "expected 1 target, got {:?}",
        host.targets
    );
    let (rule_class, name, attrs) = &host.targets[0];
    assert_eq!(rule_class, "cc_library");
    assert_eq!(name, "foo");
    assert_eq!(
        attrs.len(),
        3,
        "expected 3 attrs (name, srcs, deps), got {:?}",
        attrs
    );

    // Verify attrs
    let attr_map: HashMap<&str, &SmValue> = attrs.iter().map(|(k, v)| (k.as_str(), v)).collect();
    assert_eq!(attr_map["name"], &SmValue::String("foo".to_string()));
    assert!(matches!(attr_map["srcs"], SmValue::List(_)));
    assert!(matches!(attr_map["deps"], SmValue::List(_)));

    Ok(())
}

#[test]
fn load_multiple_targets() -> Result<()> {
    let src = r#"
cc_library(name = "lib1", srcs = ["a.c"])
cc_library(name = "lib2", srcs = ["b.c"])
cc_binary(name = "app", deps = [":lib1", ":lib2"])
"#;
    let rules = ["cc_library", "cc_binary"];
    let compiled = compile_build_file(src, &rules)?;
    let host = run_build_load(&compiled, &rules)?;

    assert_eq!(host.targets.len(), 3, "expected 3 targets");
    assert_eq!(host.targets[0].0, "cc_library");
    assert_eq!(host.targets[0].1, "lib1");
    assert_eq!(host.targets[1].0, "cc_library");
    assert_eq!(host.targets[1].1, "lib2");
    assert_eq!(host.targets[2].0, "cc_binary");
    assert_eq!(host.targets[2].1, "app");
    Ok(())
}

#[test]
fn load_emits_mangle_facts() -> Result<()> {
    let src = r#"
cc_library(
    name = "foo",
    srcs = ["a.c"],
    deps = ["//lib:util"],
)
"#;
    let rules = ["cc_library"];
    let compiled = compile_build_file(src, &rules)?;
    let host = run_build_load(&compiled, &rules)?;

    // Convert collected targets to Mangle facts.
    let mut store: MemStore = MemStore::new();
    store.create_relation("target");
    store.create_relation("target_attr");

    for (rule_class, name, attrs) in &host.targets {
        store.insert(
            "target",
            vec![
                MangleValue::String(name.clone()),
                MangleValue::String(rule_class.clone()),
            ],
        )?;
        for (attr_name, attr_val) in attrs {
            store.insert(
                "target_attr",
                vec![
                    MangleValue::String(name.clone()),
                    MangleValue::String(attr_name.clone()),
                    sm_to_mangle(attr_val),
                ],
            )?;
        }
    }
    store.merge_deltas();

    // Verify: target(foo, cc_library)
    let targets: Vec<_> = store.scan("target")?.collect();
    assert_eq!(targets.len(), 1);
    assert_eq!(targets[0][0], MangleValue::String("foo".to_string()));
    assert_eq!(targets[0][1], MangleValue::String("cc_library".to_string()));

    // Verify: target_attr(foo, srcs, ["a.c"])
    let attrs: Vec<_> = store.scan("target_attr")?.collect();
    assert_eq!(attrs.len(), 3); // name, srcs, deps
    let srcs_attr = attrs
        .iter()
        .find(|t| t[1] == MangleValue::String("srcs".to_string()))
        .unwrap();
    if let MangleValue::Compound(_, elems) = &srcs_attr[2] {
        assert_eq!(elems.len(), 1);
        assert_eq!(elems[0], MangleValue::String("a.c".to_string()));
    } else {
        panic!("expected compound, got {:?}", srcs_attr[2]);
    }

    Ok(())
}
