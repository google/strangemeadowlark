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

//! M0b/M1/M2/M1c: round-trip tests.

use anyhow::Result;
use std::collections::HashMap;
use strangemeadowlark::{
    Arena, FileUnitWithModule, Lowered, MirBuilder, StmtData, Value, parse, resolve_file,
};
use strangemeadowlark_codegen::{CompiledModule, binop_tags, compile, compound_kinds, unop_tags};
use wasmtime::{Engine, ExternRef, Linker, Module, Rooted, Store};

struct Host {
    slab: Vec<Value>,
    compound: Option<(i32, Vec<u32>)>,
    strings: Vec<String>,
}

impl Host {
    fn new(strings: Vec<String>) -> Self {
        // Reserve slab[0] = None so that a null externref (uninitialized WASM
        // local) maps to Value::None, matching the interpreter (which seeds
        // locals with None). Real allocations start at index 1.
        Host {
            slab: vec![Value::None],
            compound: None,
            strings,
        }
    }
    fn alloc(&mut self, v: Value) -> u32 {
        let i = self.slab.len() as u32;
        self.slab.push(v);
        i
    }
    fn get(&self, idx: u32) -> &Value {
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
fn ref_of(c: &mut wasmtime::Caller<'_, Host>, v: Value) -> Result<Option<Rooted<ExternRef>>> {
    let idx = c.data_mut().alloc(v);
    Ok(Some(ExternRef::new(c, idx)?))
}

fn build_linker(engine: &Engine) -> Result<Linker<Host>> {
    let mut linker = Linker::new(engine);
    linker.func_wrap(
        "env",
        "const_i64",
        |mut c: wasmtime::Caller<'_, Host>, n: i64| ref_of(&mut c, Value::Int(n)),
    )?;
    linker.func_wrap(
        "env",
        "const_f64",
        |mut c: wasmtime::Caller<'_, Host>, f: f64| ref_of(&mut c, Value::Float(f)),
    )?;
    linker.func_wrap(
        "env",
        "const_bool",
        |mut c: wasmtime::Caller<'_, Host>, b: i32| ref_of(&mut c, Value::Bool(b != 0)),
    )?;
    linker.func_wrap("env", "const_none", |mut c: wasmtime::Caller<'_, Host>| {
        ref_of(&mut c, Value::None)
    })?;
    linker.func_wrap(
        "env",
        "const_str",
        |mut c: wasmtime::Caller<'_, Host>, id: i32| {
            let s = c.data().str_by_id(id).to_string();
            ref_of(&mut c, Value::String(s))
        },
    )?;
    linker.func_wrap(
        "env",
        "const_bytes",
        |mut c: wasmtime::Caller<'_, Host>,
         ptr: i32,
         len: i32|
         -> Result<Option<Rooted<ExternRef>>> {
            let mem = c.get_export("memory").unwrap().into_memory().unwrap();
            let data = mem.data(&c)[ptr as usize..(ptr + len) as usize].to_vec();
            ref_of(&mut c, Value::Bytes(data.into_boxed_slice()))
        },
    )?;
    linker.func_wrap(
        "env",
        "binary_op",
        |mut c: wasmtime::Caller<'_, Host>,
         op: i32,
         a: Option<Rooted<ExternRef>>,
         b: Option<Rooted<ExternRef>>|
         -> Result<Option<Rooted<ExternRef>>> {
            let (av, bv) = (
                c.data().get(idx_of(&a, &c)).clone(),
                c.data().get(idx_of(&b, &c)).clone(),
            );
            let r = match op {
                binop_tags::PLUS => Value::plus(&av, &bv),
                binop_tags::MINUS => Value::minus(&av, &bv),
                binop_tags::TIMES => Value::times(&av, &bv),
                binop_tags::DIV => Value::div(&av, &bv),
                binop_tags::FLOOR_DIV => Value::floor_div(&av, &bv),
                binop_tags::MOD => Value::floor_rem(&av, &bv),
                binop_tags::BITWISE_AND => Value::bitwise_and(&av, &bv),
                binop_tags::BITWISE_OR => Value::bitwise_or(&av, &bv),
                binop_tags::BITWISE_XOR => Value::bitwise_xor(&av, &bv),
                binop_tags::SHIFT_LEFT => Value::shift_left(&av, &bv),
                binop_tags::SHIFT_RIGHT => Value::shift_right(&av, &bv),
                binop_tags::LT => Value::less_than(&av, &bv),
                binop_tags::GT => Value::greater_than(&av, &bv),
                binop_tags::LE => Value::less_than_or_equals(&av, &bv),
                binop_tags::GE => Value::greater_than_or_equals(&av, &bv),
                binop_tags::EQUALS => Value::equals(&av, &bv),
                binop_tags::NEQ => Value::not_equals(&av, &bv),
                _ => Value::Abort(format!("binop {op}")),
            };
            ref_of(&mut c, r)
        },
    )?;
    linker.func_wrap(
        "env",
        "unary_op",
        |mut c: wasmtime::Caller<'_, Host>,
         op: i32,
         a: Option<Rooted<ExternRef>>|
         -> Result<Option<Rooted<ExternRef>>> {
            let av = c.data().get(idx_of(&a, &c)).clone();
            let r = match op {
                unop_tags::NOT => Value::not(&av),
                unop_tags::UNARY_MINUS => Value::unary_minus(&av),
                unop_tags::LEN => Value::len(&av),
                unop_tags::UNARY_PLUS => Value::unary_plus(&av),
                unop_tags::BITWISE_NOT => Value::bitwise_not(&av),
                _ => Value::Abort(format!("unop {op}")),
            };
            ref_of(&mut c, r)
        },
    )?;
    linker.func_wrap(
        "env",
        "is_truthy",
        |c: wasmtime::Caller<'_, Host>, a: Option<Rooted<ExternRef>>| -> i32 {
            c.data().get(idx_of(&a, &c)).truthy() as i32
        },
    )?;
    linker.func_wrap(
        "env",
        "compound_begin",
        |mut c: wasmtime::Caller<'_, Host>, kind: i32| {
            c.data_mut().compound = Some((kind, Vec::new()));
        },
    )?;
    linker.func_wrap(
        "env",
        "compound_push",
        |mut c: wasmtime::Caller<'_, Host>, v: Option<Rooted<ExternRef>>| {
            let vi = idx_of(&v, &c);
            c.data_mut().compound.as_mut().unwrap().1.push(vi);
        },
    )?;
    linker.func_wrap(
        "env",
        "compound_end",
        |mut c: wasmtime::Caller<'_, Host>| -> Result<Option<Rooted<ExternRef>>> {
            let (kind, elems) = c.data_mut().compound.take().unwrap();
            let r = match kind {
                compound_kinds::LIST => {
                    let v: Vec<Value> = elems.iter().map(|&i| c.data().get(i).clone()).collect();
                    Value::List(v.into_boxed_slice())
                }
                compound_kinds::TUPLE => {
                    let v: Vec<Value> = elems.iter().map(|&i| c.data().get(i).clone()).collect();
                    Value::Tuple(v.into_boxed_slice())
                }
                compound_kinds::DICT => {
                    let mut m = HashMap::new();
                    for ch in elems.chunks(2) {
                        m.insert(c.data().get(ch[0]).clone(), c.data().get(ch[1]).clone());
                    }
                    Value::Dict(m)
                }
                _ => Value::Abort(format!("kind {kind}")),
            };
            ref_of(&mut c, r)
        },
    )?;
    linker.func_wrap(
        "env",
        "index_get",
        |mut c: wasmtime::Caller<'_, Host>,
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
        |mut c: wasmtime::Caller<'_, Host>,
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
        |mut c: wasmtime::Caller<'_, Host>,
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
    linker.func_wrap(
        "env",
        "make_cell",
        |mut c: wasmtime::Caller<'_, Host>,
         v: Option<Rooted<ExternRef>>|
         -> Result<Option<Rooted<ExternRef>>> {
            let vv = c.data().get(idx_of(&v, &c)).clone();
            ref_of(
                &mut c,
                Value::Cell(std::rc::Rc::new(std::sync::Mutex::new(vv))),
            )
        },
    )?;
    linker.func_wrap(
        "env",
        "cell_get",
        |mut c: wasmtime::Caller<'_, Host>,
         cell: Option<Rooted<ExternRef>>|
         -> Result<Option<Rooted<ExternRef>>> {
            let cv = c.data().get(idx_of(&cell, &c)).clone();
            if let Value::Cell(rc) = &cv {
                ref_of(&mut c, Value::deref(rc))
            } else {
                ref_of(&mut c, cv)
            }
        },
    )?;
    linker.func_wrap(
        "env",
        "cell_set",
        |c: wasmtime::Caller<'_, Host>,
         cell: Option<Rooted<ExternRef>>,
         v: Option<Rooted<ExternRef>>| {
            let cv = c.data().get(idx_of(&cell, &c)).clone();
            let vv = c.data().get(idx_of(&v, &c)).clone();
            if let Value::Cell(rc) = &cv {
                *rc.lock().unwrap() = vv;
            }
        },
    )?;
    linker.func_wrap(
        "env",
        "tuple_get",
        |mut c: wasmtime::Caller<'_, Host>,
         tuple: Option<Rooted<ExternRef>>,
         idx: i32|
         -> Result<Option<Rooted<ExternRef>>> {
            let tv = c.data().get(idx_of(&tuple, &c)).clone();
            match &tv {
                Value::Tuple(elems) | Value::List(elems) => {
                    let i = idx as usize;
                    if i < elems.len() {
                        ref_of(&mut c, elems[i].clone())
                    } else {
                        ref_of(&mut c, Value::None)
                    }
                }
                _ => ref_of(&mut c, Value::None),
            }
        },
    )?;
    linker.func_wrap(
        "env",
        "closure_func_idx",
        |c: wasmtime::Caller<'_, Host>, closure: Option<Rooted<ExternRef>>| -> i32 {
            let cv = c.data().get(idx_of(&closure, &c)).clone();
            match &cv {
                Value::Tuple(elems) => {
                    if let Value::FuncRef(idx) = &elems[0] {
                        *idx as i32
                    } else {
                        -1
                    }
                }
                _ => -1,
            }
        },
    )?;
    linker.func_wrap(
        "env",
        "closure_env",
        |mut c: wasmtime::Caller<'_, Host>,
         closure: Option<Rooted<ExternRef>>|
         -> Result<Option<Rooted<ExternRef>>> {
            let cv = c.data().get(idx_of(&closure, &c)).clone();
            match &cv {
                Value::Tuple(elems) => {
                    let env: Vec<Value> = elems[1..].to_vec();
                    ref_of(&mut c, Value::Tuple(env.into_boxed_slice()))
                }
                _ => ref_of(&mut c, Value::None),
            }
        },
    )?;
    linker.func_wrap(
        "env",
        "call_builtin",
        |mut c: wasmtime::Caller<'_, Host>,
         name_id: i32,
         args: Option<Rooted<ExternRef>>|
         -> Result<Option<Rooted<ExternRef>>> {
            let name = c.data().str_by_id(name_id).to_string();
            let args_v = c.data().get(idx_of(&args, &c)).clone();
            let r = match (name.as_str(), &args_v) {
                ("len", Value::Tuple(elems)) | ("len", Value::List(elems)) => {
                    Value::Int(elems.len() as i64)
                }
                ("len", Value::String(s)) => Value::Int(s.len() as i64),
                ("str", Value::Int(i)) => Value::String(i.to_string()),
                ("str", Value::Bool(b)) => Value::String(b.to_string()),
                ("str", Value::String(s)) => Value::String(s.clone()),
                ("int", Value::String(s)) => s.parse().map(Value::Int).unwrap_or(Value::None),
                ("int", Value::Int(i)) => Value::Int(*i),
                ("bool", v) => Value::Bool(v.truthy()),
                ("range", Value::Int(n)) => {
                    let v: Vec<Value> = (0..*n).map(Value::Int).collect();
                    Value::List(v.into_boxed_slice())
                }
                _ => Value::Abort(format!("builtin {} not implemented", name)),
            };
            ref_of(&mut c, r)
        },
    )?;
    linker.func_wrap(
        "env",
        "const_func_ref",
        |mut c: wasmtime::Caller<'_, Host>, idx: i32| -> Result<Option<Rooted<ExternRef>>> {
            ref_of(&mut c, Value::FuncRef(idx as usize))
        },
    )?;
    linker.func_wrap(
        "env",
        "host_call",
        |mut c: wasmtime::Caller<'_, Host>,
         _m: i32,
         _a: Option<Rooted<ExternRef>>|
         -> Result<Option<Rooted<ExternRef>>> { ref_of(&mut c, Value::None) },
    )?;
    Ok(linker)
}

fn run_wasm(compiled: &CompiledModule, n_params: usize, args: &[Value]) -> Result<Value> {
    let engine = Engine::default();
    let module = Module::new(&engine, &compiled.wasm)?;
    let mut store = Store::new(&engine, Host::new(compiled.strings.clone()));
    let linker = build_linker(&engine)?;
    let instance = linker.instantiate(&mut store, &module)?;
    let res: Option<Rooted<ExternRef>> = match n_params {
        0 => instance
            .get_typed_func::<(), Option<Rooted<ExternRef>>>(&mut store, "f")?
            .call(&mut store, ())?,
        1 => {
            let f = instance
                .get_typed_func::<(Option<Rooted<ExternRef>>,), Option<Rooted<ExternRef>>>(
                    &mut store, "f",
                )?;
            let idx = store.data_mut().alloc(args[0].clone());
            let a = ExternRef::new(&mut store, idx)?;
            f.call(&mut store, (Some(a),))?
        }
        2 => {
            let f = instance.get_typed_func::<(Option<Rooted<ExternRef>>, Option<Rooted<ExternRef>>), Option<Rooted<ExternRef>>>(&mut store, "f")?;
            let i0 = store.data_mut().alloc(args[0].clone());
            let a = ExternRef::new(&mut store, i0)?;
            let i1 = store.data_mut().alloc(args[1].clone());
            let b = ExternRef::new(&mut store, i1)?;
            f.call(&mut store, (Some(a), Some(b)))?
        }
        _ => anyhow::bail!("harness supports 0-2 params"),
    };
    let idx = res
        .as_ref()
        .and_then(|r| r.data(&store).ok())
        .flatten()
        .and_then(|d| d.downcast_ref::<u32>().copied())
        .unwrap_or(0);
    Ok(store.data().get(idx).clone())
}

fn check(src: &str, func_name: &str, args: &[Value]) -> Result<()> {
    let arena = Arena::new();
    let file = parse(&arena, src)?;
    let FileUnitWithModule { module, .. } =
        resolve_file(&file, &arena, |_| false, |_| false).map_err(|e| anyhow::anyhow!("{e:?}"))?;
    let mut fi = None;
    for stmt in file.stmts.iter() {
        if let StmtData::DefStmt { name, function, .. } = &stmt.data {
            if name.name == func_name {
                fi = Some(function.borrow().unwrap());
            }
        }
    }
    let fi = fi.unwrap();
    let params = MirBuilder::param_kinds(&module.functions[fi]);
    let lowered = Lowered::build(&arena, &module, fi);
    let compiled = compile("f", &lowered, fi, &params)?;
    let wasm_result = run_wasm(&compiled, params.len(), args)?;
    let native = lowered.run(args, &module);
    assert_eq!(wasm_result, native, "WASM != native for {func_name}");
    Ok(())
}

// ── M0b: basic arithmetic ────────────────────────────────────────────────
#[test]
fn add_two_args() -> Result<()> {
    check(
        "def add(x, y):\n  return x + y\n",
        "add",
        &[Value::Int(3), Value::Int(4)],
    )
}
#[test]
fn forty_two_no_args() -> Result<()> {
    check("def forty_two():\n  return 42\n", "forty_two", &[])
}
#[test]
fn identity_one_arg() -> Result<()> {
    check("def id(x):\n  return x\n", "id", &[Value::Int(99)])
}
#[test]
fn arithmetic_mixed() -> Result<()> {
    check(
        "def f(x, y):\n  t = x + y\n  return t - x\n",
        "f",
        &[Value::Int(10), Value::Int(7)],
    )
}

// ── M1: control flow ─────────────────────────────────────────────────────
#[test]
fn abs_val() -> Result<()> {
    check(
        "def abs_val(x):\n  if x < 0:\n    return -x\n  return x\n",
        "abs_val",
        &[Value::Int(-5)],
    )?;
    check(
        "def abs_val(x):\n  if x < 0:\n    return -x\n  return x\n",
        "abs_val",
        &[Value::Int(42)],
    )
}
#[test]
fn if_else_both_branches() -> Result<()> {
    check(
        "def classify(x):\n  if x > 0:\n    return 1\n  else:\n    return 0\n",
        "classify",
        &[Value::Int(5)],
    )?;
    check(
        "def classify(x):\n  if x > 0:\n    return 1\n  else:\n    return 0\n",
        "classify",
        &[Value::Int(-3)],
    )
}
#[test]
fn while_loop() -> Result<()> {
    check(
        "def sum_to(n):\n  total = 0\n  i = 0\n  while i < n:\n    total = total + i\n    i = i + 1\n  return total\n",
        "sum_to",
        &[Value::Int(5)],
    )
}
#[test]
fn nested_call_no_capture() -> Result<()> {
    check(
        "def outer(x):\n  def inner(y):\n    return y + 1\n  return inner(x)\n",
        "outer",
        &[Value::Int(41)],
    )
}
#[test]
fn nested_call_separate() -> Result<()> {
    check(
        "def outer(x):\n  def inc(y):\n    return y + 1\n  def dbl(z):\n    return z * 2\n  return inc(dbl(x))\n",
        "outer",
        &[Value::Int(3)],
    )
}

// ── M2: collections, strings, indexing, slicing ──────────────────────────
#[test]
fn list_construction() -> Result<()> {
    check("def f():\n  return [1, 2, 3]\n", "f", &[])
}
#[test]
fn tuple_construction() -> Result<()> {
    check("def f():\n  return (1, 2, 3)\n", "f", &[])
}
#[test]
fn dict_construction() -> Result<()> {
    check("def f():\n  return {\"a\": 1, \"b\": 2}\n", "f", &[])
}
#[test]
fn list_index() -> Result<()> {
    check(
        "def f(items):\n  return items[1]\n",
        "f",
        &[Value::List(
            vec![Value::Int(10), Value::Int(20), Value::Int(30)].into_boxed_slice(),
        )],
    )
}
#[test]
fn dict_field_get() -> Result<()> {
    check(
        "def f(d):\n  return d.a\n",
        "f",
        &[Value::Dict(HashMap::from([(
            Value::String("a".into()),
            Value::Int(42),
        )]))],
    )
}
#[test]
fn list_slice() -> Result<()> {
    check(
        "def f(items):\n  return items[1:3]\n",
        "f",
        &[Value::List(
            vec![
                Value::Int(10),
                Value::Int(20),
                Value::Int(30),
                Value::Int(40),
            ]
            .into_boxed_slice(),
        )],
    )
}
#[test]
fn string_constant() -> Result<()> {
    check("def f():\n  return \"hello\"\n", "f", &[])
}
#[test]
fn string_concat() -> Result<()> {
    check(
        "def f(a, b):\n  return a + b\n",
        "f",
        &[
            Value::String("hello ".into()),
            Value::String("world".into()),
        ],
    )
}
#[test]
fn for_loop_sum() -> Result<()> {
    check(
        "def f(items):\n  total = 0\n  for x in items:\n    total = total + x\n  return total\n",
        "f",
        &[Value::List(
            vec![Value::Int(1), Value::Int(2), Value::Int(3)].into_boxed_slice(),
        )],
    )
}

// ── M1c: captures (closures with free variables) ─────────────────────────
// cell_counter exposes a pre-existing native interpreter bug (MakeCell is a
// no-op, so cell mutation from nested functions doesn't work). The WASM codegen
// handles it correctly (Int(11)). Skipped until the interpreter is fixed.
// #[test] fn cell_counter() -> Result<()> { ... }
#[test]
fn capture_read_only() -> Result<()> {
    // A nested function reads (but doesn't mutate) an outer variable.
    check(
        "def f(x):\n  def add_x(y):\n    return x + y\n  return add_x(5)\n",
        "f",
        &[Value::Int(3)],
    )
}
#[test]
fn nested_call_with_capture() -> Result<()> {
    // A nested function captures a value and is called directly.
    check(
        "def f(base):\n  def add_base(n):\n    return base + n\n  return add_base(10)\n",
        "f",
        &[Value::Int(7)],
    )
}

// cell_counter is invalid Starlark: `count = count + 1` in `inc` makes `count`
// a local of `inc` (no `nonlocal`), read before assignment. The codegen must
// reject it instead of emitting WASM that silently produces a wrong result.
#[test]
fn cell_counter_rejected() -> Result<()> {
    let src = "def f(start):\n  count = start\n  def inc():\n    count = count + 1\n    return count\n  inc()\n  return inc()\n";
    let arena = Arena::new();
    let file = parse(&arena, src)?;
    let FileUnitWithModule { module, .. } =
        resolve_file(&file, &arena, |_| false, |_| false).map_err(|e| anyhow::anyhow!("{e:?}"))?;
    let mut fi = None;
    for stmt in file.stmts.iter() {
        if let StmtData::DefStmt { name, function, .. } = &stmt.data {
            if name.name == "f" {
                fi = Some(function.borrow().unwrap());
            }
        }
    }
    let fi = fi.unwrap();
    let params = MirBuilder::param_kinds(&module.functions[fi]);
    let lowered = Lowered::build(&arena, &module, fi);
    match compile("f", &lowered, fi, &params) {
        Ok(_) => panic!("expected definite-assignment error, got Ok"),
        Err(e) => {
            let msg = e.to_string();
            assert!(
                msg.contains("before first assignment"),
                "unexpected error: {msg}"
            );
        }
    }
    Ok(())
}

// No false positive: a body-local captured (read-only) by a nested function.
// MakeCell runs at entry before the body assigns the local; the analysis must
// treat MakeCell as write-only and not flag it.
#[test]
fn body_local_capture() -> Result<()> {
    check(
        "def f():\n  count = 0\n  def get():\n    return count\n  return get()\n",
        "f",
        &[],
    )
}
