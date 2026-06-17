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

//! M0b/M1/M2: round-trip tests.
//!
//! Compile each function to WASM via `strangemeadowlark_codegen`, run it in
//! wasmtime with a full externref host ABI backed by `Vec<Value>`, and assert
//! the result equals the native interpreter (`Lowered::run`).

use anyhow::Result;
use strangemeadowlark::{
    Arena, FileUnitWithModule, Lowered, MirBuilder, StmtData, Value, parse, resolve_file,
};
use strangemeadowlark_codegen::{binop_tags, compile, compound_kinds, unop_tags, CompiledModule};
use std::collections::HashMap;
use wasmtime::{Engine, ExternRef, Linker, Module, Rooted, Store};

struct Host {
    slab: Vec<Value>,
    /// Pending compound build state: (kind, elements).
    compound: Option<(i32, Vec<u32>)>,
    /// String table (from CompiledModule).
    strings: Vec<String>,
    /// Linear memory (for const_bytes).
    memory: Option<wasmtime::Memory>,
}

impl Host {
    fn new(strings: Vec<String>) -> Self {
        Host { slab: Vec::new(), compound: None, strings, memory: None }
    }
    fn alloc(&mut self, v: Value) -> u32 {
        let i = self.slab.len() as u32;
        self.slab.push(v);
        i
    }
    fn get(&self, idx: u32) -> &Value { &self.slab[idx as usize] }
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

    linker.func_wrap("env", "const_i64",
        |mut c: wasmtime::Caller<'_, Host>, n: i64| ref_of(&mut c, Value::Int(n)))?;
    linker.func_wrap("env", "const_f64",
        |mut c: wasmtime::Caller<'_, Host>, f: f64| ref_of(&mut c, Value::Float(f)))?;
    linker.func_wrap("env", "const_bool",
        |mut c: wasmtime::Caller<'_, Host>, b: i32| ref_of(&mut c, Value::Bool(b != 0)))?;
    linker.func_wrap("env", "const_none",
        |mut c: wasmtime::Caller<'_, Host>| ref_of(&mut c, Value::None))?;
    linker.func_wrap("env", "const_str",
        |mut c: wasmtime::Caller<'_, Host>, id: i32| {
            let s = c.data().str_by_id(id).to_string();
            ref_of(&mut c, Value::String(s))
        })?;
    linker.func_wrap("env", "const_bytes",
        |mut c: wasmtime::Caller<'_, Host>, ptr: i32, len: i32| -> Result<Option<Rooted<ExternRef>>> {
            let mem = c.get_export("memory").unwrap().into_memory().unwrap();
            let data = mem.data(&c)[ptr as usize..(ptr + len) as usize].to_vec();
            ref_of(&mut c, Value::Bytes(data.into_boxed_slice()))
        })?;

    linker.func_wrap("env", "binary_op",
        |mut c: wasmtime::Caller<'_, Host>, op: i32,
         a: Option<Rooted<ExternRef>>, b: Option<Rooted<ExternRef>>| -> Result<Option<Rooted<ExternRef>>> {
            let (ai, bi) = (idx_of(&a, &c), idx_of(&b, &c));
            let (av, bv) = (c.data().get(ai).clone(), c.data().get(bi).clone());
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
                _ => Value::Abort(format!("unknown binop {op}")),
            };
            ref_of(&mut c, r)
        })?;
    linker.func_wrap("env", "unary_op",
        |mut c: wasmtime::Caller<'_, Host>, op: i32,
         a: Option<Rooted<ExternRef>>| -> Result<Option<Rooted<ExternRef>>> {
            let ai = idx_of(&a, &c);
            let av = c.data().get(ai).clone();
            let r = match op {
                unop_tags::NOT => Value::not(&av),
                unop_tags::UNARY_MINUS => Value::unary_minus(&av),
                unop_tags::LEN => Value::len(&av),
                unop_tags::UNARY_PLUS => Value::unary_plus(&av),
                unop_tags::BITWISE_NOT => Value::bitwise_not(&av),
                _ => Value::Abort(format!("unknown unop {op}")),
            };
            ref_of(&mut c, r)
        })?;
    linker.func_wrap("env", "is_truthy",
        |c: wasmtime::Caller<'_, Host>, a: Option<Rooted<ExternRef>>| -> i32 {
            let av = c.data().get(idx_of(&a, &c)).clone();
            av.truthy() as i32
        })?;

    // Compound protocol.
    linker.func_wrap("env", "compound_begin",
        |mut c: wasmtime::Caller<'_, Host>, kind: i32| {
            c.data_mut().compound = Some((kind, Vec::new()));
        })?;
    linker.func_wrap("env", "compound_push",
        |mut c: wasmtime::Caller<'_, Host>, v: Option<Rooted<ExternRef>>| {
            let vi = idx_of(&v, &c);
            c.data_mut().compound.as_mut().unwrap().1.push(vi);
        })?;
    linker.func_wrap("env", "compound_end",
        |mut c: wasmtime::Caller<'_, Host>| -> Result<Option<Rooted<ExternRef>>> {
            let (kind, elems) = c.data_mut().compound.take().unwrap();
            let r = match kind {
                compound_kinds::LIST => {
                    let vals: Vec<Value> = elems.iter().map(|&i| c.data().get(i).clone()).collect();
                    Value::List(vals.into_boxed_slice())
                }
                compound_kinds::TUPLE => {
                    let vals: Vec<Value> = elems.iter().map(|&i| c.data().get(i).clone()).collect();
                    Value::Tuple(vals.into_boxed_slice())
                }
                compound_kinds::DICT => {
                    let mut map = HashMap::new();
                    for chunk in elems.chunks(2) {
                        let k = c.data().get(chunk[0]).clone();
                        let v = c.data().get(chunk[1]).clone();
                        map.insert(k, v);
                    }
                    Value::Dict(map)
                }
                _ => Value::Abort(format!("unknown compound kind {kind}")),
            };
            ref_of(&mut c, r)
        })?;

    linker.func_wrap("env", "index_get",
        |mut c: wasmtime::Caller<'_, Host>,
         a: Option<Rooted<ExternRef>>, b: Option<Rooted<ExternRef>>| -> Result<Option<Rooted<ExternRef>>> {
            let (ai, bi) = (idx_of(&a, &c), idx_of(&b, &c));
            let (av, bv) = (c.data().get(ai).clone(), c.data().get(bi).clone());
            ref_of(&mut c, av.index_get(&bv))
        })?;
    linker.func_wrap("env", "field_get",
        |mut c: wasmtime::Caller<'_, Host>,
         a: Option<Rooted<ExternRef>>, name_id: i32| -> Result<Option<Rooted<ExternRef>>> {
            let ai = idx_of(&a, &c);
            let av = c.data().get(ai).clone();
            let name = c.data().str_by_id(name_id).to_string();
            ref_of(&mut c, av.field_get(&name))
        })?;
    linker.func_wrap("env", "slice",
        |mut c: wasmtime::Caller<'_, Host>,
         x: Option<Rooted<ExternRef>>, lo: Option<Rooted<ExternRef>>,
         hi: Option<Rooted<ExternRef>>, step: Option<Rooted<ExternRef>>| -> Result<Option<Rooted<ExternRef>>> {
            let xi = idx_of(&x, &c);
            let xv = c.data().get(xi).clone();
            let lo_v = if idx_of(&lo, &c) == 0 { None } else { Some(c.data().get(idx_of(&lo, &c)).clone()) };
            let hi_v = if idx_of(&hi, &c) == 0 { None } else { Some(c.data().get(idx_of(&hi, &c)).clone()) };
            let step_v = if idx_of(&step, &c) == 0 { None } else { Some(c.data().get(idx_of(&step, &c)).clone()) };
            let r = xv.slice(lo_v.as_ref(), hi_v.as_ref(), step_v.as_ref());
            ref_of(&mut c, r)
        })?;

    // Cells.
    linker.func_wrap("env", "make_cell",
        |mut c: wasmtime::Caller<'_, Host>, v: Option<Rooted<ExternRef>>| -> Result<Option<Rooted<ExternRef>>> {
            let vi = idx_of(&v, &c);
            let vv = c.data().get(vi).clone();
            ref_of(&mut c, Value::Cell(std::rc::Rc::new(std::sync::Mutex::new(vv))))
        })?;
    linker.func_wrap("env", "cell_get",
        |mut c: wasmtime::Caller<'_, Host>, cell: Option<Rooted<ExternRef>>| -> Result<Option<Rooted<ExternRef>>> {
            let ci = idx_of(&cell, &c);
            let cv = c.data().get(ci).clone();
            if let Value::Cell(rc) = &cv {
                ref_of(&mut c, Value::deref(rc))
            } else {
                ref_of(&mut c, cv)
            }
        })?;
    linker.func_wrap("env", "cell_set",
        |mut c: wasmtime::Caller<'_, Host>,
         cell: Option<Rooted<ExternRef>>, v: Option<Rooted<ExternRef>>| {
            let ci = idx_of(&cell, &c);
            let vi = idx_of(&v, &c);
            let cv = c.data().get(ci).clone();
            let vv = c.data().get(vi).clone();
            if let Value::Cell(rc) = &cv {
                *rc.lock().unwrap() = vv;
            }
        })?;

    Ok(linker)
}

fn run_wasm(compiled: &CompiledModule, n_params: usize, args: &[Value]) -> Result<Value> {
    let engine = Engine::default();
    let module = Module::new(&engine, &compiled.wasm)?;
    let mut store = Store::new(&engine, Host::new(compiled.strings.clone()));
    let linker = build_linker(&engine)?;
    let instance = linker.instantiate(&mut store, &module)?;

    let res: Option<Rooted<ExternRef>> = match n_params {
        0 => instance.get_typed_func::<(), Option<Rooted<ExternRef>>>(&mut store, "f")?.call(&mut store, ())?,
        1 => {
            let f = instance.get_typed_func::<(Option<Rooted<ExternRef>>,), Option<Rooted<ExternRef>>>(&mut store, "f")?;
            let idx = store.data_mut().alloc(args[0].clone());
            let a = ExternRef::new(&mut store, idx)?;
            f.call(&mut store, (Some(a),))?
        }
        2 => {
            let f = instance.get_typed_func::<(Option<Rooted<ExternRef>>, Option<Rooted<ExternRef>>), Option<Rooted<ExternRef>>>(&mut store, "f")?;
            let idx0 = store.data_mut().alloc(args[0].clone());
            let a = ExternRef::new(&mut store, idx0)?;
            let idx1 = store.data_mut().alloc(args[1].clone());
            let b = ExternRef::new(&mut store, idx1)?;
            f.call(&mut store, (Some(a), Some(b)))?
        }
        _ => anyhow::bail!("test harness supports 0-2 params, got {n_params}"),
    };

    let idx = res.as_ref()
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
    let mut func_index = None;
    for stmt in file.stmts.iter() {
        if let StmtData::DefStmt { name, function, .. } = &stmt.data {
            if name.name == func_name { func_index = Some(function.borrow().unwrap()); }
        }
    }
    let func_index = func_index.unwrap();
    let params = MirBuilder::param_kinds(&module.functions[func_index]);
    let lowered = Lowered::build(&arena, &module, func_index);
    let compiled = compile("f", &lowered, func_index, &params)?;
    let wasm_result = run_wasm(&compiled, params.len(), args)?;
    let native = lowered.run(args, &module);
    assert_eq!(wasm_result, native, "WASM != native for {func_name}");
    Ok(())
}

// ── M0b: single-block basic arithmetic ───────────────────────────────────

#[test] fn add_two_args() -> Result<()> { check("def add(x, y):\n  return x + y\n", "add", &[Value::Int(3), Value::Int(4)]) }
#[test] fn forty_two_no_args() -> Result<()> { check("def forty_two():\n  return 42\n", "forty_two", &[]) }
#[test] fn identity_one_arg() -> Result<()> { check("def id(x):\n  return x\n", "id", &[Value::Int(99)]) }
#[test] fn arithmetic_mixed() -> Result<()> {
    check("def f(x, y):\n  t = x + y\n  return t - x\n", "f", &[Value::Int(10), Value::Int(7)])
}

// ── M1: control flow ─────────────────────────────────────────────────────

#[test] fn abs_val() -> Result<()> {
    check("def abs_val(x):\n  if x < 0:\n    return -x\n  return x\n", "abs_val", &[Value::Int(-5)])?;
    check("def abs_val(x):\n  if x < 0:\n    return -x\n  return x\n", "abs_val", &[Value::Int(42)])
}
#[test] fn if_else_both_branches() -> Result<()> {
    check("def classify(x):\n  if x > 0:\n    return 1\n  else:\n    return 0\n", "classify", &[Value::Int(5)])?;
    check("def classify(x):\n  if x > 0:\n    return 1\n  else:\n    return 0\n", "classify", &[Value::Int(-3)])
}
#[test] fn while_loop() -> Result<()> {
    check("def sum_to(n):\n  total = 0\n  i = 0\n  while i < n:\n    total = total + i\n    i = i + 1\n  return total\n", "sum_to", &[Value::Int(5)])
}
#[test] fn nested_call_no_capture() -> Result<()> {
    check("def outer(x):\n  def inner(y):\n    return y + 1\n  return inner(x)\n", "outer", &[Value::Int(41)])
}
#[test] fn nested_call_separate() -> Result<()> {
    check("def outer(x):\n  def inc(y):\n    return y + 1\n  def dbl(z):\n    return z * 2\n  return inc(dbl(x))\n", "outer", &[Value::Int(3)])
}

// ── M2: collections, strings, indexing, slicing, cells ───────────────────

#[test] fn list_construction() -> Result<()> {
    check("def f():\n  return [1, 2, 3]\n", "f", &[])
}
#[test] fn tuple_construction() -> Result<()> {
    check("def f():\n  return (1, 2, 3)\n", "f", &[])
}
#[test] fn dict_construction() -> Result<()> {
    check("def f():\n  return {\"a\": 1, \"b\": 2}\n", "f", &[])
}
#[test] fn list_index() -> Result<()> {
    check("def f(items):\n  return items[1]\n", "f",
        &[Value::List(vec![Value::Int(10), Value::Int(20), Value::Int(30)].into_boxed_slice())])
}
#[test] fn dict_field_get() -> Result<()> {
    check("def f(d):\n  return d.a\n", "f",
        &[Value::Dict(HashMap::from([(Value::String("a".into()), Value::Int(42))]))])
}
#[test] fn list_slice() -> Result<()> {
    check("def f(items):\n  return items[1:3]\n", "f",
        &[Value::List(vec![Value::Int(10), Value::Int(20), Value::Int(30), Value::Int(40)].into_boxed_slice())])
}
#[test] fn string_constant() -> Result<()> {
    check("def f():\n  return \"hello\"\n", "f", &[])
}
#[test] fn string_concat() -> Result<()> {
    // String concatenation via + operator.
    check("def f(a, b):\n  return a + b\n", "f", &[Value::String("hello ".into()), Value::String("world".into())])
}
#[test] fn for_loop_sum() -> Result<()> {
    check("def f(items):\n  total = 0\n  for x in items:\n    total = total + x\n  return total\n", "f",
        &[Value::List(vec![Value::Int(1), Value::Int(2), Value::Int(3)].into_boxed_slice())])
}
// len() is a builtin resolved as a name, not UnOp::Len — deferred to builtins.
// #[test] fn len_of_list() -> Result<()> { ... }
// ── M1c (captures): deferred ─────────────────────────────────────────────
// Cell mutation requires FreeVar access (captures), which needs the env param (M1c).
// #[test] fn cell_mutation() -> Result<()> { ... }
