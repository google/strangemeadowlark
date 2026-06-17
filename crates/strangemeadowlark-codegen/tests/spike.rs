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

//! M0b/M1: round-trip tests.
//!
//! Compile each function to WASM via `strangemeadowlark_codegen`, run it in
//! wasmtime with a minimal `externref` host ABI backed by `Vec<Value>`, and
//! assert the result equals the native interpreter (`Lowered::run`).

use anyhow::Result;
use strangemeadowlark::{
    Arena, FileUnitWithModule, Lowered, MirBuilder, StmtData, Value, parse, resolve_file,
};
use strangemeadowlark_codegen::{binop_tags, compile, unop_tags};
use wasmtime::{Engine, ExternRef, Linker, Module, Rooted, Store};

struct Host {
    slab: Vec<Value>,
}

impl Host {
    fn new() -> Self {
        Host { slab: Vec::new() }
    }
    fn alloc(&mut self, v: Value) -> u32 {
        let i = self.slab.len() as u32;
        self.slab.push(v);
        i
    }
    fn get(&self, idx: u32) -> &Value {
        &self.slab[idx as usize]
    }
}

fn idx_of<T>(val: &Option<Rooted<ExternRef>>, caller: &wasmtime::Caller<'_, T>) -> u32 {
    val.as_ref()
        .and_then(|r| r.data(caller).ok())
        .flatten()
        .and_then(|d| d.downcast_ref::<u32>().copied())
        .unwrap_or(0)
}

fn ref_of(caller: &mut wasmtime::Caller<'_, Host>, v: Value) -> Result<Option<Rooted<ExternRef>>> {
    let idx = caller.data_mut().alloc(v);
    Ok(Some(ExternRef::new(caller, idx)?))
}

/// Build a linker with the full M1 host ABI.
fn build_linker(engine: &Engine) -> Result<Linker<Host>> {
    let mut linker = Linker::new(engine);

    linker.func_wrap(
        "env", "const_i64",
        |mut c: wasmtime::Caller<'_, Host>, n: i64| -> Result<Option<Rooted<ExternRef>>> {
            ref_of(&mut c, Value::Int(n))
        },
    )?;
    linker.func_wrap(
        "env", "const_bool",
        |mut c: wasmtime::Caller<'_, Host>, b: i32| -> Result<Option<Rooted<ExternRef>>> {
            ref_of(&mut c, Value::Bool(b != 0))
        },
    )?;
    linker.func_wrap(
        "env", "const_none",
        |mut c: wasmtime::Caller<'_, Host>| -> Result<Option<Rooted<ExternRef>>> {
            ref_of(&mut c, Value::None)
        },
    )?;
    linker.func_wrap(
        "env", "binary_op",
        |mut c: wasmtime::Caller<'_, Host>,
         op: i32,
         a: Option<Rooted<ExternRef>>,
         b: Option<Rooted<ExternRef>>|
         -> Result<Option<Rooted<ExternRef>>> {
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
        },
    )?;
    linker.func_wrap(
        "env", "unary_op",
        |mut c: wasmtime::Caller<'_, Host>,
         op: i32,
         a: Option<Rooted<ExternRef>>|
         -> Result<Option<Rooted<ExternRef>>> {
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
        },
    )?;
    linker.func_wrap(
        "env", "is_truthy",
        |c: wasmtime::Caller<'_, Host>, a: Option<Rooted<ExternRef>>| -> i32 {
            let ai = idx_of(&a, &c);
            let av = c.data().get(ai).clone();
            match av {
                Value::Bool(b) => b as i32,
                Value::None => 0,
                Value::Int(i) => (i != 0) as i32,
                Value::String(s) => (!s.is_empty()) as i32,
                _ => 1,
            }
        },
    )?;

    Ok(linker)
}

/// Run the compiled WASM function `f` with `args` and return the result.
fn run_wasm(wasm: &[u8], n_params: usize, args: &[Value]) -> Result<Value> {
    let engine = Engine::default();
    let module = Module::new(&engine, wasm)?;
    let mut store = Store::new(&engine, Host::new());
    let linker = build_linker(&engine)?;
    let instance = linker.instantiate(&mut store, &module)?;

    let res: Option<Rooted<ExternRef>> = match n_params {
        0 => {
            let f = instance.get_typed_func::<(), Option<Rooted<ExternRef>>>(&mut store, "f")?;
            f.call(&mut store, ())?
        }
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
            let f = instance.get_typed_func::<
                (Option<Rooted<ExternRef>>, Option<Rooted<ExternRef>>),
                Option<Rooted<ExternRef>>,
            >(&mut store, "f")?;
            let idx0 = store.data_mut().alloc(args[0].clone());
            let a = ExternRef::new(&mut store, idx0)?;
            let idx1 = store.data_mut().alloc(args[1].clone());
            let b = ExternRef::new(&mut store, idx1)?;
            f.call(&mut store, (Some(a), Some(b)))?
        }
        _ => anyhow::bail!("test harness supports 0-2 params, got {n_params}"),
    };

    let idx = res
        .as_ref()
        .and_then(|r| r.data(&store).ok())
        .flatten()
        .and_then(|d| d.downcast_ref::<u32>().copied())
        .unwrap_or(0);
    Ok(store.data().get(idx).clone())
}

/// End-to-end: lower `func_name` from `src`, compile to WASM, run with `args`,
/// assert equals native interpreter.
fn check(src: &str, func_name: &str, args: &[Value]) -> Result<()> {
    let arena = Arena::new();
    let file = parse(&arena, src)?;
    let FileUnitWithModule { module, .. } =
        resolve_file(&file, &arena, |_| false, |_| false).map_err(|e| anyhow::anyhow!("{e:?}"))?;

    let mut func_index = None;
    for stmt in file.stmts.iter() {
        if let StmtData::DefStmt { name, function, .. } = &stmt.data {
            if name.name == func_name {
                func_index = Some(function.borrow().unwrap());
            }
        }
    }
    let func_index = func_index.unwrap();
    let params = MirBuilder::param_kinds(&module.functions[func_index]);
    let lowered = Lowered::build(&arena, &module, func_index);

    let compiled = compile("f", &lowered, func_index, &params)?;
    let wasm_result = run_wasm(&compiled.wasm, params.len(), args)?;
    let native = lowered.run(args, &module);

    assert_eq!(wasm_result, native, "WASM != native for {func_name}");
    Ok(())
}

// ── M0b: single-block basic arithmetic ───────────────────────────────────

#[test]
fn add_two_args() -> Result<()> {
    check("def add(x, y):\n  return x + y\n", "add", &[Value::Int(3), Value::Int(4)])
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

// ── M1: control flow (if/else, loops) ────────────────────────────────────

#[test]
fn abs_val() -> Result<()> {
    // if/else with comparison + unary minus.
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
    // Loop with accumulator: sum 0..n.
    check(
        "def sum_to(n):\n  total = 0\n  i = 0\n  while i < n:\n    total = total + i\n    i = i + 1\n  return total\n",
        "sum_to",
        &[Value::Int(5)],
    )
}

// ── M1: for loops (deferred — needs IndexGet, M2) ────────────────────────
// #[test]
// fn for_loop() -> Result<()> {
//     check(
//         "def sum_list(items):\n  total = 0\n  for x in items:\n    total = total + x\n  return total\n",
//         "sum_list",
//         &[Value::List(vec![Value::Int(1), Value::Int(2), Value::Int(3)].into_boxed_slice())],
//     )
// }

// ── M1: direct calls to nested functions ─────────────────────────────────

#[test]
fn nested_call_no_capture() -> Result<()> {
    // Direct call to a capture-free nested function.
    check(
        "def outer(x):\n  def inner(y):\n    return y + 1\n  return inner(x)\n",
        "outer",
        &[Value::Int(41)],
    )
}

#[test]
fn nested_call_separate() -> Result<()> {
    // Two nested functions, both called from outer (no cross-capture).
    check(
        "def outer(x):\n  def inc(y):\n    return y + 1\n  def dbl(z):\n    return z * 2\n  return inc(dbl(x))\n",
        "outer",
        &[Value::Int(3)],
    )
}
// Add this to the test to debug
