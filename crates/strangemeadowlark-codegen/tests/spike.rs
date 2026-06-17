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

//! M0b spike: round-trip tests.
//!
//! For each test function we (1) parse+resolve+lower it to MIR, (2) compile it
//! to WASM via `strangemeadowlark_codegen`, (3) run the exported WASM function
//! in wasmtime with a minimal `externref` host ABI backed by a `Vec<Value>`
//! value slab, and (4) compare the result to the native interpreter
//! (`Lowered::run`). This validates the value model, `wasm-encoder` usage, and
//! L1+L2 calling-convention specialization.
//!
//! The host ABI here is a minimal stand-in; the real ABI lives in
//! `strangemeadowlark-runtime` from M1 onward.

use anyhow::Result;
use strangemeadowlark::{
    Arena, FileUnitWithModule, Lowered, MirBuilder, StmtData, Value, parse, resolve_file,
};
use strangemeadowlark_codegen::compile_function;
use wasmtime::{Engine, ExternRef, Linker, Module, Rooted, Store};

/// A minimal host: a value slab indexed by `externref`-carried `u32`.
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
}

/// Extract the `u32` slab index carried by an externref.
fn idx_of<T>(val: &Option<Rooted<ExternRef>>, caller: &wasmtime::Caller<'_, T>) -> u32 {
    val.as_ref()
        .and_then(|r| r.data(caller).ok())
        .flatten()
        .and_then(|d| d.downcast_ref::<u32>().copied())
        .unwrap_or(0)
}

/// Run the compiled WASM function `f` (exported by `compile_function`) with
/// `args` and return the result Value. Supports 0-2 params (the spike's scope).
fn run_wasm(wasm: &[u8], n_params: usize, args: &[Value]) -> Result<Value> {
    let engine = Engine::default();
    let module = Module::new(&engine, wasm)?;
    let mut store = Store::new(&engine, Host::new());
    let mut linker = Linker::new(&engine);

    linker.func_wrap(
        "env",
        "const_i64",
        |mut caller: wasmtime::Caller<'_, Host>, n: i64| -> Result<Option<Rooted<ExternRef>>> {
            let idx = caller.data_mut().alloc(Value::Int(n));
            Ok(Some(ExternRef::new(&mut caller, idx)?))
        },
    )?;
    linker.func_wrap(
        "env",
        "const_bool",
        |mut caller: wasmtime::Caller<'_, Host>, b: i32| -> Result<Option<Rooted<ExternRef>>> {
            let idx = caller.data_mut().alloc(Value::Bool(b != 0));
            Ok(Some(ExternRef::new(&mut caller, idx)?))
        },
    )?;
    linker.func_wrap(
        "env",
        "const_none",
        |mut caller: wasmtime::Caller<'_, Host>| -> Result<Option<Rooted<ExternRef>>> {
            let idx = caller.data_mut().alloc(Value::None);
            Ok(Some(ExternRef::new(&mut caller, idx)?))
        },
    )?;
    linker.func_wrap(
        "env",
        "binary_op",
        |mut caller: wasmtime::Caller<'_, Host>,
         op: i32,
         a: Option<Rooted<ExternRef>>,
         b: Option<Rooted<ExternRef>>|
         -> Result<Option<Rooted<ExternRef>>> {
            let ai = idx_of(&a, &caller);
            let bi = idx_of(&b, &caller);
            let (av, bv) = {
                let host = caller.data();
                (host.slab[ai as usize].clone(), host.slab[bi as usize].clone())
            };
            // Reuse the interpreter's exact semantics for a faithful comparison.
            let r = match op {
                0 => Value::plus(&av, &bv),
                1 => Value::minus(&av, &bv),
                2 => Value::times(&av, &bv),
                _ => Value::Abort(format!("unknown op {op}")),
            };
            let idx = caller.data_mut().alloc(r);
            Ok(Some(ExternRef::new(&mut caller, idx)?))
        },
    )?;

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
    Ok(store.data().slab[idx as usize].clone())
}

/// End-to-end: lower `func_name` from `src`, compile to WASM, run with `args`,
/// and assert the WASM result equals the native interpreter result.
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

    let compiled = compile_function("f", &lowered, &params)?;
    let wasm_result = run_wasm(&compiled.wasm, params.len(), args)?;

    // Native interpreter ground truth (same `lowered`).
    let native = lowered.run(args, &module);

    assert_eq!(wasm_result, native, "WASM != native interpreter for {func_name}");
    Ok(())
}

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
    // t = x + y; return t - x  ==>  y  (two binary ops, single block, a temp)
    check(
        "def f(x, y):\n  t = x + y\n  return t - x\n",
        "f",
        &[Value::Int(10), Value::Int(7)],
    )
}
