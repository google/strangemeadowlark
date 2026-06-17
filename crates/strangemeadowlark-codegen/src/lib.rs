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

//! WASM code generation backend for StrangeMeadowlark.
//!
//! Compiles the resolved [`strangemeadowlark`] MIR ([`Lowered`]) into a
//! `wasm32-unknown-unknown` module. All StrangeMeadowlark values are
//! represented as `externref` handles into a host-side value slab; the
//! generated module manipulates only handles and calls host imports for every
//! operation (mirroring the design of `mangle-codegen`).
//!
//! ## Calling convention (per-function specialization)
//!
//! - **L1:** capture-free functions drop the `env` parameter.
//! - **L2:** fixed-arity, non-variadic functions take individual `externref`
//!   parameters (no args tuple, no host unpacking). Variadic / keyword-only
//!   functions keep the uniform `(env, args_tuple) -> result` signature (later).
//! - **L3** (opt-in, later): concrete scalar `StaticType` uses native WASM types.
//!
//! Direct calls use the specialized signature; indirect calls go through
//! uniform trampolines (only escaping functions get trampolines) — later.
//!
//! # Status (M0b spike)
//!
//! Minimal, verifiable lowering that de-risks the value model, `wasm-encoder`
//! usage, and L1+L2 specialization. Scope:
//! - Single-block functions (control flow arrives in M1).
//! - Capture-free (L1) and fixed-arity non-variadic (L2) only.
//! - `Instruction::Assign`/`Eval` with `Rvalue::Use`/`BinaryOp`; `Terminator::Return`.
//! - `Operand::Local`/`Constant(Int|Bool|None)`.
//! - Host imports: `const_i64`, `const_bool`, `const_none`, `binary_op`.
//!
//! See the "Strangemeadowlark Evolution Plan" note for the full design.

use anyhow::{bail, ensure, Result};
use strangemeadowlark::{
    BinOp, Instruction, Local, Operand, ParamKind, Place, Ref, Rvalue, Terminator, Value,
};
use wasm_encoder::{
    CodeSection, EntityType, ExportKind, ExportSection, Function, FunctionSection, ImportSection,
    Instruction as Wasm, Module, TypeSection, ValType,
};

pub use strangemeadowlark::Lowered;

/// The compiled output of the code generator.
pub struct CompiledModule {
    /// The WASM bytecode (`wasm32-unknown-unknown`).
    pub wasm: Vec<u8>,
}

// --- Host import indices (must match the order in the import section) ---
const IMP_CONST_I64: u32 = 0; // (i64) -> externref
const IMP_CONST_BOOL: u32 = 1; // (i32) -> externref
const IMP_CONST_NONE: u32 = 2; // () -> externref
const IMP_BINARY_OP: u32 = 3; // (i32, externref, externref) -> externref
const NUM_IMPORTS: u32 = 4;

// --- Type indices ---
const TY_CONST_I64: u32 = 0; // (i64) -> externref
const TY_CONST_BOOL: u32 = 1; // (i32) -> externref
const TY_CONST_NONE: u32 = 2; // () -> externref
const TY_BINARY_OP: u32 = 3; // (i32, externref, externref) -> externref
// The user function's type index is assigned after the import types.

/// Binary-op tags passed to the host `binary_op` import.
const OP_PLUS: i32 = 0;
const OP_MINUS: i32 = 1;
const OP_TIMES: i32 = 2;

/// Compile a single StrangeMeadowlark function to a WASM module.
///
/// `params` is the function's parameter signature, obtained via
/// [`strangemeadowlark::MirBuilder::param_kinds`]. The function is exported
/// from the module under `name`.
///
/// # M0b spike limitations
/// - The function must be capture-free (L1) and fixed-arity non-variadic (L2).
/// - Only single-block functions with `Return` terminator are supported.
/// - Only `Assign`/`Eval` of `Use`/`BinaryOp` rvalues, with `Local`/`Constant`
///   operands, are lowered.
pub fn compile_function(
    name: &str,
    lowered: &Lowered<'_>,
    params: &[ParamKind],
) -> Result<CompiledModule> {
    // --- Specialization decision (L1 + L2) ---
    ensure!(
        is_capture_free(lowered),
        "M0b spike: function `{name}` is not capture-free (L1 not satisfied)"
    );
    ensure!(
        is_fixed_arity(params),
        "M0b spike: function `{name}` is variadic/keyword-only (L2 not satisfied)"
    );
    let n_params = params.len();

    let frame_size = lowered.locals().len();
    ensure!(
        frame_size >= 1 + n_params,
        "M0b spike: frame_size {frame_size} < 1 + {n_params} params"
    );

    // --- Local index mapping ---
    // WASM locals are laid out as: [param_0 .. param_{n-1}, return, temps...]
    //   SML local 0 (return)              -> WASM n_params
    //   SML local 1..=n_params (params)   -> WASM 0..n_params-1   (sml - 1)
    //   SML local > n_params (temps)      -> WASM sml             (unchanged)
    let wasm_local = |sml: usize| -> u32 {
        if sml == 0 {
            n_params as u32
        } else if sml <= n_params {
            (sml - 1) as u32
        } else {
            sml as u32
        }
    };

    // --- Build the module ---
    let mut module = Module::new();

    // 1. Types
    let mut types = TypeSection::new();
    types.ty().function(vec![ValType::I64], vec![ValType::EXTERNREF]); // T0 const_i64
    types.ty().function(vec![ValType::I32], vec![ValType::EXTERNREF]); // T1 const_bool
    types.ty().function(vec![], vec![ValType::EXTERNREF]); // T2 const_none
    types.ty().function(
        // T3 binary_op
        vec![ValType::I32, ValType::EXTERNREF, ValType::EXTERNREF],
        vec![ValType::EXTERNREF],
    );
    // T4 user fn: (externref * n_params) -> externref
    let user_ty: u32 = 4;
    types
        .ty()
        .function(vec![ValType::EXTERNREF; n_params], vec![ValType::EXTERNREF]);
    module.section(&types);

    // 2. Imports (host ABI: constants + binary_op)
    let mut imports = ImportSection::new();
    imports.import("env", "const_i64", EntityType::Function(TY_CONST_I64));
    imports.import("env", "const_bool", EntityType::Function(TY_CONST_BOOL));
    imports.import("env", "const_none", EntityType::Function(TY_CONST_NONE));
    imports.import("env", "binary_op", EntityType::Function(TY_BINARY_OP));
    module.section(&imports);

    // 3. Functions (one user function; its index is NUM_IMPORTS)
    let mut functions = FunctionSection::new();
    functions.function(user_ty);
    module.section(&functions);

    // 4. Exports
    let mut exports = ExportSection::new();
    exports.export(name, ExportKind::Func, NUM_IMPORTS);
    module.section(&exports);

    // 5. Code
    let mut codes = CodeSection::new();
    let user_fn = emit_function(lowered, n_params, frame_size, &wasm_local)?;
    codes.function(&user_fn);
    module.section(&codes);

    Ok(CompiledModule {
        wasm: module.finish(),
    })
}

fn emit_function(
    lowered: &Lowered<'_>,
    n_params: usize,
    frame_size: usize,
    wasm_local: &impl Fn(usize) -> u32,
) -> Result<Function> {
    // Additional locals (beyond the n_params declared in the type): the return
    // slot plus any temps, all externref.
    let n_extra_locals = frame_size.saturating_sub(n_params);
    let mut func = Function::new(vec![(n_extra_locals as u32, ValType::EXTERNREF)]);

    let blocks = lowered.blocks();
    ensure!(
        blocks.len() == 1,
        "M0b spike: only single-block functions supported (got {} blocks)",
        blocks.len()
    );
    let block = &blocks[0];

    for instr in block.instructions() {
        match instr {
            Instruction::Nop | Instruction::Ascribe(..) => {}
            Instruction::Eval(rv) => {
                emit_rvalue(&mut func, rv, wasm_local)?;
                func.instruction(&Wasm::Drop);
            }
            Instruction::Assign(place, rv) => {
                let local = place_local(place)?;
                emit_rvalue(&mut func, rv, wasm_local)?;
                func.instruction(&Wasm::LocalSet(wasm_local(local.index())));
            }
            Instruction::MakeCell(_) | Instruction::MkFunc(..) => {
                bail!("M0b spike: MakeCell/MkFunc not supported")
            }
        }
    }

    match block.terminator() {
        Terminator::Return => {
            func.instruction(&Wasm::LocalGet(wasm_local(0))); // LOCAL_RETURN
            func.instruction(&Wasm::End);
        }
        other => bail!("M0b spike: terminator {other:?} not supported"),
    }
    Ok(func)
}

fn emit_rvalue(func: &mut Function, rv: &Rvalue, wasm_local: &impl Fn(usize) -> u32) -> Result<()> {
    match rv {
        Rvalue::Use(op) => emit_operand(func, op, wasm_local),
        Rvalue::BinaryOp(binop, a, b) => {
            let tag = binop_tag(*binop)?;
            func.instruction(&Wasm::I32Const(tag));
            emit_operand(func, a, wasm_local)?;
            emit_operand(func, b, wasm_local)?;
            func.instruction(&Wasm::Call(IMP_BINARY_OP));
            Ok(())
        }
        other => bail!("M0b spike: rvalue {other:?} not supported"),
    }
}

fn emit_operand(
    func: &mut Function,
    op: &Operand,
    wasm_local: &impl Fn(usize) -> u32,
) -> Result<()> {
    match op {
        Operand::Local(l) => {
            func.instruction(&Wasm::LocalGet(wasm_local(l.index())));
            Ok(())
        }
        Operand::Constant(Value::Int(i)) => {
            func.instruction(&Wasm::I64Const(*i));
            func.instruction(&Wasm::Call(IMP_CONST_I64));
            Ok(())
        }
        Operand::Constant(Value::Bool(b)) => {
            func.instruction(&Wasm::I32Const(*b as i32));
            func.instruction(&Wasm::Call(IMP_CONST_BOOL));
            Ok(())
        }
        Operand::Constant(Value::None) => {
            func.instruction(&Wasm::Call(IMP_CONST_NONE));
            Ok(())
        }
        Operand::Constant(v) => bail!("M0b spike: constant {v:?} not supported"),
        Operand::FreeVar(_) | Operand::Cell(_) | Operand::Copy(_) => {
            bail!("M0b spike: operand {op:?} not supported (not capture-free?)")
        }
    }
}

fn binop_tag(op: BinOp) -> Result<i32> {
    Ok(match op {
        BinOp::Plus => OP_PLUS,
        BinOp::Minus => OP_MINUS,
        BinOp::Times => OP_TIMES,
        _ => bail!("M0b spike: BinOp {op:?} not supported"),
    })
}

fn place_local(place: &Place) -> Result<Local> {
    ensure!(
        place.projections().is_empty(),
        "M0b spike: place projections not supported"
    );
    match place.place_ref() {
        Ref::Local(l) => Ok(l),
        Ref::FreeVar(_) => bail!("M0b spike: FreeVar place not supported"),
    }
}

/// L1: a function is capture-free if it has no cells/free-vars.
fn is_capture_free(lowered: &Lowered<'_>) -> bool {
    for b in lowered.blocks() {
        for instr in b.instructions() {
            match instr {
                Instruction::MakeCell(_) | Instruction::MkFunc(..) => return false,
                Instruction::Assign(p, rv) => {
                    if place_uses_capture(p) || rvalue_uses_capture(rv) {
                        return false;
                    }
                }
                Instruction::Eval(rv) => {
                    if rvalue_uses_capture(rv) {
                        return false;
                    }
                }
                _ => {}
            }
        }
        if terminator_uses_capture(b.terminator()) {
            return false;
        }
    }
    true
}

fn place_uses_capture(p: &Place) -> bool {
    matches!(p.place_ref(), Ref::FreeVar(_)) || !p.projections().is_empty()
}

fn rvalue_uses_capture(rv: &Rvalue) -> bool {
    match rv {
        Rvalue::Use(op) | Rvalue::UnaryOp(_, op) => operand_uses_capture(op),
        Rvalue::BinaryOp(_, a, b) => operand_uses_capture(a) || operand_uses_capture(b),
        Rvalue::IndexGet(a, b) => operand_uses_capture(a) || operand_uses_capture(b),
        Rvalue::FieldGet(op, _) => operand_uses_capture(op),
        Rvalue::Slice { x, lo, hi, step } => {
            operand_uses_capture(x)
                || lo.as_ref().is_some_and(operand_uses_capture)
                || hi.as_ref().is_some_and(operand_uses_capture)
                || step.as_ref().is_some_and(operand_uses_capture)
        }
        // Construction rvalues (Tuple/List/Dict) only reference plain `Local`s,
        // which cannot be captures (free vars appear as `Operand::FreeVar`).
        Rvalue::Tuple(_) | Rvalue::List(_) | Rvalue::Dict(_) => false,
    }
}

fn operand_uses_capture(op: &Operand) -> bool {
    matches!(op, Operand::FreeVar(_) | Operand::Cell(_) | Operand::Copy(_))
}

fn terminator_uses_capture(t: &Terminator) -> bool {
    match t {
        Terminator::ConditionalJump { cond, .. } => operand_uses_capture(cond),
        // Call's func/args are `Local` (not `Operand`); closures require MkFunc,
        // which is rejected above. No Operand-typed capture fields here.
        _ => false,
    }
}

/// L2: fixed-arity, non-variadic (every param is Positional or Optional).
fn is_fixed_arity(params: &[ParamKind]) -> bool {
    params
        .iter()
        .all(|p| matches!(p, ParamKind::Positional { .. } | ParamKind::Optional { .. }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn placeholder() {
        // The real round-trip tests (emit WASM, run in wasmtime, compare to the
        // native interpreter) live in `tests/spike.rs`.
        let _ = binop_tag(BinOp::Plus).unwrap();
    }
}
