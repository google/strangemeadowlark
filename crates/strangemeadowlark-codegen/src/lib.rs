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
//! represented as `externref` handles into a host-side value slab.
//!
//! # Status (M1)
//!
//! Multi-block control flow via `br_table` dispatch; `Jump`/`ConditionalJump`/
//! `Return`/`Abort` terminators; direct calls to capture-free fixed-arity
//! functions; nested functions emitted as separate WASM functions. Block
//! ownership is determined by CFG traversal (the MIR builder interleaves nested
//! function blocks within the parent's blocks).

use std::collections::{HashMap, HashSet};

use anyhow::{bail, ensure, Result};
use strangemeadowlark::{
    BinOp, BlockData, Instruction, Local, Operand, ParamKind, Place, Ref, Rvalue, Terminator,
    UnOp, Value,
};
use wasm_encoder::{
    BlockType, CodeSection, EntityType, ExportKind, ExportSection, Function, FunctionSection,
    ImportSection, Instruction as Wasm, Module, TypeSection, ValType,
};

pub use strangemeadowlark::Lowered;

pub struct CompiledModule {
    pub wasm: Vec<u8>,
}

pub mod binop_tags {
    pub const PLUS: i32 = 0;
    pub const MINUS: i32 = 1;
    pub const TIMES: i32 = 2;
    pub const DIV: i32 = 3;
    pub const FLOOR_DIV: i32 = 4;
    pub const MOD: i32 = 5;
    pub const BITWISE_AND: i32 = 6;
    pub const BITWISE_OR: i32 = 7;
    pub const BITWISE_XOR: i32 = 8;
    pub const SHIFT_LEFT: i32 = 9;
    pub const SHIFT_RIGHT: i32 = 10;
    pub const LT: i32 = 11;
    pub const GT: i32 = 12;
    pub const LE: i32 = 13;
    pub const GE: i32 = 14;
    pub const EQUALS: i32 = 15;
    pub const NEQ: i32 = 16;
}

pub mod unop_tags {
    pub const NOT: i32 = 0;
    pub const UNARY_MINUS: i32 = 1;
    pub const LEN: i32 = 2;
    pub const UNARY_PLUS: i32 = 3;
    pub const BITWISE_NOT: i32 = 4;
}

const IMP_CONST_I64: u32 = 0;
const IMP_CONST_BOOL: u32 = 1;
const IMP_CONST_NONE: u32 = 2;
const IMP_BINARY_OP: u32 = 3;
const IMP_UNARY_OP: u32 = 4;
const IMP_IS_TRUTHY: u32 = 5;
const NUM_IMPORTS: u32 = 6;

const TY_CONST_I64: u32 = 0;
const TY_CONST_BOOL: u32 = 1;
const TY_CONST_NONE: u32 = 2;
const TY_BINARY_OP: u32 = 3;
const TY_UNARY_OP: u32 = 4;
const TY_IS_TRUTHY: u32 = 5;

struct FuncInfo {
    func_index: usize,
    wasm_idx: u32,
    type_idx: u32,
    local_offset: usize,
    frame_size: usize,
    params: Vec<ParamKind>,
    capture_free: bool,
    fixed_arity: bool,
    /// Absolute block indices belonging to this function (from CFG traversal).
    blocks: Vec<usize>,
    /// Absolute block index → relative index (0..n).
    block_map: HashMap<usize, usize>,
}

pub fn compile(
    name: &str,
    lowered: &Lowered<'_>,
    main_func_index: usize,
    main_params: &[ParamKind],
) -> Result<CompiledModule> {
    let func_infos = build_func_infos(lowered, main_func_index, main_params)?;
    let callee_map = build_callee_map(lowered);

    let mut module = Module::new();

    let mut types = TypeSection::new();
    emit_import_types(&mut types);
    for fi in &func_infos {
        emit_func_type(&mut types, fi);
    }
    module.section(&types);

    let mut imports = ImportSection::new();
    imports.import("env", "const_i64", EntityType::Function(TY_CONST_I64));
    imports.import("env", "const_bool", EntityType::Function(TY_CONST_BOOL));
    imports.import("env", "const_none", EntityType::Function(TY_CONST_NONE));
    imports.import("env", "binary_op", EntityType::Function(TY_BINARY_OP));
    imports.import("env", "unary_op", EntityType::Function(TY_UNARY_OP));
    imports.import("env", "is_truthy", EntityType::Function(TY_IS_TRUTHY));
    module.section(&imports);

    let mut functions = FunctionSection::new();
    for fi in &func_infos {
        functions.function(fi.type_idx);
    }
    module.section(&functions);

    let mut exports = ExportSection::new();
    exports.export(name, ExportKind::Func, NUM_IMPORTS);
    module.section(&exports);

    let mut codes = CodeSection::new();
    for fi in &func_infos {
        let func = emit_function(lowered, fi, &callee_map, &func_infos)?;
        codes.function(&func);
    }
    module.section(&codes);

    Ok(CompiledModule {
        wasm: module.finish(),
    })
}

fn emit_import_types(types: &mut TypeSection) {
    types.ty().function(vec![ValType::I64], vec![ValType::EXTERNREF]);
    types.ty().function(vec![ValType::I32], vec![ValType::EXTERNREF]);
    types.ty().function(vec![], vec![ValType::EXTERNREF]);
    types.ty().function(
        vec![ValType::I32, ValType::EXTERNREF, ValType::EXTERNREF],
        vec![ValType::EXTERNREF],
    );
    types.ty().function(
        vec![ValType::I32, ValType::EXTERNREF],
        vec![ValType::EXTERNREF],
    );
    types.ty().function(vec![ValType::EXTERNREF], vec![ValType::I32]);
}

fn emit_func_type(types: &mut TypeSection, fi: &FuncInfo) {
    let param_tys: Vec<ValType> = if fi.capture_free && fi.fixed_arity {
        vec![ValType::EXTERNREF; fi.params.len()]
    } else if fi.capture_free {
        vec![ValType::EXTERNREF]
    } else {
        vec![ValType::EXTERNREF, ValType::EXTERNREF]
    };
    types.ty().function(param_tys, vec![ValType::EXTERNREF]);
}

// ── FuncInfo construction with CFG traversal ─────────────────────────────

fn build_func_infos(
    lowered: &Lowered<'_>,
    main_func_index: usize,
    main_params: &[ParamKind],
) -> Result<Vec<FuncInfo>> {
    let total_locals = lowered.locals().len();

    // Collect all function start blocks.
    let mut all_starts: Vec<(usize, usize, Vec<ParamKind>)> =
        vec![(main_func_index, 0, main_params.to_vec())];
    for (&fi, descr) in lowered.funcs() {
        all_starts.push((fi, descr.start_block(), descr.params().to_vec()));
    }
    let start_set: HashSet<usize> = all_starts.iter().map(|(_, sb, _)| *sb).collect();

    // Sort by start_block to compute local offsets.
    all_starts.sort_by_key(|(_, sb, _)| *sb);

    let mut infos = Vec::new();
    for (i, (func_index, start_block, params)) in all_starts.iter().enumerate() {
        let (frame_size, local_offset) = if i == 0 {
            // Main function: frame = total minus all nested frames; offset = 0.
            let nested_total: usize = lowered.funcs().values().map(|d| d.frame_size()).sum();
            (total_locals - nested_total, 0usize)
        } else {
            let d = &lowered.funcs()[func_index];
            (d.frame_size(), d.local_offset())
        };

        // CFG traversal to find this function's blocks (non-contiguous!).
        let blocks = collect_blocks(lowered, *start_block, &start_set);
        let block_map: HashMap<usize, usize> = blocks
            .iter()
            .enumerate()
            .map(|(rel, &abs)| (abs, rel))
            .collect();

        let capture_free = is_capture_free_blocks(lowered, &blocks, *start_block);
        let fixed_arity = is_fixed_arity(params);

        infos.push(FuncInfo {
            func_index: *func_index,
            wasm_idx: NUM_IMPORTS + i as u32,
            type_idx: NUM_IMPORTS + i as u32,
            local_offset,
            frame_size,
            params: params.clone(),
            capture_free,
            fixed_arity,
            blocks,
            block_map,
        });
    }
    Ok(infos)
}

/// Traverse the CFG from `start`, collecting all reachable blocks that don't
/// belong to another function (aren't in `other_starts`, except `start` itself).
fn collect_blocks(lowered: &Lowered<'_>, start: usize, other_starts: &HashSet<usize>) -> Vec<usize> {
    let mut visited = HashSet::new();
    let mut stack = vec![start];
    let mut blocks = Vec::new();
    while let Some(b) = stack.pop() {
        if !visited.insert(b) {
            continue;
        }
        if b != start && other_starts.contains(&b) {
            continue;
        }
        blocks.push(b);
        let block = &lowered.blocks()[b];
        match block.terminator() {
            Terminator::Jump(t) => stack.push(t.index()),
            Terminator::ConditionalJump { true_tgt, false_tgt, .. } => {
                stack.push(true_tgt.index());
                stack.push(false_tgt.index());
            }
            Terminator::Call { target, .. } => stack.push(target.index()),
            _ => {}
        }
    }
    blocks.sort();
    blocks
}

/// Callee-origin map: MIR Local (absolute) → (func_index, has_captures).
fn build_callee_map(lowered: &Lowered<'_>) -> HashMap<usize, (usize, bool)> {
    let mut func_refs: HashMap<usize, usize> = HashMap::new();
    let mut closures: HashMap<usize, (usize, bool)> = HashMap::new();

    for block in lowered.blocks() {
        for instr in block.instructions() {
            match instr {
                Instruction::Assign(place, Rvalue::Use(Operand::Constant(Value::FuncRef(idx)))) => {
                    if let Ref::Local(l) = place.place_ref() {
                        func_refs.insert(l.index(), *idx);
                    }
                }
                Instruction::Assign(place, Rvalue::Tuple(elems)) => {
                    if let Ref::Local(l) = place.place_ref() {
                        if let Some(&fidx) = func_refs.get(&elems[0].index()) {
                            closures.insert(l.index(), (fidx, elems.len() > 1));
                        }
                    }
                }
                Instruction::Assign(place, Rvalue::Use(Operand::Local(src))) => {
                    if let Ref::Local(l) = place.place_ref() {
                        if let Some(&v) = closures.get(&src.index()) {
                            closures.insert(l.index(), v);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    closures
}

// ── Function body emission ───────────────────────────────────────────────

struct EmitCtx<'a> {
    fi: &'a FuncInfo,
    lowered: &'a Lowered<'a>,
    callee_map: &'a HashMap<usize, (usize, bool)>,
    func_infos: &'a [FuncInfo],
}

impl<'a> EmitCtx<'a> {
    fn wasm_local(&self, mir_local: usize) -> u32 {
        // MIR local indices are frame-relative (0 = return, 1..=n_params = params).
        let n_params = self.fi.params.len();
        if mir_local == 0 {
            n_params as u32
        } else if mir_local <= n_params {
            (mir_local - 1) as u32
        } else {
            mir_local as u32
        }
    }
    fn return_local(&self) -> u32 {
        self.wasm_local(0) // MIR local 0 is always the return slot
    }
    fn rel_block(&self, abs: usize) -> usize {
        *self.fi.block_map.get(&abs).unwrap_or_else(|| panic!("block {abs} not in function's block map"))
    }
}

fn emit_function(
    lowered: &Lowered<'_>,
    fi: &FuncInfo,
    callee_map: &HashMap<usize, (usize, bool)>,
    func_infos: &[FuncInfo],
) -> Result<Function> {
    let n_params = fi.params.len();
    // Compute max MIR local index in this function's blocks. The builder
    // interleaves nested locals, so frame_size alone doesn't cover all indices.
    let max_local = fi
        .blocks
        .iter()
        .flat_map(|&b| collect_local_indices(&lowered.blocks()[b]))
        .max()
        .unwrap_or(0);
    let n_wasm_locals = max_local + 1;
    let n_extra = n_wasm_locals.saturating_sub(n_params);
    let n_blocks = fi.blocks.len();
    let multi = n_blocks > 1;

    let local_decls: Vec<(u32, ValType)> = if multi {
        vec![(n_extra as u32, ValType::EXTERNREF), (1, ValType::I32)]
    } else {
        vec![(n_extra as u32, ValType::EXTERNREF)]
    };
    let mut func = Function::new(local_decls);
    let next_local = if multi { Some((n_extra + n_params) as u32) } else { None };

    let ctx = EmitCtx { fi, lowered, callee_map, func_infos };

    if !multi {
        let block = &lowered.blocks()[fi.blocks[0]];
        emit_instructions(&mut func, block, &ctx)?;
        emit_terminator(&mut func, block, &ctx, next_local, 0)?;
        func.instruction(&Wasm::End);
        return Ok(func);
    }

    // Multi-block: br_table dispatch.
    let next = next_local.unwrap();
    func.instruction(&Wasm::Loop(BlockType::Empty)); // $top

    // Open blocks: $default (depth n), $B_{n-1}..$B_0 (depths n-1..0).
    func.instruction(&Wasm::Block(BlockType::Empty)); // $default
    for _ in 0..n_blocks {
        func.instruction(&Wasm::Block(BlockType::Empty));
    }

    // br_table inside $B_0 (innermost).
    let targets: Vec<u32> = (0..n_blocks as u32).collect();
    func.instruction(&Wasm::LocalGet(next));
    func.instruction(&Wasm::BrTable(std::borrow::Cow::Owned(targets), n_blocks as u32));
    func.instruction(&Wasm::End); // close $B_0

    // Emit each block's body + terminator.
    for (i, &abs_block) in fi.blocks.iter().enumerate() {
        let block = &lowered.blocks()[abs_block];
        emit_instructions(&mut func, block, &ctx)?;
        let br_top = (n_blocks - i) as u32;
        emit_terminator(&mut func, block, &ctx, Some(next), br_top)?;
        if i < n_blocks - 1 {
            func.instruction(&Wasm::End); // close $B_{i+1}
        }
    }

    // $default body
    func.instruction(&Wasm::Unreachable);
    func.instruction(&Wasm::End); // close $default
    func.instruction(&Wasm::Unreachable);
    func.instruction(&Wasm::End); // close $top
    func.instruction(&Wasm::Unreachable);
    func.instruction(&Wasm::End); // function end
    Ok(func)
}

fn emit_instructions(func: &mut Function, block: &BlockData, ctx: &EmitCtx<'_>) -> Result<()> {
    for instr in block.instructions() {
        match instr {
            Instruction::Nop | Instruction::Ascribe(..) | Instruction::MakeCell(_)
            | Instruction::MkFunc(..) => {}
            Instruction::Eval(rv) => {
                emit_rvalue(func, rv, ctx)?;
                func.instruction(&Wasm::Drop);
            }
            Instruction::Assign(place, rv) => {
                let local = place_local(place)?;
                emit_rvalue(func, rv, ctx)?;
                func.instruction(&Wasm::LocalSet(ctx.wasm_local(local.index())));
            }
        }
    }
    Ok(())
}

fn emit_terminator(
    func: &mut Function,
    block: &BlockData,
    ctx: &EmitCtx<'_>,
    next: Option<u32>,
    br_top: u32,
) -> Result<()> {
    match block.terminator() {
        Terminator::Return => {
            func.instruction(&Wasm::LocalGet(ctx.return_local()));
            func.instruction(&Wasm::Return);
        }
        Terminator::Jump(target) => {
            let n = next.unwrap();
            func.instruction(&Wasm::I32Const(ctx.rel_block(target.index()) as i32));
            func.instruction(&Wasm::LocalSet(n));
            func.instruction(&Wasm::Br(br_top));
        }
        Terminator::ConditionalJump { cond, true_tgt, false_tgt } => {
            let n = next.unwrap();
            emit_operand(func, cond, ctx)?;
            func.instruction(&Wasm::Call(IMP_IS_TRUTHY));
            func.instruction(&Wasm::If(BlockType::Empty));
            func.instruction(&Wasm::I32Const(ctx.rel_block(true_tgt.index()) as i32));
            func.instruction(&Wasm::LocalSet(n));
            func.instruction(&Wasm::Else);
            func.instruction(&Wasm::I32Const(ctx.rel_block(false_tgt.index()) as i32));
            func.instruction(&Wasm::LocalSet(n));
            func.instruction(&Wasm::End);
            func.instruction(&Wasm::Br(br_top));
        }
        Terminator::Call {
            func: callee, args, kwargs, starred_arg, starstar_arg, destination, target,
        } => {
            let n = next.unwrap();
            emit_direct_call(func, *callee, args, kwargs, *starred_arg, *starstar_arg, ctx)?;
            func.instruction(&Wasm::LocalSet(ctx.wasm_local(destination.index())));
            func.instruction(&Wasm::I32Const(ctx.rel_block(target.index()) as i32));
            func.instruction(&Wasm::LocalSet(n));
            func.instruction(&Wasm::Br(br_top));
        }
        Terminator::Abort(_) => {
            func.instruction(&Wasm::Unreachable);
        }
    }
    Ok(())
}

fn emit_direct_call(
    func: &mut Function,
    callee: Local,
    args: &[Local],
    kwargs: &[(String, Local)],
    starred: Option<Local>,
    starstar: Option<Local>,
    ctx: &EmitCtx<'_>,
) -> Result<()> {
    let (func_index, has_captures) = ctx
        .callee_map
        .get(&callee.index())
        .copied()
        .ok_or_else(|| anyhow::anyhow!("M1: indirect call (callee Local {} not in callee map)", callee.index()))?;

    ensure!(!has_captures, "M1: direct call to function with captures not yet supported");
    ensure!(kwargs.is_empty(), "M1: keyword args in direct calls not yet supported");
    ensure!(starred.is_none(), "M1: *args in direct calls not yet supported");
    ensure!(starstar.is_none(), "M1: **kwargs in direct calls not yet supported");

    let target_fi = ctx
        .func_infos
        .iter()
        .find(|fi| fi.func_index == func_index)
        .ok_or_else(|| anyhow::anyhow!("M1: callee func_index {} not in module", func_index))?;

    ensure!(
        target_fi.capture_free && target_fi.fixed_arity,
        "M1: call target not capture-free fixed-arity (func_index {})", func_index
    );

    let n_target_params = target_fi.params.len();
    ensure!(args.len() == n_target_params, "M1: arity mismatch (got {} args, expected {})", args.len(), n_target_params);

    for a in args {
        func.instruction(&Wasm::LocalGet(ctx.wasm_local(a.index())));
    }
    func.instruction(&Wasm::Call(target_fi.wasm_idx));
    Ok(())
}

// ── Rvalue / Operand emission ────────────────────────────────────────────

fn emit_rvalue(func: &mut Function, rv: &Rvalue, ctx: &EmitCtx<'_>) -> Result<()> {
    match rv {
        Rvalue::Use(op) => emit_operand(func, op, ctx),
        Rvalue::BinaryOp(op, a, b) => {
            func.instruction(&Wasm::I32Const(binop_tag(*op)?));
            emit_operand(func, a, ctx)?;
            emit_operand(func, b, ctx)?;
            func.instruction(&Wasm::Call(IMP_BINARY_OP));
            Ok(())
        }
        Rvalue::UnaryOp(op, a) => {
            func.instruction(&Wasm::I32Const(unop_tag(*op)?));
            emit_operand(func, a, ctx)?;
            func.instruction(&Wasm::Call(IMP_UNARY_OP));
            Ok(())
        }
        // Closure tuples only appear in closure creation. For direct calls, the
        // callee_map resolves the target without reading the tuple.
        Rvalue::Tuple(_) => {
            func.instruction(&Wasm::Call(IMP_CONST_NONE));
            Ok(())
        }
        other => bail!("M1: rvalue {other:?} not supported"),
    }
}

fn emit_operand(func: &mut Function, op: &Operand, ctx: &EmitCtx<'_>) -> Result<()> {
    match op {
        Operand::Local(l) => {
            func.instruction(&Wasm::LocalGet(ctx.wasm_local(l.index())));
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
        Operand::Constant(Value::None) | Operand::Constant(Value::FuncRef(_)) => {
            func.instruction(&Wasm::Call(IMP_CONST_NONE));
            Ok(())
        }
        Operand::Constant(v) => bail!("M1: constant {v:?} not supported"),
        // Copy of a plain local (no projections) = just read the local. This
        // appears in closure-creation patterns; the value is never consumed
        // for direct calls (the closure tuple becomes a `none` placeholder).
        Operand::Copy(place) => {
            ensure!(place.projections().is_empty(), "M1: Copy with projections not supported");
            match place.place_ref() {
                Ref::Local(l) => {
                    func.instruction(&Wasm::LocalGet(ctx.wasm_local(l.index())));
                    Ok(())
                }
                Ref::FreeVar(_) => bail!("M1: FreeVar copy not supported (captures)"),
            }
        }
        Operand::FreeVar(_) | Operand::Cell(_) => {
            bail!("M1: operand {op:?} not supported (captures not yet implemented)")
        }
    }
}

fn binop_tag(op: BinOp) -> Result<i32> {
    Ok(match op {
        BinOp::Plus => binop_tags::PLUS,
        BinOp::Minus => binop_tags::MINUS,
        BinOp::Times => binop_tags::TIMES,
        BinOp::Div => binop_tags::DIV,
        BinOp::FloorDiv => binop_tags::FLOOR_DIV,
        BinOp::RemFloorDivOrStringInterpolation => binop_tags::MOD,
        BinOp::BitwiseAnd => binop_tags::BITWISE_AND,
        BinOp::BitwiseOr => binop_tags::BITWISE_OR,
        BinOp::BitwiseXor => binop_tags::BITWISE_XOR,
        BinOp::ShiftLeft => binop_tags::SHIFT_LEFT,
        BinOp::ShiftRight => binop_tags::SHIFT_RIGHT,
        BinOp::Lt => binop_tags::LT,
        BinOp::Gt => binop_tags::GT,
        BinOp::Le => binop_tags::LE,
        BinOp::Ge => binop_tags::GE,
        BinOp::Equals => binop_tags::EQUALS,
        BinOp::Neq => binop_tags::NEQ,
        _ => bail!("M1: BinOp {op:?} not supported"),
    })
}

fn unop_tag(op: UnOp) -> Result<i32> {
    Ok(match op {
        UnOp::Not => unop_tags::NOT,
        UnOp::UnaryMinus => unop_tags::UNARY_MINUS,
        UnOp::Len => unop_tags::LEN,
        UnOp::UnaryPlus => unop_tags::UNARY_PLUS,
        UnOp::BitwiseNot => unop_tags::BITWISE_NOT,
        _ => bail!("M1: UnOp {op:?} not supported"),
    })
}

fn place_local(place: &Place) -> Result<Local> {
    ensure!(place.projections().is_empty(), "M1: place projections not supported");
    match place.place_ref() {
        Ref::Local(l) => Ok(l),
        Ref::FreeVar(_) => bail!("M1: FreeVar place not supported"),
    }
}

/// Collect all MIR local indices referenced in a block (instructions + terminator).
/// Used to determine how many WASM locals a function needs (the builder interleaves
/// nested function locals, so frame_size alone underestimates).
fn collect_local_indices(block: &BlockData) -> Vec<usize> {
    let mut indices = Vec::new();
    for instr in block.instructions() {
        match instr {
            Instruction::MakeCell(l) | Instruction::MkFunc(l, _) => {
                indices.push(l.index());
            }
            Instruction::Assign(place, rv) => {
                if let Ref::Local(l) = place.place_ref() {
                    indices.push(l.index());
                }
                indices.extend(rvalue_locals(rv));
            }
            Instruction::Eval(rv) => {
                indices.extend(rvalue_locals(rv));
            }
            _ => {}
        }
    }
    match block.terminator() {
        Terminator::Call { func, args, kwargs, starred_arg, starstar_arg, destination, .. } => {
            indices.push(func.index());
            indices.push(destination.index());
            indices.extend(args.iter().map(|l| l.index()));
            indices.extend(kwargs.iter().map(|(_, l)| l.index()));
            if let Some(l) = starred_arg { indices.push(l.index()); }
            if let Some(l) = starstar_arg { indices.push(l.index()); }
        }
        Terminator::ConditionalJump { cond, .. } => {
            indices.extend(operand_locals(cond));
        }
        _ => {}
    }
    indices
}

fn rvalue_locals(rv: &Rvalue) -> Vec<usize> {
    match rv {
        Rvalue::Use(op) | Rvalue::UnaryOp(_, op) => operand_locals(op),
        Rvalue::BinaryOp(_, a, b) | Rvalue::IndexGet(a, b) => {
            let mut v = operand_locals(a);
            v.extend(operand_locals(b));
            v
        }
        Rvalue::FieldGet(op, _) => operand_locals(op),
        Rvalue::Slice { x, lo, hi, step } => {
            let mut v = operand_locals(x);
            if let Some(o) = lo { v.extend(operand_locals(o)); }
            if let Some(o) = hi { v.extend(operand_locals(o)); }
            if let Some(o) = step { v.extend(operand_locals(o)); }
            v
        }
        Rvalue::Tuple(ls) | Rvalue::List(ls) => ls.iter().map(|l| l.index()).collect(),
        Rvalue::Dict(pairs) => pairs.iter().flat_map(|(a, b)| [a.index(), b.index()]).collect(),
    }
}

fn operand_locals(op: &Operand) -> Vec<usize> {
    match op {
        Operand::Local(l) | Operand::Cell(l) => vec![l.index()],
        Operand::Copy(place) => {
            if let Ref::Local(l) = place.place_ref() { vec![l.index()] } else { vec![] }
        }
        _ => vec![],
    }
}

// ── Specialization checks ────────────────────────────────────────────────

/// A function is capture-free if it has no FreeVar accesses in its own blocks.
/// Closure-creation instructions (MakeCell, MkFunc, Copy of locals) do NOT
/// count as captures — they create closures for nested functions.
fn is_capture_free_blocks(lowered: &Lowered<'_>, blocks: &[usize], _start: usize) -> bool {
    for &b in blocks {
        let block = &lowered.blocks()[b];
        for instr in block.instructions() {
            match instr {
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
        if terminator_uses_capture(block.terminator()) {
            return false;
        }
    }
    true
}

fn place_uses_capture(p: &Place) -> bool {
    matches!(p.place_ref(), Ref::FreeVar(_))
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
        // Tuple/List/Dict construction only references plain Locals, not captures.
        Rvalue::Tuple(_) | Rvalue::List(_) | Rvalue::Dict(_) => false,
    }
}

/// Only FreeVar operands are captures. Cell and Copy(Local) are closure
/// creation or cell-owner access, not captures of the current function.
fn operand_uses_capture(op: &Operand) -> bool {
    match op {
        Operand::FreeVar(_) => true,
        Operand::Copy(place) => matches!(place.place_ref(), Ref::FreeVar(_)),
        _ => false,
    }
}

fn terminator_uses_capture(t: &Terminator) -> bool {
    match t {
        Terminator::ConditionalJump { cond, .. } => operand_uses_capture(cond),
        _ => false,
    }
}

fn is_fixed_arity(params: &[ParamKind]) -> bool {
    params
        .iter()
        .all(|p| matches!(p, ParamKind::Positional { .. } | ParamKind::Optional { .. }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn op_tags_present() {
        assert_eq!(binop_tag(BinOp::Plus).unwrap(), binop_tags::PLUS);
        assert_eq!(unop_tag(UnOp::UnaryMinus).unwrap(), unop_tags::UNARY_MINUS);
    }
}
