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
//! # Status (M2)
//!
//! Multi-block control flow via `br_table` dispatch; direct calls to
//! capture-free fixed-arity functions; nested functions; collections
//! (List/Tuple/Dict via compound protocol); cells (MakeCell + cell_get/set);
//! IndexGet/FieldGet/Slice; string/float/bytes constants; captures (FreeVar).

use std::collections::{HashMap, HashSet};

use anyhow::{bail, ensure, Result};
use strangemeadowlark::{
    BinOp, BlockData, Instruction, Local, Operand, ParamKind, Place, Projection, Ref, Rvalue,
    Terminator, UnOp, Value,
};
use wasm_encoder::{
    BlockType, CodeSection, EntityType, ExportKind, ExportSection, Function, FunctionSection,
    ImportSection, Instruction as Wasm, Module, TypeSection, ValType,
};

pub use strangemeadowlark::Lowered;

/// The compiled output of the code generator.
pub struct CompiledModule {
    pub wasm: Vec<u8>,
    /// String constants table (index 0 = first string, referenced as `str_id - 1`).
    pub strings: Vec<String>,
}

// ── Public op-tag constants ──────────────────────────────────────────────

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

/// Compound kinds for `compound_begin`.
pub mod compound_kinds {
    pub const LIST: i32 = 0;
    pub const TUPLE: i32 = 1;
    pub const DICT: i32 = 2;
}

// ── Host import / type indices ───────────────────────────────────────────
// Imports are ordered: must match the import section and the type section.
const IMP_CONST_I64: u32 = 0; // (i64) -> externref
const IMP_CONST_F64: u32 = 1; // (f64) -> externref
const IMP_CONST_BOOL: u32 = 2; // (i32) -> externref
const IMP_CONST_NONE: u32 = 3; // () -> externref
const IMP_CONST_STR: u32 = 4; // (i32) -> externref
const IMP_CONST_BYTES: u32 = 5; // (i32, i32) -> externref  (ptr, len in linear mem)
const IMP_BINARY_OP: u32 = 6; // (i32, externref, externref) -> externref
const IMP_UNARY_OP: u32 = 7; // (i32, externref) -> externref
const IMP_IS_TRUTHY: u32 = 8; // (externref) -> i32
const IMP_COMPOUND_BEGIN: u32 = 9; // (i32) -> ()
const IMP_COMPOUND_PUSH: u32 = 10; // (externref) -> ()
const IMP_COMPOUND_END: u32 = 11; // () -> externref
const IMP_INDEX_GET: u32 = 12; // (externref, externref) -> externref
const IMP_FIELD_GET: u32 = 13; // (externref, i32) -> externref
const IMP_SLICE: u32 = 14; // (externref, externref, externref, externref) -> externref
const IMP_MAKE_CELL: u32 = 15; // (externref) -> externref
const IMP_CELL_GET: u32 = 16; // (externref) -> externref
const IMP_CELL_SET: u32 = 17; // (externref, externref) -> ()
const NUM_IMPORTS: u32 = 18;

// Type indices (must match emit_import_types order).
const TY_CONST_I64: u32 = 0;
const TY_CONST_F64: u32 = 1;
const TY_CONST_BOOL: u32 = 2;
const TY_CONST_NONE: u32 = 3;
const TY_CONST_STR: u32 = 4;
const TY_CONST_BYTES: u32 = 5;
const TY_BINARY_OP: u32 = 6;
const TY_UNARY_OP: u32 = 7;
const TY_IS_TRUTHY: u32 = 8;
const TY_COMPOUND_BEGIN: u32 = 9;
const TY_COMPOUND_PUSH: u32 = 10;
const TY_COMPOUND_END: u32 = 11;
const TY_INDEX_GET: u32 = 12;
const TY_FIELD_GET: u32 = 13;
const TY_SLICE: u32 = 14;
const TY_MAKE_CELL: u32 = 15;
const TY_CELL_GET: u32 = 16;
const TY_CELL_SET: u32 = 17;

struct FuncInfo {
    func_index: usize,
    wasm_idx: u32,
    type_idx: u32,
    local_offset: usize,
    frame_size: usize,
    params: Vec<ParamKind>,
    capture_free: bool,
    fixed_arity: bool,
    blocks: Vec<usize>,
    block_map: HashMap<usize, usize>,
}

/// String table builder: deduplicates strings and assigns IDs.
struct StringTable {
    map: HashMap<String, u32>,
    list: Vec<String>,
}

impl StringTable {
    fn new() -> Self {
        StringTable { map: HashMap::new(), list: Vec::new() }
    }
    /// Intern a string, returning its 1-based ID (0 is reserved for "no string").
    fn intern(&mut self, s: &str) -> u32 {
        if let Some(&id) = self.map.get(s) {
            return id;
        }
        let id = (self.list.len() + 1) as u32;
        self.list.push(s.to_string());
        self.map.insert(s.to_string(), id);
        id
    }
    fn finish(self) -> Vec<String> {
        self.list
    }
}

pub fn compile(
    name: &str,
    lowered: &Lowered<'_>,
    main_func_index: usize,
    main_params: &[ParamKind],
) -> Result<CompiledModule> {
    let func_infos = build_func_infos(lowered, main_func_index, main_params)?;
    let callee_map = build_callee_map(lowered);
    let mut strings = StringTable::new();

    let mut module = Module::new();

    let mut types = TypeSection::new();
    emit_import_types(&mut types);
    for fi in &func_infos {
        emit_func_type(&mut types, fi);
    }
    module.section(&types);

    let mut imports = ImportSection::new();
    emit_imports(&mut imports);
    module.section(&imports);

    let mut functions = FunctionSection::new();
    for fi in &func_infos {
        functions.function(fi.type_idx);
    }
    module.section(&functions);

    // Memory for const_bytes (ptr,len into linear memory).
    let mut memories = wasm_encoder::MemorySection::new();
    memories.memory(wasm_encoder::MemoryType {
        minimum: 1,
        maximum: Some(1),
        memory64: false,
        shared: false,
        page_size_log2: None,
    });
    module.section(&memories);

    // Exports (must come after memories in the section order).
    let mut exports = ExportSection::new();
    exports.export(name, ExportKind::Func, NUM_IMPORTS);
    module.section(&exports);

    // Data section: write all bytes constants into linear memory at known offsets.
    let mut data_section = wasm_encoder::DataSection::new();
    let mut bytes_offsets: HashMap<Vec<u8>, u32> = HashMap::new();
    let mut mem_offset: u32 = 0;
    // Collect all bytes constants from the MIR.
    for block in lowered.blocks() {
        for instr in block.instructions() {
            if let Instruction::Assign(_, rv) = instr {
                collect_bytes(rv, &mut bytes_offsets, &mut mem_offset, &mut data_section);
            }
        }
    }
    if !bytes_offsets.is_empty() {
        module.section(&data_section);
    }

    let mut codes = CodeSection::new();
    for fi in &func_infos {
        let func = emit_function(lowered, fi, &callee_map, &func_infos, &mut strings, &bytes_offsets)?;
        codes.function(&func);
    }
    module.section(&codes);

    Ok(CompiledModule {
        wasm: module.finish(),
        strings: strings.finish(),
    })
}

fn collect_bytes(
    rv: &Rvalue,
    offsets: &mut HashMap<Vec<u8>, u32>,
    mem_offset: &mut u32,
    data: &mut wasm_encoder::DataSection,
) {
    if let Rvalue::Use(Operand::Constant(Value::Bytes(b))) = rv {
        let key = b.to_vec();
        if !offsets.contains_key(&key) {
            let off = *mem_offset;
            offsets.insert(key.clone(), off);
            data.active(
                0,
                &wasm_encoder::ConstExpr::i32_const(off as i32),
                key.clone(),
            );
            *mem_offset += key.len() as u32;
        }
    }
}

fn emit_imports(imports: &mut ImportSection) {
    imports.import("env", "const_i64", EntityType::Function(TY_CONST_I64));
    imports.import("env", "const_f64", EntityType::Function(TY_CONST_F64));
    imports.import("env", "const_bool", EntityType::Function(TY_CONST_BOOL));
    imports.import("env", "const_none", EntityType::Function(TY_CONST_NONE));
    imports.import("env", "const_str", EntityType::Function(TY_CONST_STR));
    imports.import("env", "const_bytes", EntityType::Function(TY_CONST_BYTES));
    imports.import("env", "binary_op", EntityType::Function(TY_BINARY_OP));
    imports.import("env", "unary_op", EntityType::Function(TY_UNARY_OP));
    imports.import("env", "is_truthy", EntityType::Function(TY_IS_TRUTHY));
    imports.import("env", "compound_begin", EntityType::Function(TY_COMPOUND_BEGIN));
    imports.import("env", "compound_push", EntityType::Function(TY_COMPOUND_PUSH));
    imports.import("env", "compound_end", EntityType::Function(TY_COMPOUND_END));
    imports.import("env", "index_get", EntityType::Function(TY_INDEX_GET));
    imports.import("env", "field_get", EntityType::Function(TY_FIELD_GET));
    imports.import("env", "slice", EntityType::Function(TY_SLICE));
    imports.import("env", "make_cell", EntityType::Function(TY_MAKE_CELL));
    imports.import("env", "cell_get", EntityType::Function(TY_CELL_GET));
    imports.import("env", "cell_set", EntityType::Function(TY_CELL_SET));
}

fn emit_import_types(types: &mut TypeSection) {
    types.ty().function(vec![ValType::I64], vec![ValType::EXTERNREF]); // 0 const_i64
    types.ty().function(vec![ValType::F64], vec![ValType::EXTERNREF]); // 1 const_f64
    types.ty().function(vec![ValType::I32], vec![ValType::EXTERNREF]); // 2 const_bool
    types.ty().function(vec![], vec![ValType::EXTERNREF]); // 3 const_none
    types.ty().function(vec![ValType::I32], vec![ValType::EXTERNREF]); // 4 const_str
    types.ty().function(vec![ValType::I32, ValType::I32], vec![ValType::EXTERNREF]); // 5 const_bytes
    types.ty().function(
        vec![ValType::I32, ValType::EXTERNREF, ValType::EXTERNREF],
        vec![ValType::EXTERNREF],
    ); // 6 binary_op
    types.ty().function(
        vec![ValType::I32, ValType::EXTERNREF],
        vec![ValType::EXTERNREF],
    ); // 7 unary_op
    types.ty().function(vec![ValType::EXTERNREF], vec![ValType::I32]); // 8 is_truthy
    types.ty().function(vec![ValType::I32], vec![]); // 9 compound_begin
    types.ty().function(vec![ValType::EXTERNREF], vec![]); // 10 compound_push
    types.ty().function(vec![], vec![ValType::EXTERNREF]); // 11 compound_end
    types.ty().function(
        vec![ValType::EXTERNREF, ValType::EXTERNREF],
        vec![ValType::EXTERNREF],
    ); // 12 index_get
    types.ty().function(
        vec![ValType::EXTERNREF, ValType::I32],
        vec![ValType::EXTERNREF],
    ); // 13 field_get
    types.ty().function(
        vec![ValType::EXTERNREF, ValType::EXTERNREF, ValType::EXTERNREF, ValType::EXTERNREF],
        vec![ValType::EXTERNREF],
    ); // 14 slice
    types.ty().function(
        vec![ValType::EXTERNREF],
        vec![ValType::EXTERNREF],
    ); // 15 make_cell
    types.ty().function(
        vec![ValType::EXTERNREF],
        vec![ValType::EXTERNREF],
    ); // 16 cell_get
    types.ty().function(
        vec![ValType::EXTERNREF, ValType::EXTERNREF],
        vec![],
    ); // 17 cell_set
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

    let mut all_starts: Vec<(usize, usize, Vec<ParamKind>)> =
        vec![(main_func_index, 0, main_params.to_vec())];
    for (&fi, descr) in lowered.funcs() {
        all_starts.push((fi, descr.start_block(), descr.params().to_vec()));
    }
    let start_set: HashSet<usize> = all_starts.iter().map(|(_, sb, _)| *sb).collect();

    all_starts.sort_by_key(|(_, sb, _)| *sb);

    let mut infos = Vec::new();
    for (i, (func_index, start_block, params)) in all_starts.iter().enumerate() {
        let (frame_size, local_offset) = if i == 0 {
            let nested_total: usize = lowered.funcs().values().map(|d| d.frame_size()).sum();
            (total_locals - nested_total, 0usize)
        } else {
            let d = &lowered.funcs()[func_index];
            (d.frame_size(), d.local_offset())
        };

        let blocks = collect_blocks(lowered, *start_block, &start_set);
        let block_map: HashMap<usize, usize> = blocks
            .iter()
            .enumerate()
            .map(|(rel, &abs)| (abs, rel))
            .collect();

        let capture_free = is_capture_free_blocks(lowered, &blocks);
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

fn collect_blocks(lowered: &Lowered<'_>, start: usize, other_starts: &HashSet<usize>) -> Vec<usize> {
    let mut visited = HashSet::new();
    let mut stack = vec![start];
    let mut blocks = Vec::new();
    while let Some(b) = stack.pop() {
        if !visited.insert(b) { continue; }
        if b != start && other_starts.contains(&b) { continue; }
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

/// Callee-origin map: MIR Local → (func_index, has_captures).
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
    strings: &'a mut StringTable,
    bytes_offsets: &'a HashMap<Vec<u8>, u32>,
}

impl<'a> EmitCtx<'a> {
    fn wasm_local(&self, mir_local: usize) -> u32 {
        let n_params = self.fi.params.len();
        if mir_local == 0 { n_params as u32 }
        else if mir_local <= n_params { (mir_local - 1) as u32 }
        else { mir_local as u32 }
    }
    fn return_local(&self) -> u32 { self.wasm_local(0) }
    fn rel_block(&self, abs: usize) -> usize {
        *self.fi.block_map.get(&abs).unwrap_or_else(|| panic!("block {abs} not in block map"))
    }
    fn intern_str(&mut self, s: &str) -> u32 { self.strings.intern(s) }
}

fn emit_function(
    lowered: &Lowered<'_>,
    fi: &FuncInfo,
    callee_map: &HashMap<usize, (usize, bool)>,
    func_infos: &[FuncInfo],
    strings: &mut StringTable,
    bytes_offsets: &HashMap<Vec<u8>, u32>,
) -> Result<Function> {
    let n_params = fi.params.len();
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

    let mut ctx = EmitCtx { fi, lowered, callee_map, func_infos, strings, bytes_offsets };

    if !multi {
        let block = &lowered.blocks()[fi.blocks[0]];
        emit_instructions(&mut func, block, &mut ctx)?;
        emit_terminator(&mut func, block, &mut ctx, next_local, 0)?;
        func.instruction(&Wasm::End);
        return Ok(func);
    }

    let next = next_local.unwrap();
    func.instruction(&Wasm::Loop(BlockType::Empty));

    func.instruction(&Wasm::Block(BlockType::Empty));
    for _ in 0..n_blocks {
        func.instruction(&Wasm::Block(BlockType::Empty));
    }

    let targets: Vec<u32> = (0..n_blocks as u32).collect();
    func.instruction(&Wasm::LocalGet(next));
    func.instruction(&Wasm::BrTable(std::borrow::Cow::Owned(targets), n_blocks as u32));
    func.instruction(&Wasm::End);

    for (i, &abs_block) in fi.blocks.iter().enumerate() {
        let block = &lowered.blocks()[abs_block];
        emit_instructions(&mut func, block, &mut ctx)?;
        let br_top = (n_blocks - i) as u32;
        emit_terminator(&mut func, block, &mut ctx, Some(next), br_top)?;
        if i < n_blocks - 1 {
            func.instruction(&Wasm::End);
        }
    }

    func.instruction(&Wasm::Unreachable);
    func.instruction(&Wasm::End); // $default
    func.instruction(&Wasm::Unreachable);
    func.instruction(&Wasm::End); // $top
    func.instruction(&Wasm::Unreachable);
    func.instruction(&Wasm::End); // function end
    Ok(func)
}

fn emit_instructions(func: &mut Function, block: &BlockData, ctx: &mut EmitCtx<'_>) -> Result<()> {
    for instr in block.instructions() {
        match instr {
            Instruction::Nop | Instruction::Ascribe(..) => {}
            Instruction::MakeCell(l) => {
                func.instruction(&Wasm::LocalGet(ctx.wasm_local(l.index())));
                func.instruction(&Wasm::Call(IMP_MAKE_CELL));
                func.instruction(&Wasm::LocalSet(ctx.wasm_local(l.index())));
            }
            Instruction::MkFunc(_, _) => { /* no-op: closures built as Tuple */ }
            Instruction::Eval(rv) => {
                emit_rvalue(func, rv, ctx)?;
                func.instruction(&Wasm::Drop);
            }
            Instruction::Assign(place, rv) => {
                emit_assign(func, place, rv, ctx)?;
            }
        }
    }
    Ok(())
}

/// Emit an `Assign(place, rv)`. Handles place projections (Deref for cells,
/// Index for index assignment).
fn emit_assign(func: &mut Function, place: &Place, rv: &Rvalue, ctx: &mut EmitCtx<'_>) -> Result<()> {
    if place.projections().is_empty() {
        // Simple local assignment.
        match place.place_ref() {
            Ref::Local(l) => {
                emit_rvalue(func, rv, ctx)?;
                func.instruction(&Wasm::LocalSet(ctx.wasm_local(l.index())));
            }
            Ref::FreeVar(idx) => {
                // Assign through a free-var cell.
                emit_rvalue(func, rv, ctx)?;
                func.instruction(&Wasm::I32Const(idx as i32));
                func.instruction(&Wasm::Call(IMP_CELL_SET));
            }
        }
        return Ok(());
    }

    // Projection::Deref — assign through a cell.
    if let Some(Projection::Deref) = place.projections().first() {
        emit_rvalue(func, rv, ctx)?;
        match place.place_ref() {
            Ref::Local(l) => {
                // cell_set(local, value) — but cell_set takes (cell, value).
                // We need: local.get cell_local; swap with value; cell_set.
                // Actually, the value is already on the stack. We need to get
                // the cell, then call cell_set(cell, value).
                // Stack: [value] → we need [cell, value] for cell_set.
                // Use a temp approach: store value, get cell, get value, cell_set.
                // But we don't have a temp local here... 
                // Alternative: emit cell first, then value, then cell_set.
                // Let me re-emit: drop the value, get cell, re-emit value, cell_set.
                // That's wasteful. Better: change the order.
                // Actually, let's just swap: get cell first, then emit value, then cell_set.
                func.instruction(&Wasm::Drop); // drop the already-emitted value
                func.instruction(&Wasm::LocalGet(ctx.wasm_local(l.index()))); // cell
                emit_rvalue(func, rv, ctx)?; // value
                func.instruction(&Wasm::Call(IMP_CELL_SET));
            }
            Ref::FreeVar(idx) => {
                func.instruction(&Wasm::Drop);
                // Free var is already a cell; get it via a free-var read.
                // We need a free_var_get import... but for now, free vars are
                // passed as env. This is the captures path (M1c).
                bail!("M2: cell assign through FreeVar not yet supported (idx={idx})");
            }
        }
        return Ok(());
    }

    // Projection::Index(idx_local) — index assignment (container[idx] = val).
    if let Some(Projection::Index(idx_local)) = place.projections().first() {
        match place.place_ref() {
            Ref::Local(l) => {
                // index_set(container, idx, value) — but we don't have an
                // index_set import. The interpreter uses Value::index_set.
                // For M2, we bail (index assignment is rare in BUILD files).
                let _ = (l, idx_local);
                bail!("M2: index assignment (container[idx] = val) not yet supported");
            }
            _ => bail!("M2: index assignment on non-local not supported"),
        }
    }

    bail!("M2: unsupported place projection: {:?}", place.projections())
}

fn emit_terminator(
    func: &mut Function,
    block: &BlockData,
    ctx: &mut EmitCtx<'_>,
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
    ctx: &mut EmitCtx<'_>,
) -> Result<()> {
    let (func_index, has_captures) = ctx
        .callee_map
        .get(&callee.index())
        .copied()
        .ok_or_else(|| anyhow::anyhow!("M2: indirect call (callee Local {} not in callee map)", callee.index()))?;

    ensure!(!has_captures, "M2: direct call to function with captures not yet supported (M1c)");
    ensure!(kwargs.is_empty(), "M2: keyword args in direct calls not yet supported");
    ensure!(starred.is_none(), "M2: *args in direct calls not yet supported");
    ensure!(starstar.is_none(), "M2: **kwargs in direct calls not yet supported");

    let target_fi = ctx
        .func_infos
        .iter()
        .find(|fi| fi.func_index == func_index)
        .ok_or_else(|| anyhow::anyhow!("M2: callee func_index {} not in module", func_index))?;

    ensure!(
        target_fi.capture_free && target_fi.fixed_arity,
        "M2: call target not capture-free fixed-arity (func_index {})", func_index
    );

    let n_target_params = target_fi.params.len();
    ensure!(args.len() == n_target_params, "M2: arity mismatch (got {} args, expected {})", args.len(), n_target_params);

    for a in args {
        func.instruction(&Wasm::LocalGet(ctx.wasm_local(a.index())));
    }
    func.instruction(&Wasm::Call(target_fi.wasm_idx));
    Ok(())
}

// ── Rvalue / Operand emission ────────────────────────────────────────────

fn emit_rvalue(func: &mut Function, rv: &Rvalue, ctx: &mut EmitCtx<'_>) -> Result<()> {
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
        Rvalue::Tuple(elems) => {
            func.instruction(&Wasm::I32Const(compound_kinds::TUPLE));
            func.instruction(&Wasm::Call(IMP_COMPOUND_BEGIN));
            for e in elems.iter() {
                func.instruction(&Wasm::LocalGet(ctx.wasm_local(e.index())));
                func.instruction(&Wasm::Call(IMP_COMPOUND_PUSH));
            }
            func.instruction(&Wasm::Call(IMP_COMPOUND_END));
            Ok(())
        }
        Rvalue::List(elems) => {
            func.instruction(&Wasm::I32Const(compound_kinds::LIST));
            func.instruction(&Wasm::Call(IMP_COMPOUND_BEGIN));
            for e in elems.iter() {
                func.instruction(&Wasm::LocalGet(ctx.wasm_local(e.index())));
                func.instruction(&Wasm::Call(IMP_COMPOUND_PUSH));
            }
            func.instruction(&Wasm::Call(IMP_COMPOUND_END));
            Ok(())
        }
        Rvalue::Dict(pairs) => {
            func.instruction(&Wasm::I32Const(compound_kinds::DICT));
            func.instruction(&Wasm::Call(IMP_COMPOUND_BEGIN));
            for (k, v) in pairs.iter() {
                func.instruction(&Wasm::LocalGet(ctx.wasm_local(k.index())));
                func.instruction(&Wasm::Call(IMP_COMPOUND_PUSH));
                func.instruction(&Wasm::LocalGet(ctx.wasm_local(v.index())));
                func.instruction(&Wasm::Call(IMP_COMPOUND_PUSH));
            }
            func.instruction(&Wasm::Call(IMP_COMPOUND_END));
            Ok(())
        }
        Rvalue::IndexGet(obj, idx) => {
            emit_operand(func, obj, ctx)?;
            emit_operand(func, idx, ctx)?;
            func.instruction(&Wasm::Call(IMP_INDEX_GET));
            Ok(())
        }
        Rvalue::FieldGet(obj, name) => {
            emit_operand(func, obj, ctx)?;
            let name_id = ctx.intern_str(name);
            func.instruction(&Wasm::I32Const(name_id as i32));
            func.instruction(&Wasm::Call(IMP_FIELD_GET));
            Ok(())
        }
        Rvalue::Slice { x, lo, hi, step } => {
            emit_operand(func, x, ctx)?;
            // lo/hi/step: None if absent.
            emit_optional_operand(func, lo, ctx)?;
            emit_optional_operand(func, hi, ctx)?;
            emit_optional_operand(func, step, ctx)?;
            func.instruction(&Wasm::Call(IMP_SLICE));
            Ok(())
        }
    }
}

fn emit_optional_operand(func: &mut Function, op: &Option<Operand>, ctx: &mut EmitCtx<'_>) -> Result<()> {
    match op {
        Some(o) => emit_operand(func, o, ctx),
        None => {
            func.instruction(&Wasm::Call(IMP_CONST_NONE));
            Ok(())
        }
    }
}

fn emit_operand(func: &mut Function, op: &Operand, ctx: &mut EmitCtx<'_>) -> Result<()> {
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
        Operand::Constant(Value::Float(f)) => {
            func.instruction(&Wasm::F64Const(wasm_encoder::Ieee64::from(*f)));
            func.instruction(&Wasm::Call(IMP_CONST_F64));
            Ok(())
        }
        Operand::Constant(Value::Bool(b)) => {
            func.instruction(&Wasm::I32Const(*b as i32));
            func.instruction(&Wasm::Call(IMP_CONST_BOOL));
            Ok(())
        }
        Operand::Constant(Value::String(s)) => {
            let id = ctx.intern_str(s);
            func.instruction(&Wasm::I32Const(id as i32));
            func.instruction(&Wasm::Call(IMP_CONST_STR));
            Ok(())
        }
        Operand::Constant(Value::Bytes(b)) => {
            let key = b.to_vec();
            let &offset = ctx
                .bytes_offsets
                .get(&key)
                .ok_or_else(|| anyhow::anyhow!("M2: bytes constant not in data section"))?;
            func.instruction(&Wasm::I32Const(offset as i32));
            func.instruction(&Wasm::I32Const(b.len() as i32));
            func.instruction(&Wasm::Call(IMP_CONST_BYTES));
            Ok(())
        }
        Operand::Constant(Value::None) | Operand::Constant(Value::FuncRef(_)) => {
            func.instruction(&Wasm::Call(IMP_CONST_NONE));
            Ok(())
        }
        Operand::Constant(v) => bail!("M2: constant {v:?} not supported"),
        Operand::Cell(l) => {
            // Read through a cell: cell_get(local).
            func.instruction(&Wasm::LocalGet(ctx.wasm_local(l.index())));
            func.instruction(&Wasm::Call(IMP_CELL_GET));
            Ok(())
        }
        Operand::Copy(place) => {
            if place.projections().is_empty() {
                match place.place_ref() {
                    Ref::Local(l) => {
                        func.instruction(&Wasm::LocalGet(ctx.wasm_local(l.index())));
                        Ok(())
                    }
                    Ref::FreeVar(idx) => {
                        // Free var is a cell; Copy(FreeVar) reads through it.
                        // For capture-free functions this won't appear.
                        // For functions with captures (M1c), we'd use env.
                        bail!("M2: FreeVar copy (idx={idx}) not supported — captures need env param (M1c)");
                    }
                }
            } else if let Some(Projection::Deref) = place.projections().first() {
                // Copy with Deref: read through a cell.
                match place.place_ref() {
                    Ref::Local(l) => {
                        func.instruction(&Wasm::LocalGet(ctx.wasm_local(l.index())));
                        func.instruction(&Wasm::Call(IMP_CELL_GET));
                        Ok(())
                    }
                    Ref::FreeVar(idx) => {
                        // Copy(FreeVar, Deref): read the free var cell's value.
                        // Same as Operand::FreeVar — needs env param (M1c).
                        bail!("M2: FreeVar Deref copy (idx={idx}) not supported — captures need env param (M1c)");
                    }
                }
            } else {
                bail!("M2: Copy with unsupported projection: {:?}", place.projections())
            }
        }
        Operand::FreeVar(idx) => {
            // Free var access: read through the env. Needs env param (M1c).
            bail!("M2: FreeVar operand (idx={idx}) not supported — captures need env param (M1c)");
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
        _ => bail!("M2: BinOp {op:?} not supported"),
    })
}

fn unop_tag(op: UnOp) -> Result<i32> {
    Ok(match op {
        UnOp::Not => unop_tags::NOT,
        UnOp::UnaryMinus => unop_tags::UNARY_MINUS,
        UnOp::Len => unop_tags::LEN,
        UnOp::UnaryPlus => unop_tags::UNARY_PLUS,
        UnOp::BitwiseNot => unop_tags::BITWISE_NOT,
        _ => bail!("M2: UnOp {op:?} not supported"),
    })
}

// ── Local index collection ───────────────────────────────────────────────

fn collect_local_indices(block: &BlockData) -> Vec<usize> {
    let mut indices = Vec::new();
    for instr in block.instructions() {
        match instr {
            Instruction::MakeCell(l) | Instruction::MkFunc(l, _) => {
                indices.push(l.index());
            }
            Instruction::Assign(place, rv) => {
                if let Ref::Local(l) = place.place_ref() { indices.push(l.index()); }
                if let Some(Projection::Index(idx)) = place.projections().first() {
                    indices.push(idx.index());
                }
                indices.extend(rvalue_locals(rv));
            }
            Instruction::Eval(rv) => { indices.extend(rvalue_locals(rv)); }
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
        Terminator::ConditionalJump { cond, .. } => { indices.extend(operand_locals(cond)); }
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
            let mut v = Vec::new();
            if let Ref::Local(l) = place.place_ref() { v.push(l.index()); }
            if let Some(Projection::Index(idx)) = place.projections().first() { v.push(idx.index()); }
            v
        }
        _ => vec![],
    }
}

// ── Specialization checks ────────────────────────────────────────────────

fn is_capture_free_blocks(lowered: &Lowered<'_>, blocks: &[usize]) -> bool {
    for &b in blocks {
        let block = &lowered.blocks()[b];
        for instr in block.instructions() {
            match instr {
                Instruction::Assign(p, rv) => {
                    if place_uses_capture(p) || rvalue_uses_capture(rv) { return false; }
                }
                Instruction::Eval(rv) => {
                    if rvalue_uses_capture(rv) { return false; }
                }
                _ => {}
            }
        }
        if terminator_uses_capture(block.terminator()) { return false; }
    }
    true
}

fn place_uses_capture(p: &Place) -> bool {
    matches!(p.place_ref(), Ref::FreeVar(_))
}

fn rvalue_uses_capture(rv: &Rvalue) -> bool {
    match rv {
        Rvalue::Use(op) | Rvalue::UnaryOp(_, op) => operand_uses_capture(op),
        Rvalue::BinaryOp(_, a, b) | Rvalue::IndexGet(a, b) => operand_uses_capture(a) || operand_uses_capture(b),
        Rvalue::FieldGet(op, _) => operand_uses_capture(op),
        Rvalue::Slice { x, lo, hi, step } => {
            operand_uses_capture(x)
                || lo.as_ref().is_some_and(operand_uses_capture)
                || hi.as_ref().is_some_and(operand_uses_capture)
                || step.as_ref().is_some_and(operand_uses_capture)
        }
        Rvalue::Tuple(_) | Rvalue::List(_) | Rvalue::Dict(_) => false,
    }
}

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
    params.iter().all(|p| matches!(p, ParamKind::Positional { .. } | ParamKind::Optional { .. }))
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
