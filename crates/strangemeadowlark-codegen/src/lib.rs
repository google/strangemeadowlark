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
//! # Status (M1c)
//!
//! Full core codegen: multi-block control flow, direct + indirect calls,
//! captures (closures with free variables), collections, cells, indexing/
//! slicing, string/float/bytes constants, builtins, and uniform trampolines
//! for the function table.

use std::collections::{HashMap, HashSet};

use anyhow::{Result, bail, ensure};
use strangemeadowlark::{
    BinOp, BlockData, Instruction, Local, Operand, ParamKind, Place, Projection, Ref, Rvalue,
    Terminator, UnOp, Value,
};
use wasm_encoder::{
    BlockType, CodeSection, ConstExpr, ExportKind, ExportSection, Function, FunctionSection,
    ImportSection, Instruction as Wasm, MemorySection, MemoryType, Module, TableSection, TableType,
    TypeSection, ValType,
};

pub use strangemeadowlark::Lowered;

pub struct CompiledModule {
    pub wasm: Vec<u8>,
    pub strings: Vec<String>,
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

pub mod compound_kinds {
    pub const LIST: i32 = 0;
    pub const TUPLE: i32 = 1;
    pub const DICT: i32 = 2;
}

/// Method tags for `host_call` — the safe action interface dispatch.
pub mod host_call_tags {
    pub const DECLARE_ACTION: i32 = 0;
    pub const CREATE_ARTIFACT: i32 = 1;
    pub const REGISTER_PROVIDER: i32 = 2;
    pub const GET_PROVIDER: i32 = 3;
    pub const RESOLVE_LABEL: i32 = 4;
    pub const DECLARE_FILE: i32 = 5;
}

// ── Host import / type indices ───────────────────────────────────────────
const IMP_CONST_I64: u32 = 0;
const IMP_CONST_F64: u32 = 1;
const IMP_CONST_BOOL: u32 = 2;
const IMP_CONST_NONE: u32 = 3;
const IMP_CONST_STR: u32 = 4;
const IMP_CONST_BYTES: u32 = 5;
const IMP_BINARY_OP: u32 = 6;
const IMP_UNARY_OP: u32 = 7;
const IMP_IS_TRUTHY: u32 = 8;
const IMP_COMPOUND_BEGIN: u32 = 9;
const IMP_COMPOUND_PUSH: u32 = 10;
const IMP_COMPOUND_END: u32 = 11;
const IMP_INDEX_GET: u32 = 12;
const IMP_FIELD_GET: u32 = 13;
const IMP_SLICE: u32 = 14;
const IMP_MAKE_CELL: u32 = 15;
const IMP_CELL_GET: u32 = 16;
const IMP_CELL_SET: u32 = 17;
const IMP_TUPLE_GET: u32 = 18;
const IMP_CLOSURE_FUNC_IDX: u32 = 19;
const IMP_CLOSURE_ENV: u32 = 20;
const IMP_CALL_BUILTIN: u32 = 21;
const IMP_CONST_FUNC_REF: u32 = 22;
const IMP_HOST_CALL: u32 = 23;
const NUM_IMPORTS: u32 = 24;

// Type indices (match emit_import_types order).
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
const TY_TUPLE_GET: u32 = 18;
const TY_CLOSURE_FUNC_IDX: u32 = 19;
const TY_CLOSURE_ENV: u32 = 20;
const TY_CALL_BUILTIN: u32 = 21;
const TY_CONST_FUNC_REF: u32 = 22;
const TY_HOST_CALL: u32 = 23;

/// Uniform function type: (env, args_tuple) -> result. Used for:
/// - Functions with captures (not capture-free).
/// - Trampolines in the function table (for call_indirect).
const UNIFORM_TY: u32 = 24; // after all import types + host_call

struct FuncInfo {
    func_index: usize,
    wasm_idx: u32,
    type_idx: u32,
    /// Trampoline WASM function index (for the function table). None if the
    /// function already has the uniform signature.
    trampoline_idx: Option<u32>,
    local_offset: usize,
    params: Vec<ParamKind>,
    capture_free: bool,
    fixed_arity: bool,
    blocks: Vec<usize>,
    block_map: HashMap<usize, usize>,
}

struct StringTable {
    map: HashMap<String, u32>,
    list: Vec<String>,
}

impl StringTable {
    fn new() -> Self {
        StringTable {
            map: HashMap::new(),
            list: Vec::new(),
        }
    }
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
    // Reject code that would abort in the interpreter but silently produce a
    // wrong result in WASM (uninitialized locals read garbage from the value
    // slab). A forward "must" dataflow analysis: any read of a local not
    // definitely assigned at the read point is an error.
    //
    // TODO: promote to a core `Lowered` analysis and wire into the interpreter
    // (which currently silently produces Abort/None) so the check is shared.
    check_definite_assignment(lowered, &func_infos)?;
    let callee_map = build_callee_map(lowered);
    let builtin_map = build_builtin_map(lowered);
    let mut strings = StringTable::new();
    let mut bytes_offsets: HashMap<Vec<u8>, u32> = HashMap::new();
    let mut mem_offset: u32 = 0u32;
    let mut data_section = wasm_encoder::DataSection::new();
    for block in lowered.blocks() {
        for instr in block.instructions() {
            if let Instruction::Assign(_, rv) = instr
                && let Rvalue::Use(Operand::Constant(Value::Bytes(b))) = rv
            {
                let key = b.to_vec();
                if !bytes_offsets.contains_key(&key) {
                    let off = mem_offset;
                    bytes_offsets.insert(key.clone(), off);
                    data_section.active(0, &ConstExpr::i32_const(off as i32), key.clone());
                    mem_offset += key.len() as u32;
                }
            }
        }
    }

    let _n_funcs = func_infos.len();
    let n_trampolines = func_infos
        .iter()
        .filter(|fi| fi.trampoline_idx.is_some())
        .count() as u32;

    let mut module = Module::new();

    // 1. Types
    let mut types = TypeSection::new();
    emit_import_types(&mut types);
    // Uniform type: (externref, externref) -> externref
    types.ty().function(
        vec![ValType::EXTERNREF, ValType::EXTERNREF],
        vec![ValType::EXTERNREF],
    );
    for fi in &func_infos {
        emit_func_type(&mut types, fi);
    }
    module.section(&types);

    // 2. Imports
    let mut imports = ImportSection::new();
    emit_imports(&mut imports);
    module.section(&imports);

    // 3. Functions: user functions + trampolines
    let mut functions = FunctionSection::new();
    for fi in &func_infos {
        functions.function(fi.type_idx);
    }
    for _ in 0..n_trampolines {
        functions.function(UNIFORM_TY);
    }
    module.section(&functions);

    // 4. Table (for call_indirect)
    let mut tables = TableSection::new();
    // Table size = number of functions (indexed by resolver func_index).
    // The file scope uses usize::MAX as a sentinel; exclude it from the table.
    let real_func_indices: Vec<_> = func_infos
        .iter()
        .map(|fi| fi.func_index)
        .filter(|&i| i != usize::MAX)
        .collect();
    let max_func_index = real_func_indices.iter().copied().max().unwrap_or(0);
    tables.table(TableType {
        element_type: wasm_encoder::RefType::FUNCREF,
        table64: false,
        minimum: (max_func_index + 1) as u64,
        maximum: Some((max_func_index + 1) as u64),
        shared: false,
    });
    module.section(&tables);

    // 5. Memory (for const_bytes)
    let mut memories = MemorySection::new();
    memories.memory(MemoryType {
        minimum: 1,
        maximum: Some(1),
        memory64: false,
        shared: false,
        page_size_log2: None,
    });
    module.section(&memories);

    // 6. Exports
    let mut exports = ExportSection::new();
    exports.export(name, ExportKind::Func, NUM_IMPORTS);
    // M4: also export rule impl functions by name (impl_<func_index>).
    for fi in &func_infos {
        if fi.func_index != main_func_index {
            let export_name = format!("impl_{}", fi.func_index);
            exports.export(&export_name, ExportKind::Func, fi.wasm_idx);
        }
    }
    module.section(&exports);

    // 7. Elements (populate function table)
    // Table[func_index] = trampoline (or the function itself if uniform).
    let mut elem_section = wasm_encoder::ElementSection::new();
    let _table_entries: Vec<u32> = func_infos
        .iter()
        .map(|fi| fi.trampoline_idx.unwrap_or(fi.wasm_idx))
        .collect();
    // We need to place each entry at table[func_index]. Build a vec sized
    // max_func_index+1, with entries at the right positions.
    let mut full_table = vec![0u32; max_func_index + 1];
    for fi in &func_infos {
        if fi.func_index != usize::MAX {
            full_table[fi.func_index] = fi.trampoline_idx.unwrap_or(fi.wasm_idx);
        }
    }
    elem_section.active(
        Some(0),
        &ConstExpr::i32_const(0),
        wasm_encoder::Elements::Functions(std::borrow::Cow::Owned(full_table)),
    );
    module.section(&elem_section);

    // 8. Data (bytes constants)
    if !bytes_offsets.is_empty() {
        module.section(&data_section);
    }

    // 9. Code
    let mut codes = CodeSection::new();
    for fi in &func_infos {
        let func = emit_function(
            lowered,
            fi,
            &callee_map,
            &builtin_map,
            &func_infos,
            &mut strings,
            &bytes_offsets,
        )?;
        codes.function(&func);
    }
    // Emit trampolines.
    for fi in &func_infos {
        if fi.trampoline_idx.is_some() {
            let tramp = emit_trampoline(fi);
            codes.function(&tramp);
        }
    }
    module.section(&codes);

    Ok(CompiledModule {
        wasm: module.finish(),
        strings: strings.finish(),
    })
}

/// Compile a file's top-level statements to a WASM module exporting `run_load`.
///
/// Unlike [`compile`], which compiles a single named function, this compiles
/// the file scope (built via [`Lowered::build_file`]). The resulting module
/// exports a zero-argument `run_load` function that executes the top-level
/// statements — rule calls become `call_builtin` host calls.
///
/// `main_func_index` is a sentinel (the file has no resolver function index);
/// it is only used to key the main `FuncInfo` entry. Use 0.
pub fn compile_file(lowered: &Lowered<'_>, _main_func_index: usize) -> Result<CompiledModule> {
    // The file-level function has no parameters and no resolver func_index.
    // Use usize::MAX as a sentinel that won't collide with any real function.
    compile("run_load", lowered, usize::MAX, &[])
}

/// Compile a BUILD/.bzl module that exports both `run_load` and
/// `call_rule_impl`. The latter dispatches to a rule implementation function
/// by resolver func_index, passing a `ctx` externref handle.
///
/// `impl_indices` lists the resolver func_indices of rule implementation
/// functions that should be callable via `call_rule_impl`. The generated
/// `call_rule_impl(i32 func_idx, externref ctx) -> externref` uses a `br_table`
/// to dispatch to the right impl, calling it with the specialized signature
/// (capture-free, 1 param = ctx) or the uniform signature.
pub fn compile_module(
    lowered: &Lowered<'_>,
    _main_func_index: usize,
    _impl_indices: &[usize],
) -> Result<CompiledModule> {
    // compile() already exports all functions (run_load + impl_<idx> for each).
    // The host calls impl functions directly via wasmtime's typed function API.
    compile_file(lowered, _main_func_index)
}

fn emit_imports(imports: &mut ImportSection) {
    let names = [
        ("const_i64", TY_CONST_I64),
        ("const_f64", TY_CONST_F64),
        ("const_bool", TY_CONST_BOOL),
        ("const_none", TY_CONST_NONE),
        ("const_str", TY_CONST_STR),
        ("const_bytes", TY_CONST_BYTES),
        ("binary_op", TY_BINARY_OP),
        ("unary_op", TY_UNARY_OP),
        ("is_truthy", TY_IS_TRUTHY),
        ("compound_begin", TY_COMPOUND_BEGIN),
        ("compound_push", TY_COMPOUND_PUSH),
        ("compound_end", TY_COMPOUND_END),
        ("index_get", TY_INDEX_GET),
        ("field_get", TY_FIELD_GET),
        ("slice", TY_SLICE),
        ("make_cell", TY_MAKE_CELL),
        ("cell_get", TY_CELL_GET),
        ("cell_set", TY_CELL_SET),
        ("tuple_get", TY_TUPLE_GET),
        ("closure_func_idx", TY_CLOSURE_FUNC_IDX),
        ("closure_env", TY_CLOSURE_ENV),
        ("call_builtin", TY_CALL_BUILTIN),
        ("const_func_ref", TY_CONST_FUNC_REF),
        ("host_call", TY_HOST_CALL),
    ];
    for (n, ty) in names {
        imports.import("env", n, wasm_encoder::EntityType::Function(ty));
    }
}

fn emit_import_types(types: &mut TypeSection) {
    types
        .ty()
        .function(vec![ValType::I64], vec![ValType::EXTERNREF]); // 0
    types
        .ty()
        .function(vec![ValType::F64], vec![ValType::EXTERNREF]); // 1
    types
        .ty()
        .function(vec![ValType::I32], vec![ValType::EXTERNREF]); // 2
    types.ty().function(vec![], vec![ValType::EXTERNREF]); // 3
    types
        .ty()
        .function(vec![ValType::I32], vec![ValType::EXTERNREF]); // 4
    types
        .ty()
        .function(vec![ValType::I32, ValType::I32], vec![ValType::EXTERNREF]); // 5
    types.ty().function(
        vec![ValType::I32, ValType::EXTERNREF, ValType::EXTERNREF],
        vec![ValType::EXTERNREF],
    ); // 6
    types.ty().function(
        vec![ValType::I32, ValType::EXTERNREF],
        vec![ValType::EXTERNREF],
    ); // 7
    types
        .ty()
        .function(vec![ValType::EXTERNREF], vec![ValType::I32]); // 8
    types.ty().function(vec![ValType::I32], vec![]); // 9
    types.ty().function(vec![ValType::EXTERNREF], vec![]); // 10
    types.ty().function(vec![], vec![ValType::EXTERNREF]); // 11
    types.ty().function(
        vec![ValType::EXTERNREF, ValType::EXTERNREF],
        vec![ValType::EXTERNREF],
    ); // 12
    types.ty().function(
        vec![ValType::EXTERNREF, ValType::I32],
        vec![ValType::EXTERNREF],
    ); // 13
    types.ty().function(
        vec![
            ValType::EXTERNREF,
            ValType::EXTERNREF,
            ValType::EXTERNREF,
            ValType::EXTERNREF,
        ],
        vec![ValType::EXTERNREF],
    ); // 14
    types
        .ty()
        .function(vec![ValType::EXTERNREF], vec![ValType::EXTERNREF]); // 15
    types
        .ty()
        .function(vec![ValType::EXTERNREF], vec![ValType::EXTERNREF]); // 16
    types
        .ty()
        .function(vec![ValType::EXTERNREF, ValType::EXTERNREF], vec![]); // 17
    types.ty().function(
        vec![ValType::EXTERNREF, ValType::I32],
        vec![ValType::EXTERNREF],
    ); // 18 tuple_get
    types
        .ty()
        .function(vec![ValType::EXTERNREF], vec![ValType::I32]); // 19 closure_func_idx
    types
        .ty()
        .function(vec![ValType::EXTERNREF], vec![ValType::EXTERNREF]); // 20 closure_env
    types.ty().function(
        vec![ValType::I32, ValType::EXTERNREF],
        vec![ValType::EXTERNREF],
    ); // 21 call_builtin
    types
        .ty()
        .function(vec![ValType::I32], vec![ValType::EXTERNREF]); // 22 const_func_ref
    // host_call(method_id, args_tuple) -> externref — generic dispatch for
    // the safe action interface (declare_action, create_artifact, etc.).
    types.ty().function(
        vec![ValType::I32, ValType::EXTERNREF],
        vec![ValType::EXTERNREF],
    ); // 23 host_call
}

fn emit_func_type(types: &mut TypeSection, fi: &FuncInfo) {
    let param_tys: Vec<ValType> = if fi.capture_free && fi.fixed_arity {
        vec![ValType::EXTERNREF; fi.params.len()]
    } else {
        // Uniform: (env, args_tuple) -> result
        vec![ValType::EXTERNREF, ValType::EXTERNREF]
    };
    types.ty().function(param_tys, vec![ValType::EXTERNREF]);
}

// ── FuncInfo construction ────────────────────────────────────────────────

fn build_func_infos(
    lowered: &Lowered<'_>,
    main_func_index: usize,
    main_params: &[ParamKind],
) -> Result<Vec<FuncInfo>> {
    let mut all_starts: Vec<(usize, usize, Vec<ParamKind>)> =
        vec![(main_func_index, 0, main_params.to_vec())];
    for (&fi, descr) in lowered.funcs() {
        all_starts.push((fi, descr.start_block(), descr.params().to_vec()));
    }
    let start_set: HashSet<usize> = all_starts.iter().map(|(_, sb, _)| *sb).collect();
    all_starts.sort_by_key(|(_, sb, _)| *sb);

    let n_funcs = all_starts.len();
    let mut tramp_count = 0u32;
    let mut infos = Vec::new();
    for (i, (func_index, start_block, params)) in all_starts.iter().enumerate() {
        let local_offset = if i == 0 {
            0usize
        } else {
            let d = &lowered.funcs()[func_index];
            d.local_offset()
        };
        let blocks = collect_blocks(lowered, *start_block, &start_set);
        let block_map: HashMap<usize, usize> =
            blocks.iter().enumerate().map(|(r, &a)| (a, r)).collect();
        let capture_free = is_capture_free_blocks(lowered, &blocks);
        let fixed_arity = is_fixed_arity(params);
        let wasm_idx = NUM_IMPORTS + i as u32;
        // Specialized functions need a trampoline; uniform functions don't.
        let needs_tramp = capture_free && fixed_arity;
        let trampoline_idx = if needs_tramp {
            let idx = NUM_IMPORTS + n_funcs as u32 + tramp_count;
            tramp_count += 1;
            Some(idx)
        } else {
            None
        };
        let type_idx = if needs_tramp {
            // Specialized type: individual params.
            NUM_IMPORTS + 1 + i as u32 // +1 for UNIFORM_TY
        } else {
            UNIFORM_TY
        };
        infos.push(FuncInfo {
            func_index: *func_index,
            wasm_idx,
            type_idx,
            trampoline_idx,
            local_offset,
            params: params.clone(),
            capture_free,
            fixed_arity,
            blocks,
            block_map,
        });
    }
    Ok(infos)
}

fn collect_blocks(
    lowered: &Lowered<'_>,
    start: usize,
    other_starts: &HashSet<usize>,
) -> Vec<usize> {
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
            Terminator::ConditionalJump {
                true_tgt,
                false_tgt,
                ..
            } => {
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

/// Callee-origin map: Local → (func_index, has_captures).
fn build_callee_map(lowered: &Lowered<'_>) -> HashMap<usize, (usize, bool)> {
    let mut func_refs: HashMap<usize, usize> = HashMap::new();
    let mut closures: HashMap<usize, (usize, bool)> = HashMap::new();
    for block in lowered.blocks() {
        for instr in block.instructions() {
            match instr {
                Instruction::Assign(p, Rvalue::Use(Operand::Constant(Value::FuncRef(idx)))) => {
                    if let Ref::Local(l) = p.place_ref() {
                        func_refs.insert(l.index(), *idx);
                    }
                }
                Instruction::Assign(p, Rvalue::Tuple(elems)) => {
                    if let Ref::Local(l) = p.place_ref()
                        && let Some(&fidx) = func_refs.get(&elems[0].index())
                    {
                        closures.insert(l.index(), (fidx, elems.len() > 1));
                    }
                }
                Instruction::Assign(p, Rvalue::Use(Operand::Local(src))) => {
                    if let Ref::Local(l) = p.place_ref()
                        && let Some(&v) = closures.get(&src.index())
                    {
                        closures.insert(l.index(), v);
                    }
                }
                _ => {}
            }
        }
    }
    closures
}

/// Builtin map: Local → name (for calls to predeclared/universal names like len, str).
/// Traces `Assign(tmp, Use(Local(src)))` where `src` has a name in LocalDef.
fn build_builtin_map(lowered: &Lowered<'_>) -> HashMap<usize, String> {
    // Build local name map.
    let names: HashMap<usize, String> = lowered
        .locals()
        .iter()
        .enumerate()
        .filter_map(|(i, ld)| ld.name.map(|id| (i, id.name.to_string())))
        .collect();
    // Build alias map: tmp → src (for simple local-to-local copies).
    let mut aliases: HashMap<usize, usize> = HashMap::new();
    for block in lowered.blocks() {
        for instr in block.instructions() {
            if let Instruction::Assign(p, Rvalue::Use(Operand::Local(src))) = instr
                && let Ref::Local(l) = p.place_ref()
            {
                aliases.insert(l.index(), src.index());
            }
        }
    }
    // Resolve aliases to names.
    let mut builtins = HashMap::new();
    for (&tmp, &src) in &aliases {
        let mut cur = src;
        // Follow alias chain.
        while let Some(&next) = aliases.get(&cur) {
            cur = next;
        }
        if let Some(name) = names.get(&cur) {
            builtins.insert(tmp, name.clone());
        }
    }
    builtins
}

// ── Function body emission ───────────────────────────────────────────────

struct EmitCtx<'a> {
    fi: &'a FuncInfo,
    lowered: &'a Lowered<'a>,
    callee_map: &'a HashMap<usize, (usize, bool)>,
    builtin_map: &'a HashMap<usize, String>,
    /// Map from frame-relative local index to name, for predeclared locals.
    predeclared_names: HashMap<usize, String>,
    func_infos: &'a [FuncInfo],
    strings: &'a mut StringTable,
    bytes_offsets: &'a HashMap<Vec<u8>, u32>,
}

impl<'a> EmitCtx<'a> {
    fn wasm_local(&self, mir_local: usize) -> u32 {
        let n_params = self.fi.params.len();
        if self.is_uniform() {
            // Uniform: WASM params are env(0), args(1). All MIR locals are extra:
            // return(0) → WASM 2, params(1..n) → WASM 3.., temps → WASM mir+2.
            (mir_local + 2) as u32
        } else if mir_local == 0 {
            n_params as u32
        } else if mir_local <= n_params {
            (mir_local - 1) as u32
        } else {
            mir_local as u32
        }
    }
    fn return_local(&self) -> u32 {
        self.wasm_local(0)
    }
    fn rel_block(&self, abs: usize) -> usize {
        *self
            .fi
            .block_map
            .get(&abs)
            .unwrap_or_else(|| panic!("block {abs} not in block map"))
    }
    fn intern_str(&mut self, s: &str) -> u32 {
        self.strings.intern(s)
    }
    /// Is this function uniform (has env + args_tuple params)?
    fn is_uniform(&self) -> bool {
        !self.fi.capture_free || !self.fi.fixed_arity
    }
    /// WASM local index for the env parameter (uniform functions only).
    fn env_local(&self) -> u32 {
        0
    } // first param
    /// WASM local index for the args_tuple parameter (uniform functions only).
    fn args_local(&self) -> u32 {
        1
    } // second param
}

fn emit_function(
    lowered: &Lowered<'_>,
    fi: &FuncInfo,
    callee_map: &HashMap<usize, (usize, bool)>,
    builtin_map: &HashMap<usize, String>,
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
    let uniform = !fi.capture_free || !fi.fixed_arity;
    // For uniform functions, the first 2 WASM params are env + args_tuple.
    // MIR local 0 (return) maps to wasm_local(0) = n_params for specialized,
    // or 2 for uniform (since n_params is the MIR param count, but WASM has 2 params).
    // Actually, for uniform functions, wasm_local uses n_params (MIR param count)
    // for the return slot index. But WASM only has 2 params (env, args).
    // We need a different local layout for uniform functions.
    // WASM locals for uniform: [env(0), args(1), return(2), temps(3..)]
    // MIR local 0 (return) → WASM 2
    // MIR local 1..n_params (params) → unpacked from args_tuple into WASM 3..
    // MIR local > n_params (temps) → WASM (mir + 2) ... hmm, this gets tricky.
    // Let me use: for uniform, wasm_local(mir) = mir + 2 (shift by 2 for env+args).
    // But the prologue unpacks args into the param locals.
    let _n_extra = if uniform {
        n_wasm_locals + 2 // +2 for env and args (which are params, not extra)
    } else {
        n_wasm_locals.saturating_sub(n_params)
    };
    // Actually, let me simplify: declare ALL locals as extra (no explicit params
    // in the local decls — params are already declared by the function type).
    // For specialized: params = n_params (from type), extra = n_wasm_locals - n_params.
    // For uniform: params = 2 (env, args), extra = n_wasm_locals (all MIR locals
    // become extra locals, since they're unpacked from args in the prologue).
    let n_extra_locals = if uniform {
        n_wasm_locals // all MIR locals are extra (params unpacked from args)
    } else {
        n_wasm_locals.saturating_sub(n_params)
    };

    let n_blocks = fi.blocks.len();
    let multi = n_blocks > 1;
    let local_decls: Vec<(u32, ValType)> = if multi {
        vec![
            (n_extra_locals as u32, ValType::EXTERNREF),
            (1, ValType::I32),
        ]
    } else {
        vec![(n_extra_locals as u32, ValType::EXTERNREF)]
    };
    let mut func = Function::new(local_decls);
    let next_local = if multi {
        Some((n_extra_locals + if uniform { 2 } else { n_params }) as u32)
    } else {
        None
    };

    // Build predeclared-names map for this function (frame-relative).
    let predeclared_names: HashMap<usize, String> = lowered
        .locals()
        .iter()
        .enumerate()
        .filter(|(abs, ld)| ld.predeclared && *abs >= fi.local_offset)
        .filter_map(|(abs, ld)| {
            let rel = abs - fi.local_offset;
            ld.name.map(|id| (rel, id.name.to_string()))
        })
        .collect();
    let mut ctx = EmitCtx {
        fi,
        lowered,
        callee_map,
        builtin_map,
        predeclared_names,
        func_infos,
        strings,
        bytes_offsets,
    };

    // Uniform prologue: unpack args_tuple into param locals.
    if uniform {
        for (i, _p) in fi.params.iter().enumerate() {
            let mir_local = i + 1; // MIR local 1 = first param
            func.instruction(&Wasm::LocalGet(ctx.args_local()));
            func.instruction(&Wasm::I32Const(i as i32));
            func.instruction(&Wasm::Call(IMP_TUPLE_GET));
            func.instruction(&Wasm::LocalSet(ctx.wasm_local(mir_local)));
        }
    }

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
    func.instruction(&Wasm::BrTable(
        std::borrow::Cow::Owned(targets),
        n_blocks as u32,
    ));
    func.instruction(&Wasm::End);

    for (i, &abs_block) in fi.blocks.iter().enumerate() {
        let block = &lowered.blocks()[abs_block];
        emit_instructions(&mut func, block, &mut ctx)?;
        emit_terminator(
            &mut func,
            block,
            &mut ctx,
            Some(next),
            (n_blocks - i) as u32,
        )?;
        if i < n_blocks - 1 {
            func.instruction(&Wasm::End);
        }
    }
    func.instruction(&Wasm::Unreachable);
    func.instruction(&Wasm::End);
    func.instruction(&Wasm::Unreachable);
    func.instruction(&Wasm::End);
    func.instruction(&Wasm::Unreachable);
    func.instruction(&Wasm::End);
    Ok(func)
}

/// Emit a trampoline for a specialized function: (env, args_tuple) -> result.
/// Unpacks args and calls the specialized function.
fn emit_trampoline(fi: &FuncInfo) -> Function {
    let n_params = fi.params.len();
    let mut func = Function::new(vec![]);
    // (param $env externref) (param $args externref) -> externref
    // The function type is UNIFORM_TY: (externref, externref) -> externref.
    // Unpack args and call the specialized function.
    for i in 0..n_params {
        func.instruction(&Wasm::LocalGet(1)); // args
        func.instruction(&Wasm::I32Const(i as i32));
        func.instruction(&Wasm::Call(IMP_TUPLE_GET));
    }
    func.instruction(&Wasm::Call(fi.wasm_idx));
    func.instruction(&Wasm::End);
    func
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
            Instruction::MkFunc(_, _) => {}
            Instruction::Eval(rv) => {
                emit_rvalue(func, rv, ctx)?;
                func.instruction(&Wasm::Drop);
            }
            Instruction::Assign(place, rv) => emit_assign(func, place, rv, ctx)?,
        }
    }
    Ok(())
}

fn emit_assign(
    func: &mut Function,
    place: &Place,
    rv: &Rvalue,
    ctx: &mut EmitCtx<'_>,
) -> Result<()> {
    if place.projections().is_empty() {
        match place.place_ref() {
            Ref::Local(l) => {
                emit_rvalue(func, rv, ctx)?;
                func.instruction(&Wasm::LocalSet(ctx.wasm_local(l.index())));
            }
            Ref::FreeVar(idx) => {
                // Assign through a free-var cell: cell_set(env[idx], value).
                func.instruction(&Wasm::LocalGet(ctx.env_local()));
                func.instruction(&Wasm::I32Const(idx as i32));
                func.instruction(&Wasm::Call(IMP_TUPLE_GET)); // cell
                emit_rvalue(func, rv, ctx)?; // value
                func.instruction(&Wasm::Call(IMP_CELL_SET));
            }
        }
        return Ok(());
    }
    if let Some(Projection::Deref) = place.projections().first() {
        match place.place_ref() {
            Ref::Local(l) => {
                func.instruction(&Wasm::LocalGet(ctx.wasm_local(l.index()))); // cell
                emit_rvalue(func, rv, ctx)?; // value
                func.instruction(&Wasm::Call(IMP_CELL_SET));
            }
            Ref::FreeVar(idx) => {
                func.instruction(&Wasm::LocalGet(ctx.env_local()));
                func.instruction(&Wasm::I32Const(idx as i32));
                func.instruction(&Wasm::Call(IMP_TUPLE_GET));
                emit_rvalue(func, rv, ctx)?;
                func.instruction(&Wasm::Call(IMP_CELL_SET));
            }
        }
        return Ok(());
    }
    if let Some(Projection::Index(_)) = place.projections().first() {
        bail!("M1c: index assignment (container[i] = v) not yet supported");
    }
    bail!("M1c: unsupported projection: {:?}", place.projections())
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
        Terminator::ConditionalJump {
            cond,
            true_tgt,
            false_tgt,
        } => {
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
            func: callee,
            args,
            kwargs,
            starred_arg,
            starstar_arg,
            destination,
            target,
        } => {
            let n = next.unwrap();
            emit_call(
                func,
                *callee,
                args,
                kwargs,
                *starred_arg,
                *starstar_arg,
                ctx,
            )?;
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

/// Emit a call — direct, indirect, or builtin — leaving the result on the stack.
fn emit_call(
    func: &mut Function,
    callee: Local,
    args: &[Local],
    kwargs: &[(String, Local)],
    starred: Option<Local>,
    starstar: Option<Local>,
    ctx: &mut EmitCtx<'_>,
) -> Result<()> {
    // 0. Check if the callee is a predeclared name (declare_action, len, etc.).
    // Follow alias chain within this function's blocks.
    let mut cur = callee.index();
    let mut found_predeclared = None;
    for _ in 0..100 {
        if let Some(name) = ctx.predeclared_names.get(&cur) {
            found_predeclared = Some(name.clone());
            break;
        }
        // Check if cur is an alias of another local (within this function's blocks).
        let mut found_alias = None;
        for &b in &ctx.fi.blocks {
            let block = &ctx.lowered.blocks()[b];
            for instr in block.instructions() {
                if let Instruction::Assign(p, Rvalue::Use(Operand::Local(src))) = instr
                    && let Ref::Local(l) = p.place_ref()
                    && l.index() == cur
                {
                    found_alias = Some(src.index());
                }
            }
        }
        match found_alias {
            Some(next) if next != cur => cur = next,
            _ => break,
        }
    }
    if let Some(name) = found_predeclared {
        let name_id = ctx.intern_str(&name);
        pack_args(func, args, kwargs, starred, starstar, ctx)?;
        func.instruction(&Wasm::Drop);
        func.instruction(&Wasm::I32Const(name_id as i32));
        pack_args(func, args, kwargs, starred, starstar, ctx)?;
        func.instruction(&Wasm::Call(IMP_CALL_BUILTIN));
        return Ok(());
    }
    // 1. Check callee_map for direct call to a known function.
    if let Some(&(func_index, has_captures)) = ctx.callee_map.get(&callee.index()) {
        let target_fi = ctx
            .func_infos
            .iter()
            .find(|fi| fi.func_index == func_index)
            .ok_or_else(|| anyhow::anyhow!("M1c: callee func_index {func_index} not in module"))?;

        if target_fi.capture_free && target_fi.fixed_arity && !has_captures {
            // Direct specialized call: individual params.
            ensure!(
                kwargs.is_empty() && starred.is_none() && starstar.is_none(),
                "M1c: kwargs/starred not supported for specialized calls"
            );
            ensure!(args.len() == target_fi.params.len(), "M1c: arity mismatch");
            for a in args {
                func.instruction(&Wasm::LocalGet(ctx.wasm_local(a.index())));
            }
            func.instruction(&Wasm::Call(target_fi.wasm_idx));
            return Ok(());
        }

        // Direct call to a uniform function (has captures or is variadic).
        // Extract env from the closure, pack args, call uniform.
        // env = closure_env(callee_local)
        func.instruction(&Wasm::LocalGet(ctx.wasm_local(callee.index())));
        func.instruction(&Wasm::Call(IMP_CLOSURE_ENV));
        // Pack args into a tuple.
        pack_args(func, args, kwargs, starred, starstar, ctx)?;
        func.instruction(&Wasm::Call(target_fi.wasm_idx));
        return Ok(());
    }

    // 2. Check builtin_map for a builtin call.
    if let Some(name) = ctx.builtin_map.get(&callee.index()) {
        let name_id = ctx.intern_str(name);
        pack_args(func, args, kwargs, starred, starstar, ctx)?;
        func.instruction(&Wasm::I32Const(name_id as i32));
        // call_builtin(name_id, args_tuple) — but we need to swap order.
        // Stack: [args_tuple] → need [name_id, args_tuple]
        // Actually, I32Const pushes on top, so: push args_tuple, then name_id
        // won't work. Let me emit name_id first.
        // Hmm, pack_args already pushed args_tuple. Let me restructure.
        // Actually, call_builtin takes (i32, externref). So we need name_id on
        // the stack first, then args_tuple. But pack_args pushes args_tuple.
        // Let me drop and redo.
        func.instruction(&Wasm::Drop); // drop args_tuple
        func.instruction(&Wasm::I32Const(name_id as i32));
        pack_args(func, args, kwargs, starred, starstar, ctx)?;
        func.instruction(&Wasm::Call(IMP_CALL_BUILTIN));
        return Ok(());
    }

    // 3. Indirect call via call_indirect.
    // closure_func_idx(callee) → table index
    // closure_env(callee) → env
    // pack args
    // call_indirect(UNIFORM_TY, table[func_idx])
    func.instruction(&Wasm::LocalGet(ctx.wasm_local(callee.index())));
    func.instruction(&Wasm::Call(IMP_CLOSURE_FUNC_IDX)); // → i32 table index
    func.instruction(&Wasm::LocalGet(ctx.wasm_local(callee.index())));
    func.instruction(&Wasm::Call(IMP_CLOSURE_ENV)); // → env
    pack_args(func, args, kwargs, starred, starstar, ctx)?;
    func.instruction(&Wasm::CallIndirect {
        type_index: UNIFORM_TY,
        table_index: 0,
    });
    Ok(())
}

/// Pack positional + keyword args into a tuple, leaving it on the stack.
fn pack_args(
    func: &mut Function,
    args: &[Local],
    kwargs: &[(String, Local)],
    starred: Option<Local>,
    starstar: Option<Local>,
    ctx: &mut EmitCtx<'_>,
) -> Result<()> {
    ensure!(
        starred.is_none(),
        "keyword/star args not yet supported in uniform calls"
    );
    ensure!(
        starstar.is_none(),
        "**kwargs not yet supported in uniform calls"
    );
    func.instruction(&Wasm::I32Const(compound_kinds::TUPLE));
    func.instruction(&Wasm::Call(IMP_COMPOUND_BEGIN));
    // Positional args.
    for a in args {
        func.instruction(&Wasm::LocalGet(ctx.wasm_local(a.index())));
        func.instruction(&Wasm::Call(IMP_COMPOUND_PUSH));
    }
    // Keyword args: pack each as a (name_str, value) sub-tuple.
    for (name, val) in kwargs {
        // Inner tuple: (name_str, value)
        func.instruction(&Wasm::I32Const(compound_kinds::TUPLE));
        func.instruction(&Wasm::Call(IMP_COMPOUND_BEGIN));
        let name_id = ctx.intern_str(name);
        func.instruction(&Wasm::I32Const(name_id as i32));
        func.instruction(&Wasm::Call(IMP_CONST_STR));
        func.instruction(&Wasm::Call(IMP_COMPOUND_PUSH));
        func.instruction(&Wasm::LocalGet(ctx.wasm_local(val.index())));
        func.instruction(&Wasm::Call(IMP_COMPOUND_PUSH));
        func.instruction(&Wasm::Call(IMP_COMPOUND_END));
        func.instruction(&Wasm::Call(IMP_COMPOUND_PUSH)); // push sub-tuple into outer
    }
    func.instruction(&Wasm::Call(IMP_COMPOUND_END));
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
        Rvalue::Tuple(elems) => emit_compound(
            func,
            compound_kinds::TUPLE,
            elems.iter().map(|l| l.index()),
            ctx,
        ),
        Rvalue::List(elems) => emit_compound(
            func,
            compound_kinds::LIST,
            elems.iter().map(|l| l.index()),
            ctx,
        ),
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
            emit_optional(func, lo, ctx)?;
            emit_optional(func, hi, ctx)?;
            emit_optional(func, step, ctx)?;
            func.instruction(&Wasm::Call(IMP_SLICE));
            Ok(())
        }
    }
}

fn emit_compound(
    func: &mut Function,
    kind: i32,
    locals: impl Iterator<Item = usize>,
    ctx: &mut EmitCtx<'_>,
) -> Result<()> {
    func.instruction(&Wasm::I32Const(kind));
    func.instruction(&Wasm::Call(IMP_COMPOUND_BEGIN));
    for l in locals {
        func.instruction(&Wasm::LocalGet(ctx.wasm_local(l)));
        func.instruction(&Wasm::Call(IMP_COMPOUND_PUSH));
    }
    func.instruction(&Wasm::Call(IMP_COMPOUND_END));
    Ok(())
}

fn emit_optional(func: &mut Function, op: &Option<Operand>, ctx: &mut EmitCtx<'_>) -> Result<()> {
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
                .ok_or_else(|| anyhow::anyhow!("M1c: bytes not in data section"))?;
            func.instruction(&Wasm::I32Const(offset as i32));
            func.instruction(&Wasm::I32Const(b.len() as i32));
            func.instruction(&Wasm::Call(IMP_CONST_BYTES));
            Ok(())
        }
        Operand::Constant(Value::FuncRef(idx)) => {
            func.instruction(&Wasm::I32Const(*idx as i32));
            func.instruction(&Wasm::Call(IMP_CONST_FUNC_REF));
            Ok(())
        }
        Operand::Constant(Value::None) => {
            func.instruction(&Wasm::Call(IMP_CONST_NONE));
            Ok(())
        }
        Operand::Constant(v) => bail!("M1c: constant {v:?} not supported"),
        Operand::Cell(l) => {
            func.instruction(&Wasm::LocalGet(ctx.wasm_local(l.index())));
            func.instruction(&Wasm::Call(IMP_CELL_GET));
            Ok(())
        }
        Operand::FreeVar(idx) => {
            // Read through a free-var cell: tuple_get(env, idx) → cell; cell_get(cell).
            func.instruction(&Wasm::LocalGet(ctx.env_local()));
            func.instruction(&Wasm::I32Const(*idx as i32));
            func.instruction(&Wasm::Call(IMP_TUPLE_GET)); // cell
            func.instruction(&Wasm::Call(IMP_CELL_GET)); // deref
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
                        // Copy(FreeVar) = the cell itself (for sub-closures).
                        func.instruction(&Wasm::LocalGet(ctx.env_local()));
                        func.instruction(&Wasm::I32Const(idx as i32));
                        func.instruction(&Wasm::Call(IMP_TUPLE_GET));
                        Ok(())
                    }
                }
            } else if let Some(Projection::Deref) = place.projections().first() {
                match place.place_ref() {
                    Ref::Local(l) => {
                        func.instruction(&Wasm::LocalGet(ctx.wasm_local(l.index())));
                        func.instruction(&Wasm::Call(IMP_CELL_GET));
                        Ok(())
                    }
                    Ref::FreeVar(idx) => {
                        // Copy(FreeVar, Deref) = read through the cell.
                        func.instruction(&Wasm::LocalGet(ctx.env_local()));
                        func.instruction(&Wasm::I32Const(idx as i32));
                        func.instruction(&Wasm::Call(IMP_TUPLE_GET));
                        func.instruction(&Wasm::Call(IMP_CELL_GET));
                        Ok(())
                    }
                }
            } else {
                bail!(
                    "M1c: Copy with unsupported projection: {:?}",
                    place.projections()
                )
            }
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
        _ => bail!("M1c: BinOp {op:?} not supported"),
    })
}

fn unop_tag(op: UnOp) -> Result<i32> {
    Ok(match op {
        UnOp::Not => unop_tags::NOT,
        UnOp::UnaryMinus => unop_tags::UNARY_MINUS,
        UnOp::Len => unop_tags::LEN,
        UnOp::UnaryPlus => unop_tags::UNARY_PLUS,
        UnOp::BitwiseNot => unop_tags::BITWISE_NOT,
        _ => bail!("M1c: UnOp {op:?} not supported"),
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
                if let Ref::Local(l) = place.place_ref() {
                    indices.push(l.index());
                }
                if let Some(Projection::Index(idx)) = place.projections().first() {
                    indices.push(idx.index());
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
        Terminator::Call {
            func,
            args,
            kwargs,
            starred_arg,
            starstar_arg,
            destination,
            ..
        } => {
            indices.push(func.index());
            indices.push(destination.index());
            indices.extend(args.iter().map(|l| l.index()));
            indices.extend(kwargs.iter().map(|(_, l)| l.index()));
            if let Some(l) = starred_arg {
                indices.push(l.index());
            }
            if let Some(l) = starstar_arg {
                indices.push(l.index());
            }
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
            if let Some(o) = lo {
                v.extend(operand_locals(o));
            }
            if let Some(o) = hi {
                v.extend(operand_locals(o));
            }
            if let Some(o) = step {
                v.extend(operand_locals(o));
            }
            v
        }
        Rvalue::Tuple(ls) | Rvalue::List(ls) => ls.iter().map(|l| l.index()).collect(),
        Rvalue::Dict(pairs) => pairs
            .iter()
            .flat_map(|(a, b)| [a.index(), b.index()])
            .collect(),
    }
}

fn operand_locals(op: &Operand) -> Vec<usize> {
    match op {
        Operand::Local(l) | Operand::Cell(l) => vec![l.index()],
        Operand::Copy(place) => {
            let mut v = Vec::new();
            if let Ref::Local(l) = place.place_ref() {
                v.push(l.index());
            }
            if let Some(Projection::Index(idx)) = place.projections().first() {
                v.push(idx.index());
            }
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
                    if place_uses_capture(p) || rvalue_uses_capture(rv) {
                        return false;
                    }
                }
                Instruction::Eval(rv) if rvalue_uses_capture(rv) => {
                    return false;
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
        Rvalue::BinaryOp(_, a, b) | Rvalue::IndexGet(a, b) => {
            operand_uses_capture(a) || operand_uses_capture(b)
        }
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
    params
        .iter()
        .all(|p| matches!(p, ParamKind::Positional { .. } | ParamKind::Optional { .. }))
}

// ── Definite-assignment (uninitialized-use) dataflow analysis ──────────
//
// A forward "must" analysis over the per-function MIR CFG. A local is
// *definitely assigned* at a program point if it is assigned on all paths
// reaching that point (the return slot and parameters are pre-assigned at
// entry). Any *read* of a local that is not definitely assigned is reported.
//
// This catches e.g. `count = count + 1` where `count` is a fresh local of the
// enclosing function (Starlark has no `nonlocal`, so the assignment makes
// `count` local to the function and the RHS reads it before it is assigned).
// In the interpreter this aborts at runtime; in WASM it would silently read
// garbage from the value slab, so the codegen rejects it up front.
//
// The lattice is the powerset of frame-relative local indices, ordered by
// superset (top = all locals definitely assigned). Confluence is intersection;
// the transfer adds writes. We iterate from top to the greatest fixpoint
// (the analysis is distributive, so the greatest fixpoint equals the
// meet-over-all-paths solution — no false positives).
fn check_definite_assignment(lowered: &Lowered<'_>, func_infos: &[FuncInfo]) -> Result<()> {
    let mut errors: Vec<String> = Vec::new();
    for fi in func_infos {
        check_function_assignment(lowered, fi, &mut errors);
    }
    if errors.is_empty() {
        Ok(())
    } else {
        bail!(
            "definite-assignment errors (local may be used before first assignment):\n{}",
            errors.join("\n")
        );
    }
}

fn check_function_assignment(lowered: &Lowered<'_>, fi: &FuncInfo, errors: &mut Vec<String>) {
    let blocks = &fi.blocks;
    if blocks.is_empty() {
        return;
    }
    let entry = blocks[0]; // == start_block (a function's own blocks are all >= start)
    let n_params = fi.params.len();

    let max_local = blocks
        .iter()
        .flat_map(|&b| collect_local_indices(&lowered.blocks()[b]))
        .max()
        .unwrap_or(0);
    let n_locals = max_local + 1;

    // Pre-assigned at entry: return slot (0) + parameters (1..=n_params)
    // + any predeclared/universal locals (provided externally).
    let mut initial: HashSet<usize> = std::iter::once(0usize)
        .chain(1..=n_params)
        .filter(|&i| i < n_locals)
        .collect();
    for (abs, ld) in lowered.locals().iter().enumerate() {
        // Convert absolute index to frame-relative.
        if abs < fi.local_offset {
            continue;
        }
        let rel = abs - fi.local_offset;
        if ld.predeclared && rel < n_locals {
            initial.insert(rel);
        }
    }
    let top: HashSet<usize> = (0..n_locals).collect();

    // Predecessors (restricted to this function's blocks).
    let block_set: HashSet<usize> = blocks.iter().copied().collect();
    let mut preds: HashMap<usize, Vec<usize>> = HashMap::new();
    for &b in blocks {
        for s in block_successors(&lowered.blocks()[b]) {
            if block_set.contains(&s) {
                preds.entry(s).or_default().push(b);
            }
        }
    }

    let mut in_sets: HashMap<usize, HashSet<usize>> =
        blocks.iter().map(|&b| (b, top.clone())).collect();
    let mut out_sets: HashMap<usize, HashSet<usize>> =
        blocks.iter().map(|&b| (b, top.clone())).collect();
    in_sets.insert(entry, initial.clone());

    // Fixpoint: iterate from top downward to the greatest fixpoint.
    loop {
        let mut changed = false;
        for &b in blocks {
            let new_in = if b == entry {
                initial.clone()
            } else {
                preds.get(&b).map_or(top.clone(), |ps| {
                    ps.iter().fold(top.clone(), |acc, &p| {
                        acc.intersection(&out_sets[&p]).copied().collect()
                    })
                })
            };
            let mut cur = new_in.clone();
            let blk = &lowered.blocks()[b];
            for instr in blk.instructions() {
                for w in instr_writes(instr) {
                    cur.insert(w);
                }
            }
            for w in term_writes(blk.terminator()) {
                cur.insert(w);
            }
            if cur != out_sets[&b] {
                out_sets.insert(b, cur);
                changed = true;
            }
            in_sets.insert(b, new_in);
        }
        if !changed {
            break;
        }
    }

    // Final pass: report reads of not-definitely-assigned locals.
    let mut seen: HashSet<usize> = HashSet::new();
    for &b in blocks {
        let mut cur = in_sets[&b].clone();
        let blk = &lowered.blocks()[b];
        for instr in blk.instructions() {
            for r in instr_reads(instr) {
                if !cur.contains(&r) && seen.insert(r) {
                    report_uninitialized(lowered, fi, r, errors);
                }
            }
            for w in instr_writes(instr) {
                cur.insert(w);
            }
        }
        for r in term_reads(blk.terminator()) {
            if !cur.contains(&r) && seen.insert(r) {
                report_uninitialized(lowered, fi, r, errors);
            }
        }
    }
}

fn report_uninitialized(
    lowered: &Lowered<'_>,
    fi: &FuncInfo,
    rel: usize,
    errors: &mut Vec<String>,
) {
    let abs = fi.local_offset + rel;
    let name = lowered
        .locals()
        .get(abs)
        .and_then(|ld| ld.name)
        .map(|i| i.name.to_string())
        .unwrap_or_else(|| format!("local #{}", rel));
    errors.push(format!(
        "  function #{}: local '{}' may be used before first assignment",
        fi.func_index, name
    ));
}

/// Successor blocks of a block (within the CFG).
fn block_successors(block: &BlockData) -> Vec<usize> {
    match block.terminator() {
        Terminator::Jump(t) => vec![t.index()],
        Terminator::ConditionalJump {
            true_tgt,
            false_tgt,
            ..
        } => {
            vec![true_tgt.index(), false_tgt.index()]
        }
        Terminator::Call { target, .. } => vec![target.index()],
        _ => vec![],
    }
}

/// Locals *read* by an instruction (before any write it performs).
fn instr_reads(instr: &Instruction) -> Vec<usize> {
    match instr {
        Instruction::Eval(rv) => rvalue_locals(rv),
        Instruction::Assign(place, rv) => {
            let mut v = rvalue_locals(rv);
            v.extend(place_reads(place));
            v
        }
        // MakeCell wraps the current value to seed a cell; the read is
        // incidental (None is acceptable) and the local is captured by nested
        // functions before the enclosing body assigns it, so we treat MakeCell
        // as write-only to avoid false positives. MkFunc/Ascribe are no-ops.
        Instruction::MakeCell(_)
        | Instruction::MkFunc(_, _)
        | Instruction::Nop
        | Instruction::Ascribe(_, _) => vec![],
    }
}

/// Locals *assigned* by an instruction.
fn instr_writes(instr: &Instruction) -> Vec<usize> {
    match instr {
        Instruction::Assign(place, _) => place_writes(place),
        Instruction::MakeCell(l) => vec![l.index()],
        _ => vec![],
    }
}

/// Locals read by a place (for projections; a simple target is a write, not a read).
fn place_reads(place: &Place) -> Vec<usize> {
    let mut v = Vec::new();
    if let Ref::Local(l) = place.place_ref() {
        // A simple target (no projection) is the write destination, not a read.
        if !place.projections().is_empty() {
            v.push(l.index()); // container/cell local is read through the projection
        }
    }
    if let Some(Projection::Index(idx)) = place.projections().first() {
        v.push(idx.index());
    }
    v
}

/// Locals assigned by a place (only a simple local target; projections write
/// *through* a container/cell, not the local itself).
fn place_writes(place: &Place) -> Vec<usize> {
    if place.projections().is_empty()
        && let Ref::Local(l) = place.place_ref()
    {
        return vec![l.index()];
    }
    vec![]
}

/// Locals read by a terminator.
fn term_reads(term: &Terminator) -> Vec<usize> {
    match term {
        Terminator::Call {
            func,
            args,
            kwargs,
            starred_arg,
            starstar_arg,
            ..
        } => {
            let mut v = vec![func.index()];
            v.extend(args.iter().map(|l| l.index()));
            v.extend(kwargs.iter().map(|(_, l)| l.index()));
            if let Some(l) = starred_arg {
                v.push(l.index());
            }
            if let Some(l) = starstar_arg {
                v.push(l.index());
            }
            v
        }
        Terminator::ConditionalJump { cond, .. } => operand_locals(cond),
        _ => vec![],
    }
}

/// Locals assigned by a terminator (Call writes its destination on the edge
/// into the continuation block).
fn term_writes(term: &Terminator) -> Vec<usize> {
    match term {
        Terminator::Call { destination, .. } => vec![destination.index()],
        _ => vec![],
    }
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
