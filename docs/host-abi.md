# Host ABI

The BUILD-file WASM module imports 23 host functions from the `env` module. All StrangeMeadowlark values are `externref` handles.

(Rule implementations use the Component Model WIT interface in [`wit/rule-extension.wit`](../wit/rule-extension.wit) rather than this core-WASM ABI.)

## Constants

| Import | Signature | Purpose |
|--------|-----------|---------|
| `const_i64` | `(i64) → externref` | Integer literal |
| `const_f64` | `(f64) → externref` | Float literal |
| `const_bool` | `(i32) → externref` | Boolean literal |
| `const_none` | `() → externref` | None |
| `const_str` | `(i32) → externref` | String literal (ID into string table) |
| `const_bytes` | `(i32, i32) → externref` | Bytes literal (ptr, len in linear memory) |
| `const_func_ref` | `(i32) → externref` | Function reference (for closure tuples) |

## Arithmetic & comparison

| Import | Signature | Purpose |
|--------|-----------|---------|
| `binary_op` | `(i32, externref, externref) → externref` | Binary op (tag from `binop_tags`) |
| `unary_op` | `(i32, externref) → externref` | Unary op (tag from `unop_tags`) |
| `is_truthy` | `(externref) → i32` | Truthiness test |

## Collections & cells

| Import | Signature | Purpose |
|--------|-----------|---------|
| `compound_begin` | `(i32) → ()` | Start building a compound (kind from `compound_kinds`) |
| `compound_push` | `(externref) → ()` | Push element into pending compound |
| `compound_end` | `() → externref` | Finalize compound (supports nesting via a stack) |
| `make_cell` | `(externref) → externref` | Wrap value in a mutable cell |
| `cell_get` | `(externref) → externref` | Read through a cell |
| `cell_set` | `(externref, externref) → ()` | Write through a cell |

## Indexing

| Import | Signature | Purpose |
|--------|-----------|---------|
| `index_get` | `(externref, externref) → externref` | `container[key]` |
| `field_get` | `(externref, i32) → externref` | `obj.field` (field name ID) |
| `slice` | `(externref, externref, externref, externref) → externref` | `x[lo:hi:step]` (None for absent) |

## Closures

| Import | Signature | Purpose |
|--------|-----------|---------|
| `tuple_get` | `(externref, i32) → externref` | Get element from env tuple |
| `closure_func_idx` | `(externref) → i32` | Extract func_index from closure |
| `closure_env` | `(externref) → externref` | Extract env tuple from closure |

## Build-graph & builtins

| Import | Signature | Purpose |
|--------|-----------|---------|
| `call_builtin` | `(i32, externref) → externref` | Builtin/rule call (name ID, args tuple). Interception point for declarative rule calls in BUILD files during loading. |
