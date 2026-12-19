# Architecture

## Three-phase model (like Bazel)

```
MODULE.smlk + BUILD files ──▶ Loading ──▶ module/target/target_attr/depends_on facts
                                 │
                                 ▼
                            Analysis ──▶ action/provider facts
                                 │
                                 ▼
                            Execution ──▶ artifacts on disk (smlk-out/)
```

All three phases read from and write to one **Mangle fact store** (`BuildGraphStore`). There is no separate graph representation.

## Module resolution & Loading

1. If a `MODULE.smlk` file exists at the workspace root, resolve external module dependencies (`smlk_dep`, `local_path_override`) against a local registry using **Minimal Version Selection (MVS)** with strict per-module repo visibility. Emit `module(Name, Version, RootPath)` and `module_dep(Name, DepName, Version)` facts.
2. For each reachable package (`//pkg:target` or `@repo//pkg:target`), parse its `BUILD` file → AST → resolve → MIR → WASM (`compile_file`).
3. Instantiate in wasmtime, call `run_load()`.
4. Rule calls (`rust_binary(...)`, `cc_library(...)`, `cc_import(...)`, `rust_import(...)`, custom rules) become `call_builtin` host calls, validated against each rule's registered `RuleSchema`.
5. Host emits `target(Label, RuleClass)`, `target_attr(Label, AttrName, Value)`, and `depends_on(Label, DepLabel)` facts.

## Analysis

1. Targets are topologically ordered by `depends_on` so dependency providers are computed first.
2. Each target is dispatched to its registered `RuleExtension` (native Rust or a WASM Component implementing `wit/rule-extension.wit`).
3. `analyze(ctx)` receives typed attributes, dependency providers, and `BuildConfig`, and returns structured `ActionSpec`s (`argv`, `inputs`, `outputs`, `mnemonic`) and `Provider`s.
4. Host records `action`, `action_input`, `action_output`, and `provider` facts in the Mangle store.

**Safety property**: both compiled BUILD modules (core WASM, no WASI) and WASM Component rule extensions (`world rule-extension`, zero imports) have zero ambient capability — no filesystem, no network, no process spawning. They only declare. The host `SpawnRunner` is the sole executor.

## Execution

1. Extract actions from analysis. Outputs for workspace label builds are placed out-of-tree under `smlk-out/<mode>/...` (configured via `BuildConfig.out_dir`), keeping source trees and external modules clean.
2. Build an `ActionGraph` (dependencies inferred from input/output artifact overlap).
3. Topological sort (Kahn's algorithm, cycle detection).
4. `execute_graph`: run each action via a `SpawnRunner` (creating output directories as needed), skipping cache hits.
5. Cache: all outputs exist and are newer than all inputs (mtime-based; TODO: SHA-256).

## WASM codegen

- **Target**: `wasm32-unknown-unknown` (no WASI — modules only declare actions).
- **Value model**: all StrangeMeadowlark values are `externref` handles into a host-side `Vec<Value>` slab. No GC or heap in WASM.
- **Calling convention** (per-function specialization):
  - **L1**: capture-free functions drop the `env` parameter.
  - **L2**: fixed-arity non-variadic functions take individual `externref` params (no args tuple).
  - **Uniform**: variadic/keyword-only functions and escaping functions (via trampolines) use `(env, args_tuple) → result`.
- **Control flow**: multi-block `br_table` dispatch. Block ownership via CFG traversal (the MIR builder interleaves nested function blocks).
- **Definite-assignment analysis**: rejects use-before-assignment at compile time. Prevents WASM silently producing wrong results from uninitialized locals.

## Crate dependency direction

```
strangemeadowlark (core, pure)
  ↑
strangemeadowlark-codegen  (MIR → WASM, wasm-encoder)
  ↑
strangemeadowlark-runtime  (SpawnRunner, ActionGraph, wasmtime)
  ↑
strangemeadowlark-driver   (CLI)

strangemeadowlark-mangle   (schema + fact bridge; depends on mangle-rs)
```

The core crate has no WASM or wasmtime dependencies. The codegen crate has `wasm-encoder` but no wasmtime. Only the runtime and driver pull in wasmtime.
