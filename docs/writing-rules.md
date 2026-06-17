# Writing Build Rules

This tutorial shows how to add a new build rule. Unlike Bazel, where rule implementations are Java classes or interpreted Starlark, StrangeMeadowlark rule implementations are **compiled to WASM** and executed in a sandboxed wasmtime runtime.

## How rules work

A rule has two parts:

1. **Rule call** (in a BUILD file): `my_rule(name="foo", srcs=["a.txt"])` — processed during *loading*. Produces `target`/`target_attr` facts.
2. **Rule implementation** (in a `.bzl` file): `def _impl(ctx): ...` — executed during *analysis*. Declares actions and providers, producing `action`/`provider` facts.

## Step 1: Write a rule implementation

```python
# rules/my_rule.bzl
def _impl(ctx):
    # ctx is a dict with "label" and "attrs"
    src = "main.c"
    out = "main.o"
    declare_action([src], [out], "gcc -c " + src + " -o " + out)
    register_provider("CcInfo", out)
    return None
```

The impl receives a `ctx` handle. It calls predeclared builtins (`declare_action`, `register_provider`) to *declare* what should happen. It does **not** run `gcc` itself — the host does that during execution.

## Step 2: Register the rule name

The driver (or test) tells the resolver which names are predeclared rules:

```rust
use strangemeadowlark::{Arena, parse, resolve_file, Lowered};

let src = r#"
def _impl(ctx):
    declare_action(["main.c"], ["main.o"], "gcc -c main.c -o main.o")
    register_provider("CcInfo", "main.o")
    return None
"#;

let arena = Arena::new();
let file = parse(&arena, src)?;
let FileUnitWithModule { module, .. } = resolve_file(
    &file, &arena,
    // Predeclared names: rule names + action builtins
    |s| matches!(s, "declare_action" | "register_provider" | "create_artifact" | "declare_file"),
    // Universal names
    |s| matches!(s, "None" | "True" | "False"),
)?;
```

## Step 3: Compile to WASM

```rust
use strangemeadowlark_codegen::compile_module;

let lowered = Lowered::build_file(&arena, &module, file.stmts);
let compiled = compile_module(&lowered, 0, &[])?;
// compiled.wasm: the WASM module
// compiled.strings: the string table
```

The module exports:
- `run_load()`: executes top-level statements (rule registrations).
- `impl_<idx>(ctx)`: each top-level `def` function, callable by the host during analysis.

## Step 4: Run analysis

```rust
// Build a ctx dict with the target's label and attributes.
let ctx = strangemeadowlark::Value::Dict(HashMap::from([
    (Value::String("label".into()), Value::String("//src:foo".into())),
    (Value::String("attrs".into()), Value::Dict(HashMap::from([
        (Value::String("srcs".into()), Value::List(vec![Value::String("main.c".into())].into())),
    ]))),
]));

// Instantiate the WASM module and call impl_0 with the ctx handle.
// (See tests/analysis.rs for the full wasmtime wiring.)
```

The host intercepts `declare_action` and `register_provider` calls, collecting actions and providers.

## Step 5: Execute actions

```rust
use strangemeadowlark_runtime::{Action, ActionGraph, LocalSpawnRunner, execute_graph};

let actions = vec![
    Action {
        id: "compile_main".into(),
        target: "//src:foo".into(),
        inputs: vec!["main.c".into()],
        outputs: vec!["main.o".into()],
        command: vec!["gcc".into(), "-c".into(), "main.c".into(), "-o".into(), "main.o".into()],
        working_dir: ".".into(),
    },
];

let graph = ActionGraph::new(actions);
let runner = LocalSpawnRunner;
let results = execute_graph(&graph, &runner, std::path::Path::new("."))?;
```

## How this differs from Bazel

| | Bazel | StrangeMeadowlark |
|---|---|---|
| Rule impl language | Java or interpreted Starlark | StrangeMeadowlark compiled to WASM |
| Execution | Java VM or Starlark interpreter | wasmtime (sandboxed, no ambient capability) |
| Build graph | Skyframe DAG (opaque Java objects) | Mangle facts (Datalog database) |
| Queries | `bazel query` (separate tool) | Datalog over the same fact store |
| Extensions | Java native rules + Starlark | WASM modules (any language → WASM) |

### WASM modules as extensions

Because rule implementations compile to `wasm32-unknown-unknown`, you can write build rules in **any language that compiles to WASM** — Rust, C, Go, AssemblyScript, etc. The only requirement is that the module exports the expected functions (`run_load`, `impl_<idx>`) and imports the host ABI.

A WASM extension module:
1. Exports `run_load()` — registers rule names (or is pre-registered by the driver).
2. Exports `impl_<N>(ctx: externref) -> externref` — the rule implementation.
3. Imports the 24 host functions (see [Host ABI](host-abi.md)).
4. Has no WASI imports — zero ambient capability.

The host loads the `.wasm` file, instantiates it with the host ABI linker, and calls the impl functions during analysis. The rule logic runs in a sandbox; it can only declare actions and query the graph.

## Complete example

See `crates/strangemeadowlark-codegen/tests/analysis.rs` for a complete end-to-end test that:
1. Compiles a `.bzl` file with `_impl(ctx)` to WASM.
2. Calls the impl with a ctx handle.
3. Verifies `declare_action` and `register_provider` are intercepted.

See `crates/strangemeadowlark-runtime/src/lib.rs` (`end_to_end_c_build` test) for action execution that compiles, links, and runs a C program.
