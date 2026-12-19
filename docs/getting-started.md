# Getting Started with `smlk`

`smlk` is the StrangeMeadowlark build-system CLI. It loads declarative `BUILD`
files, validates and analyzes targets via native or WASM Component rule
extensions, stores the build graph as Mangle Datalog facts, and executes
actions with caching.

## 1. Install `smlk`

From the repository root:

```sh
cargo install --path crates/strangemeadowlark-driver
```

Verify the installation and see the built-in rules:

```sh
smlk info
```

(Or run directly without installing via `cargo run --bin smlk -- <args>`.)

---

## 2. Write a `BUILD` file

A `BUILD` file declares targets and their dependencies. For example, a Rust
library and binary in the same directory:

```python
# BUILD
rust_library(
    name = "greeter",
    srcs = ["greeter.rs"],
    edition = "2021",
)

rust_binary(
    name = "app",
    srcs = ["main.rs"],
    deps = [":greeter"],
    edition = "2021",
)
```

For C or C++:

```python
# BUILD
cc_library(
    name = "formatter",
    srcs = ["formatter.cc"],
    hdrs = ["include/formatter.hpp"],
    includes = ["include"],
    copts = ["-std=c++17"],
)

cc_binary(
    name = "hello_cpp",
    srcs = ["main.cc"],
    deps = [":formatter"],
    copts = ["-std=c++17"],
)
```

Built-in rules:

| Rule | Purpose | Key attributes |
|---|---|---|
| `rust_library` | Compile a Rust `.rlib` | `name`, `srcs`*, `deps`, `edition`, `crate_name` |
| `rust_binary` | Compile & link a Rust binary | `name`, `srcs`*, `deps`, `edition`, `crate_name` |
| `cc_library` | Compile C (`.c`) or C++ (`.cc`/`.cpp`/`.cxx`) objects | `name`, `srcs`*, `hdrs`, `deps`, `includes`, `copts`, `linkopts` |
| `cc_binary` | Compile & link a C or C++ binary | `name`, `srcs`*, `hdrs`, `deps`, `includes`, `copts`, `linkopts` |

(* required)

---

## 3. Build a package

```sh
smlk build examples/rust
./examples/rust/hello_rust
```

Output:

```text
[built] rustc_mathlib
[built] rustc_greeter
[built] rustc_hello_rust
Hello from Rust! 20 + 22 = 42
```

Run `smlk build examples/rust` a second time without modifying sources and
every action is skipped as `[cached]`.

### Build modes

Pass `--mode` to select compilation flags:

```sh
smlk build examples/cpp --mode dbg        # adds -g
smlk build examples/cpp --mode fastbuild  # default
smlk build examples/cpp --mode opt        # adds -O (Rust) / -O2 (C/C++)
```

---

## 4. Query the build graph

Because the build graph is a Mangle Datalog database, you can run arbitrary
queries over targets, attributes, dependencies, actions, and providers with
`smlk query <dir> <datalog-program> <predicate>`:

```sh
# Direct dependencies of //:hello_rust
smlk query examples/rust \
  'dep(D) :- depends_on("//:hello_rust", D).' \
  dep

# Transitive dependencies
smlk query examples/rust \
  'trans_dep(A, B) :- depends_on(A, B). trans_dep(A, C) :- trans_dep(A, B), depends_on(B, C).' \
  trans_dep

# Actions and commands for the C++ example
smlk query examples/cpp \
  'acts(Label, Mnemonic, Cmd) :- action(_, Label, Mnemonic, Cmd).' \
  acts
```

See [`mangle-queries.md`](mangle-queries.md) for the full predicate schema
(`target/2`, `target_attr/3`, `depends_on/2`, `action/4`, `action_input/2`,
`action_output/2`, `provider/4`).

---

## 5. Use custom WASM Component rule extensions

Pass one or more `--ext <file.wasm>` flags to load third-party rule extensions
implementing [`wit/rule-extension.wit`](../wit/rule-extension.wit):

```sh
smlk info --ext ./my_rules.component.wasm
smlk build ./my_project --ext ./my_rules.component.wasm
```

Rule extensions run in a zero-WASI wasmtime sandbox — they can only declare
actions and providers, never touch disk or spawn processes directly. See
[`writing-rules.md`](writing-rules.md) to author your own native or WASM
Component rules.

---

## Next steps

- Try the ready-to-run projects in [`examples/`](../examples/README.md) (Rust, C, C++).
- Read [`writing-rules.md`](writing-rules.md) to add new rule types.
- Read [`architecture.md`](architecture.md) for the internal design.
