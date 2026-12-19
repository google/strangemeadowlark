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
| `rust_library` | Compile a Rust `.rlib` | `name`, `srcs`*, `deps`, `edition`, `crate_name`, `crate_features`, `rustc_flags` |
| `rust_binary` | Compile & link a Rust binary | `name`, `srcs`*, `deps`, `edition`, `crate_name`, `crate_features`, `rustc_flags` |
| `rust_import` | Import a prebuilt `.rlib` | `name`, `rlib`*, `crate_name`, `deps` |
| `cc_library` | Compile C (`.c`) or C++ (`.cc`/`.cpp`/`.cxx`) objects | `name`, `srcs`*, `hdrs`, `deps`, `includes`, `copts`, `linkopts` |
| `cc_binary` | Compile & link a C or C++ binary | `name`, `srcs`*, `hdrs`, `deps`, `includes`, `copts`, `linkopts` |
| `cc_import` | Import a prebuilt static `.a` library | `name`, `static_library`*, `hdrs`, `includes`, `linkopts`, `deps`, `is_cpp` |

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

## 5. Multi-package workspaces, `MODULE.smlk`, and local registries

For larger projects with multiple packages (`//libs/math:math`, `//app:demo`)
and external dependencies (`@greeter_ext//:greeter_ext`), add a `MODULE.smlk`
file at the workspace root:

```python
# MODULE.smlk
module(name = "multi_pkg_demo", version = "0.1.0")
smlk_dep(name = "greeter_ext", version = "1.0.0")

# Optional: point a dependency at a local checkout during development
# local_path_override(module_name = "greeter_ext", path = "../greeter_ext")
```

External modules are resolved via **Minimal Version Selection (MVS)** from a
local registry (`--registry <dir>`, `SMLK_REGISTRY`, or `./registry` if
present):

```text
registry/
  modules/
    greeter_ext/
      1.0.0/
        MODULE.smlk      # module metadata & transitive smlk_dep(...)
        source.json      # {"type": "local_path", "path": "..."}
        BUILD            # optional overlay BUILD file (e.g. cc_import / rust_import)
```

Build a target by label (outputs are placed out-of-tree under
`smlk-out/<mode>/...`):

```sh
smlk build //app:demo --workspace examples/workspace
./examples/workspace/smlk-out/fastbuild/app/demo
```

Query modules and cross-package dependencies with Mangle:

```sh
smlk query //app:demo 'm(Name, Ver) :- module(Name, Ver, _).' m --workspace examples/workspace
```

### Importing prebuilt C/C++ static libraries and Rust `.rlib`s

Use `cc_import` and `rust_import` in any `BUILD` file (or in a registry
module's overlay `BUILD` file) to expose prebuilt artifacts as normal targets:

```python
# third_party/BUILD
cc_import(
    name = "calc",
    static_library = "libcalc.a",
    hdrs = ["include/calc.h"],
    includes = ["include"],
    linkopts = ["-lpthread"],
)

rust_import(
    name = "pre",
    crate_name = "pre",
    rlib = "libpre.rlib",
)
```

Downstream targets depend on them like any source-built library (`deps = ["//third_party:calc"]` or `deps = ["@sqlite3//:sqlite3"]`).

---

## 6. Use custom WASM Component rule extensions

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
