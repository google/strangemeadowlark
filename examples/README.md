# Examples

Self-contained example projects showing how StrangeMeadowlark (`smlk`) drives
builds for **Rust**, **C**, and **C++** projects (each with libraries and a
binary) from declarative `BUILD` files.

| Directory | Language | Targets |
|---|---|---|
| [`rust/`](rust/) | Rust (`rustc`) | `rust_library("mathlib")` → `rust_library("greeter")` → `rust_binary("hello_rust")` |
| [`c/`](c/) | C (`cc`) | `cc_library("mathlib")` → `cc_binary("hello_c")` |
| [`cpp/`](cpp/) | C++ (`c++`, C++17) | `cc_library("formatter")` → `cc_binary("hello_cpp")` |
| [`workspace/`](workspace/) | Multi-package + `MODULE.smlk` + local registry | `//libs/math:math` + `@greeter_ext//:greeter_ext` → `//app:demo` |

## Building and running

After `cargo install --path crates/strangemeadowlark-driver` (or replace
`smlk` with `cargo run --bin smlk --`):

```sh
# Build & run the Rust example
smlk build examples/rust
./examples/rust/hello_rust

# Build & run the C example
smlk build examples/c
./examples/c/hello_c

# Build & run the C++ example
smlk build examples/cpp
./examples/cpp/hello_cpp

# Build & run the multi-package + local-registry workspace example
smlk build //app:demo --workspace examples/workspace
./examples/workspace/smlk-out/fastbuild/app/demo
```

Running `smlk build` a second time without modifying source files reports
`[cached]` for every action.

## Querying the build graph with Mangle

```sh
# List transitive dependencies in the Rust example
smlk query examples/rust \
  'trans_dep(A, B) :- depends_on(A, B). trans_dep(A, C) :- trans_dep(A, B), depends_on(B, C).' \
  trans_dep

# List all actions declared by the C++ example
smlk query examples/cpp \
  'acts(Label, Mnemonic, Cmd) :- action(_, Label, Mnemonic, Cmd).' \
  acts
```
