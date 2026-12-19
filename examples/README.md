# Examples

Self-contained example projects showing how StrangeMeadowlark drives builds
for **Rust**, **C**, and **C++** projects (each with libraries and a binary)
from declarative `BUILD` files.

| Directory | Language | Targets |
|---|---|---|
| [`rust/`](rust/) | Rust (`rustc`) | `rust_library("mathlib")` → `rust_library("greeter")` → `rust_binary("hello_rust")` |
| [`c/`](c/) | C (`cc`) | `cc_library("mathlib")` → `cc_binary("hello_c")` |
| [`cpp/`](cpp/) | C++ (`c++`, C++17) | `cc_library("formatter")` → `cc_binary("hello_cpp")` |

## Building and running

From the repository root:

```sh
# Build & run the Rust example
cargo run -p strangemeadowlark-driver -- build examples/rust
./examples/rust/hello_rust

# Build & run the C example
cargo run -p strangemeadowlark-driver -- build examples/c
./examples/c/hello_c

# Build & run the C++ example
cargo run -p strangemeadowlark-driver -- build examples/cpp
./examples/cpp/hello_cpp
```

Running `build` a second time without modifying source files reports
`[cached]` for every action.

## Querying the build graph with Mangle

```sh
# List transitive dependencies in the Rust example
cargo run -p strangemeadowlark-driver -- query examples/rust \
  'trans_dep(A, B) :- depends_on(A, B). trans_dep(A, C) :- trans_dep(A, B), depends_on(B, C).' \
  trans_dep

# List all actions declared by the C++ example
cargo run -p strangemeadowlark-driver -- query examples/cpp \
  'acts(Label, Mnemonic, Cmd) :- action(_, Label, Mnemonic, Cmd).' \
  acts
```
