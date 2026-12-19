# StrangeMeadowlark

A clean, extensible build system where declarative `BUILD` files compile to
WASM, build rules are native Rust or WASM Component extensions
([`wit/rule-extension.wit`](wit/rule-extension.wit)), and the entire build
graph is a [Mangle](https://codeberg.org/TauCeti/mangle-rs) Datalog database.

## Quick start

Install the `smlk` CLI:

```sh
cargo install --path crates/strangemeadowlark-driver
```

Build and run the included Rust, C, and C++ examples:

```sh
smlk build examples/rust && ./examples/rust/hello_rust
smlk build examples/c    && ./examples/c/hello_c
smlk build examples/cpp  && ./examples/cpp/hello_cpp
```

Query the build graph with Mangle Datalog:

```sh
smlk query examples/rust \
  'trans_dep(A, B) :- depends_on(A, B). trans_dep(A, C) :- trans_dep(A, B), depends_on(B, C).' \
  trans_dep
```

Inspect registered rules (including any `--ext <component.wasm>` extensions):

```sh
smlk info
```

## Documentation

- [Getting Started (`smlk` CLI)](docs/getting-started.md) — installing `smlk`, writing `BUILD` files, building, querying, and loading `.wasm` rule extensions.
- [Examples](examples/README.md) — Rust, C, and C++ library + binary example projects.
- [Writing Build Rules](docs/writing-rules.md) — extending StrangeMeadowlark with native Rust or WASM Component rules.
- [Architecture](docs/architecture.md) — three-phase pipeline, WASM codegen, and crate layout.
- [Mangle Queries](docs/mangle-queries.md) — Datalog queries over the build graph.
- [Host ABI](docs/host-abi.md) — core-WASM host imports for compiled `BUILD` files.

## Background

strangemeadowlark started out as a Rust port of
[starlark-go](https://github.com/google/starlark-go)'s parser and resolver.
Bazel and Starlark compatibility are no longer goals; if you need a
Starlark-compatible implementation, see
[starlark-go](https://github.com/google/starlark-go) or
[starlark-rust](https://github.com/facebook/starlark-rust).

## Development

### Testing

```sh
cargo test --workspace
```

### Testing with Leak Sanitizer

The core compiler crate uses `bumpalo` with arena-allocated AST references.
Because `bumpalo` does not run `Drop`, you can verify against leaks on Linux
with:

```sh
RUSTFLAGS="-Z sanitizer=leak -Zexport-executable-symbols" cargo test --target x86_64-unknown-linux-gnu
```

The `-Zexport-executable-symbols` flag works around
[rust-lang/rust#111073](https://github.com/rust-lang/rust/issues/111073#issuecomment-2104652448).
Have `llvm-symbolizer` on your `PATH` for symbolized stack traces.
