# StrangeMeadowlark

A Bazel replacement where the build graph is a [Mangle](https://codeberg.org/TauCeti/mangle-rs) Datalog database, BUILD files compile to WASM, and build rules are WASM modules.

## Quick facts

- **DSL**: StrangeMeadowlark — a gradually-typed Starlark dialect compiled to `wasm32-unknown-unknown`.
- **Build graph**: Mangle facts (`target`, `depends_on`, `action`, `provider`, …). One representation, queryable via Datalog.
- **Rule execution**: sandboxed WASM. Modules declare actions; the host decides what runs.
- **Implementation**: Rust workspace. No Java, no C++ client.

## Workspace layout

```
crates/
  strangemeadowlark/          # compiler core (parser, resolver, types, MIR, interpreter)
  strangemeadowlark-codegen/  # MIR → WASM (wasm-encoder)
  strangemeadowlark-runtime/  # SpawnRunner, ActionGraph, action execution + cache
  strangemeadowlark-mangle/   # build-graph Mangle schema + fact bridge (stub)
  strangemeadowlark-driver/   # CLI binary (stub)
```

## Build & test

```sh
cargo build --workspace
cargo test --workspace      # 161 tests
```

## Documentation

- [Architecture](architecture.md) — three-phase model, WASM codegen, host ABI.
- [Host ABI](host-abi.md) — the 24 host imports; safe action interface.
- [Writing Build Rules](writing-rules.md) — tutorial: how to add a new rule, including as a WASM module.
- [Mangle Queries](mangle-queries.md) — Datalog queries over the build graph.
