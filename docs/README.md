# StrangeMeadowlark

A Bazel replacement where the build graph is a [Mangle](https://codeberg.org/TauCeti/mangle-rs) Datalog database, declarative BUILD files compile to WASM, and build rules are native Rust or WASM Component extensions.

## Quick facts

- **DSL**: StrangeMeadowlark — a gradually-typed Starlark dialect for declarative BUILD files, compiled to `wasm32-unknown-unknown`.
- **Build graph**: Mangle facts (`target`, `target_attr`, `depends_on`, `action`, `action_input`, `action_output`, `provider`). One representation, queryable via Datalog.
- **Rule extensions**: native Rust or sandboxed WASM Components implementing [`wit/rule-extension.wit`](../wit/rule-extension.wit) with zero ambient capability (no WASI). Extensions declare actions; the host `SpawnRunner` decides what runs.
- **Implementation**: Rust workspace. No Java, no C++ client.

## Workspace layout

```
wit/
  rule-extension.wit          # WIT contract for native & WASM Component rule extensions
crates/
  strangemeadowlark/          # compiler core (parser, resolver, types, MIR, interpreter)
  strangemeadowlark-codegen/  # MIR → WASM (wasm-encoder)
  strangemeadowlark-mangle/   # BuildGraphStore: Mangle schema, fact bridge, Datalog queries
  strangemeadowlark-runtime/  # ExtensionRegistry, WASM Component host, built-in Rust/C rules,
                              # loading/analysis pipeline, ActionGraph, SpawnRunner + cache
  strangemeadowlark-driver/   # `smlk` CLI binary (build, query, info)
```

## Build & test

```sh
cargo build --workspace
cargo test --workspace      # 156 tests
```

## Documentation

- [Getting Started (`smlk` CLI)](getting-started.md) — end-user guide for installing and running `smlk`.
- [Architecture](architecture.md) — three-phase model, WASM codegen, extension model.
- [Writing Build Rules](writing-rules.md) — guide: extending StrangeMeadowlark with native Rust or WASM Component rules.
- [Host ABI](host-abi.md) — the 23 core-WASM host imports used by compiled BUILD files.
- [Mangle Queries](mangle-queries.md) — Datalog queries over the build graph.
