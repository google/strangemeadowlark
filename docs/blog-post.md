# strangemeadowlark: a clean, extensible build system backed by WASM Components and Datalog

*Code: [codeberg.org/TauCeti/strangemeadowlark](https://codeberg.org/TauCeti/strangemeadowlark)*

---

Modern build systems converge on the same three-phase pipeline: a declarative
language for describing targets, an analysis phase that determines what
commands to run, and an executor that schedules them with caching. Bazel,
Buck, Pants, and Please all share this shape.

In practice, however, that conceptual clarity is often buried under
accumulated complexity. The build graph ends up split across multiple
in-memory structures — a dependency DAG here, an action graph there, a
provider cache somewhere else — and extending the system with a new language
or toolchain means either writing rules in an untyped scripting language or
reaching into internal host APIs.

**strangemeadowlark** is designed around a cleaner separation of concerns:

1. **Declarative BUILD files** compiled to sandboxed WASM.
2. **Typed, polyglot rule extensions** built on a single WebAssembly
   Component Model (WIT) contract — implemented either natively in Rust or
   loaded dynamically as `.wasm` components.
3. **One build graph** — a [Mangle](https://codeberg.org/TauCeti/mangle-rs)
   Datalog fact database that every phase reads from, writes to, and queries.

---

## Clean architecture: three phases, one fact store

```
BUILD files (declarative SML → WASM)
       │
       ▼  Loading (schema-validated against ExtensionRegistry)
Mangle Fact Store: target/2, target_attr/3, depends_on/2
       │
       ▼  Analysis (native Rust or WASM Component RuleExtension)
Mangle Fact Store: action/4, action_input/2, action_output/2, provider/4
       │
       ▼  Execution (ActionGraph + pluggable SpawnRunner)
Artifacts on disk
```

Each phase has a narrow, well-defined boundary:

- **Loading** compiles a `BUILD` file to `wasm32-unknown-unknown` and runs
  `run_load()` inside **wasmtime** with zero WASI imports. Each rule call
  (`rust_binary(...)`, `cc_library(...)`, or any custom rule) is validated
  against the rule's registered schema — catching unknown attributes,
  missing required fields, and type mismatches immediately — and recorded as
  `target`, `target_attr`, and `depends_on` facts.
- **Analysis** topologically orders targets by `depends_on` so dependency
  providers are available first, then dispatches each target to its
  registered `RuleExtension`. The extension is a pure function from
  `AnalysisContext` to `AnalysisResult`: it returns structured `ActionSpec`s
  (with tokenized `argv`, never shell strings) and typed `Provider`s, which
  the host records as `action`, `action_input`, `action_output`, and
  `provider` facts.
- **Execution** builds an `ActionGraph` from artifact input/output overlap,
  topologically sorts it with cycle detection, checks the cache, and runs
  each action through a pluggable `SpawnRunner`.

This layering is mirrored directly in the Cargo workspace — five crates with
a strict dependency direction, keeping the compiler core pure (no WASM or
wasmtime dependencies in the parser, resolver, type checker, or MIR):

```
wit/rule-extension.wit       # WIT contract for native & WASM Component rules

strangemeadowlark            # core: parse, resolve, gradual types, MIR
  ↑ strangemeadowlark-codegen  (MIR → WASM via wasm-encoder)
  ↑ strangemeadowlark-runtime  (ExtensionRegistry, WASM Component host,
                                built-in rules, pipeline, ActionGraph, SpawnRunner)
  ↑ strangemeadowlark-driver   (CLI)

strangemeadowlark-mangle     # BuildGraphStore: Mangle schema, fact bridge, queries
```

---

## Extensibility first: one WIT contract for native and WASM rules

In Bazel, native rules live in Java while user rules are interpreted
Starlark with a different API surface and runtime model. In
strangemeadowlark, **every** rule — built-in or third-party — implements the
exact same typed WIT interface in `wit/rule-extension.wit`:

```wit
package strangemeadowlark:rules@0.1.0;

world rule-extension {
    use types.{rule-schema, analysis-context, analysis-result};

    export describe-rules: func() -> list<rule-schema>;
    export analyze: func(ctx: analysis-context) -> result<analysis-result, string>;
}
```

This design gives us three properties that are hard to retrofit later:

1. **Self-describing rules.** `describe-rules()` declares each rule's name
   and typed attribute schema (`str`, `label`, `bool`, `int`, `list<str>`,
   `list<label>`, required flags, and defaults). The loader uses this schema
   directly to validate `BUILD` files and derive `depends_on` edges from
   label attributes — no ad-hoc glue code per rule.
2. **Pure, capability-free analysis.** `world rule-extension` imports no
   WASI interfaces at all. A WASM Component extension has **zero ambient
   capability**: no filesystem, no network, no process spawning. It can only
   transform an `analysis-context` (validated attributes, dependency
   providers, and `build-config`) into an `analysis-result` (declared actions
   and providers). The host `SpawnRunner` is the sole executor.
3. **Polyglot and uniform.** Built-in `rust_library`, `rust_binary`,
   `cc_library`, and `cc_binary` rules implement `RuleExtension` in native
   Rust using the WIT-generated types directly. Custom rules can be written
   in Rust (via `wit-bindgen`), Go, C/C++, or any language targeting the
   WebAssembly Component Model, compiled to a `.wasm` component, and
   registered into the exact same `ExtensionRegistry` via
   `WasmComponentExtension::from_file(...)`.

Meanwhile, `BUILD` files stay concise and declarative:

```python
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

---

## One build graph, queryable with Datalog

Because loading and analysis write directly into a single **Mangle** fact
store (`BuildGraphStore`), there is no secondary graph representation to
keep in sync and no separate query engine to maintain.

Questions that usually require dedicated subcommands or hand-rolled graph
traversals become short Datalog queries:

```datalog
# Transitive dependencies of //app:main
trans_dep(Label, Dep) :- depends_on(Label, Dep).
trans_dep(Label, Dep) :- trans_dep(Label, Mid), depends_on(Mid, Dep).

# Reverse dependencies: everything that depends on //lib:util
rdep(Label) :- depends_on(Label, "//lib:util").

# All actions declared by Rust rules
rust_actions(Label, Mnemonic, Cmd) :-
    target(Label, "rust_binary"),
    action(_, Label, Mnemonic, Cmd).

# Providers exported by a target
exported_rlibs(Label, Rlib) :-
    provider(Label, "RustInfo", "rlib", Rlib).
```

Recursion, transitive closure, reverse dependencies, and cross-phase joins
(connecting targets, attributes, providers, and actions) come directly from
the relational model. And because Mangle supports both an in-process edge
interpreter and a sandboxed `mangle-vm` WASM execution path, queries can
even be supplied safely by untrusted extensions.

---

## Working end to end

The full pipeline — declarative `BUILD` file → WASM loading → schema
validation → `RuleExtension` analysis → Mangle queries → `ActionGraph`
execution with caching — runs end to end today for both Rust and C projects:

- **`rust_library` + `rust_binary`**: loads a declarative `BUILD` file,
  validates attributes against `RustRulesExtension`'s schema, passes
  `RustInfo` (`crate_name`, `rlib`) from library to binary, invokes `rustc`
  in topological order, runs the resulting binary, queries the Mangle store
  for dependencies and actions, and verifies cache hits on rebuild.
- **`cc_library` + `cc_binary`**: propagates `CcInfo` (`objects`, `headers`)
  across targets, compiles and links with `cc`, and executes the output.
- **WASM Component extensions**: loads and invokes zero-import `.wasm`
  components implementing `wit/rule-extension.wit` through
  `WasmComponentExtension`.

## What comes next

With the core architecture, WIT extension boundary, and Mangle fact store in
place, the next steps build directly on these foundations:

- **CLI driver**: wiring `build`, `query`, `clean`, and `info` subcommands
  in `strangemeadowlark-driver` over multi-package workspaces.
- **Content-addressed caching & CAS**: replacing the current mtime check
  with SHA-256 digests and an RE API v2–compatible local/remote cache.
- **OS sandboxing**: implementing Linux namespace and macOS seatbelt
  isolation behind `SandboxSpawnRunner`.
- **Extension-side Mangle queries**: exposing read-only Datalog queries as an
  optional WIT import for advanced analysis rules and aspects.

Clean boundaries make a build system easier to reason about, safer to run,
and straightforward to extend — and putting WASM Components and Datalog at
the center keeps the core small while leaving the rule ecosystem wide open.

---

*Thanks to the starlark-go authors (where the parser lineage began), and to
the Mangle project for the Datalog engine this is built on.*
