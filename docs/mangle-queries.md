# Mangle Queries

The build graph **is** a Mangle Datalog database. Query it directly.

## Fact schema

### Module facts (from `MODULE.smlk` + MVS)

```datalog
module(Name, Version, RootPath).
module_dep(Name, DepName, Version).
```

### Loading facts (from `run_load`)

```datalog
target(Label, RuleClass).
target_attr(Label, AttrName, Value).
depends_on(Label, Dep).
```

### Analysis facts (from `RuleExtension::analyze`)

```datalog
action(ActionId, Label, Mnemonic, Command).
action_input(ActionId, Artifact).
action_output(ActionId, Artifact).
provider(Label, ProviderKey, FieldName, Value).
```

## Running queries

Use `mangle_driver::compile` + `execute` over a pre-populated `MemStore`:

```rust
use mangle_ast::Arena;
use mangle_driver::{compile, execute};
use mangle_interpreter::MemStore;

let store: MemStore = /* ... populate with facts ... */;
let arena = Arena::new_with_global_interner();
let query = r#"
    trans_dep(Label, Dep) :- depends_on(Label, Dep).
    trans_dep(Label, Dep) :- trans_dep(Label, Mid), depends_on(Mid, Dep).
"#;
let (mut ir, stratified) = compile(query, &arena)?;
let interpreter = execute(&mut ir, &stratified, Box::new(store))?;
for tuple in interpreter.store().scan("trans_dep")? {
    println!("{:?}", tuple);
}
```

## Example queries

### Direct dependencies

```datalog
direct_dep(Dep) :- depends_on("//app:main", Dep).
```

### Transitive closure

```datalog
trans_dep(Label, Dep) :- depends_on(Label, Dep).
trans_dep(Label, Dep) :- trans_dep(Label, Mid), depends_on(Mid, Dep).
```

### Reverse dependencies

```datalog
rdep(Label) :- depends_on(Label, "//lib:util").
```

### Actions for a target

```datalog
target_action(ActionId, Kind, Cmd) :-
    action(ActionId, "//app:main", Kind, Cmd).
```

### Artifacts produced by a target's actions

```datalog
target_output(Artifact) :-
    action(ActionId, "//lib:util", _, _),
    action_output(ActionId, Artifact).
```

### All targets of a rule class

```datalog
cc_lib(Label) :- target(Label, "cc_library").
```

### Providers for a target

```datalog
target_provider(Key, Field, Val) :- provider("//lib:core", Key, Field, Val).
```

### Resolved modules and module dependencies

```datalog
resolved_mod(Name, Version) :- module(Name, Version, _).
mod_edge(From, To, Version) :- module_dep(From, To, Version).
```

## Two execution paths

| Path | When to use | How |
|------|-------------|-----|
| **Edge interpreter** | Trusted, in-process queries | `mangle_driver::compile` + `execute` with `MemStore` |
| **WASM (`mangle-vm`)** | Untrusted / extension-supplied queries | `mangle_driver::compile_to_wasm` + `mangle_vm::Vm::execute` |

Both share the same `Store`/IR. The edge interpreter is faster at small scale; the WASM path sandboxes the query program.

See `crates/strangemeadowlark-codegen/tests/mangle_query.rs` for runnable examples of all queries above.
