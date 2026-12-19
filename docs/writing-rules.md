# Writing Build Rules

In StrangeMeadowlark, **BUILD files** are declarative StrangeMeadowlark files, while **rule implementations** (`rust_binary`, `cc_library`, or custom rules) are **native Rust or WASM Component extensions** implementing a single typed WIT contract: [`wit/rule-extension.wit`](../wit/rule-extension.wit).

---

## 1. The WIT contract

Every rule extension implements `world rule-extension`:

```wit
package strangemeadowlark:rules@0.1.0;

world rule-extension {
    use types.{rule-schema, analysis-context, analysis-result};

    export describe-rules: func() -> list<rule-schema>;
    export analyze: func(ctx: analysis-context) -> result<analysis-result, string>;
}
```

### Key types

| Type | Role |
|---|---|
| `rule-schema` | Rule name (e.g. `"rust_binary"`) + `list<attr-schema>`. |
| `attr-schema` | Attribute `name`, `ty` (`attr-type`), `required: bool`, `default-val: option<attr-value>`. |
| `attr-type` | `str-type`, `label-type`, `bool-type`, `int-type`, `str-list`, `label-list`. |
| `attr-value` | Typed value matching `attr-type`. |
| `analysis-context` | `label`, `package-dir`, `rule-name`, validated `attrs`, `deps` (`list<dep-providers>`), and `config` (`target-cpu`, `mode`). |
| `action-spec` | `id`, `mnemonic`, `inputs`, `outputs`, tokenized `argv` (never a shell string), and `env`. |
| `provider` | `key` (e.g. `"RustInfo"`, `"CcInfo"`, `"DefaultInfo"`) + typed `fields: list<tuple<string, attr-value>>`. |
| `analysis-result` | `actions: list<action-spec>` + `providers: list<provider>`. |

### Lifecycle

1. **Registration**: the host calls `describe-rules()` once when registering the extension in `ExtensionRegistry`.
2. **Loading**: when a `BUILD` file calls `my_rule(name = "...", ...)`, the host validates keyword arguments against the registered `rule-schema` (rejecting unknown attributes, missing required attributes, and type mismatches; filling defaults). Attributes typed `label-type` or `label-list` automatically produce `depends_on(Label, DepLabel)` Mangle facts.
3. **Analysis**: targets are topologically ordered by `depends_on`. For each target, the host calls `analyze(ctx)` with the target's validated attributes and the `Provider`s returned by its direct dependencies. Returned `action-spec`s and `provider`s are recorded as Mangle facts (`action/4`, `action_input/2`, `action_output/2`, `provider/4`).
4. **Execution**: the host builds an `ActionGraph` from input/output artifact overlap and executes actions through a `SpawnRunner`.

### Safety property

`world rule-extension` imports **no WASI interfaces**. A WASM Component extension has zero ambient capability — it cannot read the filesystem, open sockets, or spawn processes. It can only transform `analysis-context` into `analysis-result`.

---

## 2. Calling rules from a BUILD file

BUILD files remain concise and declarative:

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

Relative labels like `":greeter"` are normalized to `"//<package_dir>:greeter"` during loading.

---

## 3. Option 1: Native Rust extension

Built-in rules (like `RustRulesExtension` and `CcRulesExtension` in `crates/strangemeadowlark-runtime/src/builtin_rules.rs`) implement `RuleExtension` directly in Rust using the WIT-generated types:

```rust
use anyhow::{Result, bail};
use std::sync::Arc;
use strangemeadowlark_runtime::extension::{
    ActionSpec, AnalysisContext, AnalysisResult, AttrSchema, AttrType, AttrValue,
    ExtensionRegistry, Provider, RuleExtension, RuleSchema, get_attr, get_provider_field,
};

pub struct ProtoRulesExtension;

impl RuleExtension for ProtoRulesExtension {
    fn describe_rules(&self) -> Result<Vec<RuleSchema>> {
        Ok(vec![RuleSchema {
            name: "proto_gen".into(),
            attrs: vec![
                AttrSchema {
                    name: "srcs".into(),
                    ty: AttrType::StrList,
                    required: true,
                    default_val: None,
                },
                AttrSchema {
                    name: "deps".into(),
                    ty: AttrType::LabelList,
                    required: false,
                    default_val: Some(AttrValue::LabelList(vec![])),
                },
            ],
        }])
    }

    fn analyze(&self, ctx: &AnalysisContext) -> Result<AnalysisResult> {
        let srcs = match get_attr(ctx, "srcs") {
            Some(AttrValue::StrList(xs)) if !xs.is_empty() => xs,
            _ => bail!("{}: 'srcs' must be non-empty", ctx.label),
        };

        // Read providers from direct dependencies.
        let mut include_dirs = Vec::new();
        for dep in &ctx.deps {
            if let Some(AttrValue::StrList(dirs)) =
                get_provider_field(dep, "ProtoInfo", "include_dirs")
            {
                include_dirs.extend(dirs.iter().cloned());
            }
        }

        let out = format!("{}.pb.rs", srcs[0].trim_end_matches(".proto"));
        let mut argv = vec!["protoc".into()];
        for dir in &include_dirs {
            argv.push(format!("-I{dir}"));
        }
        argv.push(srcs[0].clone());
        argv.push(format!("--rust_out={out}"));

        Ok(AnalysisResult {
            actions: vec![ActionSpec {
                id: format!("protoc_{}", ctx.label),
                mnemonic: "Protoc".into(),
                inputs: srcs.clone(),
                outputs: vec![out.clone()],
                argv,
                env: vec![],
            }],
            providers: vec![Provider {
                key: "ProtoInfo".into(),
                fields: vec![
                    ("generated".into(), AttrValue::StrVal(out)),
                    (
                        "include_dirs".into(),
                        AttrValue::StrList(vec![ctx.package_dir.clone()]),
                    ),
                ],
            }],
        })
    }
}
```

Register it alongside built-in rules:

```rust
let mut registry = ExtensionRegistry::new();
registry.register(Arc::new(ProtoRulesExtension))?;
```

---

## 4. Option 2: WASM Component extension

External rules can be authored in any language that targets the WebAssembly Component Model (Rust, Go, C/C++, etc.) and loaded dynamically as a `.wasm` file.

### Step 1: Create a Rust guest crate

```toml
# my-rules/Cargo.toml
[package]
name = "my-rules"
version = "0.1.0"
edition = "2024"

[lib]
crate-type = ["cdylib"]

[dependencies]
wit-bindgen = "0.41"
```

Copy `wit/rule-extension.wit` into `my-rules/wit/rule-extension.wit` (or point `path:` to the repo's `wit/` directory).

### Step 2: Implement `Guest`

```rust
// my-rules/src/lib.rs
wit_bindgen::generate!({
    path: "wit/rule-extension.wit",
    world: "rule-extension",
});

use strangemeadowlark::rules::types::{
    ActionSpec, AnalysisContext, AnalysisResult, AttrSchema, AttrType, AttrValue, Provider,
    RuleSchema,
};

struct MyRules;

impl Guest for MyRules {
    fn describe_rules() -> Vec<RuleSchema> {
        vec![RuleSchema {
            name: "copy_file".into(),
            attrs: vec![
                AttrSchema {
                    name: "src".into(),
                    ty: AttrType::StrType,
                    required: true,
                    default_val: None,
                },
                AttrSchema {
                    name: "out".into(),
                    ty: AttrType::StrType,
                    required: true,
                    default_val: None,
                },
            ],
        }]
    }

    fn analyze(ctx: AnalysisContext) -> Result<AnalysisResult, String> {
        let find_str = |key: &str| -> Result<String, String> {
            ctx.attrs
                .iter()
                .find(|(k, _)| k == key)
                .and_then(|(_, v)| match v {
                    AttrValue::StrVal(s) => Some(s.clone()),
                    _ => None,
                })
                .ok_or_else(|| format!("{}: missing string attr '{key}'", ctx.label))
        };

        let src = find_str("src")?;
        let out = find_str("out")?;

        Ok(AnalysisResult {
            actions: vec![ActionSpec {
                id: format!("copy_{}", ctx.label),
                mnemonic: "CopyFile".into(),
                inputs: vec![src.clone()],
                outputs: vec![out.clone()],
                argv: vec!["cp".into(), src, out.clone()],
                env: vec![],
            }],
            providers: vec![Provider {
                key: "DefaultInfo".into(),
                fields: vec![("file".into(), AttrValue::StrVal(out))],
            }],
        })
    }
}

export!(MyRules);
```

### Step 3: Build the `.wasm` component

Using `wasm32-unknown-unknown` + `wasm-tools` (keeps the component strictly import-free, matching `world rule-extension`):

```sh
rustup target add wasm32-unknown-unknown
cargo build --target wasm32-unknown-unknown --release
wasm-tools component new target/wasm32-unknown-unknown/release/my_rules.wasm -o my_rules.component.wasm
```

(If you use `cargo-component`, run `cargo component build --release`.)

### Step 4: Load and register on the host

```rust
use std::path::Path;
use std::sync::Arc;
use strangemeadowlark_runtime::extension::{ExtensionRegistry, WasmComponentExtension};

let mut registry = ExtensionRegistry::new();
let ext = WasmComponentExtension::from_file(Path::new("my_rules.component.wasm"))?;
registry.register(Arc::new(ext))?;
```

Once registered, `copy_file(name = "...", src = "...", out = "...")` can be called from any `BUILD` file, validated against its schema, analyzed in the wasmtime component sandbox, queried via Mangle, and executed by `SpawnRunner`.

---

## 5. Querying your rule's facts in Mangle

Every target, attribute, dependency, action, and provider produced by your extension is automatically stored in `BuildGraphStore` and queryable via Datalog:

```datalog
my_actions(Label, Mnemonic, Cmd) :-
    target(Label, "copy_file"),
    action(_, Label, Mnemonic, Cmd).

my_outputs(Label, File) :-
    provider(Label, "DefaultInfo", "file", File).
```

---

## Complete examples in the repo

- [`wit/rule-extension.wit`](../wit/rule-extension.wit) — canonical WIT interface.
- [`crates/strangemeadowlark-runtime/src/builtin_rules.rs`](../crates/strangemeadowlark-runtime/src/builtin_rules.rs) — `RustRulesExtension` (`rust_library`, `rust_binary`) and `CcRulesExtension` (`cc_library`, `cc_binary`).
- [`crates/strangemeadowlark-runtime/tests/extensions.rs`](../crates/strangemeadowlark-runtime/tests/extensions.rs) — end-to-end tests for Rust & C builds, schema validation errors, Mangle queries, and loading a zero-import WASM Component via `WasmComponentExtension`.
