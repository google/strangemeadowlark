// Copyright 2026 the strangemeadowlark authors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//      http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! End-to-end tests for native & WASM Component rule extensions:
//!
//! 1. Declarative BUILD file with `rust_library` + `rust_binary` →
//!    loading → schema validation → native `RustRulesExtension` analysis →
//!    Mangle Datalog queries → real `rustc` compilation & execution + cache hit.
//! 2. Declarative BUILD file with `cc_library` + `cc_binary` →
//!    loading → native `CcRulesExtension` analysis → real `cc` compile/link/run.
//! 3. Schema validation rejects unknown attributes, missing required
//!    attributes, and type mismatches.
//! 4. Real WASM Component (`.wasm`) implementing `wit/rule-extension.wit`
//!    (`describe-rules` + `analyze`), loaded via `WasmComponentExtension` and
//!    executed in wasmtime with zero WASI imports.

use anyhow::Result;
use mangle_common::Value as MangleValue;
use std::fs;
use std::process::Command;
use std::sync::Arc;
use strangemeadowlark_mangle::BuildGraphStore;
use strangemeadowlark_runtime::LocalSpawnRunner;
use strangemeadowlark_runtime::builtin_rules::{CcRulesExtension, RustRulesExtension};
use strangemeadowlark_runtime::extension::{
    BuildConfig, ExtensionRegistry, RuleExtension, WasmComponentExtension,
};
use strangemeadowlark_runtime::pipeline::{build_package, load_build_file};

fn default_config() -> BuildConfig {
    BuildConfig {
        target_cpu: std::env::consts::ARCH.to_string(),
        mode: "fastbuild".into(),
        out_dir: String::new(),
    }
}

fn default_registry() -> ExtensionRegistry {
    let mut reg = ExtensionRegistry::new();
    reg.register(Arc::new(RustRulesExtension)).unwrap();
    reg.register(Arc::new(CcRulesExtension)).unwrap();
    reg
}

#[test]
fn end_to_end_rust_build_and_mangle_query() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let dir = tmp.path();

    fs::write(
        dir.join("greeter.rs"),
        r#"
pub fn answer() -> i32 {
    42
}
"#,
    )?;
    fs::write(
        dir.join("main.rs"),
        r#"
fn main() {
    std::process::exit(greeter::answer());
}
"#,
    )?;

    let build_src = r#"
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
"#;

    let registry = default_registry();
    let runner = LocalSpawnRunner;
    let config = default_config();

    let (graph_store, results) =
        build_package(build_src, "", &registry, &config, &runner, dir)?;
    assert_eq!(results.len(), 2);
    assert!(results.iter().all(|r| r.exit_code == 0));

    // Execute the compiled Rust binary and verify exit code 42.
    let status = Command::new(dir.join("app")).status()?;
    assert_eq!(status.code(), Some(42));

    // Query the Mangle build-graph store for dependencies and actions.
    let dep_rows = graph_store.query(
        r#"dep_of_app(D) :- depends_on("//:app", D)."#,
        "dep_of_app",
    )?;
    assert_eq!(dep_rows, vec![vec![MangleValue::String("//:greeter".into())]]);

    let action_rows = graph_store.query(
        r#"rust_actions(Label, Mnemonic) :- action(_, Label, Mnemonic, _)."#,
        "rust_actions",
    )?;
    let mut pairs: Vec<(String, String)> = action_rows
        .into_iter()
        .map(|row| match (&row[0], &row[1]) {
            (MangleValue::String(a), MangleValue::String(b)) => (a.clone(), b.clone()),
            other => panic!("unexpected row: {other:?}"),
        })
        .collect();
    pairs.sort();
    assert_eq!(
        pairs,
        vec![
            ("//:app".into(), "RustcCompileBin".into()),
            ("//:greeter".into(), "RustcCompileLib".into()),
        ]
    );

    // Rebuild should hit the action cache.
    let (_store2, results2) =
        build_package(build_src, "", &registry, &config, &runner, dir)?;
    assert!(results2.iter().all(|r| r.stderr == "[cached]"));

    Ok(())
}

#[test]
fn end_to_end_cc_build_from_declarative_build_file() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let dir = tmp.path();

    fs::write(dir.join("util.h"), "int get_code(void);\n")?;
    fs::write(
        dir.join("util.c"),
        "#include \"util.h\"\nint get_code(void) { return 7; }\n",
    )?;
    fs::write(
        dir.join("main.c"),
        "#include \"util.h\"\nint main(void) { return get_code(); }\n",
    )?;

    let build_src = r#"
cc_library(
    name = "util",
    srcs = ["util.c"],
    hdrs = ["util.h"],
)

cc_binary(
    name = "hello",
    srcs = ["main.c"],
    deps = [":util"],
)
"#;

    let registry = default_registry();
    let runner = LocalSpawnRunner;
    let config = default_config();

    let (graph_store, results) =
        build_package(build_src, "", &registry, &config, &runner, dir)?;
    assert_eq!(results.len(), 3); // compile util.c, compile main.c, link hello

    let status = Command::new(dir.join("hello")).status()?;
    assert_eq!(status.code(), Some(7));

    // Verify provider facts were recorded.
    let prov_rows = graph_store.query(
        r#"cc_prov(Label, Field) :- provider(Label, "CcInfo", Field, _)."#,
        "cc_prov",
    )?;
    assert!(!prov_rows.is_empty());

    Ok(())
}

fn copy_dir_recursive(src: &std::path::Path, dst: &std::path::Path) -> Result<()> {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let ty = entry.file_type()?;
        let dst_path = dst.join(entry.file_name());
        if ty.is_dir() {
            copy_dir_recursive(&entry.path(), &dst_path)?;
        } else {
            fs::copy(entry.path(), &dst_path)?;
        }
    }
    Ok(())
}

#[test]
fn examples_rust_c_and_cpp_build_and_run() -> Result<()> {
    let repo_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let examples_dir = repo_root.join("examples");
    let registry = default_registry();
    let runner = LocalSpawnRunner;
    let config = default_config();

    for (subdir, bin_name, expected_stdout) in [
        ("rust", "hello_rust", "Hello from Rust! 20 + 22 = 42"),
        ("c", "hello_c", "Hello from C! 20 + 22 = 42"),
        ("cpp", "hello_cpp", "Hello from C++! 20 + 22 = 42"),
    ] {
        let tmp = tempfile::tempdir()?;
        copy_dir_recursive(&examples_dir.join(subdir), tmp.path())?;
        let build_src = fs::read_to_string(tmp.path().join("BUILD"))?;
        let (_store, results) =
            build_package(&build_src, "", &registry, &config, &runner, tmp.path())?;
        assert!(results.iter().all(|r| r.exit_code == 0));

        let output = Command::new(tmp.path().join(bin_name)).output()?;
        assert!(output.status.success(), "{subdir} binary failed");
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert!(
            stdout.contains(expected_stdout),
            "{subdir}: expected '{expected_stdout}', got '{stdout}'"
        );
    }

    Ok(())
}

#[test]
fn schema_validation_rejects_bad_attrs() {
    let registry = default_registry();

    // Unknown attribute
    let mut store = BuildGraphStore::new();
    let err = load_build_file(
        r#"rust_binary(name = "bad", srcs = ["a.rs"], bogus = "x")"#,
        "",
        &registry,
        &mut store,
    )
    .unwrap_err();
    assert!(
        format!("{err:#}").contains("no attribute 'bogus'"),
        "unexpected error: {err:#}"
    );

    // Missing required attribute (`srcs`)
    let mut store = BuildGraphStore::new();
    let err = load_build_file(r#"rust_binary(name = "bad")"#, "", &registry, &mut store)
        .unwrap_err();
    assert!(
        format!("{err:#}").contains("missing required attribute 'srcs'"),
        "unexpected error: {err:#}"
    );

    // Wrong attribute type (`edition` expects str, got int)
    let mut store = BuildGraphStore::new();
    let err = load_build_file(
        r#"rust_binary(name = "bad", srcs = ["a.rs"], edition = 2021)"#,
        "",
        &registry,
        &mut store,
    )
    .unwrap_err();
    assert!(
        format!("{err:#}").contains("StrType"),
        "unexpected error: {err:#}"
    );
}

#[test]
fn wasm_component_extension_describes_and_analyzes() -> Result<()> {
    // Construct a minimal valid WASM Component in WAT that implements
    // `world rule-extension` (`describe-rules` + `analyze`) with ZERO imports
    // (proving zero ambient capability).
    //
    // `describe-rules()` returns an empty list (ptr=0, len=0).
    // `analyze(ctx)` returns `Ok(AnalysisResult { actions: [], providers: [] })`
    // (discriminant=0, actions=(0,0), providers=(0,0)).
    let component_wat = r#"
(component
  (type $attr-type (variant
    (case "str-type")
    (case "label-type")
    (case "bool-type")
    (case "int-type")
    (case "str-list")
    (case "label-list")
  ))
  (export $e-attr-type "attr-type" (type $attr-type))
  (type $attr-value (variant
    (case "str-val" string)
    (case "label-val" string)
    (case "bool-val" bool)
    (case "int-val" s64)
    (case "str-list" (list string))
    (case "label-list" (list string))
  ))
  (export $e-attr-value "attr-value" (type $attr-value))
  (type $attr-schema (record
    (field "name" string)
    (field "ty" $e-attr-type)
    (field "required" bool)
    (field "default-val" (option $e-attr-value))
  ))
  (export $e-attr-schema "attr-schema" (type $attr-schema))
  (type $rule-schema (record
    (field "name" string)
    (field "attrs" (list $e-attr-schema))
  ))
  (export $e-rule-schema "rule-schema" (type $rule-schema))
  (type $provider (record
    (field "key" string)
    (field "fields" (list (tuple string $e-attr-value)))
  ))
  (export $e-provider "provider" (type $provider))
  (type $dep-providers (record
    (field "label" string)
    (field "providers" (list $e-provider))
  ))
  (export $e-dep-providers "dep-providers" (type $dep-providers))
  (type $build-config (record
    (field "target-cpu" string)
    (field "mode" string)
    (field "out-dir" string)
  ))
  (export $e-build-config "build-config" (type $build-config))
  (type $action-spec (record
    (field "id" string)
    (field "mnemonic" string)
    (field "inputs" (list string))
    (field "outputs" (list string))
    (field "argv" (list string))
    (field "env" (list (tuple string string)))
  ))
  (export $e-action-spec "action-spec" (type $action-spec))
  (type $analysis-context (record
    (field "label" string)
    (field "package-dir" string)
    (field "rule-name" string)
    (field "attrs" (list (tuple string $e-attr-value)))
    (field "deps" (list $e-dep-providers))
    (field "config" $e-build-config)
  ))
  (export $e-analysis-context "analysis-context" (type $analysis-context))
  (type $analysis-result (record
    (field "actions" (list $e-action-spec))
    (field "providers" (list $e-provider))
  ))
  (export $e-analysis-result "analysis-result" (type $analysis-result))

  (core module $m
    (memory (export "memory") 1)
    (global $bump (mut i32) (i32.const 1024))

    (func (export "cabi_realloc")
      (param $old i32) (param $old_size i32) (param $align i32) (param $new_size i32)
      (result i32)
      (local $ptr i32)
      (local $mask i32)
      (local.set $mask (i32.sub (local.get $align) (i32.const 1)))
      (local.set $ptr
        (i32.and
          (i32.add (global.get $bump) (local.get $mask))
          (i32.xor (local.get $mask) (i32.const -1))
        )
      )
      (global.set $bump (i32.add (local.get $ptr) (local.get $new_size)))
      (local.get $ptr)
    )

    ;; describe-rules() -> retptr pointing to (ptr=0, len=0)
    (func (export "describe-rules") (result i32)
      (i32.store (i32.const 0) (i32.const 0))
      (i32.store (i32.const 4) (i32.const 0))
      (i32.const 0)
    )

    ;; analyze(label_ptr, label_len, pkg_ptr, pkg_len, rule_ptr, rule_len,
    ;;         attrs_ptr, attrs_len, deps_ptr, deps_len,
    ;;         cpu_ptr, cpu_len, mode_ptr, mode_len, out_dir_ptr, out_dir_len) -> retptr
    ;; layout: offset 0 = tag (0 = Ok), offset 4..12 = actions (0,0), offset 12..20 = providers (0,0)
    (func (export "analyze")
      (param i32 i32 i32 i32 i32 i32 i32 i32 i32 i32 i32 i32 i32 i32 i32 i32)
      (result i32)
      (i32.store (i32.const 64) (i32.const 0))
      (i32.store (i32.const 68) (i32.const 0))
      (i32.store (i32.const 72) (i32.const 0))
      (i32.store (i32.const 76) (i32.const 0))
      (i32.store (i32.const 80) (i32.const 0))
      (i32.const 64)
    )
  )

  (core instance $i (instantiate $m))

  (func $describe-rules (result (list $e-rule-schema))
    (canon lift (core func $i "describe-rules") (memory $i "memory") (realloc (func $i "cabi_realloc")))
  )
  (func $analyze (param "ctx" $e-analysis-context) (result (result $e-analysis-result (error string)))
    (canon lift (core func $i "analyze") (memory $i "memory") (realloc (func $i "cabi_realloc")))
  )

  (export "describe-rules" (func $describe-rules))
  (export "analyze" (func $analyze))
)
"#;

    let wasm_bytes = wat::parse_str(component_wat)?;
    let ext = WasmComponentExtension::from_bytes(&wasm_bytes)?;

    let rules = ext.describe_rules()?;
    assert!(rules.is_empty());

    let ctx = strangemeadowlark_runtime::extension::AnalysisContext {
        label: "//:noop".into(),
        package_dir: String::new(),
        rule_name: "noop".into(),
        attrs: vec![],
        deps: vec![],
        config: default_config(),
    };
    let res = ext.analyze(&ctx)?;
    assert!(res.actions.is_empty());
    assert!(res.providers.is_empty());

    Ok(())
}
