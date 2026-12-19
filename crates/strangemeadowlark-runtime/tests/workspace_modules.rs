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

//! Integration tests for:
//! - Multi-package builds (`//libs/math:math` + `//app:demo`)
//! - `MODULE.smlk` + local registry + Minimal Version Selection (MVS)
//! - `local_path_override`
//! - Strict repo visibility (undeclared `@repo` rejected)
//! - `cc_import` (prebuilt static `.a` library) and `rust_import` (prebuilt `.rlib`)
//! - Out-of-tree `smlk-out/` outputs

use anyhow::Result;
use mangle_common::Value as MangleValue;
use std::fs;
use std::path::Path;
use std::process::Command;
use std::sync::Arc;
use strangemeadowlark_runtime::LocalSpawnRunner;
use strangemeadowlark_runtime::builtin_rules::{CcRulesExtension, RustRulesExtension};
use strangemeadowlark_runtime::extension::{BuildConfig, ExtensionRegistry};
use strangemeadowlark_runtime::module::resolve_module_graph;
use strangemeadowlark_runtime::pipeline::build_workspace;

fn default_registry() -> ExtensionRegistry {
    let mut reg = ExtensionRegistry::new();
    reg.register(Arc::new(RustRulesExtension)).unwrap();
    reg.register(Arc::new(CcRulesExtension)).unwrap();
    reg
}

fn out_of_tree_config() -> BuildConfig {
    BuildConfig {
        target_cpu: std::env::consts::ARCH.to_string(),
        mode: "fastbuild".into(),
        out_dir: "smlk-out/fastbuild".into(),
    }
}

fn copy_dir_recursive(src: &Path, dst: &Path) -> Result<()> {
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
fn multi_package_workspace_with_local_registry_builds_out_of_tree() -> Result<()> {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let tmp = tempfile::tempdir()?;
    copy_dir_recursive(&repo_root.join("examples/workspace"), tmp.path())?;

    let registry = default_registry();
    let runner = LocalSpawnRunner;
    let config = out_of_tree_config();

    let (store, results) = build_workspace(
        tmp.path(),
        &["//app:demo".into()],
        Some(&tmp.path().join("registry")),
        &registry,
        &config,
        &runner,
    )?;
    assert_eq!(results.len(), 3);
    assert!(results.iter().all(|r| r.exit_code == 0));

    // Binary is written out-of-tree under smlk-out/fastbuild/app/demo.
    let bin = tmp.path().join("smlk-out/fastbuild/app/demo");
    assert!(bin.exists(), "expected binary at {}", bin.display());
    // Source directories stay clean.
    assert!(!tmp.path().join("app/demo").exists());
    assert!(!tmp.path().join("libs/math/libmath.rlib").exists());

    let output = Command::new(&bin).output()?;
    assert!(output.status.success());
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("answer = 42"),
        "unexpected stdout: {stdout}"
    );

    // Mangle store has module and cross-module dependency facts.
    let mod_rows = store.query(
        r#"m(Name, Ver) :- module(Name, Ver, _)."#,
        "m",
    )?;
    let mut mods: Vec<(String, String)> = mod_rows
        .into_iter()
        .map(|r| match (&r[0], &r[1]) {
            (MangleValue::String(a), MangleValue::String(b)) => (a.clone(), b.clone()),
            other => panic!("unexpected row: {other:?}"),
        })
        .collect();
    mods.sort();
    assert_eq!(
        mods,
        vec![
            ("greeter_ext".into(), "1.0.0".into()),
            ("multi_pkg_demo".into(), "0.1.0".into()),
        ]
    );

    let dep_rows = store.query(
        r#"d(Dep) :- depends_on("//app:demo", Dep)."#,
        "d",
    )?;
    let mut deps: Vec<String> = dep_rows
        .into_iter()
        .map(|r| match &r[0] {
            MangleValue::String(s) => s.clone(),
            other => panic!("unexpected: {other:?}"),
        })
        .collect();
    deps.sort();
    assert_eq!(
        deps,
        vec![
            "//libs/math:math".to_string(),
            "@greeter_ext//:greeter_ext".to_string(),
        ]
    );

    Ok(())
}

#[test]
fn mvs_picks_highest_version_and_local_override_wins() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let reg = tmp.path().join("registry");

    // Root depends on A@1.0.0 and B@1.0.0; A@1.0.0 depends on B@1.2.0.
    // MVS must select B@1.2.0.
    fs::write(
        tmp.path().join("MODULE.smlk"),
        r#"
module(name = "root", version = "0.1.0")
smlk_dep(name = "a", version = "1.0.0")
smlk_dep(name = "b", version = "1.0.0")
"#,
    )?;

    let a_dir = reg.join("modules/a/1.0.0");
    fs::create_dir_all(&a_dir)?;
    fs::write(
        a_dir.join("MODULE.smlk"),
        r#"
module(name = "a", version = "1.0.0")
smlk_dep(name = "b", version = "1.2.0")
"#,
    )?;

    for ver in ["1.0.0", "1.2.0"] {
        let b_dir = reg.join(format!("modules/b/{ver}"));
        fs::create_dir_all(&b_dir)?;
        fs::write(
            b_dir.join("MODULE.smlk"),
            format!("module(name = \"b\", version = \"{ver}\")\n"),
        )?;
    }

    let mg = resolve_module_graph(tmp.path(), Some(&reg))?;
    assert_eq!(mg.modules["b"].version, "1.2.0");

    // Undeclared repo reference must fail strict visibility.
    assert!(mg.resolve_repo("root", "undeclared").is_err());

    // Now test local_path_override on root.
    let local_b = tmp.path().join("local_b");
    fs::create_dir_all(&local_b)?;
    fs::write(
        local_b.join("MODULE.smlk"),
        "module(name = \"b\", version = \"9.9.9\")\n",
    )?;
    fs::write(
        tmp.path().join("MODULE.smlk"),
        r#"
module(name = "root", version = "0.1.0")
smlk_dep(name = "b", version = "1.0.0")
local_path_override(module_name = "b", path = "local_b")
"#,
    )?;
    let mg2 = resolve_module_graph(tmp.path(), Some(&reg))?;
    assert_eq!(mg2.modules["b"].root_dir, local_b);
    assert_eq!(mg2.modules["b"].version, "9.9.9");

    Ok(())
}

#[test]
fn cc_import_and_rust_import_consume_prebuilt_libraries() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let dir = tmp.path();

    // 1. Prebuild a real C static library `third_party/libcalc.a` + header.
    let tp = dir.join("third_party");
    fs::create_dir_all(tp.join("include"))?;
    fs::write(tp.join("include/calc.h"), "int triple(int x);\n")?;
    fs::write(tp.join("calc.c"), "int triple(int x) { return x * 3; }\n")?;
    assert!(
        Command::new("cc")
            .args(["-c", "calc.c", "-o", "calc.o"])
            .current_dir(&tp)
            .status()?
            .success()
    );
    assert!(
        Command::new("ar")
            .args(["rcs", "libcalc.a", "calc.o"])
            .current_dir(&tp)
            .status()?
            .success()
    );
    fs::remove_file(tp.join("calc.o"))?;

    // 2. Prebuild a real Rust `.rlib` `third_party/libpre.rlib`.
    fs::write(tp.join("pre.rs"), "pub fn val() -> i32 { 19 }\n")?;
    assert!(
        Command::new("rustc")
            .args([
                "--crate-type",
                "rlib",
                "--crate-name",
                "pre",
                "--edition",
                "2021",
                "pre.rs",
                "-o",
                "libpre.rlib",
            ])
            .current_dir(&tp)
            .status()?
            .success()
    );

    // 3. Declare cc_import + rust_import in third_party/BUILD.
    fs::write(
        tp.join("BUILD"),
        r#"
cc_import(
    name = "calc",
    static_library = "libcalc.a",
    hdrs = ["include/calc.h"],
    includes = ["include"],
)

rust_import(
    name = "pre",
    crate_name = "pre",
    rlib = "libpre.rlib",
)
"#,
    )?;

    // 4. Consume both from //app:c_app and //app:rs_app.
    let app = dir.join("app");
    fs::create_dir_all(&app)?;
    fs::write(
        app.join("main.c"),
        "#include \"calc.h\"\nint main(void) { return triple(14); }\n",
    )?;
    fs::write(
        app.join("main.rs"),
        "fn main() { std::process::exit(pre::val()); }\n",
    )?;
    fs::write(
        app.join("BUILD"),
        r#"
cc_binary(
    name = "c_app",
    srcs = ["main.c"],
    deps = ["//third_party:calc"],
)

rust_binary(
    name = "rs_app",
    srcs = ["main.rs"],
    deps = ["//third_party:pre"],
    edition = "2021",
)
"#,
    )?;

    let registry = default_registry();
    let runner = LocalSpawnRunner;
    let config = out_of_tree_config();

    let (_store, _results) = build_workspace(
        dir,
        &["//app:c_app".into(), "//app:rs_app".into()],
        None,
        &registry,
        &config,
        &runner,
    )?;

    let c_status = Command::new(dir.join("smlk-out/fastbuild/app/c_app")).status()?;
    assert_eq!(c_status.code(), Some(42));

    let rs_status = Command::new(dir.join("smlk-out/fastbuild/app/rs_app")).status()?;
    assert_eq!(rs_status.code(), Some(19));

    Ok(())
}
