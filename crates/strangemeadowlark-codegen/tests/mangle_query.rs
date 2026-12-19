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

//! M5: Mangle query integration.
//!
//! Populate a Mangle fact store with build-graph facts (from loading + analysis),
//! then run Datalog queries over them using the edge interpreter
//! (`mangle_driver::compile` + `execute`). Tests transitive dependency
//! queries, reverse dependencies, and action lookups.

use anyhow::Result;
use mangle_ast::Arena;
use mangle_common::{Store as MangleStore, Value as MangleValue};
use mangle_driver::{compile, execute};
use mangle_interpreter::MemStore;
use std::collections::HashMap;

/// Build a fact store simulating the output of M3 (loading) + M4 (analysis).
fn build_fact_store() -> MemStore {
    let mut store = MemStore::new();

    // --- Loading facts (M3) ---
    store.create_relation("target");
    store.create_relation("depends_on");

    // target(Label, RuleClass)
    insert_str_pair(&mut store, "target", "//lib:util", "cc_library");
    insert_str_pair(&mut store, "target", "//lib:core", "cc_library");
    insert_str_pair(&mut store, "target", "//app:main", "cc_binary");

    // depends_on(Label, Dep)
    insert_str_pair(&mut store, "depends_on", "//lib:core", "//lib:util");
    insert_str_pair(&mut store, "depends_on", "//app:main", "//lib:core");
    insert_str_pair(&mut store, "depends_on", "//app:main", "//lib:util");

    // --- Analysis facts (M4) ---
    store.create_relation("action");
    store.create_relation("action_input");
    store.create_relation("action_output");
    store.create_relation("provider");

    // action(ActionId, Label, Kind, Command)
    store
        .insert(
            "action",
            vec![
                MangleValue::String("act_util_0".into()),
                MangleValue::String("//lib:util".into()),
                MangleValue::String("compile".into()),
                MangleValue::String("gcc -c util.c -o util.o".into()),
            ],
        )
        .unwrap();
    store
        .insert(
            "action",
            vec![
                MangleValue::String("act_core_0".into()),
                MangleValue::String("//lib:core".into()),
                MangleValue::String("compile".into()),
                MangleValue::String("gcc -c core.c -o core.o".into()),
            ],
        )
        .unwrap();
    store
        .insert(
            "action",
            vec![
                MangleValue::String("act_main_0".into()),
                MangleValue::String("//app:main".into()),
                MangleValue::String("link".into()),
                MangleValue::String("gcc -o main main.o core.o util.o".into()),
            ],
        )
        .unwrap();

    // action_input(ActionId, Artifact)
    insert_str_pair(&mut store, "action_input", "act_util_0", "util.c");
    insert_str_pair(&mut store, "action_input", "act_core_0", "core.c");
    insert_str_pair(&mut store, "action_input", "act_main_0", "main.o");

    // action_output(ActionId, Artifact)
    insert_str_pair(&mut store, "action_output", "act_util_0", "util.o");
    insert_str_pair(&mut store, "action_output", "act_core_0", "core.o");
    insert_str_pair(&mut store, "action_output", "act_main_0", "main");

    // provider(Label, ProviderKey, Value)
    store
        .insert(
            "provider",
            vec![
                MangleValue::String("//lib:util".into()),
                MangleValue::String("CcInfo".into()),
                MangleValue::String("util.o".into()),
            ],
        )
        .unwrap();
    store
        .insert(
            "provider",
            vec![
                MangleValue::String("//lib:core".into()),
                MangleValue::String("CcInfo".into()),
                MangleValue::String("core.o".into()),
            ],
        )
        .unwrap();

    store.merge_deltas();
    store
}

fn insert_str_pair(store: &mut MemStore, rel: &str, a: &str, b: &str) {
    store
        .insert(
            rel,
            vec![MangleValue::String(a.into()), MangleValue::String(b.into())],
        )
        .unwrap();
}

fn run_query(store: MemStore, query: &str) -> Result<HashMap<String, Vec<Vec<MangleValue>>>> {
    let arena = Arena::new_with_global_interner();
    let (mut ir, stratified) = compile(query, &arena)?;
    let interpreter = execute(&mut ir, &stratified, Box::new(store))?;
    let st = interpreter.store();
    let mut results = HashMap::new();
    for name in st.relation_names() {
        let tuples: Vec<Vec<MangleValue>> = st.scan(&name)?.collect();
        if !tuples.is_empty() {
            results.insert(name, tuples);
        }
    }
    Ok(results)
}

fn assert_str_results(
    results: &HashMap<String, Vec<Vec<MangleValue>>>,
    rel: &str,
    expected: &[&[&str]],
) {
    let tuples = results
        .get(rel)
        .unwrap_or_else(|| panic!("relation '{rel}' not in results"));
    let mut actual: Vec<Vec<String>> = tuples
        .iter()
        .map(|t| {
            t.iter()
                .map(|v| match v {
                    MangleValue::String(s) => s.clone(),
                    MangleValue::Number(n) => n.to_string(),
                    _ => format!("{v:?}"),
                })
                .collect()
        })
        .collect();
    actual.sort();
    let mut exp: Vec<Vec<String>> = expected
        .iter()
        .map(|t| t.iter().map(|s| s.to_string()).collect())
        .collect();
    exp.sort();
    assert_eq!(actual, exp, "relation '{rel}' mismatch");
}

#[test]
fn query_direct_dependencies() -> Result<()> {
    let store = build_fact_store();
    // Which targets does //app:main depend on?
    let query = r#"
        direct_dep(Dep) :- depends_on("//app:main", Dep).
    "#;
    let results = run_query(store, query)?;
    assert_str_results(&results, "direct_dep", &[&["//lib:core"], &["//lib:util"]]);
    Ok(())
}

#[test]
fn query_transitive_deps() -> Result<()> {
    let store = build_fact_store();
    // Transitive closure of all dependencies.
    let query = r#"
        trans_dep(Label, Dep) :- depends_on(Label, Dep).
        trans_dep(Label, Dep) :- trans_dep(Label, Mid), depends_on(Mid, Dep).
    "#;
    let results = run_query(store, query)?;

    // //app:main transitively depends on core and util.
    let main_deps: Vec<String> = results["trans_dep"]
        .iter()
        .filter(|t| t[0] == MangleValue::String("//app:main".into()))
        .map(|t| match &t[1] {
            MangleValue::String(s) => s.clone(),
            _ => String::new(),
        })
        .collect();
    let mut main_deps_sorted = main_deps.clone();
    main_deps_sorted.sort();
    assert_eq!(main_deps_sorted, vec!["//lib:core", "//lib:util"]);

    // //lib:core depends on util.
    let core_deps: Vec<String> = results["trans_dep"]
        .iter()
        .filter(|t| t[0] == MangleValue::String("//lib:core".into()))
        .map(|t| match &t[1] {
            MangleValue::String(s) => s.clone(),
            _ => String::new(),
        })
        .collect();
    assert_eq!(core_deps, vec!["//lib:util"]);

    Ok(())
}

#[test]
fn query_reverse_deps() -> Result<()> {
    let store = build_fact_store();
    // What depends on //lib:util?
    let query = r#"
        rdep(Label) :- depends_on(Label, "//lib:util").
    "#;
    let results = run_query(store, query)?;
    assert_str_results(&results, "rdep", &[&["//app:main"], &["//lib:core"]]);
    Ok(())
}

#[test]
fn query_actions_for_target() -> Result<()> {
    let store = build_fact_store();
    // What actions belong to //app:main?
    let query = r#"
        target_action(ActionId, Kind, Cmd) :- action(ActionId, "//app:main", Kind, Cmd).
    "#;
    let results = run_query(store, query)?;
    assert_str_results(
        &results,
        "target_action",
        &[&["act_main_0", "link", "gcc -o main main.o core.o util.o"]],
    );
    Ok(())
}

#[test]
fn query_action_outputs() -> Result<()> {
    let store = build_fact_store();
    // What artifacts are produced by actions for //lib:util?
    let query = r#"
        util_output(Artifact) :- action(ActionId, "//lib:util", _, _), action_output(ActionId, Artifact).
    "#;
    let results = run_query(store, query)?;
    assert_str_results(&results, "util_output", &[&["util.o"]]);
    Ok(())
}

#[test]
fn query_all_cc_library_targets() -> Result<()> {
    let store = build_fact_store();
    let query = r#"
        cc_lib(Label) :- target(Label, "cc_library").
    "#;
    let results = run_query(store, query)?;
    assert_str_results(&results, "cc_lib", &[&["//lib:core"], &["//lib:util"]]);
    Ok(())
}

#[test]
fn query_providers_for_target() -> Result<()> {
    let store = build_fact_store();
    let query = r#"
        target_provider(Key, Val) :- provider("//lib:core", Key, Val).
    "#;
    let results = run_query(store, query)?;
    assert_str_results(&results, "target_provider", &[&["CcInfo", "core.o"]]);
    Ok(())
}
