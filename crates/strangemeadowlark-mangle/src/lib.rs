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

//! Mangle (Datalog) build-graph schema and fact bridge for StrangeMeadowlark.
//!
//! The configured build graph **is** a Mangle fact database (single
//! representation, not a derived view). This crate owns:
//!
//! - the canonical predicate names (`target/2`, `target_attr/3`,
//!   `depends_on/2`, `action/4`, `action_input/2`, `action_output/2`,
//!   `provider/4`),
//! - typed fact-emission helpers for loading and analysis,
//! - in-process Datalog query execution over the fact store.

use anyhow::{Result, anyhow};
use mangle_ast::Arena;
use mangle_common::{Store as MangleStore, Value as MangleValue};
use mangle_driver::{compile, execute};
use mangle_interpreter::MemStore;

/// Predicate names for the build-graph Mangle schema.
pub mod predicates {
    pub const MODULE: &str = "module";
    pub const MODULE_DEP: &str = "module_dep";
    pub const TARGET: &str = "target";
    pub const TARGET_ATTR: &str = "target_attr";
    pub const DEPENDS_ON: &str = "depends_on";
    pub const ACTION: &str = "action";
    pub const ACTION_INPUT: &str = "action_input";
    pub const ACTION_OUTPUT: &str = "action_output";
    pub const PROVIDER: &str = "provider";
}

/// Build-graph fact store backed by a Mangle [`MemStore`].
pub struct BuildGraphStore {
    store: MemStore,
}

impl Default for BuildGraphStore {
    fn default() -> Self {
        Self::new()
    }
}

impl BuildGraphStore {
    /// Creates an empty build-graph store with all schema relations initialized.
    pub fn new() -> Self {
        let mut store = MemStore::new();
        for rel in [
            predicates::MODULE,
            predicates::MODULE_DEP,
            predicates::TARGET,
            predicates::TARGET_ATTR,
            predicates::DEPENDS_ON,
            predicates::ACTION,
            predicates::ACTION_INPUT,
            predicates::ACTION_OUTPUT,
            predicates::PROVIDER,
        ] {
            store.create_relation(rel);
        }
        Self { store }
    }

    /// Borrows the underlying Mangle [`MemStore`].
    pub fn store(&self) -> &MemStore {
        &self.store
    }

    /// Mutably borrows the underlying Mangle [`MemStore`].
    pub fn store_mut(&mut self) -> &mut MemStore {
        &mut self.store
    }

    /// Commits pending deltas so newly inserted facts are visible to queries.
    pub fn commit(&mut self) {
        self.store.merge_deltas();
    }

    /// Emits `module(Name, Version, RootPath)`.
    pub fn add_module(&mut self, name: &str, version: &str, root_path: &str) -> Result<()> {
        self.store
            .insert(
                predicates::MODULE,
                vec![
                    MangleValue::String(name.to_string()),
                    MangleValue::String(version.to_string()),
                    MangleValue::String(root_path.to_string()),
                ],
            )
            .map_err(|e| anyhow!("insert module: {e:?}"))?;
        Ok(())
    }

    /// Emits `module_dep(Name, DepName, Version)`.
    pub fn add_module_dep(&mut self, name: &str, dep_name: &str, version: &str) -> Result<()> {
        self.store
            .insert(
                predicates::MODULE_DEP,
                vec![
                    MangleValue::String(name.to_string()),
                    MangleValue::String(dep_name.to_string()),
                    MangleValue::String(version.to_string()),
                ],
            )
            .map_err(|e| anyhow!("insert module_dep: {e:?}"))?;
        Ok(())
    }

    /// Emits `target(Label, RuleClass)`.
    pub fn add_target(&mut self, label: &str, rule_class: &str) -> Result<()> {
        self.store
            .insert(
                predicates::TARGET,
                vec![
                    MangleValue::String(label.to_string()),
                    MangleValue::String(rule_class.to_string()),
                ],
            )
            .map_err(|e| anyhow!("insert target: {e:?}"))?;
        Ok(())
    }

    /// Emits `target_attr(Label, AttrName, Value)`.
    pub fn add_target_attr(
        &mut self,
        label: &str,
        attr_name: &str,
        value: MangleValue,
    ) -> Result<()> {
        self.store
            .insert(
                predicates::TARGET_ATTR,
                vec![
                    MangleValue::String(label.to_string()),
                    MangleValue::String(attr_name.to_string()),
                    value,
                ],
            )
            .map_err(|e| anyhow!("insert target_attr: {e:?}"))?;
        Ok(())
    }

    /// Emits `depends_on(Label, DepLabel)`.
    pub fn add_depends_on(&mut self, label: &str, dep_label: &str) -> Result<()> {
        self.store
            .insert(
                predicates::DEPENDS_ON,
                vec![
                    MangleValue::String(label.to_string()),
                    MangleValue::String(dep_label.to_string()),
                ],
            )
            .map_err(|e| anyhow!("insert depends_on: {e:?}"))?;
        Ok(())
    }

    /// Emits `action(ActionId, Label, Mnemonic, Command)` along with
    /// `action_input(ActionId, Path)` and `action_output(ActionId, Path)`.
    pub fn add_action(
        &mut self,
        action_id: &str,
        label: &str,
        mnemonic: &str,
        argv: &[String],
        inputs: &[String],
        outputs: &[String],
    ) -> Result<()> {
        self.store
            .insert(
                predicates::ACTION,
                vec![
                    MangleValue::String(action_id.to_string()),
                    MangleValue::String(label.to_string()),
                    MangleValue::String(mnemonic.to_string()),
                    MangleValue::String(argv.join(" ")),
                ],
            )
            .map_err(|e| anyhow!("insert action: {e:?}"))?;
        for inp in inputs {
            self.store
                .insert(
                    predicates::ACTION_INPUT,
                    vec![
                        MangleValue::String(action_id.to_string()),
                        MangleValue::String(inp.clone()),
                    ],
                )
                .map_err(|e| anyhow!("insert action_input: {e:?}"))?;
        }
        for out in outputs {
            self.store
                .insert(
                    predicates::ACTION_OUTPUT,
                    vec![
                        MangleValue::String(action_id.to_string()),
                        MangleValue::String(out.clone()),
                    ],
                )
                .map_err(|e| anyhow!("insert action_output: {e:?}"))?;
        }
        Ok(())
    }

    /// Emits `provider(Label, ProviderKey, FieldName, Value)`.
    pub fn add_provider_field(
        &mut self,
        label: &str,
        provider_key: &str,
        field_name: &str,
        value: MangleValue,
    ) -> Result<()> {
        self.store
            .insert(
                predicates::PROVIDER,
                vec![
                    MangleValue::String(label.to_string()),
                    MangleValue::String(provider_key.to_string()),
                    MangleValue::String(field_name.to_string()),
                    value,
                ],
            )
            .map_err(|e| anyhow!("insert provider: {e:?}"))?;
        Ok(())
    }

    /// Runs a Datalog program against a snapshot of the current fact store and
    /// returns all tuples derived for `query_pred`.
    pub fn query(&self, program_src: &str, query_pred: &str) -> Result<Vec<Vec<MangleValue>>> {
        // Snapshot the current facts into a fresh MemStore so queries don't
        // mutate the primary build-graph store.
        let mut snapshot = MemStore::new();
        for name in self.store.relation_names() {
            snapshot.create_relation(&name);
            if let Ok(iter) = self.store.scan(&name) {
                for tuple in iter {
                    snapshot
                        .insert(&name, tuple)
                        .map_err(|e| anyhow!("snapshot insert {name}: {e:?}"))?;
                }
            }
        }
        snapshot.merge_deltas();

        let arena = Arena::new_with_global_interner();
        let (mut ir, stratified) =
            compile(program_src, &arena).map_err(|e| anyhow!("mangle compile: {e:?}"))?;
        let interpreter = execute(&mut ir, &stratified, Box::new(snapshot))
            .map_err(|e| anyhow!("mangle execute: {e:?}"))?;

        let rows = interpreter
            .store()
            .scan(query_pred)
            .map(|iter| iter.collect())
            .unwrap_or_default();
        Ok(rows)
    }
}
