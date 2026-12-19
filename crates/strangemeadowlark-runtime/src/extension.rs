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

//! Native and WASM Component rule extensions.
//!
//! All build rules (`rust_binary`, `rust_library`, `cc_binary`, `cc_library`,
//! user-defined rules) implement the same WIT contract defined in
//! `wit/rule-extension.wit`:
//!
//! - `describe-rules() -> list<rule-schema>` — self-describing rule names and
//!   typed attribute schemas used during BUILD file loading & validation.
//! - `analyze(ctx: analysis-context) -> result<analysis-result, string>` —
//!   pure, side-effect-free analysis returning structured [`ActionSpec`]s and
//!   typed [`Provider`]s.
//!
//! Both native Rust extensions (implementing [`RuleExtension`]) and sandboxed
//! WASM Component extensions ([`WasmComponentExtension`]) register into the
//! same [`ExtensionRegistry`].

use anyhow::{Context, Result, anyhow, bail};
use mangle_common::Value as MangleValue;
use std::collections::HashMap;
use std::path::Path;
use std::sync::Arc;
use strangemeadowlark::Value as SmValue;
use wasmtime::component::{Component, Linker};
use wasmtime::{Config, Engine, Store};

/// Generated host bindings from `wit/rule-extension.wit`.
pub mod wit {
    wasmtime::component::bindgen!({
        path: "../../wit/rule-extension.wit",
        world: "rule-extension",
    });
}

pub use wit::strangemeadowlark::rules::types::{
    ActionSpec, AnalysisContext, AnalysisResult, AttrSchema, AttrType, AttrValue, BuildConfig,
    DepProviders, Provider, RuleSchema,
};

// ── Trait & Registry ─────────────────────────────────────────────────────

/// A build-rule extension (either native Rust or a sandboxed WASM component).
pub trait RuleExtension: Send + Sync {
    /// Returns the schemas of all rules provided by this extension.
    fn describe_rules(&self) -> Result<Vec<RuleSchema>>;

    /// Analyzes a single target and returns its declared actions and providers.
    fn analyze(&self, ctx: &AnalysisContext) -> Result<AnalysisResult>;
}

/// Registry mapping rule names (e.g. `"rust_binary"`, `"cc_library"`) to their
/// schema and extension implementation.
pub struct ExtensionRegistry {
    schemas: HashMap<String, RuleSchema>,
    extensions: HashMap<String, Arc<dyn RuleExtension>>,
}

impl Default for ExtensionRegistry {
    fn default() -> Self {
        Self::new()
    }
}

impl ExtensionRegistry {
    pub fn new() -> Self {
        Self {
            schemas: HashMap::new(),
            extensions: HashMap::new(),
        }
    }

    /// Registers an extension and indexes all rules it describes.
    pub fn register(&mut self, ext: Arc<dyn RuleExtension>) -> Result<()> {
        let rules = ext.describe_rules()?;
        for schema in rules {
            if self.schemas.contains_key(&schema.name) {
                bail!("duplicate rule registration: '{}'", schema.name);
            }
            let name = schema.name.clone();
            self.schemas.insert(name.clone(), schema);
            self.extensions.insert(name, Arc::clone(&ext));
        }
        Ok(())
    }

    pub fn has_rule(&self, name: &str) -> bool {
        self.schemas.contains_key(name)
    }

    pub fn schema(&self, name: &str) -> Option<&RuleSchema> {
        self.schemas.get(name)
    }

    pub fn rule_names(&self) -> Vec<&str> {
        self.schemas.keys().map(|s| s.as_str()).collect()
    }

    /// Dispatches analysis for `ctx.rule_name` to the registered extension.
    pub fn analyze(&self, ctx: &AnalysisContext) -> Result<AnalysisResult> {
        let ext = self
            .extensions
            .get(&ctx.rule_name)
            .ok_or_else(|| anyhow!("unknown rule '{}'", ctx.rule_name))?;
        ext.analyze(ctx)
    }
}

// ── WASM Component Extension ─────────────────────────────────────────────

/// A rule extension backed by a compiled WASM Component (`.wasm`) implementing
/// `world rule-extension` from `wit/rule-extension.wit`.
///
/// The component world imports **no WASI interfaces** — it has zero ambient
/// capability (no filesystem, no network, no process spawning).
pub struct WasmComponentExtension {
    engine: Engine,
    component: Component,
}

impl WasmComponentExtension {
    /// Loads a WASM Component from raw bytes.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self> {
        let mut config = Config::new();
        config.wasm_component_model(true);
        let engine = Engine::new(&config)?;
        let component =
            Component::from_binary(&engine, bytes).context("compile WASM rule component")?;
        Ok(Self { engine, component })
    }

    /// Loads a WASM Component from a `.wasm` file on disk.
    pub fn from_file(path: &Path) -> Result<Self> {
        let bytes = std::fs::read(path)
            .with_context(|| format!("read WASM component {}", path.display()))?;
        Self::from_bytes(&bytes)
    }

    fn instantiate(&self) -> Result<(Store<()>, wit::RuleExtension)> {
        let linker = Linker::new(&self.engine);
        let mut store = Store::new(&self.engine, ());
        let bindings = wit::RuleExtension::instantiate(&mut store, &self.component, &linker)
            .context("instantiate WASM rule component")?;
        Ok((store, bindings))
    }
}

impl RuleExtension for WasmComponentExtension {
    fn describe_rules(&self) -> Result<Vec<RuleSchema>> {
        let (mut store, bindings) = self.instantiate()?;
        bindings
            .call_describe_rules(&mut store)
            .context("WASM call describe-rules")
    }

    fn analyze(&self, ctx: &AnalysisContext) -> Result<AnalysisResult> {
        let (mut store, bindings) = self.instantiate()?;
        let res = bindings
            .call_analyze(&mut store, ctx)
            .context("WASM call analyze")?;
        res.map_err(|msg| anyhow!("WASM rule '{}' analysis error: {msg}", ctx.rule_name))
    }
}

// ── Attribute validation & conversions ───────────────────────────────────

/// Validates raw StrangeMeadowlark keyword arguments from a BUILD rule call
/// against a [`RuleSchema`], filling in defaults and returning typed
/// `(name, AttrValue)` pairs.
pub fn validate_attrs(
    schema: &RuleSchema,
    raw_attrs: &[(String, SmValue)],
) -> Result<Vec<(String, AttrValue)>> {
    let raw_map: HashMap<&str, &SmValue> =
        raw_attrs.iter().map(|(k, v)| (k.as_str(), v)).collect();

    // Reject unknown attributes.
    for (k, _) in raw_attrs {
        if k == "name" {
            continue;
        }
        if !schema.attrs.iter().any(|a| &a.name == k) {
            bail!("rule '{}' has no attribute '{}'", schema.name, k);
        }
    }

    let mut typed = Vec::with_capacity(schema.attrs.len());
    for attr in &schema.attrs {
        if let Some(raw_val) = raw_map.get(attr.name.as_str()) {
            let v = coerce_sm_value(&schema.name, &attr.name, attr.ty, raw_val)?;
            typed.push((attr.name.clone(), v));
        } else if let Some(default) = &attr.default_val {
            typed.push((attr.name.clone(), default.clone()));
        } else if attr.required {
            bail!(
                "rule '{}' missing required attribute '{}'",
                schema.name,
                attr.name
            );
        }
    }
    Ok(typed)
}

fn coerce_sm_value(
    rule: &str,
    attr: &str,
    expected: AttrType,
    val: &SmValue,
) -> Result<AttrValue> {
    match (expected, val) {
        (AttrType::StrType, SmValue::String(s)) => Ok(AttrValue::StrVal(s.clone())),
        (AttrType::LabelType, SmValue::String(s)) => Ok(AttrValue::LabelVal(s.clone())),
        (AttrType::BoolType, SmValue::Bool(b)) => Ok(AttrValue::BoolVal(*b)),
        (AttrType::IntType, SmValue::Int(n)) => Ok(AttrValue::IntVal(*n)),
        (AttrType::StrList, SmValue::List(items)) => {
            let mut out = Vec::new();
            for item in items.iter() {
                match item {
                    SmValue::String(s) => out.push(s.clone()),
                    other => bail!(
                        "rule '{rule}' attr '{attr}': expected list[str], got element {other:?}"
                    ),
                }
            }
            Ok(AttrValue::StrList(out))
        }
        (AttrType::LabelList, SmValue::List(items)) => {
            let mut out = Vec::new();
            for item in items.iter() {
                match item {
                    SmValue::String(s) => out.push(s.clone()),
                    other => bail!(
                        "rule '{rule}' attr '{attr}': expected list[label], got element {other:?}"
                    ),
                }
            }
            Ok(AttrValue::LabelList(out))
        }
        _ => bail!(
            "rule '{rule}' attr '{attr}': expected {expected:?}, got {val:?}"
        ),
    }
}

/// Converts an [`AttrValue`] into a Mangle [`MangleValue`] for fact storage.
pub fn attr_value_to_mangle(val: &AttrValue) -> MangleValue {
    match val {
        AttrValue::StrVal(s) | AttrValue::LabelVal(s) => MangleValue::String(s.clone()),
        AttrValue::BoolVal(b) => MangleValue::String(if *b { "true" } else { "false" }.into()),
        AttrValue::IntVal(n) => MangleValue::Number(*n),
        AttrValue::StrList(xs) | AttrValue::LabelList(xs) => MangleValue::Compound(
            mangle_common::CompoundKind::List,
            xs.iter()
                .map(|s| MangleValue::String(s.clone()))
                .collect(),
        ),
    }
}

/// Helper for extensions to look up an attribute by name.
pub fn get_attr<'a>(ctx: &'a AnalysisContext, name: &str) -> Option<&'a AttrValue> {
    ctx.attrs
        .iter()
        .find(|(k, _)| k == name)
        .map(|(_, v)| v)
}

/// Helper for extensions to look up a provider field on a dependency.
pub fn get_provider_field<'a>(
    dep: &'a DepProviders,
    provider_key: &str,
    field: &str,
) -> Option<&'a AttrValue> {
    dep.providers
        .iter()
        .find(|p| p.key == provider_key)
        .and_then(|p| p.fields.iter().find(|(k, _)| k == field))
        .map(|(_, v)| v)
}
