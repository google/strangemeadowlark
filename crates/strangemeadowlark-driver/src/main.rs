// Copyright 2026 Google LLC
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

//! StrangeMeadowlark build-system driver (CLI).
//!
//! Orchestrates: parse -> resolve -> type_pass -> MIR -> WASM (via
//! [`strangemeadowlark_codegen`]), execute BUILD modules in an embedded
//! wasmtime runtime with the safe action interface (via
//! [`strangemeadowlark_runtime`]), and query the configured build graph via
//! Mangle (via [`strangemeadowlark_mangle`]).
//!
//! # Status (M0a)
//!
//! Skeleton. Subcommands (`build`, `query`, `clean`, `info`) and the
//! loading/analysis/execution orchestration arrive in later milestones.

fn main() -> anyhow::Result<()> {
    println!("strangemeadowlark-driver (skeleton, M0a)");
    println!(
        "  workspace: strangemeadowlark + strangemeadowlark-codegen + strangemeadowlark-mangle + strangemeadowlark-runtime"
    );
    Ok(())
}
