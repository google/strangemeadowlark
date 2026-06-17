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

//! WASM runtime and host ABI for executing StrangeMeadowlark BUILD modules.
//!
//! Owns:
//! - the SML `externref` value slab (`Vec<strangemeadowlark::Value>` — the
//!   existing dynamic `Value` enum becomes the `externref` backing; no new
//!   value type is introduced for SML),
//! - the SML import set (constants, collections/cells, arithmetic/comparison,
//!   calls/builtins, and the **build-graph / safe-action** imports such as
//!   `declare_action`, `create_artifact`, `register_provider`,
//!   `get_provider`, `resolve_label`, `mangle_query`),
//! - a wasmtime `Linker` wiring those imports (a second linker alongside the
//!   Mangle one from `mangle-vm`),
//! - the in-process Mangle query path (edge interpreter) for trusted queries.
//!
//! ## Safety property
//!
//! A compiled BUILD module has **zero ambient capability**: no `wasi_fs`, no
//! process spawning, no raw memory exports beyond `alloc`/`dealloc`. Its only
//! effects are *declarations* (facts). The driver is the sole executor of
//! actions: modules *request*, the host *decides*.
//!
//! # Status (M0a)
//!
//! Skeleton. `wasmtime` and the host ABI are wired in M0b-M4.

#![allow(dead_code)]
