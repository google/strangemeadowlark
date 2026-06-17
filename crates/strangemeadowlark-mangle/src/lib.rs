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

//! Mangle (Datalog) build-graph schema and fact bridge for StrangeMeadowlark.
//!
//! The configured build graph **is** a Mangle fact database (single
//! representation, not a derived view). This crate owns:
//!
//! - the build-graph predicate schema, authored as a Mangle program with `Decl`
//!   type bounds. `mangle-analysis::BoundsChecker` enforces arity and
//!   per-position type bounds at compile time — the concrete mechanism that
//!   delivers the architecture note's "no `Any` in facts" property.
//! - the mapping from StrangeMeadowlark `StaticType`-annotated records to
//!   Mangle `Decl` schemas.
//! - helpers that emit facts (targets, attributes, actions, providers,
//!   artifacts) into a Mangle `Store` / `Host` during loading and analysis.
//!
//! Query execution itself lives in `strangemeadowlark-runtime` / the driver:
//! `mangle_driver::compile` + `compile_to_wasm` (WASM, sandboxed) or the edge
//! interpreter (in-process, trusted).
//!
//! # Status (M0a)
//!
//! Skeleton. The schema and bridge are implemented in later milestones
//! (M3-M5). This stub exists to validate the (now registry) dependencies on
//! the published `mangle-*` crates.

#![allow(dead_code)]
