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

//! WASM code generation backend for StrangeMeadowlark.
//!
//! Compiles the resolved [`strangemeadowlark`] MIR ([`Lowered`]) into a
//! `wasm32-unknown-unknown` module. All StrangeMeadowlark values are
//! represented as `externref` handles into a host-side value slab; the
//! generated module manipulates only handles and calls host imports for every
//! operation (mirroring the design of `mangle-codegen`).
//!
//! ## Calling convention
//!
//! Per-function specialization (see the evolution plan):
//! - **L1:** capture-free functions drop the `env` parameter.
//! - **L2:** fixed-arity, non-variadic functions take individual `externref`
//!   parameters (no args tuple, no host unpacking). Variadic / keyword-only
//!   functions keep the uniform `(env, args_tuple) -> result` signature.
//! - **L3** (opt-in, later): concrete scalar `StaticType` (`Int`/`Bool`/`Float`)
//!   use native WASM types (`i64`/`i32`/`f64`); deferred due to boxing/trap cost.
//!
//! Direct calls use the specialized signature; indirect calls go through
//! uniform trampolines in the function table (only escaping functions get
//! trampolines).
//!
//! # Status (M0a)
//!
//! Skeleton. The lowering is implemented in later milestones:
//! - **M0b:** trivial MIR -> WASM spike; L1+L2 specialization; direct calls.
//! - **M1:** control flow, calls, trampolines, callee-origin + escape analyses.
//! - **M2:** collections, cells, index/field/slice, builtins.
//!
//! See the "Strangemeadowlark Evolution Plan" note for the full design.

#![allow(dead_code)]

pub use strangemeadowlark::Lowered;
