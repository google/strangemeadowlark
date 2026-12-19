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

//! WASM runtime, host ABI, and action execution for StrangeMeadowlark.
//!
//! This crate owns:
//! - the SML `externref` value slab and host ABI (wiring the 24 host imports
//!   through a wasmtime `Linker`),
//! - the safe action interface (actions are *declared* by WASM modules, never
//!   executed directly — the driver decides what runs),
//! - the `SpawnRunner` trait and implementations (`LocalSpawnRunner`,
//!   `SandboxSpawnRunner`) that execute declared actions,
//! - the action graph (topological sort + execution + local cache),
//! - the in-process Mangle query path (edge interpreter).
//!
//! ## Safety property
//!
//! A compiled BUILD module has **zero ambient capability**: no `wasi_fs`, no
//! process spawning, no raw memory exports beyond `alloc`/`dealloc`. Its only
//! effects are *declarations* (facts). The `SpawnRunner` is the sole executor
//! of actions: modules *request*, the host *decides*.

#![allow(dead_code)]

pub mod builtin_rules;
pub mod extension;
pub mod module;
pub mod pipeline;

use anyhow::{Context, Result, bail, ensure};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::Command;

// ── Action representation ────────────────────────────────────────────────

/// A declared action: a command to run with inputs and outputs.
#[derive(Debug, Clone)]
pub struct Action {
    pub id: String,
    pub target: String,
    pub inputs: Vec<String>,
    pub outputs: Vec<String>,
    pub command: Vec<String>,
    pub working_dir: PathBuf,
}

/// Result of executing an action.
#[derive(Debug, Clone)]
pub struct SpawnResult {
    pub action_id: String,
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
}

// ── SpawnRunner trait ────────────────────────────────────────────────────

/// Strategy for executing declared actions.
///
/// Implementations:
/// - [`LocalSpawnRunner`]: runs commands directly via `std::process::Command`.
/// - [`SandboxSpawnRunner`]: runs commands in a platform-specific sandbox
///   (namespace on Linux, seatbelt on macOS). TODO.
pub trait SpawnRunner {
    fn run(&self, action: &Action) -> Result<SpawnResult>;
}

/// Runs actions directly via `std::process::Command` — no sandboxing.
pub struct LocalSpawnRunner;

impl SpawnRunner for LocalSpawnRunner {
    fn run(&self, action: &Action) -> Result<SpawnResult> {
        ensure!(
            !action.command.is_empty(),
            "empty command for action {}",
            action.id
        );
        // Ensure parent directories exist for out-of-tree outputs.
        for out in &action.outputs {
            let out_path = if Path::new(out).is_absolute() {
                PathBuf::from(out)
            } else {
                action.working_dir.join(out)
            };
            if let Some(parent) = out_path.parent()
                && !parent.as_os_str().is_empty()
            {
                std::fs::create_dir_all(parent).with_context(|| {
                    format!("create output directory {}", parent.display())
                })?;
            }
        }
        let mut cmd = Command::new(&action.command[0]);
        cmd.args(&action.command[1..]);
        cmd.current_dir(&action.working_dir);
        let output = cmd
            .output()
            .with_context(|| format!("failed to spawn: {:?}", action.command))?;
        Ok(SpawnResult {
            action_id: action.id.clone(),
            exit_code: output.status.code().unwrap_or(-1),
            stdout: String::from_utf8_lossy(&output.stdout).to_string(),
            stderr: String::from_utf8_lossy(&output.stderr).to_string(),
        })
    }
}

/// Runs actions in a platform-specific sandbox. TODO: implement actual
/// sandboxing (Linux namespaces, macOS seatbelt). For now, delegates to
/// `LocalSpawnRunner`.
pub struct SandboxSpawnRunner {
    inner: LocalSpawnRunner,
}

impl Default for SandboxSpawnRunner {
    fn default() -> Self {
        Self::new()
    }
}

impl SandboxSpawnRunner {
    pub fn new() -> Self {
        SandboxSpawnRunner {
            inner: LocalSpawnRunner,
        }
    }
}

impl SpawnRunner for SandboxSpawnRunner {
    fn run(&self, action: &Action) -> Result<SpawnResult> {
        // TODO: wrap in sandbox (namespace/seatbelt). For now, local.
        self.inner.run(action)
    }
}

// ── Action graph ─────────────────────────────────────────────────────────

/// A directed acyclic graph of actions, where edges represent dependencies
/// (an action depends on another if it consumes the other's output).
pub struct ActionGraph {
    actions: Vec<Action>,
    /// action_index → set of action_index dependencies.
    deps: Vec<HashSet<usize>>,
}

impl ActionGraph {
    pub fn new(actions: Vec<Action>) -> Self {
        // Build output → action_index map.
        let mut output_map: HashMap<String, usize> = HashMap::new();
        for (i, a) in actions.iter().enumerate() {
            for out in &a.outputs {
                output_map.insert(out.clone(), i);
            }
        }
        // Compute dependencies: action i depends on action j if i reads an
        // output of j.
        let mut deps = vec![HashSet::new(); actions.len()];
        for (i, a) in actions.iter().enumerate() {
            for inp in &a.inputs {
                if let Some(&j) = output_map.get(inp)
                    && i != j
                {
                    deps[i].insert(j);
                }
            }
        }
        ActionGraph { actions, deps }
    }

    /// Topological sort: actions with no dependencies first.
    /// Returns an error if there's a cycle.
    pub fn topological_sort(&self) -> Result<Vec<usize>> {
        let n = self.actions.len();
        let mut in_degree: Vec<usize> = self.deps.iter().map(|s| s.len()).collect();
        let mut queue: Vec<usize> = (0..n).filter(|&i| in_degree[i] == 0).collect();
        let mut order = Vec::with_capacity(n);
        // Build reverse dependency map: j → [i, ...] (who depends on j).
        let mut rev_deps: Vec<Vec<usize>> = vec![Vec::new(); n];
        for (i, deps) in self.deps.iter().enumerate() {
            for &j in deps {
                rev_deps[j].push(i);
            }
        }
        while let Some(i) = queue.pop() {
            order.push(i);
            for &j in &rev_deps[i] {
                in_degree[j] -= 1;
                if in_degree[j] == 0 {
                    queue.push(j);
                }
            }
        }
        if order.len() != n {
            bail!("cycle detected in action graph");
        }
        Ok(order)
    }

    pub fn actions(&self) -> &[Action] {
        &self.actions
    }
}

// ── Action execution with cache ──────────────────────────────────────────

/// Executes actions in topological order, skipping cache hits.
///
/// A cache hit occurs when all output files exist and are newer than all input
/// files. TODO: use content hashes (SHA-256) instead of mtime for correctness.
pub fn execute_graph(
    graph: &ActionGraph,
    runner: &dyn SpawnRunner,
    workdir: &Path,
) -> Result<Vec<SpawnResult>> {
    let order = graph.topological_sort()?;
    let mut results = Vec::new();
    for &i in &order {
        let action = &graph.actions()[i];
        // Check cache: all outputs exist and newer than all inputs.
        if is_cache_hit(action, workdir) {
            results.push(SpawnResult {
                action_id: action.id.clone(),
                exit_code: 0,
                stdout: String::new(),
                stderr: "[cached]".to_string(),
            });
            continue;
        }
        let result = runner.run(action)?;
        if result.exit_code != 0 {
            bail!(
                "action {} failed (exit {}):\n{}",
                action.id,
                result.exit_code,
                result.stderr
            );
        }
        results.push(result);
    }
    Ok(results)
}

fn is_cache_hit(action: &Action, workdir: &Path) -> bool {
    // All outputs must exist.
    for out in &action.outputs {
        if !workdir.join(out).exists() {
            return false;
        }
    }
    // All inputs must be older than all outputs (mtime-based).
    let out_mtime = action
        .outputs
        .iter()
        .filter_map(|o| {
            workdir
                .join(o)
                .metadata()
                .ok()
                .and_then(|m| m.modified().ok())
        })
        .min();
    let Some(min_out) = out_mtime else {
        return false;
    };
    for inp in &action.inputs {
        if let Ok(meta) = workdir.join(inp).metadata()
            && let Ok(mtime) = meta.modified()
            && mtime > min_out
        {
            return false;
        }
    }
    true
}

// ── Tests ────────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn local_spawn_runs_echo() {
        let action = Action {
            id: "test_echo".into(),
            target: "//test:echo".into(),
            inputs: vec![],
            outputs: vec![],
            command: vec!["echo".into(), "hello".into()],
            working_dir: PathBuf::from("."),
        };
        let runner = LocalSpawnRunner;
        let result = runner.run(&action).unwrap();
        assert_eq!(result.exit_code, 0);
        assert!(result.stdout.contains("hello"));
    }

    #[test]
    fn topological_sort_orders_deps() {
        let actions = vec![
            Action {
                id: "link".into(),
                target: "//:app".into(),
                inputs: vec!["a.o".into(), "b.o".into()],
                outputs: vec!["app".into()],
                command: vec![
                    "gcc".into(),
                    "-o".into(),
                    "app".into(),
                    "a.o".into(),
                    "b.o".into(),
                ],
                working_dir: PathBuf::from("."),
            },
            Action {
                id: "compile_a".into(),
                target: "//:a".into(),
                inputs: vec!["a.c".into()],
                outputs: vec!["a.o".into()],
                command: vec![
                    "gcc".into(),
                    "-c".into(),
                    "a.c".into(),
                    "-o".into(),
                    "a.o".into(),
                ],
                working_dir: PathBuf::from("."),
            },
            Action {
                id: "compile_b".into(),
                target: "//:b".into(),
                inputs: vec!["b.c".into()],
                outputs: vec!["b.o".into()],
                command: vec![
                    "gcc".into(),
                    "-c".into(),
                    "b.c".into(),
                    "-o".into(),
                    "b.o".into(),
                ],
                working_dir: PathBuf::from("."),
            },
        ];
        let graph = ActionGraph::new(actions);
        let order = graph.topological_sort().unwrap();
        // link depends on compile_a and compile_b, so it must come last.
        let link_pos = order
            .iter()
            .position(|&i| graph.actions()[i].id == "link")
            .unwrap();
        let compile_a_pos = order
            .iter()
            .position(|&i| graph.actions()[i].id == "compile_a")
            .unwrap();
        let compile_b_pos = order
            .iter()
            .position(|&i| graph.actions()[i].id == "compile_b")
            .unwrap();
        assert!(link_pos > compile_a_pos);
        assert!(link_pos > compile_b_pos);
    }

    #[test]
    fn cycle_detection() {
        let actions = vec![
            Action {
                id: "a".into(),
                target: "//:a".into(),
                inputs: vec!["b.out".into()],
                outputs: vec!["a.out".into()],
                command: vec!["true".into()],
                working_dir: PathBuf::from("."),
            },
            Action {
                id: "b".into(),
                target: "//:b".into(),
                inputs: vec!["a.out".into()],
                outputs: vec!["b.out".into()],
                command: vec!["true".into()],
                working_dir: PathBuf::from("."),
            },
        ];
        let graph = ActionGraph::new(actions);
        assert!(graph.topological_sort().is_err());
    }

    #[test]
    fn end_to_end_c_build() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path();

        // Write source files.
        fs::write(dir.join("main.c"), "int main() { return 42; }\n").unwrap();

        let actions = vec![
            Action {
                id: "compile_main".into(),
                target: "//:hello".into(),
                inputs: vec!["main.c".into()],
                outputs: vec!["main.o".into()],
                command: vec![
                    "cc".into(),
                    "-c".into(),
                    "main.c".into(),
                    "-o".into(),
                    "main.o".into(),
                ],
                working_dir: dir.to_path_buf(),
            },
            Action {
                id: "link_hello".into(),
                target: "//:hello".into(),
                inputs: vec!["main.o".into()],
                outputs: vec!["hello".into()],
                command: vec!["cc".into(), "-o".into(), "hello".into(), "main.o".into()],
                working_dir: dir.to_path_buf(),
            },
        ];
        let graph = ActionGraph::new(actions);
        let runner = LocalSpawnRunner;
        let results = execute_graph(&graph, &runner, dir).unwrap();
        assert_eq!(results.len(), 2);
        assert_eq!(results[0].exit_code, 0);
        assert_eq!(results[1].exit_code, 0);
        // The binary should exist.
        assert!(dir.join("hello").exists());

        // Run it and check exit code.
        let output = Command::new(dir.join("hello")).output().unwrap();
        assert_eq!(output.status.code(), Some(42));

        // Second build: cache hit (outputs exist and are newer).
        let results2 = execute_graph(&graph, &runner, dir).unwrap();
        assert_eq!(results2.len(), 2);
        assert!(results2[0].stderr.contains("[cached]"));
        assert!(results2[1].stderr.contains("[cached]"));
    }
}
