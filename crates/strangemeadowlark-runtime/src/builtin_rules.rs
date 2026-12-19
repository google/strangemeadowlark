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

//! Built-in native rule extensions (`rust_library`, `rust_binary`,
//! `cc_library`, `cc_binary`).
//!
//! These implement [`RuleExtension`] using the exact same WIT types
//! (`RuleSchema`, `AnalysisContext`, `AnalysisResult`, `ActionSpec`,
//! `Provider`) as external WASM Component extensions.

use crate::extension::{
    ActionSpec, AnalysisContext, AnalysisResult, AttrSchema, AttrType, AttrValue, Provider,
    RuleExtension, RuleSchema, get_attr, get_provider_field,
};
use anyhow::{Result, bail};

fn target_name(label: &str) -> &str {
    label.rsplit_once(':').map(|(_, n)| n).unwrap_or(label)
}

fn join_pkg(pkg_dir: &str, path: &str) -> String {
    if pkg_dir.is_empty() || pkg_dir == "." {
        path.to_string()
    } else {
        format!("{pkg_dir}/{path}")
    }
}

fn str_list(ctx: &AnalysisContext, name: &str) -> Vec<String> {
    match get_attr(ctx, name) {
        Some(AttrValue::StrList(xs)) | Some(AttrValue::LabelList(xs)) => xs.clone(),
        _ => Vec::new(),
    }
}

fn str_val(ctx: &AnalysisContext, name: &str) -> Option<String> {
    match get_attr(ctx, name) {
        Some(AttrValue::StrVal(s)) | Some(AttrValue::LabelVal(s)) => Some(s.clone()),
        _ => None,
    }
}

// ── Rust rules (rust_library, rust_binary) ───────────────────────────────

/// Native rule extension providing `rust_library` and `rust_binary`.
pub struct RustRulesExtension;

impl RuleExtension for RustRulesExtension {
    fn describe_rules(&self) -> Result<Vec<RuleSchema>> {
        let common_attrs = || {
            vec![
                AttrSchema {
                    name: "srcs".into(),
                    ty: AttrType::StrList,
                    required: true,
                    default_val: None,
                },
                AttrSchema {
                    name: "deps".into(),
                    ty: AttrType::LabelList,
                    required: false,
                    default_val: Some(AttrValue::LabelList(vec![])),
                },
                AttrSchema {
                    name: "edition".into(),
                    ty: AttrType::StrType,
                    required: false,
                    default_val: Some(AttrValue::StrVal("2021".into())),
                },
                AttrSchema {
                    name: "crate_name".into(),
                    ty: AttrType::StrType,
                    required: false,
                    default_val: Some(AttrValue::StrVal(String::new())),
                },
            ]
        };

        Ok(vec![
            RuleSchema {
                name: "rust_library".into(),
                attrs: common_attrs(),
            },
            RuleSchema {
                name: "rust_binary".into(),
                attrs: common_attrs(),
            },
        ])
    }

    fn analyze(&self, ctx: &AnalysisContext) -> Result<AnalysisResult> {
        let srcs = str_list(ctx, "srcs");
        if srcs.is_empty() {
            bail!("{}: 'srcs' must be non-empty", ctx.label);
        }
        let name = target_name(&ctx.label);
        let crate_name = match str_val(ctx, "crate_name") {
            Some(s) if !s.is_empty() => s,
            _ => name.replace('-', "_"),
        };
        let edition = str_val(ctx, "edition").unwrap_or_else(|| "2021".into());

        // Crate root: first file in srcs (matching conventional single-root layout).
        let crate_root = join_pkg(&ctx.package_dir, &srcs[0]);
        let mut inputs: Vec<String> = srcs
            .iter()
            .map(|s| join_pkg(&ctx.package_dir, s))
            .collect();

        // Collect direct and transitive RustInfo from dependencies.
        let mut extern_flags: Vec<String> = Vec::new();
        let mut search_dirs: Vec<String> = Vec::new();
        let mut transitive_rlibs: Vec<String> = Vec::new();
        for dep in &ctx.deps {
            let dep_crate = match get_provider_field(dep, "RustInfo", "crate_name") {
                Some(AttrValue::StrVal(s)) => s.clone(),
                _ => continue,
            };
            let dep_rlib = match get_provider_field(dep, "RustInfo", "rlib") {
                Some(AttrValue::StrVal(s)) => s.clone(),
                _ => continue,
            };
            inputs.push(dep_rlib.clone());
            transitive_rlibs.push(dep_rlib.clone());
            extern_flags.push("--extern".into());
            extern_flags.push(format!("{dep_crate}={dep_rlib}"));

            let dir = dep_rlib
                .rsplit_once('/')
                .map(|(d, _)| d.to_string())
                .unwrap_or_else(|| ".".into());
            if !search_dirs.contains(&dir) {
                search_dirs.push(dir);
            }

            if let Some(AttrValue::StrList(tr)) =
                get_provider_field(dep, "RustInfo", "transitive_rlibs")
            {
                for r in tr {
                    if !inputs.contains(r) {
                        inputs.push(r.clone());
                    }
                    if !transitive_rlibs.contains(r) {
                        transitive_rlibs.push(r.clone());
                    }
                    let d = r
                        .rsplit_once('/')
                        .map(|(d, _)| d.to_string())
                        .unwrap_or_else(|| ".".into());
                    if !search_dirs.contains(&d) {
                        search_dirs.push(d);
                    }
                }
            }
        }

        let (crate_type, output_file, mnemonic, provider) = match ctx.rule_name.as_str() {
            "rust_library" => {
                let rlib = join_pkg(&ctx.package_dir, &format!("lib{crate_name}.rlib"));
                let prov = Provider {
                    key: "RustInfo".into(),
                    fields: vec![
                        ("crate_name".into(), AttrValue::StrVal(crate_name.clone())),
                        ("rlib".into(), AttrValue::StrVal(rlib.clone())),
                        (
                            "transitive_rlibs".into(),
                            AttrValue::StrList(transitive_rlibs),
                        ),
                    ],
                };
                ("rlib", rlib, "RustcCompileLib", prov)
            }
            "rust_binary" => {
                let bin = join_pkg(&ctx.package_dir, name);
                let prov = Provider {
                    key: "DefaultInfo".into(),
                    fields: vec![("executable".into(), AttrValue::StrVal(bin.clone()))],
                };
                ("bin", bin, "RustcCompileBin", prov)
            }
            other => bail!("RustRulesExtension does not handle rule '{other}'"),
        };

        let mut argv = vec![
            "rustc".into(),
            "--crate-type".into(),
            crate_type.into(),
            "--crate-name".into(),
            crate_name.clone(),
            "--edition".into(),
            edition,
        ];
        if ctx.config.mode == "opt" {
            argv.push("-O".into());
        } else if ctx.config.mode == "dbg" {
            argv.push("-g".into());
        }
        for dir in &search_dirs {
            argv.push("-L".into());
            argv.push(format!("dependency={dir}"));
        }
        argv.extend(extern_flags);
        argv.push(crate_root);
        argv.push("-o".into());
        argv.push(output_file.clone());

        let action = ActionSpec {
            id: format!("rustc_{name}"),
            mnemonic: mnemonic.into(),
            inputs,
            outputs: vec![output_file],
            argv,
            env: vec![],
        };

        Ok(AnalysisResult {
            actions: vec![action],
            providers: vec![provider],
        })
    }
}

// ── C / C++ rules (cc_library, cc_binary) ────────────────────────────────

fn is_cpp_source(path: &str) -> bool {
    path.ends_with(".cc") || path.ends_with(".cpp") || path.ends_with(".cxx")
}

fn strip_c_or_cpp_ext(path: &str) -> Option<&str> {
    for ext in [".cpp", ".cxx", ".cc", ".c"] {
        if let Some(stem) = path.strip_suffix(ext) {
            return Some(stem);
        }
    }
    None
}

/// Native rule extension providing `cc_library` and `cc_binary` for C and C++.
pub struct CcRulesExtension;

impl RuleExtension for CcRulesExtension {
    fn describe_rules(&self) -> Result<Vec<RuleSchema>> {
        let common_attrs = || {
            vec![
                AttrSchema {
                    name: "srcs".into(),
                    ty: AttrType::StrList,
                    required: true,
                    default_val: None,
                },
                AttrSchema {
                    name: "hdrs".into(),
                    ty: AttrType::StrList,
                    required: false,
                    default_val: Some(AttrValue::StrList(vec![])),
                },
                AttrSchema {
                    name: "deps".into(),
                    ty: AttrType::LabelList,
                    required: false,
                    default_val: Some(AttrValue::LabelList(vec![])),
                },
                AttrSchema {
                    name: "includes".into(),
                    ty: AttrType::StrList,
                    required: false,
                    default_val: Some(AttrValue::StrList(vec![])),
                },
                AttrSchema {
                    name: "copts".into(),
                    ty: AttrType::StrList,
                    required: false,
                    default_val: Some(AttrValue::StrList(vec![])),
                },
                AttrSchema {
                    name: "linkopts".into(),
                    ty: AttrType::StrList,
                    required: false,
                    default_val: Some(AttrValue::StrList(vec![])),
                },
            ]
        };

        Ok(vec![
            RuleSchema {
                name: "cc_library".into(),
                attrs: common_attrs(),
            },
            RuleSchema {
                name: "cc_binary".into(),
                attrs: common_attrs(),
            },
        ])
    }

    fn analyze(&self, ctx: &AnalysisContext) -> Result<AnalysisResult> {
        let srcs = str_list(ctx, "srcs");
        let hdrs = str_list(ctx, "hdrs");
        let includes = str_list(ctx, "includes");
        let copts = str_list(ctx, "copts");
        let linkopts = str_list(ctx, "linkopts");
        let name = target_name(&ctx.label);

        let mut actions = Vec::new();
        let mut own_objs = Vec::new();
        let mut uses_cpp = srcs.iter().any(|s| is_cpp_source(s));

        // Collect transitive compilation & linking context from direct deps.
        let mut dep_objs = Vec::new();
        let mut dep_hdrs = Vec::new();
        let mut dep_includes = Vec::new();
        let mut dep_linkopts = Vec::new();
        for dep in &ctx.deps {
            if let Some(AttrValue::StrList(objs)) = get_provider_field(dep, "CcInfo", "objects") {
                dep_objs.extend(objs.iter().cloned());
            }
            if let Some(AttrValue::StrList(hs)) = get_provider_field(dep, "CcInfo", "headers") {
                dep_hdrs.extend(hs.iter().cloned());
            }
            if let Some(AttrValue::StrList(incs)) = get_provider_field(dep, "CcInfo", "includes") {
                dep_includes.extend(incs.iter().cloned());
            }
            if let Some(AttrValue::StrList(lopts)) = get_provider_field(dep, "CcInfo", "linkopts") {
                dep_linkopts.extend(lopts.iter().cloned());
            }
            if let Some(AttrValue::BoolVal(true)) = get_provider_field(dep, "CcInfo", "is_cpp") {
                uses_cpp = true;
            }
        }

        let mut all_hdrs: Vec<String> = hdrs
            .iter()
            .map(|h| join_pkg(&ctx.package_dir, h))
            .collect();
        all_hdrs.extend(dep_hdrs);

        let mut all_includes: Vec<String> = includes
            .iter()
            .map(|inc| join_pkg(&ctx.package_dir, inc))
            .collect();
        all_includes.extend(dep_includes);

        // Compile each source file to an object file (cc for C, c++ for C++).
        for (idx, src) in srcs.iter().enumerate() {
            let src_path = join_pkg(&ctx.package_dir, src);
            let obj_path = strip_c_or_cpp_ext(&src_path)
                .map(|stem| format!("{stem}.o"))
                .unwrap_or_else(|| format!("{src_path}.o"));

            let mut inputs = vec![src_path.clone()];
            inputs.extend(all_hdrs.iter().cloned());

            let compiler = if is_cpp_source(src) { "c++" } else { "cc" };
            let mnemonic = if is_cpp_source(src) {
                "CppCompile"
            } else {
                "CcCompile"
            };

            let mut argv = vec![compiler.into(), "-c".into()];
            if ctx.config.mode == "opt" {
                argv.push("-O2".into());
            } else if ctx.config.mode == "dbg" {
                argv.push("-g".into());
            }
            for inc in &all_includes {
                argv.push(format!("-I{inc}"));
            }
            argv.extend(copts.iter().cloned());
            argv.push(src_path);
            argv.push("-o".into());
            argv.push(obj_path.clone());

            actions.push(ActionSpec {
                id: format!("cc_compile_{name}_{idx}"),
                mnemonic: mnemonic.into(),
                inputs,
                outputs: vec![obj_path.clone()],
                argv,
                env: vec![],
            });
            own_objs.push(obj_path);
        }

        let mut all_objs = own_objs;
        all_objs.extend(dep_objs);

        let mut all_linkopts = linkopts;
        all_linkopts.extend(dep_linkopts);

        match ctx.rule_name.as_str() {
            "cc_library" => {
                let provider = Provider {
                    key: "CcInfo".into(),
                    fields: vec![
                        ("objects".into(), AttrValue::StrList(all_objs)),
                        ("headers".into(), AttrValue::StrList(all_hdrs)),
                        ("includes".into(), AttrValue::StrList(all_includes)),
                        ("linkopts".into(), AttrValue::StrList(all_linkopts)),
                        ("is_cpp".into(), AttrValue::BoolVal(uses_cpp)),
                    ],
                };
                Ok(AnalysisResult {
                    actions,
                    providers: vec![provider],
                })
            }
            "cc_binary" => {
                let bin_path = join_pkg(&ctx.package_dir, name);
                let linker = if uses_cpp { "c++" } else { "cc" };
                let mnemonic = if uses_cpp { "CppLink" } else { "CcLink" };
                let mut argv = vec![linker.into(), "-o".into(), bin_path.clone()];
                argv.extend(all_objs.iter().cloned());
                argv.extend(all_linkopts.iter().cloned());

                actions.push(ActionSpec {
                    id: format!("cc_link_{name}"),
                    mnemonic: mnemonic.into(),
                    inputs: all_objs,
                    outputs: vec![bin_path.clone()],
                    argv,
                    env: vec![],
                });

                let provider = Provider {
                    key: "DefaultInfo".into(),
                    fields: vec![("executable".into(), AttrValue::StrVal(bin_path))],
                };
                Ok(AnalysisResult {
                    actions,
                    providers: vec![provider],
                })
            }
            other => bail!("CcRulesExtension does not handle rule '{other}'"),
        }
    }
}
