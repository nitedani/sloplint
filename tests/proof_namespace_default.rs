//! End-to-end and library-level proof tests for `namespace-default-substitution`
//! (generated `System.register` setter Oxc re-parsing + exact 134-history/branch prover).

mod support;

use serde_json::Value;
use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, repo, run_proof_study, write};
use tempfile::TempDir;

const WEBPACK_SYSTEM_PARENT: &str = r#"
class SystemLibraryPlugin {
  render(source, { chunk, moduleGraph, Template, UsageState, propertyAccess, ConcatSource }) {
    const externals = chunk.externals;
    const externalWebpackNames = externals.map((_, i) => `__WEBPACK_EXTERNAL_MODULE_${i}__`);
    const externalVarDeclarations = externalWebpackNames.map((name) => `var ${name} = {};`).join("\n");
    const externalVarInitialization = [];
    const name = "";
    const systemDependencies = JSON.stringify(externals.map((m) => m.request));
    const dynamicExport = "__WEBPACK_DYNAMIC_EXPORT__";

    const setters =
      externalWebpackNames.length === 0
        ? ""
        : Template.asString([
            "setters: [",
            Template.indent(
              externals
                .map((module, i) => {
                  const external = externalWebpackNames[i];
                  const exportsInfo = moduleGraph.getExportsInfo(module);
                  const otherUnused = exportsInfo.otherExportsInfo.getUsed(chunk.runtime) === UsageState.Unused;
                  const instructions = [];
                  const handledNames = [];
                  for (const exportInfo of exportsInfo.orderedExports) {
                    const used = exportInfo.getUsedName(undefined, chunk.runtime);
                    if (used) {
                      if (otherUnused || used !== exportInfo.name) {
                        if (exportInfo.name === "default") {
                          instructions.push(`${external}${propertyAccess([used])} = module["default"] || module;`);
                        } else {
                          instructions.push(
                            `${external}${propertyAccess([used])} = module${propertyAccess([exportInfo.name])};`
                          );
                        }
                        handledNames.push(exportInfo.name);
                      }
                    } else {
                      handledNames.push(exportInfo.name);
                    }
                  }
                  if (!otherUnused) {
                    if (!Array.isArray(module.request) || module.request.length === 1) {
                      externalVarInitialization.push(
                        `Object.defineProperty(${external}, "__esModule", { value: true });`
                      );
                    }
                    instructions.push(`${external}["default"] = module["default"] || module;`);
                    if (handledNames.length > 0) {
                      const handledVar = `${external}handledNames`;
                      externalVarInitialization.push(`var ${handledVar} = ${JSON.stringify(handledNames)};`);
                      instructions.push(
                        Template.asString([
                          "Object.keys(module).forEach(function(key) {",
                          Template.indent([
                            `if(${handledVar}.indexOf(key) >= 0)`,
                            Template.indent(`${external}[key] = module[key];`),
                          ]),
                          "});",
                        ])
                      );
                    } else {
                      instructions.push(
                        Template.asString([
                          "Object.keys(module).forEach(function(key) {",
                          Template.indent([`${external}[key] = module[key];`]),
                          "});",
                        ])
                      );
                    }
                  }
                  if (instructions.length === 0) return "function() {}";
                  return Template.asString(["function(module) {", Template.indent(instructions), "}"]);
                })
                .join(",\n")
            ),
            "],",
          ]);

    return new ConcatSource(
      Template.asString([
        `System.register(${name}${systemDependencies}, function(${dynamicExport}, __system_context__) {`,
        Template.indent([
          externalVarDeclarations,
          Template.asString(externalVarInitialization),
          "return {",
          Template.indent([setters, "execute: function() {"]),
          "};",
        ]),
        "});",
      ]),
      source
    );
  }
}

module.exports = SystemLibraryPlugin;
"#;

fn webpack_fix_source() -> String {
    WEBPACK_SYSTEM_PARENT.replace(r#"module["default"] || module"#, r#""default" in module ? module["default"] : module"#)
}

fn webpack_inverse_presence_source() -> String {
    WEBPACK_SYSTEM_PARENT.replace(r#"module["default"] || module"#, r#"!("default" in module) ? module : module["default"]"#)
}

fn webpack_nullish_source() -> String {
    WEBPACK_SYSTEM_PARENT.replace(r#"module["default"] || module"#, r#"module["default"] ?? module"#)
}

fn setup_single_file(rel: &str, src: &str) -> TempDir {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"namespace-default-fixture","private":true}"#);
    write(td.path(), rel, src);
    td
}

fn single_case(doc: &Value) -> &Value {
    let cases = doc["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "expected exactly 1 case, got: {doc}");
    &cases[0]
}

#[test]
fn webpack_system_library_parent_proves_112_of_268_and_emits_default_cli_finding() {
    let td = setup_single_file("lib/library/SystemLibraryPlugin.js", WEBPACK_SYSTEM_PARENT);

    let doc = run_proof_study(td.path(), "namespace-default", None);
    let case = single_case(&doc);
    assert_eq!(case["status"], "witness");
    assert_eq!(case["interactive"]["total_histories"], 268);
    assert_eq!(case["interactive"]["failing_histories"], 112);
    assert_eq!(case["interactive"]["selected_total"], 134);
    assert_eq!(case["interactive"]["selected_failures"], 112);
    assert_eq!(case["interactive"]["enumerate_total"], 134);
    assert_eq!(case["interactive"]["enumerate_failures"], 0);
    assert_eq!(case["interactive"]["witness"]["branch"], "selected");
    assert_eq!(case["interactive"]["witness"]["deliveries"], serde_json::json!(["undefined"]));
    assert_eq!(case["interactive"]["witness"]["expected"], "undefined");
    assert_eq!(case["interactive"]["witness"]["actual"], "namespace");

    let (exit, findings) = default_cli_proof_findings(td.path(), "namespace-default-substitution", None);
    assert_eq!(exit, 1, "P1 proof rule must fail default scan");
    assert_eq!(findings.len(), 1, "expected 1 namespace-default-substitution finding: {findings:?}");
    assert_eq!(findings[0]["priority"], "P1");
    assert_eq!(findings[0]["path"], "lib/library/SystemLibraryPlugin.js");
    let msg = findings[0]["message"].as_str().unwrap();
    assert!(msg.contains("112 / 268"), "message: {msg}");
    assert!(msg.contains("undefined"), "message: {msg}");

    assert_default_cli_proof_rule_roundtrip(td.path(), "namespace-default-substitution", None);
}

#[test]
fn webpack_fix_inverse_presence_and_diff_contrast_are_clean() {
    // 1. Presence-check fix (`"default" in module ? module["default"] : module`) -> 0 / 268.
    let fix_src = webpack_fix_source();
    let td_fix = setup_single_file("lib/library/SystemLibraryPlugin.js", &fix_src);
    let doc_fix = run_proof_study(td_fix.path(), "namespace-default", None);
    let case_fix = single_case(&doc_fix);
    assert_eq!(case_fix["status"], "exhaustive_within_scope");
    assert_eq!(case_fix["interactive"]["total_histories"], 268);
    assert_eq!(case_fix["interactive"]["failing_histories"], 0);
    assert_eq!(case_fix["interactive"]["selected_failures"], 0);
    assert_eq!(case_fix["interactive"]["enumerate_failures"], 0);
    let (_, fix_findings) = default_cli_proof_findings(td_fix.path(), "namespace-default-substitution", None);
    assert!(fix_findings.is_empty(), "fix must emit 0 CLI findings: {fix_findings:?}");

    // 2. Inverse presence-check control (`!("default" in module) ? module : module["default"]`) -> 0 / 268.
    let inv_src = webpack_inverse_presence_source();
    let td_inv = setup_single_file("lib/library/SystemLibraryPlugin.js", &inv_src);
    let doc_inv = run_proof_study(td_inv.path(), "namespace-default", None);
    let case_inv = single_case(&doc_inv);
    assert_eq!(case_inv["status"], "exhaustive_within_scope");
    assert_eq!(case_inv["interactive"]["total_histories"], 268);
    assert_eq!(case_inv["interactive"]["failing_histories"], 0);
    let (_, inv_findings) = default_cli_proof_findings(td_inv.path(), "namespace-default-substitution", None);
    assert!(inv_findings.is_empty(), "inverse presence control must emit 0 CLI findings: {inv_findings:?}");

    // 3. `--diff` contrast: parent (112/268) -> fix (0/268).
    let td_diff = repo(&[
        ("package.json", r#"{"name":"webpack-diff","private":true}"#),
        ("lib/library/SystemLibraryPlugin.js", WEBPACK_SYSTEM_PARENT),
    ]);
    write(td_diff.path(), "lib/library/SystemLibraryPlugin.js", &fix_src);
    commit(td_diff.path(), "fix: check default presence in System.register setter");

    let diff_doc = run_proof_study(td_diff.path(), "namespace-default", Some("main..HEAD"));
    let diff_case = single_case(&diff_doc);
    assert_eq!(diff_case["status"], "exhaustive_within_scope");
    assert_eq!(diff_case["interactive"]["diff_contrast"]["base_failing"], 112);
    assert_eq!(diff_case["interactive"]["diff_contrast"]["head_failing"], 0);
    assert_eq!(diff_case["interactive"]["diff_contrast"]["base_selected_failures"], 112);
    assert_eq!(diff_case["interactive"]["diff_contrast"]["base_enumerate_failures"], 0);
}

#[test]
fn nullish_coalescing_mutation_proves_exact_42_failures() {
    // 1. Two-branch webpack emitter with `??`: 42/268 (42/134 selected + 0/134 enumerate).
    let nullish_src = webpack_nullish_source();
    let td = setup_single_file("lib/library/SystemLibraryPlugin.js", &nullish_src);
    let doc = run_proof_study(td.path(), "namespace-default", None);
    let case = single_case(&doc);
    assert_eq!(case["status"], "witness");
    assert_eq!(case["interactive"]["total_histories"], 268);
    assert_eq!(case["interactive"]["failing_histories"], 42);
    assert_eq!(case["interactive"]["selected_total"], 134);
    assert_eq!(case["interactive"]["selected_failures"], 42);
    assert_eq!(case["interactive"]["enumerate_total"], 134);
    assert_eq!(case["interactive"]["enumerate_failures"], 0);
    assert_eq!(case["interactive"]["witness"]["deliveries"], serde_json::json!(["undefined"]));

    let (exit, findings) = default_cli_proof_findings(td.path(), "namespace-default-substitution", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1);

    // 2. Single-branch selected template emitter with `??`: exact 42 / 134.
    let single_nullish = r#"
export function emitSelectedRegister(dep, target) {
  return `System.register(["${dep}"], function(_export) {
    var ${target} = {};
    return {
      setters: [
        function(ns) {
          ${target}["default"] = ns["default"] ?? ns;
        }
      ],
      execute: function() {}
    };
  });`;
}
"#;
    let td_single = setup_single_file("src/emitSelected.js", single_nullish);
    let doc_single = run_proof_study(td_single.path(), "namespace-default", None);
    let case_single = single_case(&doc_single);
    assert_eq!(case_single["status"], "witness");
    assert_eq!(case_single["interactive"]["total_histories"], 134);
    assert_eq!(case_single["interactive"]["failing_histories"], 42);
    assert_eq!(case_single["interactive"]["selected_failures"], 42);

    let (exit_s, findings_s) = default_cli_proof_findings(td_single.path(), "namespace-default-substitution", None);
    assert_eq!(exit_s, 1);
    assert_eq!(findings_s.len(), 1);
}

#[test]
fn wildcard_copy_loop_restoring_default_emits_zero_findings_while_skipping_default_fails() {
    // 1. Wildcard-only setter where subsequent copy loop restores `default`: 0 / 134 -> 0 CLI findings.
    let safe_wildcard = r#"
export function emitWildcard(dep, target) {
  return `System.register(["${dep}"], function(_export) {
    var ${target} = {};
    return {
      setters: [
        function(ns) {
          ${target}["default"] = ns["default"] || ns;
          Object.keys(ns).forEach(function(key) {
            ${target}[key] = ns[key];
          });
        }
      ],
      execute: function() {}
    };
  });`;
}
"#;
    let td_safe = setup_single_file("src/wildcardSafe.js", safe_wildcard);
    let doc_safe = run_proof_study(td_safe.path(), "namespace-default", None);
    let case_safe = single_case(&doc_safe);
    assert_eq!(case_safe["status"], "exhaustive_within_scope");
    assert_eq!(case_safe["interactive"]["total_histories"], 134);
    assert_eq!(case_safe["interactive"]["failing_histories"], 0);
    assert_eq!(case_safe["interactive"]["enumerate_failures"], 0);
    let (_, safe_findings) = default_cli_proof_findings(td_safe.path(), "namespace-default-substitution", None);
    assert!(safe_findings.is_empty(), "restoring copy loop must emit 0 findings: {safe_findings:?}");

    // 2. Wildcard setter whose copy loop skips `"default"` fails 112 / 134.
    let skipping_wildcard = r#"
export function emitWildcardSkippingDefault(dep, target) {
  return `System.register(["${dep}"], function(_export) {
    var ${target} = {};
    return {
      setters: [
        function(ns) {
          ${target}["default"] = ns["default"] || ns;
          Object.keys(ns).forEach(function(key) {
            if (key !== "default") {
              ${target}[key] = ns[key];
            }
          });
        }
      ],
      execute: function() {}
    };
  });`;
}
"#;
    let td_skip = setup_single_file("src/wildcardSkip.js", skipping_wildcard);
    let doc_skip = run_proof_study(td_skip.path(), "namespace-default", None);
    let case_skip = single_case(&doc_skip);
    assert_eq!(case_skip["status"], "witness");
    assert_eq!(case_skip["interactive"]["total_histories"], 134);
    assert_eq!(case_skip["interactive"]["failing_histories"], 112);
    let (exit_skip, skip_findings) = default_cli_proof_findings(td_skip.path(), "namespace-default-substitution", None);
    assert_eq!(exit_skip, 1);
    assert_eq!(skip_findings.len(), 1);
}

#[test]
fn ordinary_option_default_and_soundness_blockers_emit_zero_findings() {
    // 1. Ordinary option default `opts.default || opts` unrelated to module namespace setters -> 0 findings.
    let ordinary_opts = r#"
export function resolveConfig(opts) {
  const chosen = opts.default || opts;
  return { value: chosen };
}
"#;
    let td_opts = setup_single_file("src/options.js", ordinary_opts);
    let doc_opts = run_proof_study(td_opts.path(), "namespace-default", None);
    assert!(doc_opts["cases"].as_array().unwrap().is_empty(), "ordinary option default must not emit witness: {doc_opts}");
    let (_, opts_findings) = default_cli_proof_findings(td_opts.path(), "namespace-default-substitution", None);
    assert!(opts_findings.is_empty(), "ordinary option default must emit 0 CLI findings: {opts_findings:?}");

    // 2. Soundness blockers -> `Unknown` -> 0 CLI findings.
    let opaque_replace = r#"
export function emitWithOpaqueReplace(dep, target, pattern, replacement) {
  const code = `System.register(["${dep}"], function(_export) {
    var ${target} = {};
    return {
      setters: [
        function(ns) {
          ${target}["default"] = ns["default"] || ns;
        }
      ],
      execute: function() {}
    };
  });`;
  return code.replace(pattern, replacement);
}
"#;

    let custom_proxy = r#"
export function emitWithProxy(dep, target) {
  return `System.register(["${dep}"], function(_export) {
    var ${target} = new Proxy({}, {});
    return {
      setters: [
        function(ns) {
          ${target}["default"] = ns["default"] || ns;
        }
      ],
      execute: function() {}
    };
  });`;
}
"#;

    let unresolved_placeholder = r#"
export function emitUnresolved(dep, target, buildDefaultRhs) {
  return `System.register(["${dep}"], function(_export) {
    var ${target} = {};
    return {
      setters: [
        function(ns) {
          ${target}["default"] = ${buildDefaultRhs("ns")};
        }
      ],
      execute: function() {}
    };
  });`;
}
"#;

    let unwired_setters = r#"
export function emitUnwired(dep, target) {
  const setters = `setters: [function(ns) { ${target}["default"] = ns["default"] || ns; }]`;
  return `System.register(["${dep}"], function(_export) {
    return { setters: [], execute: function() {} };
  });`;
}
"#;

    let opaque_plugin_cb = r#"
export function emitWithPlugin(dep, target, postProcess) {
  const code = `System.register(["${dep}"], function(_export) {
    var ${target} = {};
    return {
      setters: [
        function(ns) {
          ${target}["default"] = ns["default"] || ns;
        }
      ],
      execute: function() {}
    };
  });`;
  return postProcess(code);
}
"#;

    let custom_getter = r#"
export function emitWithGetter(dep, target) {
  return `System.register(["${dep}"], function(_export) {
    var ${target} = {};
    Object.defineProperty(${target}, "default", { get() { return undefined; } });
    return {
      setters: [
        function(ns) {
          ${target}["default"] = ns["default"] || ns;
        }
      ],
      execute: function() {}
    };
  });`;
}
"#;

    for (label, src) in [
        ("opaque-replace", opaque_replace),
        ("opaque-plugin-cb", opaque_plugin_cb),
        ("custom-proxy", custom_proxy),
        ("custom-getter", custom_getter),
        ("unresolved-placeholder", unresolved_placeholder),
        ("unwired-setters", unwired_setters),
    ] {
        let td = setup_single_file("src/blocker.js", src);
        let doc = run_proof_study(td.path(), "namespace-default", None);
        let case = single_case(&doc);
        assert_eq!(case["status"], "unknown", "{label} must be Unknown, got: {case}");
        assert!(case["unknown_reason"].as_str().is_some_and(|s| !s.is_empty()), "{label} missing unknown_reason: {case}");
        let (_, findings) = default_cli_proof_findings(td.path(), "namespace-default-substitution", None);
        assert!(findings.is_empty(), "{label} (Unknown) must emit 0 CLI findings: {findings:?}");
    }
}

#[test]
fn renamed_files_and_identifiers_preserve_exact_counts() {
    let renamed = r#"
class BundleWriter {
  emitChunk(body, { graph, deps, joinBlock, indentBlock, memberPath, JoinSource, UNUSED_FLAG }) {
    const depSlots = deps.map((_, idx) => `__DEP_SLOT_${idx}__`);
    const declLines = depSlots.map((slot) => `var ${slot} = {};`).join("\n");
    const initLines = [];

    const setterBlock =
      depSlots.length === 0
        ? ""
        : joinBlock([
            "setters: [",
            indentBlock(
              deps
                .map((depItem, idx) => {
                  const slot = depSlots[idx];
                  const info = graph.readExports(depItem);
                  const onlyExplicit = info.rest.state() === UNUSED_FLAG;
                  const lines = [];
                  const visited = [];
                  for (const entry of info.items) {
                    const alias = entry.aliasName();
                    if (alias) {
                      if (onlyExplicit || alias !== entry.rawName) {
                        if (entry.rawName === "default") {
                          lines.push(`${slot}${memberPath([alias])} = depNs["default"] || depNs;`);
                        } else {
                          lines.push(`${slot}${memberPath([alias])} = depNs${memberPath([entry.rawName])};`);
                        }
                        visited.push(entry.rawName);
                      }
                    } else {
                      visited.push(entry.rawName);
                    }
                  }
                  if (!onlyExplicit) {
                    lines.push(`${slot}["default"] = depNs["default"] || depNs;`);
                    if (visited.length > 0) {
                      const listVar = `${slot}visited`;
                      initLines.push(`var ${listVar} = ${JSON.stringify(visited)};`);
                      lines.push(
                        joinBlock([
                          "Object.keys(depNs).forEach(function(prop) {",
                          indentBlock([`if(${listVar}.indexOf(prop) >= 0)`, indentBlock(`${slot}[prop] = depNs[prop];`)]),
                          "});",
                        ])
                      );
                    } else {
                      lines.push(
                        joinBlock([
                          "Object.keys(depNs).forEach(function(prop) {",
                          indentBlock([`${slot}[prop] = depNs[prop];`]),
                          "});",
                        ])
                      );
                    }
                  }
                  if (lines.length === 0) return "function() {}";
                  return joinBlock(["function(depNs) {", indentBlock(lines), "}"]);
                })
                .join(",\n")
            ),
            "],",
          ]);

    return new JoinSource(
      joinBlock([
        `System.register([], function(exp) {`,
        indentBlock([declLines, joinBlock(initLines), "return {", indentBlock([setterBlock, "execute: function() {}"]), "};"]),
        "});",
      ]),
      body
    );
  }
}

export { BundleWriter };
"#;
    let td = setup_single_file("src/bundler/customFormat.js", renamed);

    let doc = run_proof_study(td.path(), "namespace-default", None);
    let case = single_case(&doc);
    assert_eq!(case["status"], "witness");
    assert_eq!(case["interactive"]["setter_param"], "depNs");
    assert_eq!(case["interactive"]["total_histories"], 268);
    assert_eq!(case["interactive"]["failing_histories"], 112);
    assert_eq!(case["interactive"]["selected_total"], 134);
    assert_eq!(case["interactive"]["selected_failures"], 112);
    assert_eq!(case["interactive"]["enumerate_total"], 134);
    assert_eq!(case["interactive"]["enumerate_failures"], 0);
    assert_eq!(case["interactive"]["witness"]["deliveries"], serde_json::json!(["undefined"]));

    let (exit, findings) = default_cli_proof_findings(td.path(), "namespace-default-substitution", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1);
    assert_eq!(findings[0]["path"], "src/bundler/customFormat.js");
}
