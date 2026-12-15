//! End-to-end and library-level proof tests for `captured-generated-constant`
//! (Lexical-capture prover for compiler/bundler constant-to-source emitters).

mod support;

use serde_json::Value;
use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, repo, run_proof_study, write};
use tempfile::TempDir;

const WEBPACK_CONST_DEP_JS: &str = r#"
class ConstDependency {
  constructor(expression, range, runtimeRequirements) {
    this.expression = expression;
    this.range = range;
    this.runtimeRequirements = runtimeRequirements;
  }
}

ConstDependency.Template = class ConstDependencyTemplate {
  apply(dependency, source) {
    if (typeof dependency.range === "number") {
      source.insert(dependency.range, dependency.expression);
      return;
    }
    source.replace(dependency.range[0], dependency.range[1] - 1, dependency.expression);
  }
};

module.exports = ConstDependency;
"#;

const WEBPACK_PARSER_HELPERS_JS: &str = r#"
const ConstDependency = require("../dependencies/core/ConstDependency");

exports.toConstantDependency = (parser, value, runtimeRequirements) =>
  function constDependency(expr) {
    const dep = new ConstDependency(value, expr.range, runtimeRequirements);
    dep.loc = expr.loc;
    parser.state.module.addPresentationalDependency(dep);
    return true;
  };
"#;

const WEBPACK_DEFINE_PLUGIN_PARENT_JS: &str = r#"
const { toConstantDependency } = require("../javascript/JavascriptParserHelpers");

const toCode = (code, parser, valueCacheVersions, key, runtimeTemplate, asiSafe) => {
  const transformToCode = () => {
    if (code === null) {
      return "null";
    }
    if (code === undefined) {
      return "undefined";
    }
    if (Object.is(code, -0)) {
      return "-0";
    }
    if (code instanceof RegExp && code.toString) {
      return code.toString();
    }
    if (typeof code === "function" && code.toString) {
      return `(${code.toString()})`;
    }
    if (typeof code === "object") {
      return "{}";
    }
    if (typeof code === "bigint") {
      return `${code}n`;
    }
    return `${code}`;
  };
  const strCode = transformToCode();
  if (valueCacheVersions && key) {
    valueCacheVersions.set(key, strCode);
  }
  return strCode;
};

class DefinePlugin {
  constructor(definitions) {
    this.definitions = definitions;
  }

  apply(compiler) {
    const definitions = this.definitions;
    compiler.hooks.compilation.tap("DefinePlugin", (parser, valueCacheVersions, runtimeTemplate) => {
      for (const key of Object.keys(definitions)) {
        const code = definitions[key];
        parser.hooks.expression.for(key).tap("DefinePlugin", (expr) => {
          const strCode = toCode(
            code,
            parser,
            valueCacheVersions,
            key,
            runtimeTemplate,
            !parser.isAsiPosition(expr.range[0])
          );
          return toConstantDependency(parser, strCode, null)(expr);
        });
      }
    });
  }
}

module.exports = DefinePlugin;
"#;

const WEBPACK_DEFINE_PLUGIN_FIX_JS: &str = r#"
const { toConstantDependency } = require("../javascript/JavascriptParserHelpers");

const wrapExpression = (code, asiSafe) =>
  asiSafe === null ? code : asiSafe === false ? `;(${code})` : `(${code})`;

const toCode = (code, parser, valueCacheVersions, key, runtimeTemplate, asiSafe) => {
  const transformToCode = () => {
    if (code === null) {
      return "null";
    }
    if (code === undefined) {
      return wrapExpression("void 0", asiSafe);
    }
    if (Object.is(code, -0)) {
      return "-0";
    }
    if (typeof code === "number" && !Number.isFinite(code)) {
      return wrapExpression(
        Number.isNaN(code) ? "0/0" : code > 0 ? "1/0" : "-1/0",
        asiSafe
      );
    }
    if (code instanceof RegExp && code.toString) {
      return code.toString();
    }
    if (typeof code === "function" && code.toString) {
      return `(${code.toString()})`;
    }
    if (typeof code === "object") {
      return "{}";
    }
    if (typeof code === "bigint") {
      return `${code}n`;
    }
    return `${code}`;
  };
  const strCode = transformToCode();
  if (valueCacheVersions && key) {
    valueCacheVersions.set(key, strCode);
  }
  return strCode;
};

class DefinePlugin {
  constructor(definitions) {
    this.definitions = definitions;
  }

  apply(compiler) {
    const definitions = this.definitions;
    compiler.hooks.compilation.tap("DefinePlugin", (parser, valueCacheVersions, runtimeTemplate) => {
      for (const key of Object.keys(definitions)) {
        const code = definitions[key];
        parser.hooks.expression.for(key).tap("DefinePlugin", (expr) => {
          const strCode = toCode(
            code,
            parser,
            valueCacheVersions,
            key,
            runtimeTemplate,
            !parser.isAsiPosition(expr.range[0])
          );
          return toConstantDependency(parser, strCode, null)(expr);
        });
      }
    });
  }
}

module.exports = DefinePlugin;
"#;

fn setup_webpack_dir(define_plugin_src: &str) -> TempDir {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"define-capture-fixture","private":true}"#);
    write(td.path(), "lib/dependencies/core/ConstDependency.js", WEBPACK_CONST_DEP_JS);
    write(td.path(), "lib/javascript/JavascriptParserHelpers.js", WEBPACK_PARSER_HELPERS_JS);
    write(td.path(), "lib/define/DefinePlugin.js", define_plugin_src);
    td
}

fn find_case<'a>(doc: &'a Value, fn_name: &str) -> &'a Value {
    doc["cases"]
        .as_array()
        .expect("cases array")
        .iter()
        .find(|c| c["interactive"]["fn_name"].as_str() == Some(fn_name))
        .unwrap_or_else(|| panic!("missing case for `{fn_name}` in {doc}"))
}

#[test]
fn webpack_parent_proves_144_of_216_and_emits_default_cli_finding() {
    let td = setup_webpack_dir(WEBPACK_DEFINE_PLUGIN_PARENT_JS);

    let doc = run_proof_study(td.path(), "captured-constant", None);
    let case = find_case(&doc, "toCode");
    assert_eq!(case["status"], "witness", "{case}");
    assert_eq!(case["interactive"]["total_decisions"], 216);
    assert_eq!(case["interactive"]["failing_decisions"], 144);
    assert_eq!(case["interactive"]["per_constant_failures"]["undefined"], 36);
    assert_eq!(case["interactive"]["per_constant_failures"]["NaN"], 36);
    assert_eq!(case["interactive"]["per_constant_failures"]["+Infinity"], 36);
    assert_eq!(case["interactive"]["per_constant_failures"]["-Infinity"], 36);
    assert_eq!(case["interactive"]["witness"]["constant"], "+Infinity");
    assert_eq!(case["interactive"]["witness"]["snippet"], "function f(Infinity) { return K }");
    assert_eq!(case["interactive"]["witness"]["call"], "f(0)");
    assert_eq!(case["interactive"]["witness"]["actual"], "0");
    assert_eq!(case["interactive"]["witness"]["expected"], "+Infinity");

    // Default CLI (zero extra flags) emits `captured-generated-constant` as P1 and round-trips across formats + 1 vs 4 threads.
    let (exit, findings) = default_cli_proof_findings(td.path(), "captured-generated-constant", None);
    assert_eq!(exit, 1, "P1 proof rule must fail default scan");
    assert_eq!(findings.len(), 1, "expected 1 finding: {findings:?}");
    assert_eq!(findings[0]["priority"], "P1");
    assert_eq!(findings[0]["path"], "lib/define/DefinePlugin.js");
    assert!(findings[0]["message"].as_str().unwrap().contains("Infinity"), "finding: {}", findings[0]);

    assert_default_cli_proof_rule_roundtrip(td.path(), "captured-generated-constant", None);
}

#[test]
fn webpack_fix_void1_control_and_diff_contrast_score_zero() {
    // 1. Canonical fix (`void 0`, `0/0`, `1/0`, `-1/0`): 0 / 216 and 0 CLI findings.
    let td_fix = setup_webpack_dir(WEBPACK_DEFINE_PLUGIN_FIX_JS);
    let doc = run_proof_study(td_fix.path(), "captured-constant", None);
    let case = find_case(&doc, "toCode");
    assert_eq!(case["status"], "exhaustive_within_scope", "{case}");
    assert_eq!(case["interactive"]["total_decisions"], 216);
    assert_eq!(case["interactive"]["failing_decisions"], 0);
    assert_eq!(case["interactive"]["per_constant_failures"]["undefined"], 0);
    assert_eq!(case["interactive"]["per_constant_failures"]["NaN"], 0);
    assert_eq!(case["interactive"]["per_constant_failures"]["+Infinity"], 0);
    assert_eq!(case["interactive"]["per_constant_failures"]["-Infinity"], 0);

    let (_, findings) = default_cli_proof_findings(td_fix.path(), "captured-generated-constant", None);
    assert!(findings.is_empty(), "fix must emit 0 CLI findings: {findings:?}");

    // 2. Safe `void 1` control: 0 / 216 and 0 CLI findings.
    let void1_src = WEBPACK_DEFINE_PLUGIN_FIX_JS.replace("wrapExpression(\"void 0\", asiSafe)", "wrapExpression(\"void 1\", asiSafe)");
    let td_void1 = setup_webpack_dir(&void1_src);
    let doc_v1 = run_proof_study(td_void1.path(), "captured-constant", None);
    let case_v1 = find_case(&doc_v1, "toCode");
    assert_eq!(case_v1["status"], "exhaustive_within_scope", "{case_v1}");
    assert_eq!(case_v1["interactive"]["failing_decisions"], 0);

    let (_, findings_v1) = default_cli_proof_findings(td_void1.path(), "captured-generated-constant", None);
    assert!(findings_v1.is_empty(), "void 1 control must emit 0 CLI findings: {findings_v1:?}");

    // 3. `--diff` contrast: parent (144) -> fix (0).
    let td_diff = repo(&[
        ("package.json", r#"{"name":"define-diff","private":true}"#),
        ("lib/dependencies/core/ConstDependency.js", WEBPACK_CONST_DEP_JS),
        ("lib/javascript/JavascriptParserHelpers.js", WEBPACK_PARSER_HELPERS_JS),
        ("lib/define/DefinePlugin.js", WEBPACK_DEFINE_PLUGIN_PARENT_JS),
    ]);
    write(td_diff.path(), "lib/define/DefinePlugin.js", WEBPACK_DEFINE_PLUGIN_FIX_JS);
    commit(td_diff.path(), "fix: emit capture-free constants");

    let diff_doc = run_proof_study(td_diff.path(), "captured-constant", Some("main..HEAD"));
    let diff_case = find_case(&diff_doc, "toCode");
    assert_eq!(diff_case["status"], "exhaustive_within_scope", "{diff_case}");
    assert_eq!(diff_case["interactive"]["diff"]["base_failing"], 144);
    assert_eq!(diff_case["interactive"]["diff"]["head_failing"], 0);
    assert_eq!(diff_case["interactive"]["diff"]["total_decisions"], 216);
}

#[test]
fn broken_mutations_catch_bare_nan_36_and_swapped_neg_infinity_54() {
    // 1. Bare `NaN` only: 36 / 216 failures.
    let bare_nan_src = WEBPACK_DEFINE_PLUGIN_FIX_JS.replace("? \"0/0\" : code > 0", "? \"NaN\" : code > 0");
    let td_nan = setup_webpack_dir(&bare_nan_src);
    let doc_nan = run_proof_study(td_nan.path(), "captured-constant", None);
    let case_nan = find_case(&doc_nan, "toCode");
    assert_eq!(case_nan["status"], "witness", "{case_nan}");
    assert_eq!(case_nan["interactive"]["failing_decisions"], 36);
    assert_eq!(case_nan["interactive"]["per_constant_failures"]["undefined"], 0);
    assert_eq!(case_nan["interactive"]["per_constant_failures"]["NaN"], 36);
    assert_eq!(case_nan["interactive"]["per_constant_failures"]["+Infinity"], 0);
    assert_eq!(case_nan["interactive"]["per_constant_failures"]["-Infinity"], 0);
    assert_eq!(case_nan["interactive"]["witness"]["constant"], "NaN");

    let (exit_nan, findings_nan) = default_cli_proof_findings(td_nan.path(), "captured-generated-constant", None);
    assert_eq!(exit_nan, 1);
    assert_eq!(findings_nan.len(), 1, "{findings_nan:?}");

    // 2. Swapped `+1/0` for `-Infinity`: 54 / 216 failures including 27 signed-zero (-0 vs +0) reciprocal mismatches.
    let swapped_src = WEBPACK_DEFINE_PLUGIN_FIX_JS.replace("? \"1/0\" : \"-1/0\"", "? \"1/0\" : \"1/0\"");
    let td_swap = setup_webpack_dir(&swapped_src);
    let doc_swap = run_proof_study(td_swap.path(), "captured-constant", None);
    let case_swap = find_case(&doc_swap, "toCode");
    assert_eq!(case_swap["status"], "witness", "{case_swap}");
    assert_eq!(case_swap["interactive"]["failing_decisions"], 54);
    assert_eq!(case_swap["interactive"]["per_constant_failures"]["undefined"], 0);
    assert_eq!(case_swap["interactive"]["per_constant_failures"]["NaN"], 0);
    assert_eq!(case_swap["interactive"]["per_constant_failures"]["+Infinity"], 0);
    assert_eq!(case_swap["interactive"]["per_constant_failures"]["-Infinity"], 54);
    assert_eq!(case_swap["interactive"]["signed_zero_mismatches"], 27);
    assert_eq!(case_swap["interactive"]["witness"]["constant"], "-Infinity");
    assert_eq!(case_swap["interactive"]["witness"]["actual"], "+Infinity");
    assert_eq!(case_swap["interactive"]["witness"]["expected"], "-Infinity");

    let (exit_swap, findings_swap) = default_cli_proof_findings(td_swap.path(), "captured-generated-constant", None);
    assert_eq!(exit_swap, 1);
    assert_eq!(findings_swap.len(), 1, "{findings_swap:?}");
}

#[test]
fn renamed_files_and_identifiers_preserve_exact_counts_in_esm_ts() {
    let patch_ts = r#"
export interface MutableBuffer {
  replace(from: number, to: number, text: string): void;
}

export class RangePatch {
  readonly span: [number, number];
  readonly snippet: string;

  constructor(span: [number, number], snippet: string) {
    this.span = span;
    this.snippet = snippet;
  }

  apply(buf: MutableBuffer): void {
    buf.replace(this.span[0], this.span[1] - 1, this.snippet);
  }
}
"#;

    let bridge_ts = r#"
import { RangePatch } from './rangePatch';

export function attachPatch(host: { push(p: RangePatch): void }, snippet: string) {
  return (node: { bounds: [number, number] }) => {
    host.push(new RangePatch(node.bounds, snippet));
  };
}
"#;

    let emitter_parent_ts = r#"
import { attachPatch } from './bridge';

function encodePrimitive(val: unknown): string {
  if (val === null) return 'null';
  if (val === undefined) return 'undefined';
  if (Object.is(val, -0)) return '-0';
  return String(val);
}

export function rewriteConstant(host: { push(p: unknown): void }, node: { bounds: [number, number] }, val: unknown) {
  const rendered = encodePrimitive(val);
  return attachPatch(host, rendered)(node);
}
"#;

    let emitter_fix_ts = r#"
import { attachPatch } from './bridge';

function encodePrimitive(val: unknown): string {
  if (val === null) return 'null';
  if (val === undefined) return '(void 0)';
  if (Object.is(val, -0)) return '-0';
  if (typeof val === 'number' && !Number.isFinite(val)) {
    if (Number.isNaN(val)) return '(0/0)';
    return val > 0 ? '(1/0)' : '(-1/0)';
  }
  return String(val);
}

export function rewriteConstant(host: { push(p: unknown): void }, node: { bounds: [number, number] }, val: unknown) {
  const rendered = encodePrimitive(val);
  return attachPatch(host, rendered)(node);
}
"#;

    let td_parent = TempDir::new().unwrap();
    write(td_parent.path(), "package.json", r#"{"name":"renamed-esm","private":true,"type":"module"}"#);
    write(td_parent.path(), "src/compiler/rangePatch.ts", patch_ts);
    write(td_parent.path(), "src/compiler/bridge.ts", bridge_ts);
    write(td_parent.path(), "src/compiler/serializer.ts", emitter_parent_ts);

    let doc_p = run_proof_study(td_parent.path(), "captured-constant", None);
    let case_p = find_case(&doc_p, "encodePrimitive");
    assert_eq!(case_p["status"], "witness", "{case_p}");
    assert_eq!(case_p["interactive"]["failing_decisions"], 144);
    assert_eq!(case_p["interactive"]["per_constant_failures"]["+Infinity"], 36);
    assert_eq!(case_p["interactive"]["witness"]["constant"], "+Infinity");

    let (exit_p, findings_p) = default_cli_proof_findings(td_parent.path(), "captured-generated-constant", None);
    assert_eq!(exit_p, 1);
    assert_eq!(findings_p.len(), 1, "{findings_p:?}");
    assert_eq!(findings_p[0]["path"], "src/compiler/serializer.ts");

    let td_fix = TempDir::new().unwrap();
    write(td_fix.path(), "package.json", r#"{"name":"renamed-esm-ok","private":true,"type":"module"}"#);
    write(td_fix.path(), "src/compiler/rangePatch.ts", patch_ts);
    write(td_fix.path(), "src/compiler/bridge.ts", bridge_ts);
    write(td_fix.path(), "src/compiler/serializer.ts", emitter_fix_ts);

    let doc_f = run_proof_study(td_fix.path(), "captured-constant", None);
    let case_f = find_case(&doc_f, "encodePrimitive");
    assert_eq!(case_f["status"], "exhaustive_within_scope", "{case_f}");
    assert_eq!(case_f["interactive"]["failing_decisions"], 0);

    let (_, findings_f) = default_cli_proof_findings(td_fix.path(), "captured-generated-constant", None);
    assert!(findings_f.is_empty(), "{findings_f:?}");
}

#[test]
fn direct_range_replace_and_ast_splice_sinks_are_proved() {
    let direct_src = r#"
function serializeConst(v: unknown): string {
  switch (typeof v) {
    case 'undefined':
      return 'undefined';
    case 'number':
      return '' + v;
    default:
      return JSON.stringify(v);
  }
}

export function injectConst(buf: { overwrite(s: number, e: number, t: string): void }, start: number, end: number, val: unknown) {
  const snippet = serializeConst(val);
  buf.overwrite(start, end, snippet);
}
"#;

    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"direct-sink","private":true,"type":"module"}"#);
    write(td.path(), "src/bundler.ts", direct_src);

    let doc = run_proof_study(td.path(), "captured-constant", None);
    let case = find_case(&doc, "serializeConst");
    assert_eq!(case["status"], "witness", "{case}");
    assert_eq!(case["interactive"]["failing_decisions"], 144);

    let (exit, findings) = default_cli_proof_findings(td.path(), "captured-generated-constant", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1, "{findings:?}");
}

#[test]
fn unknown_blockers_emit_zero_cli_findings() {
    // 1. Raw user-supplied code strings (`runtimeValue` / raw JS snippet) feeding ConstDependency -> Unknown, 0 CLI findings.
    let raw_code_plugin = r#"
const { toConstantDependency } = require("../javascript/JavascriptParserHelpers");

function passRawSnippet(runtimeValue, parser) {
  return runtimeValue.exec(parser);
}

class RawDefinePlugin {
  apply(parser, runtimeValue, expr) {
    const raw = passRawSnippet(runtimeValue, parser);
    return toConstantDependency(parser, raw, null)(expr);
  }
}

module.exports = RawDefinePlugin;
"#;
    let td_raw = setup_webpack_dir(raw_code_plugin);
    let doc_raw = run_proof_study(td_raw.path(), "captured-constant", None);
    let cases_raw = doc_raw["cases"].as_array().expect("cases array");
    assert!(!cases_raw.is_empty(), "expected Unknown blocker case for raw code snippet: {doc_raw}");
    assert!(cases_raw.iter().all(|c| c["status"] == "unknown"), "raw snippet must remain Unknown: {doc_raw}");
    let (_, findings_raw) = default_cli_proof_findings(td_raw.path(), "captured-generated-constant", None);
    assert!(findings_raw.is_empty(), "raw code snippet must emit 0 CLI findings: {findings_raw:?}");

    // 2. Emitter with NO expression-replacement sink -> Unknown, 0 CLI findings.
    let no_sink_src = r#"
export function formatDiagnosticValue(v: unknown): string {
  if (v === null) return 'null';
  if (v === undefined) return 'undefined';
  if (Object.is(v, -0)) return '-0';
  return `${v}`;
}
"#;
    let td_no_sink = TempDir::new().unwrap();
    write(td_no_sink.path(), "package.json", r#"{"name":"no-sink","private":true,"type":"module"}"#);
    write(td_no_sink.path(), "src/format.ts", no_sink_src);

    let doc_no_sink = run_proof_study(td_no_sink.path(), "captured-constant", None);
    let case_no_sink = find_case(&doc_no_sink, "formatDiagnosticValue");
    assert_eq!(case_no_sink["status"], "unknown", "{case_no_sink}");
    assert!(case_no_sink["unknown_reason"].as_str().unwrap_or("").contains("sink"), "expected no-sink reason: {case_no_sink}");
    let (_, findings_no_sink) = default_cli_proof_findings(td_no_sink.path(), "captured-generated-constant", None);
    assert!(findings_no_sink.is_empty(), "no-sink emitter must emit 0 CLI findings: {findings_no_sink:?}");

    // 3. Dynamic `eval` in emitter -> Unknown, 0 CLI findings.
    let eval_plugin = r#"
const { toConstantDependency } = require("../javascript/JavascriptParserHelpers");

function emitViaEval(code) {
  if (code === undefined) {
    eval("1");
    return "undefined";
  }
  return String(code);
}

exports.run = (parser, expr, code) => {
  const out = emitViaEval(code);
  return toConstantDependency(parser, out, null)(expr);
};
"#;
    let td_eval = setup_webpack_dir(eval_plugin);
    let doc_eval = run_proof_study(td_eval.path(), "captured-constant", None);
    let case_eval = find_case(&doc_eval, "emitViaEval");
    assert_eq!(case_eval["status"], "unknown", "{case_eval}");
    let (_, findings_eval) = default_cli_proof_findings(td_eval.path(), "captured-generated-constant", None);
    assert!(findings_eval.is_empty(), "eval emitter must emit 0 CLI findings: {findings_eval:?}");

    // 4. Shadowed `Number` intrinsic in emitter file -> Unknown, 0 CLI findings.
    let shadowed_plugin = format!("const Number = {{ isFinite: () => true, isNaN: () => false }};\n{WEBPACK_DEFINE_PLUGIN_PARENT_JS}");
    let td_shadow = setup_webpack_dir(&shadowed_plugin);
    let doc_shadow = run_proof_study(td_shadow.path(), "captured-constant", None);
    let case_shadow = find_case(&doc_shadow, "toCode");
    assert_eq!(case_shadow["status"], "unknown", "{case_shadow}");
    let (_, findings_shadow) = default_cli_proof_findings(td_shadow.path(), "captured-generated-constant", None);
    assert!(findings_shadow.is_empty(), "shadowed intrinsic must emit 0 CLI findings: {findings_shadow:?}");
}
