//! End-to-end integration tests for `schema-length-unit-drift` (Astra Round 15 #2):
//! - Default-ON P1 detection on Zod-shape parent (`3,884 / 24,024` wrong decisions:
//!   `547/4,004` max + `547/4,004` min + `848/4,004` exact × 2 routes `{runtime, compiled}`,
//!   shortest witness `"😀"` failing `maxLength: 1`),
//! - Repaired tree (`0 / 24,024` -> `0` findings), `U > B - 1` safe integer spelling (`0 / 24,024`),
//!   broken runtime minimum `U > B` (`602` failures), and broken compiled template only (`301` failures),
//! - Full 3-file Judge + independent symbolic `2,376`-trace consolidation refactor on repaired tree
//!   (original AND completely renamed tree, idempotent, 0 Judge regressions, 0/2,376 trace diffs),
//! - Rejection of all 3 same-type broken mutations (`1.5B` -> `43/2,376` (`12` result + `31` scan-only),
//!   `3B` -> `43/2,376` (`0` result + `43` scan-only), strict `>` -> `71/2,376` (`50` result + `21` scan-only))
//!   plus extra init call, forwarding `units`, and fallback `0`,
//! - Abstention on byte-limit, explicit UTF-16 quota, grapheme-limit, normalization, and array-only controls,
//! - 1-vs-4 thread CLI determinism.

mod support;

use slopzero::config::{Filters, Policy};
use slopzero::front::rewrite::length_unit::{
    LengthUnitProofError, synthesize_length_unit_plan, verify_composed_patch, verify_length_unit_equivalence,
};
use slopzero::output::Sort;
use slopzero::rules::length_unit::detect;
use slopzero::snapshot::Snapshot;
use slopzero::targets::Extents;
use slopzero::{diff, impact, plan, program, targets, view};
use support::{assert_default_cli_proof_rule_roundtrip, default_cli_proof_findings, write};
use tempfile::TempDir;

const PKG_JSON: &str = r#"{
  "name": "zod-shape",
  "type": "module",
  "exports": {
    ".": "./src/v4/core/index.ts"
  }
}
"#;

const TSCONFIG_JSON: &str = r#"{
  "compilerOptions": {
    "target": "ES2022",
    "module": "ESNext",
    "moduleResolution": "Bundler",
    "allowImportingTsExtensions": true,
    "strict": true,
    "noEmit": true
  },
  "include": ["src/**/*.ts"]
}
"#;

const UTIL_TS: &str = r#"export function codePointLength(str: string): number {
  const len = str.length;
  let count = len;
  for (let i = 0; i < len - 1; i++) {
    if ((str.charCodeAt(i) & 0xfc00) === 0xd800 && (str.charCodeAt(i + 1) & 0xfc00) === 0xdc00) {
      count--;
      i++;
    }
  }
  return count;
}
"#;

const DOC_TS: &str = r#"export class Doc {
  lines: string[] = [];
  private seq = 0;
  write(line: string): void {
    this.lines.push(line);
  }
  var(prefix: string): string {
    this.seq += 1;
    return `${prefix}_${this.seq}`;
  }
}
"#;

const JSON_SCHEMA_TS: &str = r#"export interface StringBag {
  minimum?: number;
  maximum?: number;
}

export interface StringSchemaNode {
  _zod: {
    bag: StringBag;
  };
}

export interface JsonStringSchema {
  type?: string;
  minLength?: number;
  maxLength?: number;
}

export const stringProcessor = (schema: StringSchemaNode, json: JsonStringSchema): void => {
  json.type = "string";
  const { minimum, maximum } = schema._zod.bag;
  if (typeof minimum === "number") json.minLength = minimum;
  if (typeof maximum === "number") json.maxLength = maximum;
};
"#;

#[derive(Clone, Copy)]
enum RuntimeMode {
    ParentRawUtf16,
    FixedCanonical,
    SafeIntegerMin,
    BrokenRuntimeMin,
}

#[derive(Clone, Copy)]
enum CompiledMode {
    ParentRawUtf16,
    FixedCanonical,
    BrokenCompiledMin,
}

fn checks_ts(mode: RuntimeMode) -> String {
    match mode {
        RuntimeMode::ParentRawUtf16 => r#"export interface ParsePayload<T = string | unknown[]> {
  value: T;
  issues: Array<{ code: string; bound: number }>;
}

export interface CheckInst<T = string | unknown[]> {
  _zod: {
    check: (payload: ParsePayload<T>) => void;
  };
}

export interface MaxLengthDef {
  readonly check: "max_length";
  readonly maximum: number;
}

export interface MinLengthDef {
  readonly check: "min_length";
  readonly minimum: number;
}

export interface ExactLengthDef {
  readonly check: "length_equals";
  readonly length: number;
}

export function initMaxLength(inst: CheckInst, def: MaxLengthDef): void {
  inst._zod.check = (payload) => {
    const input = payload.value;
    const len = input.length;
    if (len <= def.maximum) return;
    payload.issues.push({ code: "too_big", bound: def.maximum });
  };
}

export function initMinLength(inst: CheckInst, def: MinLengthDef): void {
  inst._zod.check = (payload) => {
    const input = payload.value;
    const len = input.length;
    if (len >= def.minimum) return;
    payload.issues.push({ code: "too_small", bound: def.minimum });
  };
}

export function initExactLength(inst: CheckInst, def: ExactLengthDef): void {
  inst._zod.check = (payload) => {
    const input = payload.value;
    const len = input.length;
    if (len === def.length) return;
    const tooBig = len > def.length;
    payload.issues.push({ code: tooBig ? "too_big" : "too_small", bound: def.length });
  };
}
"#
        .to_string(),
        RuntimeMode::FixedCanonical | RuntimeMode::SafeIntegerMin | RuntimeMode::BrokenRuntimeMin => {
            let min_guard = match mode {
                RuntimeMode::FixedCanonical => "units >= def.minimum && units < def.minimum * 2",
                RuntimeMode::SafeIntegerMin => "units > def.minimum - 1 && units < def.minimum * 2",
                RuntimeMode::BrokenRuntimeMin => "units > def.minimum && units < def.minimum * 2",
                RuntimeMode::ParentRawUtf16 => unreachable!(),
            };
            format!(
                r#"import * as util from "./util.ts";

export interface ParsePayload<T = string | unknown[]> {{
  value: T;
  issues: Array<{{ code: string; bound: number }}>;
}}

export interface CheckInst<T = string | unknown[]> {{
  _zod: {{
    check: (payload: ParsePayload<T>) => void;
  }};
}}

export interface MaxLengthDef {{
  readonly check: "max_length";
  readonly maximum: number;
}}

export interface MinLengthDef {{
  readonly check: "min_length";
  readonly minimum: number;
}}

export interface ExactLengthDef {{
  readonly check: "length_equals";
  readonly length: number;
}}

export function initMaxLength(inst: CheckInst, def: MaxLengthDef): void {{
  inst._zod.check = (payload) => {{
    const input = payload.value;
    const units = input.length;
    const len = typeof input === "string" && units > def.maximum ? util.codePointLength(input) : units;
    if (len <= def.maximum) return;
    payload.issues.push({{ code: "too_big", bound: def.maximum }});
  }};
}}

export function initMinLength(inst: CheckInst, def: MinLengthDef): void {{
  inst._zod.check = (payload) => {{
    const input = payload.value;
    const units = input.length;
    const len = typeof input === "string" && {min_guard} ? util.codePointLength(input) : units;
    if (len >= def.minimum) return;
    payload.issues.push({{ code: "too_small", bound: def.minimum }});
  }};
}}

export function initExactLength(inst: CheckInst, def: ExactLengthDef): void {{
  inst._zod.check = (payload) => {{
    const input = payload.value;
    const units = input.length;
    const len = typeof input === "string" && units >= def.length && units <= def.length * 2 ? util.codePointLength(input) : units;
    if (len === def.length) return;
    const tooBig = len > def.length;
    payload.issues.push({{ code: tooBig ? "too_big" : "too_small", bound: def.length }});
  }};
}}
"#
            )
        }
    }
}

fn compile_ts(mode: CompiledMode) -> String {
    match mode {
        CompiledMode::ParentRawUtf16 => r#"import type { ExactLengthDef, MaxLengthDef, MinLengthDef, ParsePayload } from "./checks.ts";
import type { Doc } from "./doc.ts";

export type LengthDef = MaxLengthDef | MinLengthDef | ExactLengthDef;

export function runWithFastPath(
  payload: ParsePayload<string>,
  compiled: (value: string) => string | symbol,
  fallback: (payload: ParsePayload<string>) => ParsePayload<string>,
  failSentinel: symbol,
): ParsePayload<string> {
  const fast = compiled(payload.value);
  if (fast !== failSentinel) {
    payload.value = fast as string;
    return payload;
  }
  return fallback(payload);
}

export function emitLengthCheck(
  doc: Doc,
  def: LengthDef,
  currentAccessor: string,
  registerConstant: (value: number, label: string) => string,
  failToken: string,
): void {
  switch (def.check) {
    case "max_length": {
      doc.write(`if (${currentAccessor}.length > ${registerConstant(def.maximum, "max")}) return ${failToken};`);
      break;
    }
    case "min_length": {
      doc.write(`if (${currentAccessor}.length < ${registerConstant(def.minimum, "min")}) return ${failToken};`);
      break;
    }
    case "length_equals": {
      doc.write(`if (${currentAccessor}.length !== ${registerConstant(def.length, "len")}) return ${failToken};`);
      break;
    }
  }
}
"#
        .to_string(),
        CompiledMode::FixedCanonical | CompiledMode::BrokenCompiledMin => {
            let min_cmp = match mode {
                CompiledMode::FixedCanonical => ">=",
                CompiledMode::BrokenCompiledMin => ">",
                CompiledMode::ParentRawUtf16 => unreachable!(),
            };
            format!(
                r#"import type {{ ExactLengthDef, MaxLengthDef, MinLengthDef, ParsePayload }} from "./checks.ts";
import type {{ Doc }} from "./doc.ts";

export type LengthDef = MaxLengthDef | MinLengthDef | ExactLengthDef;

export function runWithFastPath(
  payload: ParsePayload<string>,
  compiled: (value: string) => string | symbol,
  fallback: (payload: ParsePayload<string>) => ParsePayload<string>,
  failSentinel: symbol,
): ParsePayload<string> {{
  const fast = compiled(payload.value);
  if (fast !== failSentinel) {{
    payload.value = fast as string;
    return payload;
  }}
  return fallback(payload);
}}

export function emitLengthCheck(
  doc: Doc,
  def: LengthDef,
  currentAccessor: string,
  codePointLengthVar: string,
  registerConstant: (value: number, label: string) => string,
  failToken: string,
): void {{
  const emitLengthVar = (guard: string) => {{
    const lenVar = doc.var("len");
    doc.write(
      `const ${{lenVar}} = typeof ${{currentAccessor}} === "string" && ${{guard}} ? ${{codePointLengthVar}}(${{currentAccessor}}) : ${{currentAccessor}}.length;`,
    );
    return lenVar;
  }};

  switch (def.check) {{
    case "max_length": {{
      const max = registerConstant(def.maximum, "max");
      const lenVar = emitLengthVar(`${{currentAccessor}}.length > ${{max}}`);
      doc.write(`if (${{lenVar}} > ${{max}}) return ${{failToken}};`);
      break;
    }}
    case "min_length": {{
      const min = registerConstant(def.minimum, "min");
      const lenVar = emitLengthVar(`${{currentAccessor}}.length {min_cmp} ${{min}} && ${{currentAccessor}}.length < ${{def.minimum * 2}}`);
      doc.write(`if (${{lenVar}} < ${{min}}) return ${{failToken}};`);
      break;
    }}
    case "length_equals": {{
      const len = registerConstant(def.length, "len");
      const lenVar = emitLengthVar(`${{currentAccessor}}.length >= ${{len}} && ${{currentAccessor}}.length <= ${{def.length * 2}}`);
      doc.write(`if (${{lenVar}} !== ${{len}}) return ${{failToken}};`);
      break;
    }}
  }}
}}
"#
            )
        }
    }
}

fn build_zod_tree(rt_mode: RuntimeMode, comp_mode: CompiledMode) -> Vec<(String, String)> {
    let index = r#"export { initExactLength, initMaxLength, initMinLength } from "./checks.ts";
export { emitLengthCheck, runWithFastPath } from "./compile.ts";
export { Doc } from "./doc.ts";
export { stringProcessor } from "./json-schema-processors.ts";
export { codePointLength } from "./util.ts";
"#;
    vec![
        ("package.json".to_string(), PKG_JSON.to_string()),
        ("tsconfig.json".to_string(), TSCONFIG_JSON.to_string()),
        ("src/v4/core/util.ts".to_string(), UTIL_TS.to_string()),
        ("src/v4/core/doc.ts".to_string(), DOC_TS.to_string()),
        ("src/v4/core/json-schema-processors.ts".to_string(), JSON_SCHEMA_TS.to_string()),
        ("src/v4/core/checks.ts".to_string(), checks_ts(rt_mode)),
        ("src/v4/core/compile.ts".to_string(), compile_ts(comp_mode)),
        ("src/v4/core/index.ts".to_string(), index.to_string()),
    ]
}

fn rename_zod_tree(files: &[(String, String)]) -> Vec<(String, String)> {
    let repls = [
        ("./checks.ts", "./validators.ts"),
        ("./compile.ts", "./codegen.ts"),
        ("./util.ts", "./scalars.ts"),
        ("./json-schema-processors.ts", "./schema-emit.ts"),
        ("codePointLengthVar", "scalarCounterRef"),
        ("codePointLength", "countScalars"),
        ("currentAccessor", "exprRef"),
        ("def.maximum", "spec.upperCap"),
        ("def.minimum", "spec.lowerFloor"),
        ("def.length", "spec.exactSpan"),
        ("readonly maximum:", "readonly upperCap:"),
        ("readonly minimum:", "readonly lowerFloor:"),
        ("readonly length:", "readonly exactSpan:"),
        ("minimum?: number;", "lowerFloor?: number;"),
        ("maximum?: number;", "upperCap?: number;"),
        ("const { minimum, maximum } = schema._zod.bag;", "const { lowerFloor, upperCap } = schema._zod.bag;"),
        ("typeof minimum === \"number\") json.minLength = minimum;", "typeof lowerFloor === \"number\") json.minLength = lowerFloor;"),
        ("typeof maximum === \"number\") json.maxLength = maximum;", "typeof upperCap === \"number\") json.maxLength = upperCap;"),
        ("def: MaxLengthDef", "spec: MaxLengthDef"),
        ("def: MinLengthDef", "spec: MinLengthDef"),
        ("def: ExactLengthDef", "spec: ExactLengthDef"),
        ("def: LengthDef", "spec: LengthDef"),
        ("def.check", "spec.check"),
        ("util.", "scalars."),
        ("* as util", "* as scalars"),
        ("payload", "ctx"),
        ("input", "val"),
        ("units", "utf16Count"),
    ];
    files
        .iter()
        .map(|(p, t)| {
            let new_p = p
                .replace("checks.ts", "validators.ts")
                .replace("compile.ts", "codegen.ts")
                .replace("util.ts", "scalars.ts")
                .replace("json-schema-processors.ts", "schema-emit.ts");
            let mut new_t = t.clone();
            for (from, to) in repls {
                new_t = new_t.replace(from, to);
            }
            (new_p, new_t)
        })
        .collect()
}

fn run_planner(files: &[(String, String)], only: &[&str]) -> (program::Analysis, plan::Plan) {
    let refs: Vec<(&str, &str)> = files.iter().map(|(p, t)| (p.as_str(), t.as_str())).collect();
    let snapshot = Snapshot::from_texts(&refs);
    let only_owned: Vec<String> = only.iter().map(|s| (*s).to_string()).collect();
    let policy = Policy::load(&snapshot, &Filters { strict: false, only: &only_owned, ignore: &[], allow: None }).unwrap();
    let analysis = program::analyze(&snapshot, &policy).unwrap();
    let raw = analysis.findings.clone();
    let mut reported = diff::full_scan(&analysis.program, analysis.findings.clone(), &policy);
    let model = impact::Model::new(&analysis.program);
    view::arrange(&mut reported, Sort::Priority, &model);
    let impacts: Vec<u64> = reported.iter().map(|r| model.impact(r)).collect();
    let tgts = targets::synthesize(&reported, &impacts, &Extents::of(&analysis.program, |_| true), &snapshot);
    let result = plan::run(&analysis.program, &policy, &reported, &tgts, raw);
    (analysis, result)
}

fn apply_patch_to_files(files: &[(String, String)], patch: &slopzero::plan::patch::Patch) -> Vec<(String, String)> {
    let mut out = files.to_vec();
    for ch in &patch.files {
        if let Some(after) = ch.after.as_deref() {
            if let Some(slot) = out.iter_mut().find(|(p, _)| p == ch.path.as_str()) {
                slot.1 = after.to_string();
            } else {
                out.push((ch.path.as_str().to_string(), after.to_string()));
            }
        }
    }
    out
}

#[test]
fn parent_zod_emits_3884_of_24024_with_emoji_witness_and_refuses_refactor() {
    let files = build_zod_tree(RuntimeMode::ParentRawUtf16, CompiledMode::ParentRawUtf16);
    let (analysis, result) = run_planner(&files, &[]);
    let families = detect(&analysis.program);
    assert_eq!(families.len(), 1, "expected 1 grounded schema-length family");
    let fam = &families[0];

    assert_eq!(fam.proof.total_decisions, 24_024);
    assert_eq!(fam.proof.runtime_failures, [547, 547, 848]);
    assert_eq!(fam.proof.compiled_failures, [547, 547, 848]);
    assert_eq!(fam.proof.total_failures(), 3_884);
    let w = fam.proof.shortest_witness.as_ref().expect("shortest witness");
    assert_eq!(w.input, "😀");
    assert_eq!(w.bound, 1);
    assert_eq!(w.scalar_len, 1);
    assert_eq!(w.utf16_units, 2);

    // Strictly refuses equivalence refactor while the bug is present!
    assert!(!fam.refactor_eligible);
    assert!(synthesize_length_unit_plan(&analysis.program, fam).is_none());
    assert!(
        !result.endstate.patch.files.iter().any(|f| f.path.as_str().contains("length-check")),
        "buggy parent must never receive equivalence refactor"
    );

    // Default `slopzero --format json` (ZERO CLI flags) emits P1 `schema-length-unit-drift`.
    let td = TempDir::new().unwrap();
    for (p, t) in &files {
        write(td.path(), p, t);
    }
    let (exit, findings) = default_cli_proof_findings(td.path(), "schema-length-unit-drift", None);
    assert_eq!(exit, 1, "P1 schema-length-unit-drift must fail default scan");
    assert_eq!(findings.len(), 1, "expected 1 finding: {findings:?}");
    assert_eq!(findings[0]["priority"], "P1");
    let msg = findings[0]["message"].as_str().unwrap();
    assert!(msg.contains("3884/24024"), "msg: {msg}");
    assert!(msg.contains("547/547/848"), "msg: {msg}");
    assert!(msg.contains("😀") && msg.contains("maxLength: 1"), "msg: {msg}");

    // Full default CLI roundtrip (text, JSON, SARIF, HTML, compact HTML) + 1-vs-4 thread determinism!
    assert_default_cli_proof_rule_roundtrip(td.path(), "schema-length-unit-drift", None);
}

#[test]
fn fixed_safe_integer_and_broken_mutations_produce_exact_decision_counts() {
    // 1. Repaired Zod -> 0/24,024 failures and 0 CLI findings.
    let fixed = build_zod_tree(RuntimeMode::FixedCanonical, CompiledMode::FixedCanonical);
    let (analysis_fix, _) = run_planner(&fixed, &["schema-length-unit-drift"]);
    assert_eq!(detect(&analysis_fix.program)[0].proof.total_failures(), 0);
    let td_fix = TempDir::new().unwrap();
    for (p, t) in &fixed {
        write(td_fix.path(), p, t);
    }
    let (_, fix_findings) = default_cli_proof_findings(td_fix.path(), "schema-length-unit-drift", None);
    assert!(fix_findings.is_empty(), "fixed tree must emit 0 schema-length-unit-drift findings: {fix_findings:?}");

    // 2. Safe integer spelling `U > B - 1` -> 0/24,024 failures and 0 CLI findings.
    let safe_int = build_zod_tree(RuntimeMode::SafeIntegerMin, CompiledMode::FixedCanonical);
    let (analysis_safe, _) = run_planner(&safe_int, &["schema-length-unit-drift"]);
    let fam_safe = &detect(&analysis_safe.program)[0];
    assert_eq!(fam_safe.proof.total_decisions, 24_024);
    assert_eq!(fam_safe.proof.total_failures(), 0);

    // 3. Broken runtime minimum `U > B` -> exact 602 failures (301 runtime + 301 compiled fallback).
    let bad_rt = build_zod_tree(RuntimeMode::BrokenRuntimeMin, CompiledMode::FixedCanonical);
    let (analysis_rt, _) = run_planner(&bad_rt, &["schema-length-unit-drift"]);
    let fam_rt = &detect(&analysis_rt.program)[0];
    assert_eq!(fam_rt.proof.total_decisions, 24_024);
    assert_eq!(fam_rt.proof.runtime_failures, [0, 301, 0]);
    assert_eq!(fam_rt.proof.compiled_failures, [0, 301, 0]);
    assert_eq!(fam_rt.proof.total_failures(), 602);
    assert!(!fam_rt.refactor_eligible);
    assert!(synthesize_length_unit_plan(&analysis_rt.program, fam_rt).is_none());

    // 4. Broken compiled minimum template only `U > B` -> exact 301 failures on compiled route only.
    let bad_comp = build_zod_tree(RuntimeMode::FixedCanonical, CompiledMode::BrokenCompiledMin);
    let (analysis_comp, _) = run_planner(&bad_comp, &["schema-length-unit-drift"]);
    let fam_comp = &detect(&analysis_comp.program)[0];
    assert_eq!(fam_comp.proof.total_decisions, 24_024);
    assert_eq!(fam_comp.proof.runtime_failures, [0, 0, 0]);
    assert_eq!(fam_comp.proof.compiled_failures, [0, 301, 0]);
    assert_eq!(fam_comp.proof.total_failures(), 301);
    assert!(!fam_comp.refactor_eligible);
    assert!(synthesize_length_unit_plan(&analysis_comp.program, fam_comp).is_none());
}

#[test]
fn repaired_tree_consolidates_3_files_with_judge_and_independent_2376_oracle_on_original_and_renamed() {
    let original_files = build_zod_tree(RuntimeMode::FixedCanonical, CompiledMode::FixedCanonical);
    let renamed_files = rename_zod_tree(&original_files);

    for (label, files) in [("original", &original_files), ("renamed", &renamed_files)] {
        let (analysis, result) = run_planner(files, &[]);
        let families = detect(&analysis.program);
        assert_eq!(families.len(), 1, "{label}: expected 1 family");
        let fam = &families[0];
        assert_eq!(fam.proof.total_failures(), 0, "{label}: fixed tree must have 0 drift failures");
        assert!(fam.refactor_eligible, "{label}: fixed tree must be refactor-eligible");
        let leaf_path = fam.leaf_path.clone().expect("private sibling leaf must be chosen");
        assert_eq!(leaf_path.as_str(), "src/v4/core/length-check.ts", "{label}");

        // Judge certifies the atomic 3-file consolidation move with 0 regressions and closes the 3 monkey-patch findings!
        assert!(result.endstate.verified_zero_regressions, "{label}: Judge must certify 0 regressions");
        assert!(result.endstate.findings_cured >= 3, "{label}: must close 3 monkey-patch findings");
        let lu_idx = result
            .moves
            .iter()
            .position(|m| matches!(m.mv.proof, slopzero::plan::Proof::Semantic { strategy: "consolidate-length-unit", .. }))
            .expect("expected verified consolidate-length-unit move");
        assert_eq!(
            result.patches[lu_idx].files.len(),
            3,
            "{label}: consolidate-length-unit move must touch exactly 3 files, got {:?}",
            result.patches[lu_idx].files.iter().map(|f| f.path.as_str()).collect::<Vec<_>>()
        );
        assert!(verify_composed_patch(&analysis.program, &result.patches[lu_idx]), "{label}: 3-file move must pass oracle");
        assert!(verify_composed_patch(&analysis.program, &result.endstate.patch), "{label}: composed patch must pass oracle");

        let checks_file = fam.runtime_checks[0].unwrap().file;
        let compile_file = fam.compiled_templates[0].unwrap().file;
        let checks_path = &analysis.program.files[checks_file].path;
        let compile_path = &analysis.program.files[compile_file].path;

        let leaf_text = result.endstate.patch.files.iter().find(|f| f.path == leaf_path).unwrap().after.as_deref().unwrap();
        let checks_after = result.endstate.patch.files.iter().find(|f| f.path == *checks_path).unwrap().after.as_deref().unwrap();
        let compile_after = result.endstate.patch.files.iter().find(|f| f.path == *compile_path).unwrap().after.as_deref().unwrap();

        // 1. Clean 3-file overlay passes independent symbolic + 2,376-trace oracle!
        let verified = verify_length_unit_equivalence(
            &analysis.program,
            &fam.package_dir,
            &leaf_path,
            leaf_text,
            checks_file,
            checks_after,
            compile_file,
            compile_after,
        )
        .unwrap_or_else(|e| panic!("{label}: clean 3-file overlay must pass independent oracle: {e:?}"));
        assert_eq!(verified.guards, 3);
        assert_eq!(verified.total_traces, 2_376);

        // 2. Idempotence: applying the patch and re-running finds 0 remaining refactor sites and 0 drift findings!
        let after_files = apply_patch_to_files(files, &result.endstate.patch);
        let (analysis_after, _) = run_planner(&after_files, &[]);
        for fam_after in detect(&analysis_after.program) {
            assert_eq!(fam_after.proof.total_failures(), 0, "{label}: refactored tree must have 0 drift failures");
            assert!(!fam_after.refactor_eligible, "{label}: refactored tree must not re-trigger consolidation");
            assert!(synthesize_length_unit_plan(&analysis_after.program, &fam_after).is_none());
        }

        // 3. Same-type broken mutation #1: reduce exact upper threshold 2B -> 1.5B => 43/2,376 (12 result + 31 scan-only)!
        let mut_exact = leaf_text.replace("units <= def[key] * 2", "units <= def[key] * 1.5");
        assert_ne!(mut_exact, leaf_text);
        let err_exact = verify_length_unit_equivalence(
            &analysis.program,
            &fam.package_dir,
            &leaf_path,
            &mut_exact,
            checks_file,
            checks_after,
            compile_file,
            compile_after,
        )
        .expect_err("1.5B exact mutation must be rejected");
        assert!(
            matches!(
                err_exact,
                LengthUnitProofError::TraceMismatch {
                    changed_runtime_guards: 1,
                    changed_templates: 0,
                    result_diffs: 12,
                    scan_only_diffs: 31,
                    differing_traces: 43,
                    total_traces: 2_376,
                    ..
                }
            ),
            "{label}: expected 43/2,376 (12+31), got {err_exact:?}"
        );

        // 4. Same-type broken mutation #2: raise minimum upper threshold 2B -> 3B => 43/2,376 (0 result + 43 scan-only)!
        let mut_scan = leaf_text.replace("units < def[key] * 2", "units < def[key] * 3");
        assert_ne!(mut_scan, leaf_text);
        let err_scan = verify_length_unit_equivalence(
            &analysis.program,
            &fam.package_dir,
            &leaf_path,
            &mut_scan,
            checks_file,
            checks_after,
            compile_file,
            compile_after,
        )
        .expect_err("3B minimum scan mutation must be rejected");
        assert!(
            matches!(
                err_scan,
                LengthUnitProofError::TraceMismatch {
                    changed_runtime_guards: 1,
                    changed_templates: 0,
                    result_diffs: 0,
                    scan_only_diffs: 43,
                    differing_traces: 43,
                    total_traces: 2_376,
                    ..
                }
            ),
            "{label}: expected 43/2,376 (0+43), got {err_scan:?}"
        );

        // 5. Same-type broken mutation #3: render strict `>` instead of `>=` => 71/2,376 (50 result + 21 scan-only)!
        let mut_emit = leaf_text.replace("${units} >= ${bound}", "${units} > ${bound}");
        assert_ne!(mut_emit, leaf_text);
        let err_emit = verify_length_unit_equivalence(
            &analysis.program,
            &fam.package_dir,
            &leaf_path,
            &mut_emit,
            checks_file,
            checks_after,
            compile_file,
            compile_after,
        )
        .expect_err("strict > template mutation must be rejected");
        assert!(
            matches!(
                err_emit,
                LengthUnitProofError::TraceMismatch {
                    changed_runtime_guards: 0,
                    changed_templates: 2,
                    result_diffs: 50,
                    scan_only_diffs: 21,
                    differing_traces: 71,
                    total_traces: 2_376,
                    ..
                }
            ),
            "{label}: expected 71/2,376 (50+21), got {err_emit:?}"
        );

        // 6. Extra unsupported helper edits (init call, forwarding units, fallback 0) are blocked!
        for bad_leaf in [
            leaf_text.replace("type Bound =", "sideEffect();\ntype Bound ="),
            leaf_text.replace("finish(payload, input, length);", "finish(payload, input, units);"),
            leaf_text.replace("count(input) : units", "count(input) : 0"),
        ] {
            assert_ne!(bad_leaf, leaf_text);
            assert!(
                verify_length_unit_equivalence(
                    &analysis.program,
                    &fam.package_dir,
                    &leaf_path,
                    &bad_leaf,
                    checks_file,
                    checks_after,
                    compile_file,
                    compile_after,
                )
                .is_err(),
                "{label}: unsupported helper mutation must be rejected"
            );
        }
    }
}

#[test]
fn abstains_cleanly_on_byte_utf16_grapheme_normalization_and_array_only_controls() {
    // Control 1: explicit UTF-16 quota with NO JSON Schema string length producer -> 0 findings.
    let utf16_only =
        vec![("package.json".to_string(), PKG_JSON.to_string()), ("src/quota.ts".to_string(), checks_ts(RuntimeMode::ParentRawUtf16))];
    let (a1, _) = run_planner(&utf16_only, &["schema-length-unit-drift"]);
    assert!(a1.findings.is_empty(), "explicit UTF-16 quota without JSON Schema must abstain");

    // Control 2: byte-limit validator (`Buffer.byteLength` / `TextEncoder`) -> 0 findings.
    let mut byte_limit = build_zod_tree(RuntimeMode::ParentRawUtf16, CompiledMode::ParentRawUtf16);
    byte_limit.iter_mut().find(|(p, _)| p.ends_with("json-schema-processors.ts")).unwrap().1 = r#"
export const stringProcessor = (schema: { _zod: { bag: { maximum?: number } } }, json: { type?: string; maxLength?: number; contentEncoding?: string }): void => {
  json.type = "string";
  json.contentEncoding = "base64";
  const { maximum } = schema._zod.bag;
  if (typeof maximum === "number") json.maxLength = Buffer.byteLength(String(maximum));
};
"#
    .to_string();
    let (a2, _) = run_planner(&byte_limit, &["schema-length-unit-drift"]);
    assert!(a2.findings.is_empty(), "byte-limit contract must abstain");

    // Control 3: grapheme-limit validator (`Intl.Segmenter`) -> 0 findings.
    let mut grapheme_limit = build_zod_tree(RuntimeMode::ParentRawUtf16, CompiledMode::ParentRawUtf16);
    grapheme_limit.iter_mut().find(|(p, _)| p.ends_with("checks.ts")).unwrap().1 = r#"
export function initMaxLength(inst: { _zod: { check: (p: { value: string; issues: unknown[] }) => void } }, def: { maximum: number }): void {
  const seg = new Intl.Segmenter("en", { granularity: "grapheme" });
  inst._zod.check = (payload) => {
    const input = payload.value;
    const len = [...seg.segment(input)].length;
    if (len <= def.maximum) return;
    payload.issues.push({ code: "too_big", bound: def.maximum });
  };
}
"#
    .to_string();
    let (a3, _) = run_planner(&grapheme_limit, &["schema-length-unit-drift"]);
    assert!(a3.findings.is_empty(), "grapheme-limit validator must abstain");

    // Control 4: array-only consumer (`type = "array"` / `Array.isArray(input)`) -> 0 findings.
    let array_only = vec![
        ("package.json".to_string(), PKG_JSON.to_string()),
        (
            "src/array-schema.ts".to_string(),
            r#"export const arrayProcessor = (schema: { _zod: { bag: { maximum?: number; minimum?: number } } }, json: { type?: string; maxItems?: number; minItems?: number }): void => {
  json.type = "array";
  const { minimum, maximum } = schema._zod.bag;
  if (typeof minimum === "number") json.minItems = minimum;
  if (typeof maximum === "number") json.maxItems = maximum;
};
export function initArrayMax(inst: { _zod: { check: (p: { value: unknown[]; issues: unknown[] }) => void } }, def: { maximum: number }): void {
  inst._zod.check = (payload) => {
    const input = payload.value;
    if (!Array.isArray(input)) return;
    const len = input.length;
    if (len <= def.maximum) return;
    payload.issues.push({ code: "too_big", bound: def.maximum });
  };
}
"#
            .to_string(),
        ),
    ];
    let (a4, _) = run_planner(&array_only, &["schema-length-unit-drift"]);
    assert!(a4.findings.is_empty(), "array-only consumer must abstain");

    // Control 5: normalization before length measurement -> 0 findings.
    let mut normalized = build_zod_tree(RuntimeMode::ParentRawUtf16, CompiledMode::ParentRawUtf16);
    normalized.iter_mut().find(|(p, _)| p.ends_with("json-schema-processors.ts")).unwrap().1 = r#"
export const stringProcessor = (schema: { _zod: { bag: { maximum?: number } } }, json: { type?: string; maxLength?: number }): void => {
  json.type = "string";
  const label = "nfc".normalize("NFC");
  if (label && typeof schema._zod.bag.maximum === "number") json.maxLength = schema._zod.bag.maximum;
};
"#
    .to_string();
    let (a5, _) = run_planner(&normalized, &["schema-length-unit-drift"]);
    assert!(a5.findings.is_empty(), "normalized string contract must abstain");
}
