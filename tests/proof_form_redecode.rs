//! End-to-end and library-level proof tests for `form-value-redecode`
//! (Exact WHATWG `application/x-www-form-urlencoded` + ECMAScript `decodeURIComponent` prover).

mod support;

use serde_json::Value;
use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, repo, run_proof_study, write};
use tempfile::TempDir;

const UTILS_TS: &str = r#"
export function hasUriEncodedChars(str: string): boolean {
  const uriEncodedRegex = /%[0-9A-Fa-f]{2}/
  return uriEncodedRegex.test(str)
}
"#;

const QSS_PARENT_TS: &str = r#"
import { hasUriEncodedChars } from './utils'

export function encode(obj: Record<string, any>, pfx?: string): string {
  const normalizedObject = Object.entries(obj).flatMap(([key, value]) => {
    if (Array.isArray(value)) {
      return value.map((v) => [key, String(v)])
    }
    return [[key, String(value)]]
  })
  const searchParams = new URLSearchParams(normalizedObject)
  return (pfx || '') + searchParams.toString()
}

function toValue(mix: string): unknown {
  if (!mix) return ''
  const str = hasUriEncodedChars(mix)
    ? decodeURIComponent(mix)
    : decodeURIComponent(encodeURIComponent(mix))
  if (str === 'false') return false
  if (str === 'true') return true
  return +str * 0 === 0 && +str + '' === str ? +str : str
}

export function decode(str: string): Record<string, any> {
  const searchParams = new URLSearchParams(str)
  const searchParamsPart = [...searchParams.entries()]
  return searchParamsPart.reduce((acc, [key, value]) => {
    const previousValue = acc[key]
    if (previousValue == null) {
      acc[key] = toValue(value)
    } else if (Array.isArray(previousValue)) {
      previousValue.push(toValue(value))
    } else {
      acc[key] = [previousValue, toValue(value)]
    }
    return acc
  }, {} as Record<string, any>)
}
"#;

const QSS_FIX_TS: &str = r#"
export function encode(obj: Record<string, any>, pfx?: string): string {
  const normalizedObject = Object.entries(obj).flatMap(([key, value]) => {
    if (Array.isArray(value)) {
      return value.map((v) => [key, String(v)])
    }
    return [[key, String(value)]]
  })
  const searchParams = new URLSearchParams(normalizedObject)
  return (pfx || '') + searchParams.toString()
}

function toValue(str: unknown): unknown {
  if (!str) return ''
  if (str === 'false') return false
  if (str === 'true') return true
  return +str * 0 === 0 && +str + '' === str ? +str : str
}

export function decode(str: string): Record<string, any> {
  const searchParams = new URLSearchParams(str)
  const searchParamsPart = [...searchParams.entries()]
  return searchParamsPart.reduce((acc, [key, value]) => {
    const previousValue = acc[key]
    if (previousValue == null) {
      acc[key] = toValue(value)
    } else if (Array.isArray(previousValue)) {
      previousValue.push(toValue(value))
    } else {
      acc[key] = [previousValue, toValue(value)]
    }
    return acc
  }, {} as Record<string, any>)
}
"#;

fn single_case(doc: &Value) -> Value {
    let cases = doc["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "expected 1 form-redecode case, got: {doc}");
    cases[0].clone()
}

fn setup_dir(files: &[(&str, &str)]) -> TempDir {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"form-redecode-test","private":true,"type":"module"}"#);
    for (path, content) in files {
        write(td.path(), path, content);
    }
    td
}

#[test]
fn tanstack_router_parent_reproduces_exact_544_failures_and_default_cli_roundtrip() {
    let td = setup_dir(&[("src/utils.ts", UTILS_TS), ("src/qss.ts", QSS_PARENT_TS)]);

    let doc = run_proof_study(td.path(), "form-redecode", None);
    let case = single_case(&doc);
    assert_eq!(case["status"], "witness", "case: {case}");

    let inter = &case["interactive"];
    assert_eq!(inter["mode"], "conditional-percent-hex");
    assert_eq!(inter["total_decisions"], 9_302);
    assert_eq!(inter["words_per_shape"], 4_651);
    assert_eq!(inter["failing_decisions"], 544);
    assert_eq!(inter["single_field"]["total"], 4_651);
    assert_eq!(inter["single_field"]["wrong_returns"], 120);
    assert_eq!(inter["single_field"]["uri_errors"], 152);
    assert_eq!(inter["single_field"]["failures"], 272);
    assert_eq!(inter["repeated_key"]["total"], 4_651);
    assert_eq!(inter["repeated_key"]["wrong_returns"], 120);
    assert_eq!(inter["repeated_key"]["uri_errors"], 152);
    assert_eq!(inter["repeated_key"]["failures"], 272);

    assert_eq!(inter["witness"]["shape"], "single-field");
    assert_eq!(inter["witness"]["input"], "%44");
    assert_eq!(inter["witness"]["wire"], "q=%2544");
    assert_eq!(inter["witness"]["after_form_parse"], "%44");
    assert_eq!(inter["witness"]["outcome"], "wrong-return");
    assert_eq!(inter["witness"]["actual"], "D");
    assert_eq!(inter["witness"]["expected"], "%44");

    // Default `slopzero` CLI (zero flags) emits `form-value-redecode` as P1 + 1-vs-4 thread determinism.
    let (exit, findings) = default_cli_proof_findings(td.path(), "form-value-redecode", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1, "expected 1 finding: {findings:?}");
    assert_eq!(findings[0]["priority"], "P1");
    assert_eq!(findings[0]["path"], "src/qss.ts");
    let msg = findings[0]["message"].as_str().unwrap();
    assert!(msg.contains("544"), "message missing 544: {msg}");
    assert!(msg.contains("%44"), "message missing %44: {msg}");
    assert!(msg.contains("\"D\""), "message missing \"D\": {msg}");

    assert_default_cli_proof_rule_roundtrip(td.path(), "form-value-redecode", None);
}

#[test]
fn tanstack_router_fix_and_safe_encode_then_decode_control_score_zero() {
    // 1. Fixed `qss.ts` (no second `decodeURIComponent`).
    let td_fix = setup_dir(&[("src/qss.ts", QSS_FIX_TS)]);
    let fix_case = single_case(&run_proof_study(td_fix.path(), "form-redecode", None));
    assert_eq!(fix_case["status"], "exhaustive_within_scope", "case: {fix_case}");
    assert_eq!(fix_case["interactive"]["mode"], "none");
    assert_eq!(fix_case["interactive"]["total_decisions"], 9_302);
    assert_eq!(fix_case["interactive"]["failing_decisions"], 0);
    let (_, fix_findings) = default_cli_proof_findings(td_fix.path(), "form-value-redecode", None);
    assert!(fix_findings.is_empty(), "fixed codec must emit 0 findings: {fix_findings:?}");

    // 2. Safe `decodeURIComponent(encodeURIComponent(value))` no-op control.
    let safe_src = QSS_FIX_TS.replace(
        "function toValue(str: unknown): unknown {\n  if (!str) return ''",
        "function toValue(value: string): unknown {\n  if (!value) return ''\n  const str = decodeURIComponent(encodeURIComponent(value))",
    );
    let td_safe = setup_dir(&[("src/qss.ts", &safe_src)]);
    let safe_case = single_case(&run_proof_study(td_safe.path(), "form-redecode", None));
    assert_eq!(safe_case["status"], "exhaustive_within_scope", "case: {safe_case}");
    assert_eq!(safe_case["interactive"]["mode"], "encode-then-decode");
    assert_eq!(safe_case["interactive"]["total_decisions"], 9_302);
    assert_eq!(safe_case["interactive"]["failing_decisions"], 0);
    let (_, safe_findings) = default_cli_proof_findings(td_safe.path(), "form-value-redecode", None);
    assert!(safe_findings.is_empty(), "encode-then-decode identity must emit 0 findings: {safe_findings:?}");
}

#[test]
fn unconditional_second_decode_fails_3760_decisions_starting_on_q_percent25() {
    let bad_src = QSS_FIX_TS.replace(
        "function toValue(str: unknown): unknown {\n  if (!str) return ''",
        "function toValue(value: string): unknown {\n  if (!value) return ''\n  const str = decodeURIComponent(value)",
    );
    let td = setup_dir(&[("src/qss.ts", &bad_src)]);

    let case = single_case(&run_proof_study(td.path(), "form-redecode", None));
    assert_eq!(case["status"], "witness", "case: {case}");
    let inter = &case["interactive"];
    assert_eq!(inter["mode"], "unconditional");
    assert_eq!(inter["total_decisions"], 9_302);
    assert_eq!(inter["failing_decisions"], 3_760);
    assert_eq!(inter["single_field"]["wrong_returns"], 120);
    assert_eq!(inter["single_field"]["uri_errors"], 1_760);
    assert_eq!(inter["repeated_key"]["wrong_returns"], 120);
    assert_eq!(inter["repeated_key"]["uri_errors"], 1_760);
    assert_eq!(inter["witness"]["input"], "%");
    assert_eq!(inter["witness"]["wire"], "q=%25");
    assert_eq!(inter["witness"]["outcome"], "uri-error");

    let (exit, findings) = default_cli_proof_findings(td.path(), "form-value-redecode", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1);
    assert!(findings[0]["message"].as_str().unwrap().contains("3,760"));
    assert!(findings[0]["message"].as_str().unwrap().contains("q=%25"));
}

#[test]
fn diff_contrast_tracks_544_to_0_repair() {
    let td = repo(&[
        ("package.json", r#"{"name":"form-diff-test","private":true,"type":"module"}"#),
        ("src/utils.ts", UTILS_TS),
        ("src/qss.ts", QSS_PARENT_TS),
    ]);

    write(td.path(), "src/qss.ts", QSS_FIX_TS);
    commit(td.path(), "fix: remove redundant decodeURIComponent");

    let doc = run_proof_study(td.path(), "form-redecode", Some("main..HEAD"));
    let case = single_case(&doc);
    assert_eq!(case["status"], "exhaustive_within_scope", "case: {case}");
    assert_eq!(case["interactive"]["diff_contrast"]["base_failures"], 544);
    assert_eq!(case["interactive"]["diff_contrast"]["head_failures"], 0);
}

#[test]
fn renamed_files_and_identifiers_preserve_exact_counts_and_witnesses() {
    let renamed_helper = r#"
export const looksEscaped = (inputText: string): boolean => {
  const pat = /%[0-9a-f]{2}/i
  return pat.test(inputText)
}
"#;
    let renamed_codec = r#"
import { looksEscaped } from './percent_check'

export function packParams(record: Record<string, string | string[]>): string {
  const usp = new URLSearchParams()
  for (const [fieldName, fieldVal] of Object.entries(record)) {
    if (Array.isArray(fieldVal)) {
      for (const item of fieldVal) {
        usp.append(fieldName, String(item))
      }
    } else {
      usp.append(fieldName, String(fieldVal))
    }
  }
  return usp.toString()
}

function coerceAtom(rawPiece: string): unknown {
  if (!rawPiece) return ''
  const unpacked = looksEscaped(rawPiece) ? decodeURIComponent(rawPiece) : rawPiece
  if (unpacked === 'false') return false
  if (unpacked === 'true') return true
  return +unpacked * 0 === 0 && +unpacked + '' === unpacked ? +unpacked : unpacked
}

export function unpackParams(wireText: string): Record<string, unknown> {
  const out: Record<string, unknown> = {}
  const reader = new URLSearchParams(wireText)
  reader.forEach((rawVal, rawKey) => {
    const existing = out[rawKey]
    if (existing == null) {
      out[rawKey] = coerceAtom(rawVal)
    } else if (Array.isArray(existing)) {
      existing.push(coerceAtom(rawVal))
    } else {
      out[rawKey] = [existing, coerceAtom(rawVal)]
    }
  })
  return out
}
"#;

    let td = setup_dir(&[("src/percent_check.ts", renamed_helper), ("src/wire_codec.ts", renamed_codec)]);
    let case = single_case(&run_proof_study(td.path(), "form-redecode", None));
    assert_eq!(case["status"], "witness", "case: {case}");
    assert_eq!(case["interactive"]["total_decisions"], 9_302);
    assert_eq!(case["interactive"]["failing_decisions"], 544);
    assert_eq!(case["interactive"]["single_field"]["wrong_returns"], 120);
    assert_eq!(case["interactive"]["single_field"]["uri_errors"], 152);
    assert_eq!(case["interactive"]["repeated_key"]["wrong_returns"], 120);
    assert_eq!(case["interactive"]["repeated_key"]["uri_errors"], 152);
    assert_eq!(case["interactive"]["witness"]["input"], "%44");
    assert_eq!(case["interactive"]["witness"]["actual"], "D");

    let (exit, findings) = default_cli_proof_findings(td.path(), "form-value-redecode", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1);
    assert_eq!(findings[0]["path"], "src/wire_codec.ts");
}

#[test]
fn intentionally_double_encoded_wire_format_emits_zero_findings() {
    let double_encoded = r#"
export function packDouble(obj: Record<string, string>): string {
  const pairs = Object.entries(obj).map(([k, v]) => [k, encodeURIComponent(String(v))])
  return new URLSearchParams(pairs).toString()
}

export function unpackDouble(wire: string): Record<string, string> {
  const out: Record<string, string> = {}
  for (const [k, v] of new URLSearchParams(wire).entries()) {
    out[k] = decodeURIComponent(v)
  }
  return out
}
"#;

    let td = setup_dir(&[("src/double_codec.ts", double_encoded)]);
    let case = single_case(&run_proof_study(td.path(), "form-redecode", None));
    assert_eq!(case["status"], "unknown", "explicit double encoding must abstain as unknown: {case}");
    let (_, findings) = default_cli_proof_findings(td.path(), "form-value-redecode", None);
    assert!(findings.is_empty(), "double-encoded wire format must emit 0 CLI findings: {findings:?}");
}

#[test]
fn soundness_blockers_and_unmatched_decoders_emit_zero_findings() {
    // 1. Shadowed `URLSearchParams` and `decodeURIComponent`.
    let shadowed_src = format!("const URLSearchParams = {{}} as any;\nconst decodeURIComponent = (x: string) => x;\n{}", QSS_PARENT_TS);
    let td_shadow = setup_dir(&[("src/utils.ts", UTILS_TS), ("src/qss.ts", &shadowed_src)]);
    let (_, shadow_findings) = default_cli_proof_findings(td_shadow.path(), "form-value-redecode", None);
    assert!(shadow_findings.is_empty(), "shadowed intrinsics must emit 0 findings: {shadow_findings:?}");

    // 2. Standalone unmatched `URLSearchParams` decoder with `decodeURIComponent` (no paired encoder).
    let unmatched_usp = r#"
export function parseOnly(qs: string): Record<string, string> {
  const result: Record<string, string> = {}
  for (const [k, v] of new URLSearchParams(qs).entries()) {
    result[k] = decodeURIComponent(v)
  }
  return result
}
"#;
    let td_unmatched = setup_dir(&[("src/parse_only.ts", unmatched_usp)]);
    let unmatched_case = single_case(&run_proof_study(td_unmatched.path(), "form-redecode", None));
    assert_eq!(unmatched_case["status"], "unknown", "unmatched decoder must abstain: {unmatched_case}");
    let (_, unmatched_findings) = default_cli_proof_findings(td_unmatched.path(), "form-value-redecode", None);
    assert!(unmatched_findings.is_empty(), "unmatched decoder must emit 0 findings: {unmatched_findings:?}");

    // 3. Standalone `decodeURIComponent` without `URLSearchParams` at all.
    let standalone_decode = r#"
export function decodePathSegment(segment: string): string {
  return decodeURIComponent(segment)
}
"#;
    let td_standalone = setup_dir(&[("src/segment.ts", standalone_decode)]);
    let standalone_doc = run_proof_study(td_standalone.path(), "form-redecode", None);
    assert!(standalone_doc["cases"].as_array().unwrap().is_empty());
    let (_, standalone_findings) = default_cli_proof_findings(td_standalone.path(), "form-value-redecode", None);
    assert!(standalone_findings.is_empty());

    // 4. Custom unresolved value decoder + unrecognized guard predicate.
    let custom_decoder = r#"
import { customDecodeValue } from 'external-codec'

export function encode(obj: Record<string, string>): string {
  return new URLSearchParams(Object.entries(obj)).toString()
}

export function decode(qs: string): Record<string, unknown> {
  const out: Record<string, unknown> = {}
  for (const [k, v] of new URLSearchParams(qs).entries()) {
    out[k] = customDecodeValue(v)
  }
  return out
}
"#;
    let td_custom = setup_dir(&[("src/custom.ts", custom_decoder)]);
    let custom_case = single_case(&run_proof_study(td_custom.path(), "form-redecode", None));
    assert_eq!(custom_case["status"], "unknown", "custom external decoder must abstain: {custom_case}");
    let (_, custom_findings) = default_cli_proof_findings(td_custom.path(), "form-value-redecode", None);
    assert!(custom_findings.is_empty());

    // 5. Non-string-preserving numeric-only converter (`return Number(decodeURIComponent(v))`) abstains.
    let numeric_only = r#"
export function encodeNums(obj: Record<string, number>): string {
  return new URLSearchParams(Object.entries(obj).map(([k, v]) => [k, String(v)])).toString()
}

export function decodeNums(qs: string): Record<string, number> {
  const out: Record<string, number> = {}
  for (const [k, v] of new URLSearchParams(qs).entries()) {
    out[k] = Number(decodeURIComponent(v))
  }
  return out
}
"#;
    let td_num = setup_dir(&[("src/nums.ts", numeric_only)]);
    let num_case = single_case(&run_proof_study(td_num.path(), "form-redecode", None));
    assert_eq!(num_case["status"], "unknown", "numeric-only converter must abstain: {num_case}");
    let (_, num_findings) = default_cli_proof_findings(td_num.path(), "form-value-redecode", None);
    assert!(num_findings.is_empty());

    // 6. Early-exit guard excluding `%` inputs (`if (v.includes('%')) return v; return decodeURIComponent(v)`) abstains safely.
    let early_exit_skip = r#"
export function encodeSkip(obj: Record<string, string>): string {
  return new URLSearchParams(Object.entries(obj)).toString()
}

function safeSkip(v: string): string {
  if (v.includes('%')) return v
  return decodeURIComponent(v)
}

export function decodeSkip(qs: string): Record<string, string> {
  const out: Record<string, string> = {}
  for (const [k, v] of new URLSearchParams(qs).entries()) {
    out[k] = safeSkip(v)
  }
  return out
}
"#;
    let td_skip = setup_dir(&[("src/skip.ts", early_exit_skip)]);
    let skip_case = single_case(&run_proof_study(td_skip.path(), "form-redecode", None));
    assert_eq!(skip_case["status"], "unknown", "early-exit skip guard must abstain: {skip_case}");
    let (_, skip_findings) = default_cli_proof_findings(td_skip.path(), "form-value-redecode", None);
    assert!(skip_findings.is_empty());
}
