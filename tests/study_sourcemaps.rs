//! End-to-end integration tests for `--study sourcemaps` (Stack-Frame Wrapper Prefix &
//! Source-Map Remap Prover).

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use std::process::Command;
use support::{code, commit, repo, slopzero, write};
use tempfile::TempDir;

const VITE_BROKEN_EVALUATOR: &str = r#"
const AsyncFunction = Object.getPrototypeOf(async function () {}).constructor

let startOffset: number | undefined
function getAsyncFunctionDeclarationPaddingLineCount(): number {
  if (typeof startOffset === 'undefined') {
    const body = '/*code*/'
    const source = new AsyncFunction('a', 'b', body).toString()
    startOffset = source.slice(0, source.indexOf(body)).split('\n').length - 1
  }
  return startOffset
}

export class ESModulesEvaluator {
  startOffset = getAsyncFunctionDeclarationPaddingLineCount()

  async runInlinedModule(context: Record<string, unknown>, code: string): Promise<void> {
    const initModule = new AsyncFunction(
      '__vite_ssr_exports__',
      '__vite_ssr_import__',
      `'use strict';` + code,
    )
    await initModule(context, context)
  }
}
"#;

const VITE_BROKEN_REWRITER: &str = r#"
import { originalPositionFor } from '@jridgewell/trace-mapping'

export function rewriteStacktrace(stack: string, map: unknown, lineOffset = 2): string {
  return stack
    .split('\n')
    .map((line) => {
      return line.replace(/^ {4}at (?:.+? \()?(.+):(\d+):(\d+)\)?$/, (match, _file, rawLine, rawCol) => {
        const pos = originalPositionFor(map, {
          line: Number(rawLine) - lineOffset,
          column: Number(rawCol) - 1,
        })
        if (pos.line != null && pos.column != null) {
          return `    at ${pos.source}:${pos.line}:${pos.column + 1}`
        }
        return match
      })
    })
    .join('\n')
}
"#;

const VITE_FIXED_EVALUATOR: &str = r#"
const AsyncFunction = Object.getPrototypeOf(async function () {}).constructor

let startOffset: number | undefined
function getAsyncFunctionDeclarationPaddingLineCount(): number {
  if (typeof startOffset === 'undefined') {
    const body = '/*code*/'
    const source = new AsyncFunction('a', 'b', `'use strict';\n` + body).toString()
    startOffset = source.slice(0, source.indexOf(body)).split('\n').length - 1
  }
  return startOffset
}

export class ESModulesEvaluator {
  startOffset = getAsyncFunctionDeclarationPaddingLineCount()

  async runInlinedModule(context: Record<string, unknown>, code: string): Promise<void> {
    const initModule = new AsyncFunction(
      '__vite_ssr_exports__',
      '__vite_ssr_import__',
      `'use strict';\n` + code,
    )
    await initModule(context, context)
  }
}
"#;

const VITE_FIXED_REWRITER: &str = r#"
import { originalPositionFor } from '@jridgewell/trace-mapping'

export function rewriteStacktrace(stack: string, map: unknown, lineOffset = 3): string {
  return stack
    .split('\n')
    .map((line) => {
      return line.replace(/^ {4}at (?:.+? \()?(.+):(\d+):(\d+)\)?$/, (match, _file, rawLine, rawCol) => {
        const pos = originalPositionFor(map, {
          line: Number(rawLine) - lineOffset,
          column: Number(rawCol) - 1,
        })
        if (pos.line != null && pos.column != null) {
          return `    at ${pos.source}:${pos.line}:${pos.column + 1}`
        }
        return match
      })
    })
    .join('\n')
}
"#;

fn extract_script<'a>(html: &'a str, tag_open: &str) -> &'a str {
    html.split_once(tag_open).unwrap_or_else(|| panic!("missing {tag_open}")).1.split_once("</script>").unwrap().0
}

fn decode_gzip_base64_json(encoded: &str) -> Value {
    let gz = STANDARD.decode(encoded).expect("valid base64");
    serde_json::from_reader(GzDecoder::new(gz.as_slice())).expect("valid gzipped JSON")
}

fn strip_timings(mut value: Value) -> Value {
    value["analysis_ms"] = serde_json::json!(0);
    value["study_ms"] = serde_json::json!(0);
    value
}

fn metric<'a>(case: &'a Value, key: &str) -> Option<&'a str> {
    case["summary_metrics"].as_array()?.iter().find_map(|pair| {
        let arr = pair.as_array()?;
        (arr.first()?.as_str()? == key).then(|| arr.get(1)?.as_str())?
    })
}

fn run_json(dir: &std::path::Path, extra: &[&str]) -> Value {
    let mut args = vec!["--study", "sourcemaps", "--format", "json"];
    args.extend_from_slice(extra);
    let out = slopzero(dir, &args);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    serde_json::from_slice(&out.stdout).expect("valid study JSON")
}

#[test]
fn vite_parent_proves_13_utf16_shift_18_vs_7_and_fix_proves_zero_error() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"vite-fixture","private":true,"type":"module"}"#);
    write(td.path(), "packages/vite/src/module-runner/esmEvaluator.ts", VITE_BROKEN_EVALUATOR);
    write(td.path(), "packages/vite/src/node/ssr/ssrStacktrace.ts", VITE_BROKEN_REWRITER);

    let broken = run_json(td.path(), &[]);
    assert_eq!(broken["study"], "sourcemaps");
    let cases = broken["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "report: {broken}");
    let c = &cases[0];
    assert_eq!(c["status"], "witness");
    assert_eq!(c["headline"], "The first stack frame points to column 18 even though the expression starts at column 7.");
    assert!(c["interactive"].is_null(), "interactive must be None");
    assert_eq!(metric(c, "Host padding"), Some("(2, 0)"));
    assert_eq!(metric(c, "Prefix UTF-16 offset"), Some("(0, 13)"));
    assert_eq!(metric(c, "Total forward"), Some("(2, 13)"));
    assert_eq!(metric(c, "Net delta (line 1)"), Some("line +0, col +13"));
    assert_eq!(metric(c, "Net delta (line 2+)"), Some("line +0, col +0"));
    assert_eq!(metric(c, "Line 1 display"), Some("1:18 (expected 1:7)"));
    assert_eq!(metric(c, "Line 2 display"), Some("2:7 (exact)"));
    assert_eq!(metric(c, "64-col wide-gap control"), Some("unchanged segment"));

    // Apply Vite fix: move 'use strict';\n to its own line and bump lineOffset to 3.
    write(td.path(), "packages/vite/src/module-runner/esmEvaluator.ts", VITE_FIXED_EVALUATOR);
    write(td.path(), "packages/vite/src/node/ssr/ssrStacktrace.ts", VITE_FIXED_REWRITER);

    let fixed = run_json(td.path(), &[]);
    let fcases = fixed["cases"].as_array().unwrap();
    assert_eq!(fcases.len(), 1, "report: {fixed}");
    let fc = &fcases[0];
    assert_eq!(fc["status"], "exhaustive_within_scope");
    assert_eq!(metric(fc, "Prefix UTF-16 offset"), Some("(1, 0)"));
    assert_eq!(metric(fc, "Total forward"), Some("(3, 0)"));
    assert_eq!(metric(fc, "Net delta (line 1)"), Some("line +0, col +0"));
    assert_eq!(metric(fc, "Net delta (line 2+)"), Some("line +0, col +0"));
    assert_eq!(metric(fc, "Checks failed"), Some("0/16"));
    assert_eq!(metric(fc, "Line 1 display"), Some("1:7 (exact)"));
    assert_eq!(metric(fc, "Line 2 display"), Some("2:7 (exact)"));
}

#[test]
fn diff_contrasts_broken_parent_to_fixed_head_and_detects_regressions() {
    let td = repo(&[
        ("package.json", r#"{"name":"vite-diff","private":true,"type":"module"}"#),
        ("src/esmEvaluator.ts", VITE_BROKEN_EVALUATOR),
        ("src/ssrStacktrace.ts", VITE_BROKEN_REWRITER),
    ]);
    write(td.path(), "src/esmEvaluator.ts", VITE_FIXED_EVALUATOR);
    write(td.path(), "src/ssrStacktrace.ts", VITE_FIXED_REWRITER);
    commit(td.path(), "fix strict directive line offset");

    let diff_resolved = run_json(td.path(), &["--diff", "main..HEAD"]);
    assert!(diff_resolved["base"].is_string());
    assert!(diff_resolved["head"].is_string());
    let c = &diff_resolved["cases"][0];
    assert_eq!(c["status"], "exhaustive_within_scope");
    let diff_metric = metric(c, "Diff").expect("Diff metric");
    assert!(diff_metric.contains("resolved:"), "unexpected diff metric: {diff_metric}");
    assert!(diff_metric.contains("1:18"), "expected parent display col in diff: {diff_metric}");
    assert!(diff_metric.contains("0/16"), "expected 0/16 in diff: {diff_metric}");

    // Reverse: break head again and confirm regression contrast.
    write(td.path(), "src/esmEvaluator.ts", VITE_BROKEN_EVALUATOR);
    write(td.path(), "src/ssrStacktrace.ts", VITE_BROKEN_REWRITER);
    commit(td.path(), "regress strict directive");

    let diff_regressed = run_json(td.path(), &["--diff", "HEAD~1..HEAD"]);
    let rc = &diff_regressed["cases"][0];
    assert_eq!(rc["status"], "witness");
    let reg_metric = metric(rc, "Diff").expect("Diff metric");
    assert!(reg_metric.contains("regression:"), "unexpected regression metric: {reg_metric}");
}

#[test]
fn surrogate_pair_utf16_width_counts_two_code_units_not_one_char_or_four_bytes() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"utf16-fixture","private":true,"type":"module"}"#);
    // "/* 😀 */" is 7 Unicode scalar values, 10 UTF-8 bytes, and 8 UTF-16 code units.
    write(
        td.path(),
        "src/eval.ts",
        r#"
export const LINE_OFFSET = 2
export function runWrapped(code: string) {
  const fn = new Function('ctx', '/* 😀 */' + code)
  return fn({})
}
"#,
    );
    write(
        td.path(),
        "src/trace.ts",
        r#"
import { originalPositionFor } from '@jridgewell/trace-mapping'
import { LINE_OFFSET } from './eval'

export function mapFrame(map: unknown, line: number, col: number) {
  return originalPositionFor(map, { line: line - LINE_OFFSET, column: col - 1 })
}
"#,
    );

    let broken = run_json(td.path(), &[]);
    let c = &broken["cases"][0];
    assert_eq!(c["status"], "witness", "report: {broken}");
    assert_eq!(metric(c, "Prefix UTF-16 offset"), Some("(0, 8)"));
    assert_eq!(metric(c, "Net delta (line 1)"), Some("line +0, col +8"));
    assert_eq!(metric(c, "Net delta (line 2+)"), Some("line +0, col +0"));
    assert_eq!(c["headline"], "The first stack frame points to column 8 even though the expression starts at column 7.");

    // Compensate by the exact UTF-16 width (8) on line 1 only -> 0 error.
    write(
        td.path(),
        "src/trace.ts",
        r#"
import { originalPositionFor } from '@jridgewell/trace-mapping'
import { LINE_OFFSET } from './eval'

export function mapFrame(map: unknown, line: number, col: number) {
  const adjLine = line - LINE_OFFSET
  const adjCol = adjLine === 1 ? col - 1 - 8 : col - 1
  return originalPositionFor(map, { line: adjLine, column: adjCol })
}
"#,
    );
    let fixed = run_json(td.path(), &[]);
    let fc = &fixed["cases"][0];
    assert_eq!(fc["status"], "exhaustive_within_scope", "report: {fixed}");
    assert_eq!(metric(fc, "Net delta (line 1)"), Some("line +0, col +0"));
    assert_eq!(metric(fc, "Net delta (line 2+)"), Some("line +0, col +0"));

    // Standalone surrogate pair '😀' is exactly 2 UTF-16 code units.
    write(
        td.path(),
        "src/eval.ts",
        r#"
export const LINE_OFFSET = 2
export function runWrapped(code: string) {
  const fn = new Function('ctx', '😀' + code)
  return fn({})
}
"#,
    );
    write(
        td.path(),
        "src/trace.ts",
        r#"
import { originalPositionFor } from '@jridgewell/trace-mapping'
import { LINE_OFFSET } from './eval'

export function mapFrame(map: unknown, line: number, col: number) {
  return originalPositionFor(map, { line: line - LINE_OFFSET, column: col - 1 })
}
"#,
    );
    let emoji_only = run_json(td.path(), &[]);
    assert_eq!(metric(&emoji_only["cases"][0], "Prefix UTF-16 offset"), Some("(0, 2)"));
    assert_eq!(metric(&emoji_only["cases"][0], "Net delta (line 1)"), Some("line +0, col +2"));
}

#[test]
fn crlf_counts_as_one_line_break_not_two() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"crlf-fixture","private":true,"type":"module"}"#);
    write(
        td.path(),
        "src/eval.ts",
        r#"
export const OFFSET = 3
export function evalMod(src: string) {
  const fn = new Function('m', "'use strict';\r\n" + src)
  return fn({})
}
"#,
    );
    write(
        td.path(),
        "src/remap.ts",
        r#"
import { originalPositionFor } from '@jridgewell/trace-mapping'
import { OFFSET } from './eval'

export function remap(map: unknown, line: number, col: number) {
  return originalPositionFor(map, { line: line - OFFSET, column: col - 1 })
}
"#,
    );

    let ok = run_json(td.path(), &[]);
    let c = &ok["cases"][0];
    assert_eq!(c["status"], "exhaustive_within_scope", "report: {ok}");
    assert_eq!(metric(c, "Prefix UTF-16 offset"), Some("(1, 0)"));
    assert_eq!(metric(c, "Total forward"), Some("(3, 0)"));
    assert_eq!(metric(c, "Checks failed"), Some("0/16"));

    // Treating CRLF as 2 lines (OFFSET = 4) proves a -1 line shift witness.
    write(
        td.path(),
        "src/eval.ts",
        r#"
export const OFFSET = 4
export function evalMod(src: string) {
  const fn = new Function('m', "'use strict';\r\n" + src)
  return fn({})
}
"#,
    );
    let bad = run_json(td.path(), &[]);
    assert_eq!(bad["cases"][0]["status"], "witness", "report: {bad}");
    assert_eq!(metric(&bad["cases"][0], "Net delta (line 1)"), Some("line -1, col +0"));
}

#[test]
fn explicit_wide_gap_map_stays_on_same_segment_and_broken_later_line_compensation_is_caught() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"segments-fixture","private":true,"type":"module"}"#);
    // Explicit source map with 64-col spacing on line 0 ([6, 70]) absorbs a 13-col shift.
    write(
        td.path(),
        "src/wide.ts",
        r#"
import { originalPositionFor } from '@jridgewell/trace-mapping'

const WIDE_MAP = {
  version: 3,
  sources: ['entry.ts'],
  mappings: 'MAAM,gEAAgE',
}

export function evalWide(code: string) {
  return new Function('x', "'use strict';" + code)
}

export function remapWide(line: number, col: number) {
  return originalPositionFor(WIDE_MAP, { line: line - 2, column: col - 1 })
}
"#,
    );
    let wide = run_json(td.path(), &[]);
    let wc = &wide["cases"][0];
    assert_eq!(wc["status"], "exhaustive_within_scope", "report: {wide}");
    assert_eq!(metric(wc, "Checks failed"), Some("0/2"));

    // Broken compensation applied unconditionally to later lines fixes line 1 but breaks line 2+.
    let td2 = TempDir::new().unwrap();
    write(td2.path(), "package.json", r#"{"name":"later-line-fixture","private":true,"type":"module"}"#);
    write(
        td2.path(),
        "src/eval.ts",
        r#"
export function runMod(code: string) {
  return new Function('x', "'use strict';" + code)
}
"#,
    );
    write(
        td2.path(),
        "src/remap.ts",
        r#"
import { originalPositionFor } from '@jridgewell/trace-mapping'

export function remapUnconditional(map: unknown, line: number, col: number) {
  return originalPositionFor(map, { line: line - 2, column: col - 1 - 13 })
}
"#,
    );
    let broken_later = run_json(td2.path(), &[]);
    let bc = &broken_later["cases"][0];
    assert_eq!(bc["status"], "witness", "report: {broken_later}");
    assert_eq!(metric(bc, "Line 1 display"), Some("1:7 (exact)"));
    assert_eq!(metric(bc, "Net delta (line 1)"), Some("line +0, col +0"));
    assert_eq!(metric(bc, "Net delta (line 2+)"), Some("line +0, col -13"));
    assert!(metric(bc, "Line 2 display").is_some_and(|v| v.contains("expected 2:7")), "expected line 2 mismatch: {broken_later}");
}

#[test]
fn alpha_renamed_files_and_identifiers_preserve_exact_verdict() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"renamed-fixture","private":true,"type":"module"}"#);
    write(
        td.path(),
        "src/exec/loader.ts",
        r#"
const AsyncHost = Object.getPrototypeOf(async function () {}).constructor
export const ROW_SHIFT = 2
const HDR = "'use strict';"

export class CodeHost {
  async boot(env: unknown, payload: string) {
    const fn = new AsyncHost('env', HDR + payload)
    return fn(env)
  }
}
"#,
    );
    write(
        td.path(),
        "src/diag/frameMapper.ts",
        r#"
import { ROW_SHIFT } from '../exec/loader'

function lookupSeg(tbl: { lines: Array<Array<{ genCol: number }>> }, r: number, c: number) {
  const row = tbl.lines[r - 1]
  let hit = null
  for (const s of row) {
    if (s.genCol <= c) hit = s
  }
  return hit
}

export function fixFrame(tbl: { lines: Array<Array<{ genCol: number }>> }, r: number, k: number) {
  const x = r - ROW_SHIFT
  const y = k - 1
  return lookupSeg(tbl, x, y)
}
"#,
    );

    let broken = run_json(td.path(), &[]);
    let c = &broken["cases"][0];
    assert_eq!(c["status"], "witness", "report: {broken}");
    assert_eq!(c["headline"], "The first stack frame points to column 18 even though the expression starts at column 7.");
    assert_eq!(metric(c, "Prefix UTF-16 offset"), Some("(0, 13)"));
    assert_eq!(metric(c, "Line 1 display"), Some("1:18 (expected 1:7)"));
    assert_eq!(metric(c, "Line 2 display"), Some("2:7 (exact)"));

    write(
        td.path(),
        "src/exec/loader.ts",
        r#"
const AsyncHost = Object.getPrototypeOf(async function () {}).constructor
export const ROW_SHIFT = 3
const HDR = "'use strict';\n"

export class CodeHost {
  async boot(env: unknown, payload: string) {
    const fn = new AsyncHost('env', HDR + payload)
    return fn(env)
  }
}
"#,
    );
    let fixed = run_json(td.path(), &[]);
    assert_eq!(fixed["cases"][0]["status"], "exhaustive_within_scope", "report: {fixed}");
    assert_eq!(metric(&fixed["cases"][0], "Checks failed"), Some("0/16"));
}

#[test]
fn emits_unknown_for_dynamic_prefix_unmodeled_calibration_and_unpaired_entities() {
    // 1. Dynamic non-constant prefix
    let td_dyn = TempDir::new().unwrap();
    write(td_dyn.path(), "package.json", r#"{"name":"dyn-fixture","private":true,"type":"module"}"#);
    write(
        td_dyn.path(),
        "src/eval.ts",
        r#"
export function runDynamic(banner: string, code: string) {
  return new Function('ctx', banner + code)
}
"#,
    );
    write(
        td_dyn.path(),
        "src/remap.ts",
        r#"
import { originalPositionFor } from '@jridgewell/trace-mapping'
export function remap(map: unknown, line: number, col: number) {
  return originalPositionFor(map, { line: line - 2, column: col - 1 })
}
"#,
    );
    let dyn_rep = run_json(td_dyn.path(), &[]);
    assert_eq!(dyn_rep["cases"][0]["status"], "unknown", "report: {dyn_rep}");
    assert!(dyn_rep["cases"][0]["unknown_reason"].as_str().is_some_and(|r| r.contains("dynamic")));

    // 2. Unmodeled runtime calibration expression
    let td_cal = TempDir::new().unwrap();
    write(td_cal.path(), "package.json", r#"{"name":"cal-fixture","private":true,"type":"module"}"#);
    write(
        td_cal.path(),
        "src/eval.ts",
        r#"
declare function measureRuntimePadding(): number
export class Runner {
  startOffset = measureRuntimePadding()
  run(code: string) {
    return new Function('ctx', "'use strict';" + code)
  }
}
"#,
    );
    write(
        td_cal.path(),
        "src/remap.ts",
        r#"
import { originalPositionFor } from '@jridgewell/trace-mapping'
export function remap(map: unknown, line: number, col: number) {
  return originalPositionFor(map, { line: line - 2, column: col - 1 })
}
"#,
    );
    let cal_rep = run_json(td_cal.path(), &[]);
    assert_eq!(cal_rep["cases"][0]["status"], "unknown", "report: {cal_rep}");
    assert!(cal_rep["cases"][0]["unknown_reason"].as_str().is_some_and(|r| r.contains("unmodeled")));

    // 3. Unpaired evaluator
    let td_unpaired_eval = TempDir::new().unwrap();
    write(td_unpaired_eval.path(), "package.json", r#"{"name":"unpaired-eval","private":true,"type":"module"}"#);
    write(td_unpaired_eval.path(), "src/eval.ts", VITE_BROKEN_EVALUATOR);
    let ue_rep = run_json(td_unpaired_eval.path(), &[]);
    assert_eq!(ue_rep["cases"][0]["status"], "unknown", "report: {ue_rep}");
    assert!(ue_rep["cases"][0]["unknown_reason"].as_str().is_some_and(|r| r.contains("unpaired")));

    // 4. Unpaired rewriter
    let td_unpaired_rw = TempDir::new().unwrap();
    write(td_unpaired_rw.path(), "package.json", r#"{"name":"unpaired-rw","private":true,"type":"module"}"#);
    write(td_unpaired_rw.path(), "src/remap.ts", VITE_BROKEN_REWRITER);
    let ur_rep = run_json(td_unpaired_rw.path(), &[]);
    assert_eq!(ur_rep["cases"][0]["status"], "unknown", "report: {ur_rep}");
    assert!(ur_rep["cases"][0]["unknown_reason"].as_str().is_some_and(|r| r.contains("unpaired")));
}

#[test]
fn text_json_html_compact_round_trip_and_thread_determinism() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"roundtrip-fixture","private":true,"type":"module"}"#);
    write(td.path(), "src/esmEvaluator.ts", VITE_BROKEN_EVALUATOR);
    write(td.path(), "src/ssrStacktrace.ts", VITE_BROKEN_REWRITER);

    let text_out = slopzero(td.path(), &["--study", "sourcemaps"]);
    assert_eq!(code(&text_out), 0);
    let text = String::from_utf8(text_out.stdout).unwrap();
    assert!(text.contains("[sourcemaps]"), "{text}");
    assert!(text.contains("The first stack frame points to column 18 even though the expression starts at column 7."), "{text}");

    let json_val = run_json(td.path(), &[]);

    let html_out = slopzero(td.path(), &["--study", "sourcemaps", "--format", "html"]);
    assert_eq!(code(&html_out), 0);
    let html = String::from_utf8(html_out.stdout).unwrap();
    let embedded: Value = serde_json::from_str(extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#)).unwrap();
    assert_eq!(strip_timings(embedded), strip_timings(json_val.clone()));

    let compact_out = slopzero(td.path(), &["--study", "sourcemaps", "--format", "html", "--compact"]);
    assert_eq!(code(&compact_out), 0);
    let compact = String::from_utf8(compact_out.stdout).unwrap();
    let gz = extract_script(&compact, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    assert_eq!(strip_timings(decode_gzip_base64_json(gz)), strip_timings(json_val.clone()));

    // --study all includes sourcemaps cases.
    let all_out = slopzero(td.path(), &["--study", "all", "--format", "json"]);
    assert_eq!(code(&all_out), 0);
    let all_val: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    assert!(
        all_val["cases"].as_array().unwrap().iter().any(|c| c["study"] == "sourcemaps"),
        "expected sourcemaps in --study all: {all_val}"
    );

    // 1-thread vs 4-thread determinism.
    let run_threads = |n: &str| {
        let out = Command::new(env!("CARGO_BIN_EXE_slopzero"))
            .current_dir(td.path())
            .env("RAYON_NUM_THREADS", n)
            .args(["--study", "sourcemaps", "--format", "json"])
            .output()
            .unwrap();
        assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
        strip_timings(serde_json::from_slice::<Value>(&out.stdout).unwrap())
    };
    assert_eq!(run_threads("1"), run_threads("4"));
}
