mod support;

use serde_json::Value;
use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, repo, run_proof_study, write};

const RULE: &str = "incremental-line-break-drift";
const PATH: &str = "src/document.ts";

const SCANNER: &str = r#"
const enum Code { CR = 13, LF = 10 }
function separator(c: number) { return c === Code.CR || c === Code.LF }
function scan(s: string, initial: boolean, base = 0) {
  const starts = initial ? [base] : [];
  for (let k = 0; k < s.length; k++) {
    const ch = s.charCodeAt(k);
    if (separator(ch)) {
      if (ch === Code.CR && k + 1 < s.length && s.charCodeAt(k + 1) === Code.LF) k++;
      starts.push(base + k + 1);
    }
  }
  return starts;
}
"#;

const DOCUMENT: &str = r#"
type Point = { row: number, col: number };
type Edit = { range: { from: Point, to: Point }, value: string, length?: number };
function ordered(r: Edit["range"]) {
  const a = r.from;
  const b = r.to;
  if (a.row > b.row || (a.row === b.row && a.col > b.col)) return {from: b, to: a};
  return r;
}
export class BufferDoc {
  private text: string;
  private offsets: number[] | undefined;
  constructor(raw: string) { this.text = raw; this.offsets = undefined }
  private read() {
    if (this.offsets === undefined) this.offsets = scan(this.text, true);
    return this.offsets;
  }
  get count() { return this.read().length }
  private trim(k: number, start: number) {
    while (k > start && separator(this.text.charCodeAt(k - 1))) k--;
    return k;
  }
  private at(p: Point) {
    const xs = this.read();
    if (p.row >= xs.length) return this.text.length;
    else if (p.row < 0) return 0;
    const origin = xs[p.row];
    if (p.col <= 0) return origin;
    const next = p.row + 1 < xs.length ? xs[p.row + 1] : this.text.length;
    const offset = Math.min(origin + p.col, next);
    return this.trim(offset, origin);
  }
  private static incremental(input: Edit) {
    const e = input;
    return e !== undefined && e !== null && typeof e.value === 'string' &&
      e.range !== undefined && (e.length === undefined || typeof e.length === 'number');
  }
  update(events: Edit[]) {
    for (const change of events) {
      if (BufferDoc.incremental(change)) {
        const range = ordered(change.range);
        const i = this.at(range.from);
        const j = this.at(range.to);
        this.text = this.text.substring(0, i) + change.value + this.text.substring(j, this.text.length);
        /* guard */
        const lo = Math.max(range.from.row, 0);
        const hi = Math.max(range.to.row, 0);
        const xs = this.offsets!;
        const extra = scan(change.value, false, i);
        if (hi - lo === extra.length) {
          for (let k = 0, n = extra.length; k < n; k++) xs[k + lo + 1] = extra[k];
        } else {
          if (extra.length < 10000) {
            xs.splice(lo + 1, hi - lo, ...extra);
          } else {
            this.offsets = xs.slice(0,lo + 1).concat(extra, xs.slice(hi + 1));
          }
        }
        const delta = change.value.length - (j - i);
        if (delta !== 0) {
          for (let k = lo + 1 + extra.length, n = xs.length; k < n; k++) xs[k] = xs[k] + delta;
        }
      }
    }
  }
}
"#;

fn source(test: &str) -> String {
    let code = format!("{SCANNER}{DOCUMENT}");
    if test.is_empty() {
        return code;
    }
    code.replace(
        "/* guard */",
        &format!(
            r#"
      const end = i + change.value.length;
      const left = this.text.charCodeAt(i - 1) === Code.CR && this.text.charCodeAt(i) === Code.LF;
      const right = this.text.charCodeAt(end - 1) === Code.CR && this.text.charCodeAt(end) === Code.LF;
      if ({test}) {{ this.offsets = undefined; continue; }}"#
        ),
    )
}

fn metric<'a>(case: &'a Value, key: &str) -> &'a str {
    case["summary_metrics"].as_array().unwrap().iter().find(|pair| pair[0] == key).unwrap()[1].as_str().unwrap()
}

#[test]
fn shortest_edit_and_join_partition_reach_default_cli() {
    let dir = repo(&[(PATH, &source(""))]);
    let report = run_proof_study(dir.path(), "line-break", None);
    let case = &report["cases"][0];
    assert_eq!(case["status"], "witness", "{report}");
    assert_eq!(metric(case, "Drifting edits"), "5869 / 55520");
    assert_eq!(metric(case, "Left only"), "2907 / 2907");
    assert_eq!(metric(case, "Right only"), "2907 / 2907");
    assert_eq!(metric(case, "Both ends"), "44 / 44");
    assert_eq!(metric(case, "Deletion"), "11 / 11");
    assert_eq!(metric(case, "Neither"), "0 / 49651");
    assert_eq!(case["input"], r#""\n" [0, 0) <- "\r""#);
    let observed = case["observations"][0].as_str().unwrap();
    assert!(observed.contains("[0, 1, 2] (3 lines)") && observed.contains("[0, 2] (2 lines)"));
    let (_, findings) = default_cli_proof_findings(dir.path(), RULE, None);
    assert_eq!(findings.len(), 1);
    assert_eq!(findings[0]["priority"], "P1");
    assert_default_cli_proof_rule_roundtrip(dir.path(), RULE, None);
}

#[test]
fn guards_rebuild_on_the_joins_they_actually_cover() {
    for (guard, expected) in [("left || right", 0), ("right || left", 0), ("left && right", 5814), ("left", 2907), ("right", 2907)] {
        let dir = repo(&[(PATH, &source(guard))]);
        let report = run_proof_study(dir.path(), "line-break", None);
        let case = &report["cases"][0];
        assert_eq!(case["status"], if expected == 0 { "exhaustive_within_scope" } else { "witness" }, "{guard}: {report}");
        assert_eq!(metric(case, "Drifting edits"), format!("{expected} / 55520"));
        assert_eq!(metric(case, "Deletion"), "0 / 11");
        assert_eq!(metric(case, "Both ends"), "0 / 44");
        let (_, findings) = default_cli_proof_findings(dir.path(), RULE, None);
        assert_eq!(findings.len(), usize::from(expected > 0));
    }
}

#[test]
fn renamed_regression_compares_with_the_fixed_base() {
    let rename = |s: String| {
        s.replace("scan", "build")
            .replace("offsets", "indices")
            .replace("text", "payload")
            .replace("read", "lookup")
            .replace("BufferDoc", "Paper")
            .replace("change", "event")
            .replace("Code.", "Codes.")
            .replace("enum Code ", "enum Codes ")
            .replace("extra", "inserted")
    };
    let path = "lib/paper.ts";
    let dir = repo(&[(path, &rename(source("left || right")))]);
    write(dir.path(), path, &rename(source("")));
    commit(dir.path(), "drop invalidation");
    let diff = Some("main..HEAD");
    let report = run_proof_study(dir.path(), "line-break", diff);
    let case = &report["cases"][0];
    assert_eq!(case["status"], "witness", "{report}");
    assert_eq!(metric(case, "Diff vs base"), "Regression: 0 / 55520 -> 5869 / 55520");
    assert_eq!(default_cli_proof_findings(dir.path(), RULE, diff).1.len(), 1);
}

#[test]
fn unsupported_scanners_edits_and_observers_abstain() {
    let parent = source("");
    let variants = [
        parent.replace("c === Code.CR || ", ""),
        parent.replace("xs.splice(", "xs.customSplice("),
        parent.replace("this.text = raw;", r#"this.text = raw.replaceAll("\r", "");"#),
        parent.replace("get count()", "private get count()"),
        parent.replace("const xs = this.offsets!", "const xs = this.other!"),
        parent.replace("xs[k] + delta", "xs[k] - delta"),
        parent.replace("return this.trim(offset, origin)", "return 0"),
        parent.replace("ordered(change.range)", "unknownClamp(change.range)"),
        parent.replace("e.range !== undefined", "e.range === undefined"),
        parent.replace("const enum Code", "const Math = custom; const enum Code"),
        format!("String.prototype.charCodeAt = custom; {parent}"),
        parent.replace("private offsets: number[] | undefined;", "private offsets = [];").replace("this.offsets = undefined", ""),
        source("left || right").replace("end - 1", "j - 1"),
        source("left || right").replace("this.offsets = undefined; continue", "this.other = undefined; continue"),
    ];
    let dir = repo(&[]);
    for (i, s) in variants.iter().enumerate() {
        write(dir.path(), &format!("doc{i}.ts"), s)
    }
    let report = run_proof_study(dir.path(), "line-break", None);
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), variants.len());
    for case in cases {
        assert_eq!(case["status"], "unknown", "{case}");
    }
    assert!(default_cli_proof_findings(dir.path(), RULE, None).1.is_empty());
}

#[test]
fn factory_exposes_cached_starts_for_direct_offsets() {
    let doc = r#"
export function make(text: string) {
  return {
    text, cache: undefined as number[] | undefined,
    starts() {
      if (this.cache === undefined) this.cache = scan(this.text, true);
      return this.cache;
    },
    replace(i: number, j: number, t: string, from: number, to: number) {
      this.text = this.text.slice(0, i) + t + this.text.slice(j);
      const a = this.cache!;
      const inserted = scan(t, false, i);
      a.splice(from + 1, to - from, ...inserted);
      const d = t.length - (j - i);
      for (let n = from + 1 + inserted.length; n < a.length; n++) a[n] += d;
    }
  }
}"#;
    let dir = repo(&[(PATH, &format!("{SCANNER}{doc}"))]);
    let report = run_proof_study(dir.path(), "line-break", None);
    let case = &report["cases"][0];
    assert_eq!(case["status"], "witness", "{report}");
    assert_eq!(metric(case, "Drifting edits"), "5869 / 55520");
    let fixed = doc.replace(
        "const a = this.cache!",
        r#"
      const end = i + t.length;
      if ((this.text[i-1] === '\r' && this.text[i] === '\n') ||
          (this.text[end-1] === '\r' && this.text[end] === '\n')) {
        this.cache = undefined;
        return;
      }
      const a = this.cache!"#,
    );
    write(dir.path(), PATH, &format!("{SCANNER}{fixed}"));
    let report = run_proof_study(dir.path(), "line-break", None);
    assert_eq!(report["cases"][0]["status"], "exhaustive_within_scope", "{report}");
}
