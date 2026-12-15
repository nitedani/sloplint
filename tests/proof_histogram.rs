//! End-to-end integration tests for `histogram-bucket-conservation`
//! (default-ON P1 rule — zero CLI flags required).

mod support;

use serde_json::Value;
use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, json, repo, run_proof_study, write};
use tempfile::TempDir;

const METRIC_TS: &str = r#"export interface HistogramState {
  readonly buckets: ReadonlyArray<readonly [number, number]>;
  readonly count: number;
  readonly sum: number;
  readonly min: number;
  readonly max: number;
}

export function fromIterable(values: Iterable<number>): ReadonlyArray<number> {
  return Array.from(new Set(values)).sort((a, b) => a - b);
}

export function linear(start: number, width: number, count: number): ReadonlyArray<number> {
  const out: Array<number> = [];
  for (let i = 0; i < count; i++) {
    out.push(start + i * width);
  }
  out.push(Number.POSITIVE_INFINITY);
  return out;
}

export function makeHistogram(boundaries: ReadonlyArray<number>) {
  const values = new Array<number>(boundaries.length + 1).fill(0);
  let count = 0;
  let sum = 0;
  let min = Number.POSITIVE_INFINITY;
  let max = Number.NEGATIVE_INFINITY;

  return {
    update(value: number): void {
      let low = 0;
      let high = boundaries.length;
      while (low < high) {
        const mid = (low + high) >>> 1;
        if (value <= boundaries[mid]) {
          high = mid;
        } else {
          low = mid + 1;
        }
      }
      values[low] += 1;
      count += 1;
      sum += value;
      if (value < min) min = value;
      if (value > max) max = value;
    },
    snapshot(): HistogramState {
      const buckets: Array<readonly [number, number]> = [];
      let cumulative = 0;
      for (let i = 0; i < boundaries.length; i++) {
        cumulative += values[i];
        buckets.push([boundaries[i], cumulative]);
      }
      return { buckets, count, sum, min, max };
    },
  };
}
"#;

const OTLP_PARENT_TS: &str = r#"import type { HistogramState } from './Metric';

export interface OtlpHistogramDataPoint {
  readonly explicitBounds: ReadonlyArray<number>;
  readonly bucketCounts: ReadonlyArray<number>;
  readonly count: number;
  readonly sum: number;
}

export function exportOtlpHistogram(state: HistogramState): OtlpHistogramDataPoint {
  const size = state.buckets.length;
  const explicitBounds: Array<number> = [];
  const bucketCounts: Array<number> = [];
  let prev = 0;
  for (let i = 0; i < size; i++) {
    const [bound, count] = state.buckets[i];
    if (i < size - 1) {
      explicitBounds.push(bound);
    }
    bucketCounts.push(count - prev);
    prev = count;
  }
  return { explicitBounds, bucketCounts, count: state.count, sum: state.sum };
}
"#;

const OTEL_PARENT_TS: &str = r#"import type { HistogramState } from './Metric';

export interface OtelHistogramValue {
  readonly buckets: {
    readonly boundaries: ReadonlyArray<number>;
    readonly counts: ReadonlyArray<number>;
  };
  readonly count: number;
  readonly sum: number;
}

export function exportOtelHistogram(state: HistogramState): OtelHistogramValue {
  const size = state.buckets.length;
  const buckets = {
    boundaries: [] as Array<number>,
    counts: [] as Array<number>,
  };
  let idx = 0;
  let prev = 0;
  for (const [bound, value] of state.buckets) {
    if (idx < size - 1) {
      buckets.boundaries.push(bound);
    }
    buckets.counts.push(value - prev);
    prev = value;
    idx += 1;
  }
  return { buckets, count: state.count, sum: state.sum };
}
"#;

const PROMETHEUS_PARENT_TS: &str = r#"import type { HistogramState } from './Metric';

export function formatPrometheusHistogram(name: string, state: HistogramState): string {
  const lines: Array<string> = [];
  for (const [bound, count] of state.buckets) {
    lines.push(`${name}_bucket{le="${bound}"} ${count}`);
  }
  lines.push(`${name}_bucket{le="+Inf"} ${state.count}`);
  lines.push(`${name}_count ${state.count}`);
  lines.push(`${name}_sum ${state.sum}`);
  return lines.join('\n');
}
"#;

const OTLP_FIXED_TS: &str = r#"import type { HistogramState } from './Metric';

export interface OtlpHistogramDataPoint {
  readonly explicitBounds: ReadonlyArray<number>;
  readonly bucketCounts: ReadonlyArray<number>;
  readonly count: number;
  readonly sum: number;
}

export function exportOtlpHistogram(state: HistogramState): OtlpHistogramDataPoint {
  const explicitBounds: Array<number> = [];
  const bucketCounts: Array<number> = [];
  let prev = 0;
  for (const [bound, count] of state.buckets) {
    if (bound === Number.POSITIVE_INFINITY) continue;
    explicitBounds.push(bound);
    bucketCounts.push(count - prev);
    prev = count;
  }
  bucketCounts.push(state.count - prev);
  return { explicitBounds, bucketCounts, count: state.count, sum: state.sum };
}
"#;

const OTEL_FIXED_TS: &str = r#"import type { HistogramState } from './Metric';

export interface OtelHistogramValue {
  readonly buckets: {
    readonly boundaries: ReadonlyArray<number>;
    readonly counts: ReadonlyArray<number>;
  };
  readonly count: number;
  readonly sum: number;
}

export function exportOtelHistogram(state: HistogramState): OtelHistogramValue {
  const buckets = {
    boundaries: [] as Array<number>,
    counts: [] as Array<number>,
  };
  let prev = 0;
  for (const [bound, value] of state.buckets) {
    if (!Number.isFinite(bound)) continue;
    buckets.boundaries.push(bound);
    buckets.counts.push(value - prev);
    prev = value;
  }
  buckets.counts.push(state.count - prev);
  return { buckets, count: state.count, sum: state.sum };
}
"#;

const PROMETHEUS_FIXED_TS: &str = r#"import type { HistogramState } from './Metric';

export function formatPrometheusHistogram(name: string, state: HistogramState): string {
  const lines: Array<string> = [];
  for (const [bound, count] of state.buckets) {
    if (bound === Number.POSITIVE_INFINITY) continue;
    lines.push(`${name}_bucket{le="${bound}"} ${count}`);
  }
  lines.push(`${name}_bucket{le="+Inf"} ${state.count}`);
  lines.push(`${name}_count ${state.count}`);
  lines.push(`${name}_sum ${state.sum}`);
  return lines.join('\n');
}
"#;

const OTLP_BROKEN_FULL_TOTAL_TS: &str = r#"import type { HistogramState } from './Metric';

export function exportOtlpBrokenTotal(state: HistogramState) {
  const explicitBounds: Array<number> = [];
  const bucketCounts: Array<number> = [];
  let prev = 0;
  for (const [bound, count] of state.buckets) {
    if (bound === Number.POSITIVE_INFINITY) continue;
    explicitBounds.push(bound);
    bucketCounts.push(count - prev);
    prev = count;
  }
  bucketCounts.push(state.count);
  return { explicitBounds, bucketCounts, count: state.count };
}
"#;

fn metric_value<'a>(case: &'a Value, key_prefix: &str) -> &'a str {
    case["summary_metrics"]
        .as_array()
        .unwrap()
        .iter()
        .find_map(|pair| {
            let k = pair[0].as_str()?;
            if k.starts_with(key_prefix) { pair[1].as_str() } else { None }
        })
        .unwrap_or_else(|| panic!("missing metric `{key_prefix}` in {}", case["summary_metrics"]))
}

fn write_effect_fixture(root: &std::path::Path, otlp: &str, otel: &str, prom: &str) {
    write(root, "package.json", r#"{"name":"metrics-fixture","private":true,"type":"module"}"#);
    write(root, "src/Metric.ts", METRIC_TS);
    write(root, "src/OtlpMetrics.ts", otlp);
    write(root, "src/OtelMetrics.ts", otel);
    write(root, "src/PrometheusMetrics.ts", prom);
}

#[test]
fn effect_parent_and_fixed_default_cli_and_exact_grid_counts() {
    // 1. Vulnerable parent: default CLI (ZERO extra flags) emits `histogram-bucket-conservation` (P1)
    //    with exact counterexamples across all formats and 1-vs-4 thread determinism.
    let td_parent = TempDir::new().unwrap();
    write_effect_fixture(td_parent.path(), OTLP_PARENT_TS, OTEL_PARENT_TS, PROMETHEUS_PARENT_TS);

    let (exit, report) = json(td_parent.path(), &["--fail-on", "none"]);
    assert_eq!(exit, 0);
    let findings: Vec<&Value> =
        report["findings"].as_array().unwrap().iter().filter(|f| f["rule"].as_str() == Some("histogram-bucket-conservation")).collect();
    assert_eq!(findings.len(), 1, "expected 1 histogram-bucket-conservation finding: {findings:?}");
    assert_eq!(findings[0]["priority"], "P1");
    let msg = findings[0]["message"].as_str().unwrap();
    assert!(msg.contains("3810/7620"), "unexpected message: {msg}");
    assert!(msg.contains("[1]") && msg.contains("sample 1"), "unexpected message: {msg}");

    assert_default_cli_proof_rule_roundtrip(td_parent.path(), "histogram-bucket-conservation", None);

    // Library-level proof study verifies exact 3,810 / 7,620 breakdown and all 3 shortest witnesses.
    let parent_study = run_proof_study(td_parent.path(), "histogram", None);
    let cases = parent_study["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "{parent_study}");
    let c = &cases[0];
    assert_eq!(c["status"], "witness", "{c}");
    assert_eq!(metric_value(c, "Concrete grid decisions"), "7620 (3810 failing, 3810 passing)");
    let otlp_m = metric_value(c, "Exporter `exportOtlpHistogram`");
    assert!(
        otlp_m.contains("1270/2540 failing")
            && otlp_m.contains("finite-only: 1270 [776 mass loss, 494 cut loss with matching total]")
            && otlp_m.contains("explicit-+Inf: 0"),
        "otlp metric: {otlp_m}"
    );
    let otel_m = metric_value(c, "Exporter `exportOtelHistogram`");
    assert!(
        otel_m.contains("1270/2540 failing")
            && otel_m.contains("finite-only: 1270 [776 mass loss, 494 cut loss with matching total]")
            && otel_m.contains("explicit-+Inf: 0"),
        "otel metric: {otel_m}"
    );
    let prom_m = metric_value(c, "Exporter `formatPrometheusHistogram`");
    assert!(
        prom_m.contains("1270/2540 failing")
            && prom_m.contains("finite-only: 0")
            && prom_m.contains("explicit-+Inf: 1270")
            && prom_m.contains("duplicate-terminal: 1270"),
        "prom metric: {prom_m}"
    );

    let obs = c["observations"].as_array().unwrap().iter().filter_map(Value::as_str).collect::<Vec<_>>().join("\n");
    assert!(obs.contains("bounds [1], sample 1 -> no finite boundary and counts [1]"), "{obs}");
    assert!(obs.contains("bounds [1], sample 2 -> no finite boundary and counts [0] despite total 1"), "{obs}");
    assert!(obs.contains("bounds [1, +∞], sample 1 -> text has both le=\"Infinity\" and le=\"+Inf\""), "{obs}");

    // 2. Repaired head: 0 default CLI findings and ExhaustiveWithinScope (0/7620 failing).
    let td_fixed = TempDir::new().unwrap();
    write_effect_fixture(td_fixed.path(), OTLP_FIXED_TS, OTEL_FIXED_TS, PROMETHEUS_FIXED_TS);

    let (_, fixed_findings) = default_cli_proof_findings(td_fixed.path(), "histogram-bucket-conservation", None);
    assert!(fixed_findings.is_empty(), "expected 0 findings on fixed code: {fixed_findings:?}");

    let fixed_study = run_proof_study(td_fixed.path(), "histogram", None);
    let fc = &fixed_study["cases"][0];
    assert_eq!(fc["status"], "exhaustive_within_scope", "{fc}");
    assert_eq!(metric_value(fc, "Concrete grid decisions"), "7620 (0 failing, 7620 passing)");

    // 3. Diff contrast parent -> fixed shows `resolved (3810/7620 -> 0/7620)`.
    let td_git = repo(&[
        ("package.json", r#"{"name":"metrics-diff","private":true,"type":"module"}"#),
        ("src/Metric.ts", METRIC_TS),
        ("src/OtlpMetrics.ts", OTLP_PARENT_TS),
        ("src/OtelMetrics.ts", OTEL_PARENT_TS),
        ("src/PrometheusMetrics.ts", PROMETHEUS_PARENT_TS),
    ]);
    write(td_git.path(), "src/OtlpMetrics.ts", OTLP_FIXED_TS);
    write(td_git.path(), "src/OtelMetrics.ts", OTEL_FIXED_TS);
    write(td_git.path(), "src/PrometheusMetrics.ts", PROMETHEUS_FIXED_TS);
    commit(td_git.path(), "fix histogram exporters");

    let diff_study = run_proof_study(td_git.path(), "histogram", Some("HEAD~1..HEAD"));
    let dc = &diff_study["cases"][0];
    assert_eq!(dc["status"], "exhaustive_within_scope", "{dc}");
    assert_eq!(metric_value(dc, "Diff contrast"), "resolved (3810/7620 -> 0/7620)");
}

#[test]
fn broken_full_total_mutation_overstates_mass_2508_times() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"broken-total","private":true,"type":"module"}"#);
    write(td.path(), "src/Metric.ts", METRIC_TS);
    write(td.path(), "src/OtlpBroken.ts", OTLP_BROKEN_FULL_TOTAL_TS);

    let (exit, findings) = default_cli_proof_findings(td.path(), "histogram-bucket-conservation", None);
    assert_eq!(exit, 1, "P1 proof rule must fail default scan");
    assert_eq!(findings.len(), 1, "{findings:?}");

    let study = run_proof_study(td.path(), "histogram", None);
    let c = &study["cases"][0];
    assert_eq!(c["status"], "witness", "{c}");
    assert_eq!(metric_value(c, "Concrete grid decisions"), "2540 (2508 failing, 32 passing)");
    let exp_m = metric_value(c, "Exporter `exportOtlpBrokenTotal`");
    assert!(
        exp_m.contains("2508/2540 failing")
            && exp_m.contains("mass-overstatement: 2508")
            && exp_m.contains("all-overflow-controls-passed: 32"),
        "{exp_m}"
    );
}

#[test]
fn infinity_spelling_control_passes() {
    let metric_inf = METRIC_TS.replace("Number.POSITIVE_INFINITY", "Infinity");
    let otlp_inf = OTLP_FIXED_TS.replace("Number.POSITIVE_INFINITY", "Infinity");
    let prom_inf = PROMETHEUS_FIXED_TS.replace("Number.POSITIVE_INFINITY", "Infinity");

    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"inf-spelling","private":true,"type":"module"}"#);
    write(td.path(), "src/Metric.ts", &metric_inf);
    write(td.path(), "src/OtlpMetrics.ts", &otlp_inf);
    write(td.path(), "src/OtelMetrics.ts", OTEL_FIXED_TS);
    write(td.path(), "src/PrometheusMetrics.ts", &prom_inf);

    let (_, findings) = default_cli_proof_findings(td.path(), "histogram-bucket-conservation", None);
    assert!(findings.is_empty(), "Infinity spelling must pass with 0 findings: {findings:?}");

    let study = run_proof_study(td.path(), "histogram", None);
    assert_eq!(study["cases"][0]["status"], "exhaustive_within_scope", "{study}");
    assert_eq!(metric_value(&study["cases"][0], "Concrete grid decisions"), "7620 (0 failing, 7620 passing)");
}

#[test]
fn renamed_files_and_identifiers_preserve_verdict() {
    let renamed_producer = r#"export interface DistSnapshot {
  readonly entries: ReadonlyArray<readonly [number, number]>;
  readonly observations: number;
  readonly totalSum: number;
}

export function buildLinearCuts(base: number, step: number, n: number): ReadonlyArray<number> {
  const cuts: Array<number> = [];
  for (let i = 0; i < n; i++) {
    cuts.push(base + i * step);
  }
  cuts.push(Infinity);
  return cuts;
}

export function createDistribution(cuts: ReadonlyArray<number>) {
  const slots = new Array<number>(cuts.length + 1).fill(0);
  let observations = 0;
  let totalSum = 0;
  return {
    record(x: number): void {
      let lo = 0;
      let hi = cuts.length;
      while (lo < hi) {
        const m = (lo + hi) >>> 1;
        if (x <= cuts[m]) hi = m;
        else lo = m + 1;
      }
      slots[lo] += 1;
      observations += 1;
      totalSum += x;
    },
    read(): DistSnapshot {
      const entries: Array<readonly [number, number]> = [];
      let acc = 0;
      for (let i = 0; i < cuts.length; i++) {
        acc += slots[i];
        entries.push([cuts[i], acc]);
      }
      return { entries, observations, totalSum };
    },
  };
}
"#;

    let wire_a_bug = r#"import type { DistSnapshot } from './bins';

export function serializeWireA(snap: DistSnapshot) {
  const n = snap.entries.length;
  const cuts: Array<number> = [];
  const deltas: Array<number> = [];
  let last = 0;
  for (let k = 0; k < n; k++) {
    const [cut, cum] = snap.entries[k];
    if (k < n - 1) cuts.push(cut);
    deltas.push(cum - last);
    last = cum;
  }
  return { cuts, deltas, observations: snap.observations };
}
"#;

    let wire_b_bug = r#"import type { DistSnapshot } from './bins';

export function serializeWireB(snap: DistSnapshot) {
  const n = snap.entries.length;
  const cuts: Array<number> = [];
  const deltas: Array<number> = [];
  let cursor = 0;
  let last = 0;
  for (const [cut, cum] of snap.entries) {
    if (cursor < n - 1) cuts.push(cut);
    deltas.push(cum - last);
    last = cum;
    cursor += 1;
  }
  return { cuts, deltas, observations: snap.observations };
}
"#;

    let text_sink_bug = r#"import type { DistSnapshot } from './bins';

export function renderLines(prefix: string, snap: DistSnapshot): string {
  const rows: Array<string> = [];
  for (const [cut, cum] of snap.entries) {
    rows.push(`${prefix}_bucket{le="${cut}"} ${cum}`);
  }
  rows.push(`${prefix}_bucket{le="+Inf"} ${snap.observations}`);
  return rows.join('\n');
}
"#;

    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"renamed-dist","private":true,"type":"module"}"#);
    write(td.path(), "src/bins.ts", renamed_producer);
    write(td.path(), "src/wire_a.ts", wire_a_bug);
    write(td.path(), "src/wire_b.ts", wire_b_bug);
    write(td.path(), "src/text_sink.ts", text_sink_bug);

    let (exit, findings) = default_cli_proof_findings(td.path(), "histogram-bucket-conservation", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1, "{findings:?}");

    let study = run_proof_study(td.path(), "histogram", None);
    assert_eq!(study["cases"][0]["status"], "witness", "{study}");
    assert_eq!(metric_value(&study["cases"][0], "Concrete grid decisions"), "7620 (3810 failing, 3810 passing)");
}

#[test]
fn soundness_blockers_return_unknown_and_zero_cli_findings() {
    // 1. Unsorted / duplicate boundaries outside modeled producer -> Unknown + 0 CLI findings
    let unsorted_metric = format!("{METRIC_TS}\nexport const BAD_BOUNDS = [10, 5, 20];\n");
    let td_unsorted = TempDir::new().unwrap();
    write(td_unsorted.path(), "package.json", r#"{"name":"blk-unsorted","private":true,"type":"module"}"#);
    write(td_unsorted.path(), "src/Metric.ts", &unsorted_metric);
    write(td_unsorted.path(), "src/OtlpMetrics.ts", OTLP_PARENT_TS);
    let s_unsorted = run_proof_study(td_unsorted.path(), "histogram", None);
    assert_eq!(s_unsorted["cases"][0]["status"], "unknown", "{s_unsorted}");
    assert!(s_unsorted["cases"][0]["unknown_reason"].as_str().unwrap().contains("unsorted"), "{s_unsorted}");
    let (_, f_unsorted) = default_cli_proof_findings(td_unsorted.path(), "histogram-bucket-conservation", None);
    assert!(f_unsorted.is_empty(), "{f_unsorted:?}");

    // 2. NaN handling -> Unknown + 0 CLI findings
    let nan_metric = METRIC_TS.replace("let low = 0;", "if (Number.isNaN(value)) return;\n      let low = 0;");
    let td_nan = TempDir::new().unwrap();
    write(td_nan.path(), "package.json", r#"{"name":"blk-nan","private":true,"type":"module"}"#);
    write(td_nan.path(), "src/Metric.ts", &nan_metric);
    write(td_nan.path(), "src/OtlpMetrics.ts", OTLP_PARENT_TS);
    let s_nan = run_proof_study(td_nan.path(), "histogram", None);
    assert_eq!(s_nan["cases"][0]["status"], "unknown", "{s_nan}");
    assert!(s_nan["cases"][0]["unknown_reason"].as_str().unwrap().contains("NaN"), "{s_nan}");
    let (_, f_nan) = default_cli_proof_findings(td_nan.path(), "histogram-bucket-conservation", None);
    assert!(f_nan.is_empty(), "{f_nan:?}");

    // 3. Counter wrap (Uint32Array) -> Unknown + 0 CLI findings
    let wrap_metric = METRIC_TS.replace("new Array<number>(boundaries.length + 1).fill(0)", "new Uint32Array(boundaries.length + 1)");
    let td_wrap = TempDir::new().unwrap();
    write(td_wrap.path(), "package.json", r#"{"name":"blk-wrap","private":true,"type":"module"}"#);
    write(td_wrap.path(), "src/Metric.ts", &wrap_metric);
    write(td_wrap.path(), "src/OtlpMetrics.ts", OTLP_PARENT_TS);
    let s_wrap = run_proof_study(td_wrap.path(), "histogram", None);
    assert_eq!(s_wrap["cases"][0]["status"], "unknown", "{s_wrap}");
    assert!(s_wrap["cases"][0]["unknown_reason"].as_str().unwrap().contains("counter wrap"), "{s_wrap}");
    let (_, f_wrap) = default_cli_proof_findings(td_wrap.path(), "histogram-bucket-conservation", None);
    assert!(f_wrap.is_empty(), "{f_wrap:?}");

    // 4. Temporal delta reset -> Unknown + 0 CLI findings
    let reset_metric =
        METRIC_TS.replace("return { buckets, count, sum, min, max };", "values.fill(0);\n      return { buckets, count, sum, min, max };");
    let td_reset = TempDir::new().unwrap();
    write(td_reset.path(), "package.json", r#"{"name":"blk-reset","private":true,"type":"module"}"#);
    write(td_reset.path(), "src/Metric.ts", &reset_metric);
    write(td_reset.path(), "src/OtlpMetrics.ts", OTLP_PARENT_TS);
    let s_reset = run_proof_study(td_reset.path(), "histogram", None);
    assert_eq!(s_reset["cases"][0]["status"], "unknown", "{s_reset}");
    assert!(s_reset["cases"][0]["unknown_reason"].as_str().unwrap().contains("temporal delta reset"), "{s_reset}");
    let (_, f_reset) = default_cli_proof_findings(td_reset.path(), "histogram-bucket-conservation", None);
    assert!(f_reset.is_empty(), "{f_reset:?}");

    // 5. Unresolved custom aggregation callback -> Unknown + 0 CLI findings
    let custom_agg_otlp = r#"import type { HistogramState } from './Metric';

export function exportOtlpCustom(state: HistogramState, aggregate: (x: number) => number) {
  const explicitBounds: Array<number> = [];
  const bucketCounts: Array<number> = [];
  let prev = 0;
  for (const [bound, count] of state.buckets) {
    if (bound === Number.POSITIVE_INFINITY) continue;
    explicitBounds.push(bound);
    bucketCounts.push(aggregate(count - prev));
    prev = count;
  }
  bucketCounts.push(state.count - prev);
  return { explicitBounds, bucketCounts, count: state.count };
}
"#;
    let td_agg = TempDir::new().unwrap();
    write(td_agg.path(), "package.json", r#"{"name":"blk-agg","private":true,"type":"module"}"#);
    write(td_agg.path(), "src/Metric.ts", METRIC_TS);
    write(td_agg.path(), "src/OtlpMetrics.ts", custom_agg_otlp);
    let s_agg = run_proof_study(td_agg.path(), "histogram", None);
    assert_eq!(s_agg["cases"][0]["status"], "unknown", "{s_agg}");
    assert!(s_agg["cases"][0]["unknown_reason"].as_str().unwrap().contains("unresolved custom aggregation"), "{s_agg}");
    let (_, f_agg) = default_cli_proof_findings(td_agg.path(), "histogram-bucket-conservation", None);
    assert!(f_agg.is_empty(), "{f_agg:?}");

    // 6. Ordinary non-histogram TypeScript code -> 0 cases, 0 findings
    let td_plain = TempDir::new().unwrap();
    write(td_plain.path(), "package.json", r#"{"name":"plain","private":true,"type":"module"}"#);
    write(
        td_plain.path(),
        "src/math.ts",
        "export function prefixDiff(xs: number[]): number[] {\n  const out: number[] = [];\n  let prev = 0;\n  for (const x of xs) { out.push(x - prev); prev = x; }\n  return out;\n}\n",
    );
    let s_plain = run_proof_study(td_plain.path(), "histogram", None);
    assert_eq!(s_plain["cases"].as_array().unwrap().len(), 0, "{s_plain}");
    let (_, f_plain) = default_cli_proof_findings(td_plain.path(), "histogram-bucket-conservation", None);
    assert!(f_plain.is_empty(), "{f_plain:?}");
}
