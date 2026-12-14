//! End-to-end integration tests for `--study leases` (Protocol Lease & Deadline Gap Prover).

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use support::{code, commit, repo, slopzero, write};
use tempfile::TempDir;

const CONSTANTS_TS: &str = r#"
export const PAUSE_TIMEOUT_MS = 60 * 1000
export const PAUSE_RENEW_MS = 20 * 1000
"#;

const TELEFUNC_SHAPE_SENDER_TS: &str = r#"
import { PAUSE_RENEW_MS } from '../constants'

export class LeaseRenewalSender {
  private paused = new Set<number>()
  private renewTimer: ReturnType<typeof setTimeout> | null = null
  private stopped = false

  constructor(private readonly flowId: string) {}

  pause(index: number) {
    this.paused.add(index)
    void this.send()
  }

  private scheduleRenew() {
    if (this.renewTimer) clearTimeout(this.renewTimer)
    if (this.stopped || this.paused.size === 0) return
    this.renewTimer = setTimeout(() => {
      void this.send()
    }, PAUSE_RENEW_MS)
  }

  private async send() {
    if (this.stopped) return
    try {
      const res = await fetch('/api/flow', {
        method: 'POST',
        headers: { 'x-flow-id': this.flowId },
        body: JSON.stringify({ flowId: this.flowId, paused: [...this.paused] }),
      })
      if (res.status === 404) {
        this.stop()
        return
      }
      await res.text()
    } catch {
      // retry on next renewal window
    } finally {
      if (!this.stopped && this.paused.size > 0) {
        this.scheduleRenew()
      }
    }
  }

  stop() {
    this.stopped = true
    if (this.renewTimer) clearTimeout(this.renewTimer)
    this.renewTimer = null
  }
}
"#;

const TELEFUNC_SHAPE_HOLDER_TS: &str = r#"
import { PAUSE_TIMEOUT_MS } from '../constants'

export class LeasePauseHolder {
  private paused = new Set<number>()
  private expiryTimer: ReturnType<typeof setTimeout> | null = null

  constructor(private readonly onResume: () => void) {}

  apply(flowId: string, indices: number[]) {
    if (this.expiryTimer) clearTimeout(this.expiryTimer)
    this.paused = new Set(indices)
    if (this.paused.size > 0 && flowId) {
      this.expiryTimer = setTimeout(() => {
        this.paused.clear()
        this.onResume()
      }, PAUSE_TIMEOUT_MS)
    }
  }

  isPaused(index: number): boolean {
    return this.paused.has(index)
  }
}
"#;

const SAFE_BOUNDED_SENDER_TS: &str = r#"
import { PAUSE_TIMEOUT_MS } from '../constants'

const FAST_RENEW_MS = 5_000
const REQUEST_TIMEOUT_MS = 4_000

export class BoundedLeaseRenewer {
  private paused = new Set<number>()
  private interval: ReturnType<typeof setInterval> | null = null

  constructor(private readonly flowId: string) {
    void PAUSE_TIMEOUT_MS
  }

  start(index: number) {
    this.paused.add(index)
    this.interval = setInterval(() => {
      void this.renewOnce()
    }, FAST_RENEW_MS)
  }

  private async renewOnce() {
    if (this.paused.size === 0) return
    try {
      const res = await fetch('/api/flow', {
        method: 'POST',
        headers: { 'x-flow-id': this.flowId },
        signal: AbortSignal.timeout(REQUEST_TIMEOUT_MS),
        body: JSON.stringify({ flowId: this.flowId, paused: [...this.paused] }),
      })
      if (res.status === 404) {
        this.stop()
        return
      }
      await res.text()
    } catch {
      // next interval tick retries independently
    }
  }

  stop() {
    if (this.interval) clearInterval(this.interval)
    this.interval = null
  }
}
"#;

const SYMBOLIC_HOLDER_TS: &str = r#"
export class DynamicLeaseHolder {
  private leases = new Set<string>()
  private timer: ReturnType<typeof setTimeout> | null = null

  refresh(leaseId: string, dynamicExpireMs: number) {
    if (this.timer) clearTimeout(this.timer)
    this.leases.add(leaseId)
    this.timer = setTimeout(() => {
      this.leases.clear()
    }, dynamicExpireMs)
  }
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

#[test]
fn proves_exact_thresholds_tie_and_stall_for_telefunc_shape_lease_pair() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"lease-fixture","private":true,"type":"module"}"#);
    write(td.path(), "src/constants.ts", CONSTANTS_TS);
    write(td.path(), "src/client/sender.ts", TELEFUNC_SHAPE_SENDER_TS);
    write(td.path(), "src/server/holder.ts", TELEFUNC_SHAPE_HOLDER_TS);

    let out = slopzero(td.path(), &["--study", "leases", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["study"], "leases");

    let cases = report["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "expected 1 lease pair case: {report}");
    let case = &cases[0];
    assert_eq!(case["study"], "leases");
    assert_eq!(case["status"], "witness");

    let lab = &case["interactive"];
    assert_eq!(lab["kind"], "leases");
    assert_eq!(lab["renew_ms"], 20_000);
    assert_eq!(lab["expire_ms"], 60_000);
    assert_eq!(lab["blocking_reply_wait"], true);
    assert_eq!(lab["unbounded_reply_wait"], true);
    assert_eq!(lab["cancels_on_refresh"], true);
    assert_eq!(lab["max_safe_failure_ms"], 4_999);
    assert_eq!(lab["tie_failure_ms"], 5_000);
    assert_eq!(lab["formula"], "G = R + (k + 1) * 20000 + sum(J_i) + sum(F_i) + U < 60000");

    let scenarios = lab["scenarios"].as_array().expect("scenarios");
    let find = |id: &str| scenarios.iter().find(|s| s["id"] == id).unwrap_or_else(|| panic!("missing scenario {id}"));

    let safe = find("safe");
    assert_eq!(safe["verdict"], "safe");
    assert_eq!(safe["breaks"], false);
    assert_eq!(safe["failed_ms"], 4_999);
    assert_eq!(safe["apply_ms"], 59_999);
    assert_eq!(safe["margin_ms"], 1);
    assert_eq!(safe["gap_ms"], 0);

    let tie = find("tie");
    assert_eq!(tie["verdict"], "tie");
    assert_eq!(tie["breaks"], true);
    assert_eq!(tie["failed_ms"], 5_000);
    assert_eq!(tie["apply_ms"], 60_000);
    assert_ne!(tie["apply_wins_outcome"], tie["expire_wins_outcome"]);
    assert!(tie["apply_wins_outcome"].as_str().unwrap().contains("clearTimeout"));

    let gap = find("gap");
    assert_eq!(gap["verdict"], "gap");
    assert_eq!(gap["breaks"], true);
    assert_eq!(gap["failed_ms"], 6_000);
    assert_eq!(gap["apply_ms"], 61_000);
    assert_eq!(gap["gap_ms"], 1_000);
    let times: Vec<u64> = gap["timeline"].as_array().unwrap().iter().filter_map(|e| e["time_ms"].as_u64()).collect();
    assert_eq!(times, vec![0, 5_000, 27_000, 33_000, 55_000, 60_000, 61_000]);

    let stall = find("stall");
    assert_eq!(stall["verdict"], "stall");
    assert_eq!(stall["stall"], true);
    assert_eq!(stall["breaks"], true);
    assert!(stall["apply_ms"].is_null());

    // Also included under `--study all`.
    let all_out = slopzero(td.path(), &["--study", "all", "--format", "json"]);
    assert_eq!(code(&all_out), 0);
    let all_report: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    assert!(all_report["cases"].as_array().unwrap().iter().any(|c| c["study"] == "leases"), "expected leases case in --study all");
}

#[test]
fn proves_safe_negative_control_exhaustive_within_scope() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"safe-lease","private":true,"type":"module"}"#);
    write(td.path(), "src/constants.ts", CONSTANTS_TS);
    write(td.path(), "src/client/sender.ts", SAFE_BOUNDED_SENDER_TS);
    write(td.path(), "src/server/holder.ts", TELEFUNC_SHAPE_HOLDER_TS);

    let out = slopzero(td.path(), &["--study", "leases", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 safe case: {report}");

    let case = &cases[0];
    assert_eq!(case["status"], "exhaustive_within_scope");
    let lab = &case["interactive"];
    assert_eq!(lab["renew_ms"], 5_000);
    assert_eq!(lab["expire_ms"], 60_000);
    assert_eq!(lab["blocking_reply_wait"], false);
    assert_eq!(lab["unbounded_reply_wait"], false);
    assert_eq!(lab["reply_timeout_ms"], 4_000);

    for sc in lab["scenarios"].as_array().unwrap() {
        assert_eq!(sc["breaks"], false, "expected zero breaking scenarios in safe control: {sc}");
        assert_eq!(sc["gap_ms"], 0, "expected zero gap in safe control: {sc}");
    }
}

#[test]
fn reports_unknown_for_symbolic_non_constant_duration() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"sym-lease","private":true,"type":"module"}"#);
    write(td.path(), "src/constants.ts", CONSTANTS_TS);
    write(td.path(), "src/client/sender.ts", TELEFUNC_SHAPE_SENDER_TS);
    write(td.path(), "src/server/holder.ts", SYMBOLIC_HOLDER_TS);

    let out = slopzero(td.path(), &["--study", "leases", "--format", "json"]);
    assert_eq!(code(&out), 0);
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 symbolic unknown case: {report}");
    assert_eq!(cases[0]["status"], "unknown");
    assert!(
        cases[0]["unknown_reason"].as_str().unwrap_or("").contains("dynamicExpireMs"),
        "expected symbolic reason naming parameter: {}",
        cases[0]
    );
}

#[test]
fn diff_mode_contrasts_witness_resolved_to_exhaustive_clean() {
    let td = repo(&[
        ("package.json", r#"{"name":"diff-lease","private":true,"type":"module"}"#),
        ("src/constants.ts", CONSTANTS_TS),
        ("src/client/sender.ts", TELEFUNC_SHAPE_SENDER_TS),
        ("src/server/holder.ts", TELEFUNC_SHAPE_HOLDER_TS),
    ]);

    write(td.path(), "src/client/sender.ts", SAFE_BOUNDED_SENDER_TS);
    commit(td.path(), "bound reply timeout and tighten renewal interval");

    let out = slopzero(td.path(), &["--diff", "main..HEAD", "--study", "leases", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert!(report["base"].is_string());
    assert!(report["head"].is_string());

    let case = &report["cases"][0];
    assert_eq!(case["status"], "exhaustive_within_scope");
    let metrics = case["summary_metrics"].as_array().unwrap();
    let diff_metric = metrics.iter().find(|pair| pair[0] == "Diff vs base").map(|pair| pair[1].as_str().unwrap_or(""));
    assert_eq!(diff_metric, Some("resolved: witness -> gap-free within modeled bounds"));
}

#[test]
fn html_study_lab_and_deterministic_outputs_match() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"html-lease","private":true,"type":"module"}"#);
    write(td.path(), "src/constants.ts", CONSTANTS_TS);
    write(td.path(), "src/client/sender.ts", TELEFUNC_SHAPE_SENDER_TS);
    write(td.path(), "src/server/holder.ts", TELEFUNC_SHAPE_HOLDER_TS);

    let json1 = slopzero(td.path(), &["--study", "leases", "--format", "json"]);
    let json2 = slopzero(td.path(), &["--study", "leases", "--format", "json"]);
    assert_eq!(code(&json1), 0);
    assert_eq!(code(&json2), 0);
    let j1: Value = serde_json::from_slice(&json1.stdout).unwrap();
    let j2: Value = serde_json::from_slice(&json2.stdout).unwrap();
    assert_eq!(strip_timings(j1.clone()), strip_timings(j2));

    let html_out = slopzero(td.path(), &["--study", "leases", "--format", "html"]);
    assert_eq!(code(&html_out), 0);
    let html = String::from_utf8(html_out.stdout).unwrap();
    assert!(html.contains("buildLeaseLab"), "expected buildLeaseLab renderer in HTML bundle");
    let embedded = extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#);
    let parsed_html: Value = serde_json::from_str(embedded).unwrap();
    assert_eq!(strip_timings(parsed_html), strip_timings(j1.clone()));

    let compact_out = slopzero(td.path(), &["--study", "leases", "--format", "html", "--compact"]);
    assert_eq!(code(&compact_out), 0);
    let compact = String::from_utf8(compact_out.stdout).unwrap();
    let gz = extract_script(&compact, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    assert_eq!(strip_timings(decode_gzip_base64_json(gz)), strip_timings(j1));
}

#[test]
fn ignores_plain_sleep_and_debounce_utilities() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"plain-timers","private":true,"type":"module"}"#);
    write(
        td.path(),
        "src/util.ts",
        r#"
export function sleep(ms: number) {
  return new Promise<void>((resolve) => setTimeout(resolve, ms))
}
export function debounce(fn: () => void, delayMs: number) {
  let id: ReturnType<typeof setTimeout> | null = null
  return () => {
    if (id) clearTimeout(id)
    id = setTimeout(fn, delayMs)
  }
}
"#,
    );

    let out = slopzero(td.path(), &["--study", "leases", "--format", "json"]);
    assert_eq!(code(&out), 0);
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["cases"], serde_json::json!([]));
}

#[test]
fn does_not_cross_pair_renewer_with_shorter_unrelated_timeout() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"lease-pairing","private":true,"type":"module"}"#);
    write(td.path(), "src/constants.ts", &format!("{CONSTANTS_TS}\nexport const UPGRADE_TIMEOUT_MS = 2_000;\n"));
    write(
        td.path(),
        "src/server/a_upgrade.ts",
        r#"
import { UPGRADE_TIMEOUT_MS } from '../constants.js'
export class Upgrade {
  private timer: ReturnType<typeof setTimeout> | undefined
  private pending = new Set<string>()
  start(id: string) {
    this.pending.add(id)
    if (this.timer) clearTimeout(this.timer)
    this.timer = setTimeout(() => { this.pending.clear() }, UPGRADE_TIMEOUT_MS)
  }
}
"#,
    );
    write(td.path(), "src/client/sender.ts", TELEFUNC_SHAPE_SENDER_TS);
    write(td.path(), "src/server/z_holder.ts", TELEFUNC_SHAPE_HOLDER_TS);

    let out = slopzero(td.path(), &["--study", "leases", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 paired lease case: {report}");
    let title = cases[0]["title"].as_str().unwrap();
    assert!(!title.contains("Upgrade"), "20s renewer must not cross-pair with unrelated 2s Upgrade timeout: {title}");
    assert_eq!(cases[0]["interactive"]["expire_ms"], 60_000);
}
