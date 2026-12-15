//! End-to-end integration tests for `lease-deadline-gap` (Protocol Lease & Deadline Gap Prover).

mod support;

use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, repo, run_proof_study, write};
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

#[test]
fn proves_exact_thresholds_tie_and_stall_for_telefunc_shape_lease_pair() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"lease-fixture","private":true,"type":"module"}"#);
    write(td.path(), "src/constants.ts", CONSTANTS_TS);
    write(td.path(), "src/client/sender.ts", TELEFUNC_SHAPE_SENDER_TS);
    write(td.path(), "src/server/holder.ts", TELEFUNC_SHAPE_HOLDER_TS);

    let report = run_proof_study(td.path(), "leases", None);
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

    assert_default_cli_proof_rule_roundtrip(td.path(), "lease-deadline-gap", None);
}

#[test]
fn proves_safe_negative_control_exhaustive_within_scope() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"safe-lease","private":true,"type":"module"}"#);
    write(td.path(), "src/constants.ts", CONSTANTS_TS);
    write(td.path(), "src/client/sender.ts", SAFE_BOUNDED_SENDER_TS);
    write(td.path(), "src/server/holder.ts", TELEFUNC_SHAPE_HOLDER_TS);

    let report = run_proof_study(td.path(), "leases", None);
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
    let (_, findings) = default_cli_proof_findings(td.path(), "lease-deadline-gap", None);
    assert!(findings.is_empty());
}

#[test]
fn reports_unknown_for_symbolic_non_constant_duration() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"sym-lease","private":true,"type":"module"}"#);
    write(td.path(), "src/constants.ts", CONSTANTS_TS);
    write(td.path(), "src/client/sender.ts", TELEFUNC_SHAPE_SENDER_TS);
    write(td.path(), "src/server/holder.ts", SYMBOLIC_HOLDER_TS);

    let report = run_proof_study(td.path(), "leases", None);
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 symbolic unknown case: {report}");
    assert_eq!(cases[0]["status"], "unknown");
    assert!(
        cases[0]["unknown_reason"].as_str().unwrap_or("").contains("dynamicExpireMs"),
        "expected symbolic reason naming parameter: {}",
        cases[0]
    );
    let (_, findings) = default_cli_proof_findings(td.path(), "lease-deadline-gap", None);
    assert!(findings.is_empty());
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

    let report = run_proof_study(td.path(), "leases", Some("main..HEAD"));
    assert!(report["base"].is_string());
    assert!(report["head"].is_string());

    let case = &report["cases"][0];
    assert_eq!(case["status"], "exhaustive_within_scope");
    let metrics = case["summary_metrics"].as_array().unwrap();
    let diff_metric = metrics.iter().find(|pair| pair[0] == "Diff vs base").map(|pair| pair[1].as_str().unwrap_or(""));
    assert_eq!(diff_metric, Some("resolved: witness -> gap-free within modeled bounds"));
    let (_, findings) = default_cli_proof_findings(td.path(), "lease-deadline-gap", Some("main..HEAD"));
    assert!(findings.is_empty());
}

#[test]
fn default_cli_outputs_are_deterministic_across_formats() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"html-lease","private":true,"type":"module"}"#);
    write(td.path(), "src/constants.ts", CONSTANTS_TS);
    write(td.path(), "src/client/sender.ts", TELEFUNC_SHAPE_SENDER_TS);
    write(td.path(), "src/server/holder.ts", TELEFUNC_SHAPE_HOLDER_TS);

    assert_default_cli_proof_rule_roundtrip(td.path(), "lease-deadline-gap", None);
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

    let report = run_proof_study(td.path(), "leases", None);
    assert_eq!(report["cases"], serde_json::json!([]));
    let (_, findings) = default_cli_proof_findings(td.path(), "lease-deadline-gap", None);
    assert!(findings.is_empty());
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

    let report = run_proof_study(td.path(), "leases", None);
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "expected 1 paired lease case: {report}");
    let title = cases[0]["title"].as_str().unwrap();
    assert!(!title.contains("Upgrade"), "20s renewer must not cross-pair with unrelated 2s Upgrade timeout: {title}");
    assert_eq!(cases[0]["interactive"]["expire_ms"], 60_000);
    let (_, findings) = default_cli_proof_findings(td.path(), "lease-deadline-gap", None);
    assert_eq!(findings.len(), 1);
}
