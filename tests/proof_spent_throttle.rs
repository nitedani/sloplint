//! End-to-end and library-level proof tests for `spent-throttle-handle`
//! (exact finite timer-schedule prover over 468 schedules: 1..=4 calls × 5 gaps × 3 delivery delays).

mod support;

use serde_json::Value;
use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, repo, run_proof_study, write};
use tempfile::TempDir;

const SAFE_TIMERS_TS: &str = r#"
const SAFE_TIMERS_SYMBOL = Symbol('app:SAFE_TIMERS')

export interface SafeTimers {
  setTimeout: typeof setTimeout
  setInterval: typeof setInterval
  clearInterval: typeof clearInterval
  clearTimeout: typeof clearTimeout
}

export function getSafeTimers(): SafeTimers {
  const {
    setTimeout: safeSetTimeout,
    setInterval: safeSetInterval,
    clearInterval: safeClearInterval,
    clearTimeout: safeClearTimeout,
  } = (globalThis as any)[SAFE_TIMERS_SYMBOL] || globalThis

  return {
    setTimeout: safeSetTimeout,
    setInterval: safeSetInterval,
    clearInterval: safeClearInterval,
    clearTimeout: safeClearTimeout,
  }
}
"#;

const VITEST_RUNNER_PARENT: &str = r#"
import { getSafeTimers } from '../../utils/src/timers'

const unixNow = Date.now
const { clearTimeout, setTimeout } = getSafeTimers()

interface Runner {
  onTaskUpdate?: (packs: unknown[], events: unknown[]) => void
}

const packs = new Map<string, [unknown, unknown]>()
const eventsPacks: [string, string, undefined][] = []

function sendTasksUpdate(runner: Runner): void {
  if (packs.size) {
    const taskPacks = Array.from(packs).map(([id, task]) => [id, task[0], task[1]])
    runner.onTaskUpdate?.(taskPacks, eventsPacks)
    eventsPacks.length = 0
    packs.clear()
  }
}

export function finishSendTasksUpdate(runner: Runner): void {
  sendTasksUpdate(runner)
}

function throttle<T extends (...args: any[]) => void>(fn: T, ms: number): T {
  let last = 0
  let pendingCall: ReturnType<typeof setTimeout> | undefined

  return function call(this: any, ...args: any[]) {
    const now = unixNow()
    if (now - last > ms) {
      last = now

      clearTimeout(pendingCall)
      pendingCall = undefined

      return fn.apply(this, args)
    }

    pendingCall ??= setTimeout(call.bind(this), ms, ...args)
  } as any
}

const sendTasksUpdateThrottled = throttle(sendTasksUpdate, 100)

export function updateTask(event: string, task: { id: string; result?: unknown; meta?: unknown }, runner: Runner): void {
  eventsPacks.push([task.id, event, undefined])
  packs.set(task.id, [task.result, task.meta])
  sendTasksUpdateThrottled(runner)
}
"#;

const VITEST_RUNNER_FIX: &str = r#"
import { getSafeTimers } from '../../utils/src/timers'

const unixNow = Date.now
const { clearTimeout, setTimeout } = getSafeTimers()

interface Runner {
  onTaskUpdate?: (packs: unknown[], events: unknown[]) => void
}

const packs = new Map<string, [unknown, unknown]>()
const eventsPacks: [string, string, undefined][] = []

function sendTasksUpdate(runner: Runner): void {
  if (packs.size) {
    const taskPacks = Array.from(packs).map(([id, task]) => [id, task[0], task[1]])
    runner.onTaskUpdate?.(taskPacks, eventsPacks)
    eventsPacks.length = 0
    packs.clear()
  }
}

export function finishSendTasksUpdate(runner: Runner): void {
  sendTasksUpdate(runner)
}

function throttle<T extends (...args: any[]) => void>(fn: T, ms: number): T {
  let last = 0
  let pendingCall: ReturnType<typeof setTimeout> | undefined

  return function call(this: any, ...args: any[]) {
    const now = unixNow()
    if (now - last > ms) {
      last = now

      clearTimeout(pendingCall)
      pendingCall = undefined

      return fn.apply(this, args)
    }

    pendingCall ??= setTimeout(() => {
      pendingCall = undefined
      call.apply(this, args)
    }, ms)
  } as any
}

const sendTasksUpdateThrottled = throttle(sendTasksUpdate, 100)

export function updateTask(event: string, task: { id: string; result?: unknown; meta?: unknown }, runner: Runner): void {
  eventsPacks.push([task.id, event, undefined])
  packs.set(task.id, [task.result, task.meta])
  sendTasksUpdateThrottled(runner)
}
"#;

fn setup_files(files: &[(&str, &str)]) -> TempDir {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"spent-throttle-fixture","private":true,"type":"module"}"#);
    for (rel, content) in files {
        write(td.path(), rel, content);
    }
    td
}

fn single_case(doc: &Value) -> &Value {
    let cases = doc["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "expected exactly 1 case, got: {doc}");
    &cases[0]
}

#[test]
fn vitest_runner_parent_proves_52_of_468_and_emits_default_cli_finding() {
    let td = setup_files(&[("packages/utils/src/timers.ts", SAFE_TIMERS_TS), ("packages/runner/src/run.ts", VITEST_RUNNER_PARENT)]);

    let doc = run_proof_study(td.path(), "spent-throttle", None);
    let case = single_case(&doc);
    assert_eq!(case["status"], "witness");
    assert_eq!(case["interactive"]["window_ms"], 100);
    assert_eq!(case["interactive"]["total_schedules"], 468);
    assert_eq!(case["interactive"]["stranded_schedules"], 52);
    assert_eq!(case["interactive"]["per_delay_ms"], serde_json::json!([100, 101, 104]));
    assert_eq!(case["interactive"]["per_delay_total"], serde_json::json!([156, 156, 156]));
    assert_eq!(case["interactive"]["per_delay_failures"], serde_json::json!([52, 0, 0]));
    assert_eq!(case["interactive"]["per_length_failures"], serde_json::json!([0, 1, 8, 43]));
    assert_eq!(case["interactive"]["per_delay_per_length_failures"], serde_json::json!([[0, 1, 8, 43], [0, 0, 0, 0], [0, 0, 0, 0]]));
    assert_eq!(case["interactive"]["witness"]["calls"], 2);
    assert_eq!(case["interactive"]["witness"]["call_times_ms"], serde_json::json!([0, 0]));
    assert_eq!(case["interactive"]["witness"]["delivery_delay_ms"], 100);
    assert_eq!(case["interactive"]["witness"]["stranded_updates"], 1);
    assert_eq!(case["interactive"]["witness"]["handle_present_after_drain"], true);
    assert_eq!(case["interactive"]["witness"]["live_timers_after_drain"], 0);

    // Default CLI (zero extra flags) emits `spent-throttle-handle` as P1 and round-trips across formats + 1 vs 4 threads.
    let (exit, findings) = default_cli_proof_findings(td.path(), "spent-throttle-handle", None);
    assert_eq!(exit, 1, "P1 proof rule must fail default scan");
    assert_eq!(findings.len(), 1, "expected 1 spent-throttle-handle finding: {findings:?}");
    assert_eq!(findings[0]["priority"], "P1");
    assert_eq!(findings[0]["path"], "packages/runner/src/run.ts");
    let msg = findings[0]["message"].as_str().unwrap();
    assert!(msg.contains("52 / 468"), "message: {msg}");
    assert!(msg.contains("while work remains open"), "message must scope to open work: {msg}");
    assert!(!msg.contains("permanent loss"), "message must not overclaim permanent loss: {msg}");

    assert_default_cli_proof_rule_roundtrip(td.path(), "spent-throttle-handle", None);
}

#[test]
fn vitest_fix_inclusive_control_and_diff_contrast_are_clean() {
    // 1. Vitest fix (ClearBeforeReentry) -> 0 / 468 -> 0 CLI findings.
    let td_fix = setup_files(&[("packages/utils/src/timers.ts", SAFE_TIMERS_TS), ("packages/runner/src/run.ts", VITEST_RUNNER_FIX)]);
    let doc_fix = run_proof_study(td_fix.path(), "spent-throttle", None);
    let case_fix = single_case(&doc_fix);
    assert_eq!(case_fix["status"], "exhaustive_within_scope");
    assert_eq!(case_fix["interactive"]["total_schedules"], 468);
    assert_eq!(case_fix["interactive"]["stranded_schedules"], 0);
    assert_eq!(case_fix["interactive"]["per_delay_failures"], serde_json::json!([0, 0, 0]));
    let (_, fix_findings) = default_cli_proof_findings(td_fix.path(), "spent-throttle-handle", None);
    assert!(fix_findings.is_empty(), "fix must emit 0 CLI findings: {fix_findings:?}");

    // 2. Inclusive `>=` control on parent -> 0 / 468 -> 0 CLI findings.
    let inclusive_src = VITEST_RUNNER_PARENT.replace("now - last > ms", "now - last >= ms");
    let td_inc = setup_files(&[("packages/utils/src/timers.ts", SAFE_TIMERS_TS), ("packages/runner/src/run.ts", &inclusive_src)]);
    let doc_inc = run_proof_study(td_inc.path(), "spent-throttle", None);
    let case_inc = single_case(&doc_inc);
    assert_eq!(case_inc["status"], "exhaustive_within_scope");
    assert_eq!(case_inc["interactive"]["stranded_schedules"], 0);
    let (_, inc_findings) = default_cli_proof_findings(td_inc.path(), "spent-throttle-handle", None);
    assert!(inc_findings.is_empty(), "inclusive >= control must emit 0 CLI findings: {inc_findings:?}");

    // 3. `--diff` contrast: parent (52/468) -> fix (0/468).
    let td_diff = repo(&[
        ("package.json", r#"{"name":"throttle-diff","private":true,"type":"module"}"#),
        ("packages/utils/src/timers.ts", SAFE_TIMERS_TS),
        ("packages/runner/src/run.ts", VITEST_RUNNER_PARENT),
    ]);
    write(td_diff.path(), "packages/runner/src/run.ts", VITEST_RUNNER_FIX);
    commit(td_diff.path(), "fix: clear spent throttle handle before reentry");

    let diff_doc = run_proof_study(td_diff.path(), "spent-throttle", Some("main..HEAD"));
    let diff_case = single_case(&diff_doc);
    assert_eq!(diff_case["status"], "exhaustive_within_scope");
    assert_eq!(diff_case["interactive"]["diff_contrast"]["base_stranded"], 52);
    assert_eq!(diff_case["interactive"]["diff_contrast"]["head_stranded"], 0);
    assert_eq!(diff_case["interactive"]["diff_contrast"]["base_per_delay_failures"], serde_json::json!([52, 0, 0]));
    assert_eq!(diff_case["interactive"]["diff_contrast"]["head_per_delay_failures"], serde_json::json!([0, 0, 0]));
}

#[test]
fn post_reentry_clear_mutation_proves_44_of_468() {
    let post_clear = VITEST_RUNNER_FIX
        .replace("pendingCall = undefined\n      call.apply(this, args)", "call.apply(this, args)\n      pendingCall = undefined");
    let td = setup_files(&[("packages/utils/src/timers.ts", SAFE_TIMERS_TS), ("packages/runner/src/run.ts", &post_clear)]);

    let doc = run_proof_study(td.path(), "spent-throttle", None);
    let case = single_case(&doc);
    assert_eq!(case["status"], "witness");
    assert_eq!(case["interactive"]["total_schedules"], 468);
    assert_eq!(case["interactive"]["stranded_schedules"], 44);
    assert_eq!(case["interactive"]["per_delay_failures"], serde_json::json!([44, 0, 0]));
    assert_eq!(case["interactive"]["witness"]["calls"], 2);
    assert_eq!(case["interactive"]["witness"]["call_times_ms"], serde_json::json!([0, 0]));
    assert_eq!(case["interactive"]["witness"]["delivery_delay_ms"], 100);
    assert_eq!(case["interactive"]["witness"]["handle_present_after_drain"], false);
    assert_eq!(case["interactive"]["witness"]["live_timers_after_drain"], 0);

    let (exit, findings) = default_cli_proof_findings(td.path(), "spent-throttle-handle", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1);
}

#[test]
fn renamed_files_and_identifiers_plus_if_guard_preserve_exact_counts() {
    let renamed_timers = r#"
const BOX_KEY = Symbol('box')
export function acquireClockBox() {
  const { setTimeout: arm, clearTimeout: disarm } = (globalThis as any)[BOX_KEY] || globalThis
  return { setTimeout: arm, clearTimeout: disarm }
}
"#;
    let renamed_parent = r#"
import { acquireClockBox } from './clock_box'

const readEpoch = Date.now
const { setTimeout: armLater, clearTimeout: disarmLater } = acquireClockBox()

const bucket = new Map<string, number>()

function emitSnapshot(sink: { emit?: (items: [string, number][]) => void }): void {
  if (bucket.size) {
    sink.emit?.(Array.from(bucket.entries()))
    bucket.clear()
  }
}

function rateLimit<F extends (...payload: any[]) => void>(worker: F, windowMs: number): F {
  let prevAt = 0
  let handle: ReturnType<typeof setTimeout> | undefined

  return function invoke(this: any, ...payload: any[]) {
    const tick = readEpoch()
    if (tick - prevAt > windowMs) {
      prevAt = tick
      disarmLater(handle)
      handle = undefined
      return worker.apply(this, payload)
    }

    if (!handle) {
      handle = armLater(invoke.bind(this), windowMs, ...payload)
    }
  } as any
}

const emitSnapshotLimited = rateLimit(emitSnapshot, 100)

export function recordMetric(key: string, val: number, sink: { emit?: (items: [string, number][]) => void }): void {
  bucket.set(key, val)
  emitSnapshotLimited(sink)
}
"#;

    let td = setup_files(&[("src/clock_box.ts", renamed_timers), ("src/metrics_batch.ts", renamed_parent)]);
    let doc = run_proof_study(td.path(), "spent-throttle", None);
    let case = single_case(&doc);
    assert_eq!(case["status"], "witness");
    assert_eq!(case["interactive"]["stranded_schedules"], 52);
    assert_eq!(case["interactive"]["per_length_failures"], serde_json::json!([0, 1, 8, 43]));

    let (exit, findings) = default_cli_proof_findings(td.path(), "spent-throttle-handle", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1);
}

#[test]
fn leading_only_shadowed_and_soundness_blockers_emit_zero_findings() {
    // 1. Deliberate leading-only throttle (no deferred `setTimeout`) -> Unknown, 0 CLI findings.
    let leading_only = r#"
export function leadingThrottle<T extends (...args: any[]) => void>(fn: T, ms: number): T {
  let last = 0
  return function call(this: any, ...args: any[]) {
    const now = Date.now()
    if (now - last > ms) {
      last = now
      return fn.apply(this, args)
    }
  } as any
}
export const runLeading = leadingThrottle((x: number) => console.log(x), 100)
"#;
    let td_leading = setup_files(&[("src/leading.ts", leading_only)]);
    let doc_leading = run_proof_study(td_leading.path(), "spent-throttle", None);
    let case_leading = single_case(&doc_leading);
    assert_eq!(case_leading["status"], "unknown");
    let (_, leading_findings) = default_cli_proof_findings(td_leading.path(), "spent-throttle-handle", None);
    assert!(leading_findings.is_empty(), "leading-only throttle must emit 0 CLI findings: {leading_findings:?}");

    // 2. Shadowed `setTimeout` -> Unknown, 0 CLI findings.
    let shadowed_timer = r#"
function setTimeout(cb: (...args: any[]) => void, _ms: number, ...args: any[]) {
  cb(...args)
  return 1
}
export function throttle<T extends (...args: any[]) => void>(fn: T, ms: number): T {
  let last = 0
  let pending: number | undefined
  return function call(this: any, ...args: any[]) {
    const now = Date.now()
    if (now - last > ms) {
      last = now
      pending = undefined
      return fn.apply(this, args)
    }
    pending ??= setTimeout(call.bind(this), ms, ...args)
  } as any
}
export const runShadowTimer = throttle((x: number) => console.log(x), 100)
"#;
    let td_shadow_t = setup_files(&[("src/shadow_timer.ts", shadowed_timer)]);
    let doc_shadow_t = run_proof_study(td_shadow_t.path(), "spent-throttle", None);
    let case_shadow_t = single_case(&doc_shadow_t);
    assert_eq!(case_shadow_t["status"], "unknown");
    let (_, shadow_t_findings) = default_cli_proof_findings(td_shadow_t.path(), "spent-throttle-handle", None);
    assert!(shadow_t_findings.is_empty(), "shadowed setTimeout must emit 0 CLI findings: {shadow_t_findings:?}");

    // 3. Shadowed `Date` -> Unknown, 0 CLI findings.
    let shadowed_date = r#"
const Date = { now: () => 42 }
export function throttle<T extends (...args: any[]) => void>(fn: T, ms: number): T {
  let last = 0
  let pending: ReturnType<typeof setTimeout> | undefined
  return function call(this: any, ...args: any[]) {
    const now = Date.now()
    if (now - last > ms) {
      last = now
      clearTimeout(pending)
      pending = undefined
      return fn.apply(this, args)
    }
    pending ??= setTimeout(call.bind(this), ms, ...args)
  } as any
}
export const runShadowDate = throttle((x: number) => console.log(x), 100)
"#;
    let td_shadow_d = setup_files(&[("src/shadow_date.ts", shadowed_date)]);
    let doc_shadow_d = run_proof_study(td_shadow_d.path(), "spent-throttle", None);
    let case_shadow_d = single_case(&doc_shadow_d);
    assert_eq!(case_shadow_d["status"], "unknown");
    let (_, shadow_d_findings) = default_cli_proof_findings(td_shadow_d.path(), "spent-throttle-handle", None);
    assert!(shadow_d_findings.is_empty(), "shadowed Date must emit 0 CLI findings: {shadow_d_findings:?}");

    // 4. Unknown external timer adapter (not verified in scanned repo) -> Unknown, 0 CLI findings.
    let unknown_adapter = VITEST_RUNNER_PARENT.replace("../../utils/src/timers", "@external/unknown-timers");
    let td_unknown = setup_files(&[("src/unknown_adapter.ts", &unknown_adapter)]);
    let doc_unknown = run_proof_study(td_unknown.path(), "spent-throttle", None);
    let case_unknown = single_case(&doc_unknown);
    assert_eq!(case_unknown["status"], "unknown");
    let (_, unknown_findings) = default_cli_proof_findings(td_unknown.path(), "spent-throttle-handle", None);
    assert!(unknown_findings.is_empty(), "unknown timer adapter must emit 0 CLI findings: {unknown_findings:?}");

    // 5. Repeating `setInterval` -> Unknown, 0 CLI findings.
    let interval_throttle = r#"
export function throttle<T extends (...args: any[]) => void>(fn: T, ms: number): T {
  let last = 0
  let pending: ReturnType<typeof setInterval> | undefined
  return function call(this: any, ...args: any[]) {
    const now = Date.now()
    if (now - last > ms) {
      last = now
      clearInterval(pending)
      pending = undefined
      return fn.apply(this, args)
    }
    pending ??= setInterval(call.bind(this), ms, ...args)
  } as any
}
export const runInterval = throttle((x: number) => console.log(x), 100)
"#;
    let td_interval = setup_files(&[("src/interval.ts", interval_throttle)]);
    let doc_interval = run_proof_study(td_interval.path(), "spent-throttle", None);
    let case_interval = single_case(&doc_interval);
    assert_eq!(case_interval["status"], "unknown");
    let (_, interval_findings) = default_cli_proof_findings(td_interval.path(), "spent-throttle-handle", None);
    assert!(interval_findings.is_empty(), "setInterval must emit 0 CLI findings: {interval_findings:?}");

    // 6. Explicitly cancelled work (`signal.aborted`) -> Unknown, 0 CLI findings.
    let cancelled_throttle = r#"
export function throttle<T extends (...args: any[]) => void>(fn: T, ms: number, signal: AbortSignal): T {
  let last = 0
  let pending: ReturnType<typeof setTimeout> | undefined
  return function call(this: any, ...args: any[]) {
    if (signal.aborted) return
    const now = Date.now()
    if (now - last > ms) {
      last = now
      clearTimeout(pending)
      pending = undefined
      return fn.apply(this, args)
    }
    pending ??= setTimeout(call.bind(this), ms, ...args)
  } as any
}
"#;
    let td_cancel = setup_files(&[("src/cancelled.ts", cancelled_throttle)]);
    let doc_cancel = run_proof_study(td_cancel.path(), "spent-throttle", None);
    let case_cancel = single_case(&doc_cancel);
    assert_eq!(case_cancel["status"], "unknown");
    let (_, cancel_findings) = default_cli_proof_findings(td_cancel.path(), "spent-throttle-handle", None);
    assert!(cancel_findings.is_empty(), "explicitly cancelled throttle must emit 0 CLI findings: {cancel_findings:?}");

    // 7. Cooldown-only timer (clears handle without trailing delivery) -> Unknown, 0 CLI findings.
    let cooldown_only = r#"
export function cooldown<T extends (...args: any[]) => void>(fn: T, ms: number): T {
  let last = 0
  let pending: ReturnType<typeof setTimeout> | undefined
  return function call(this: any, ...args: any[]) {
    const now = performance.now()
    if (now - last > ms) {
      last = now
      clearTimeout(pending)
      pending = undefined
      return fn.apply(this, args)
    }
    pending ??= setTimeout(() => {
      pending = undefined
    }, ms)
  } as any
}
export const runCooldown = cooldown((x: number) => console.log(x), 100)
"#;
    let td_cooldown = setup_files(&[("src/cooldown.ts", cooldown_only)]);
    let doc_cooldown = run_proof_study(td_cooldown.path(), "spent-throttle", None);
    let case_cooldown = single_case(&doc_cooldown);
    assert_eq!(case_cooldown["status"], "unknown");
    let (_, cooldown_findings) = default_cli_proof_findings(td_cooldown.path(), "spent-throttle-handle", None);
    assert!(cooldown_findings.is_empty(), "cooldown-only timer must emit 0 CLI findings: {cooldown_findings:?}");
}

#[test]
fn performance_now_global_settimeout_proves_52_of_468() {
    let perf_parent = r#"
export function throttle<T extends (...args: any[]) => void>(fn: T, ms = 100): T {
  let last = 0
  let timer: ReturnType<typeof setTimeout> | undefined
  return function call(this: any, ...args: any[]) {
    const now = performance.now()
    if (now - last > ms) {
      last = now
      clearTimeout(timer)
      timer = undefined
      return fn.apply(this, args)
    }
    timer ??= setTimeout(() => call.apply(this, args), ms)
  } as any
}
"#;
    let td = setup_files(&[("src/perf_throttle.ts", perf_parent)]);
    let doc = run_proof_study(td.path(), "spent-throttle", None);
    let case = single_case(&doc);
    assert_eq!(case["status"], "witness");
    assert_eq!(case["interactive"]["stranded_schedules"], 52);
    assert_eq!(case["interactive"]["per_length_failures"], serde_json::json!([0, 1, 8, 43]));

    let (exit, findings) = default_cli_proof_findings(td.path(), "spent-throttle-handle", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1);
}
