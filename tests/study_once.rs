//! End-to-end integration tests for `--study once`
//! (Reentrant One-Shot Callback Prover).

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use std::path::Path;
use std::process::Command;
use support::{code, commit, repo, slopzero, write};
use tempfile::TempDir;

const VUE_EFFECT_TS: &str = r#"
export enum EffectFlags {
  ACTIVE = 1 << 0,
  RUNNING = 1 << 1,
  TRACKING = 1 << 2,
  NOTIFIED = 1 << 3,
  DIRTY = 1 << 4,
}

export type EffectScheduler = (...args: any[]) => any;

let batchDepth = 0;
let batchedEffect: ReactiveEffect | undefined;

export function startBatch(): void {
  batchDepth++;
}

export function endBatch(): void {
  if (--batchDepth > 0) {
    return;
  }
  let error: unknown;
  while (batchedEffect) {
    let e: ReactiveEffect | undefined = batchedEffect;
    batchedEffect = undefined;
    while (e) {
      const next: ReactiveEffect | undefined = e.next;
      e.next = undefined;
      e.flags &= ~EffectFlags.NOTIFIED;
      if (e.flags & EffectFlags.ACTIVE) {
        try {
          (e as ReactiveEffect).trigger();
        } catch (err) {
          if (!error) error = err;
        }
      }
      e = next;
    }
  }
  if (error) throw error;
}

export class ReactiveEffect<T = any> {
  flags: EffectFlags = EffectFlags.ACTIVE | EffectFlags.TRACKING;
  scheduler?: EffectScheduler;
  next?: ReactiveEffect;
  fn: () => T;

  constructor(fn: () => T) {
    this.fn = fn;
  }

  run(): T {
    if (!(this.flags & EffectFlags.ACTIVE)) {
      return this.fn();
    }
    this.flags |= EffectFlags.RUNNING;
    try {
      return this.fn();
    } finally {
      this.flags &= ~EffectFlags.RUNNING;
    }
  }

  notify(): void {
    if (this.flags & EffectFlags.RUNNING) {
      return;
    }
    if (!(this.flags & EffectFlags.NOTIFIED)) {
      this.flags |= EffectFlags.NOTIFIED;
      this.next = batchedEffect;
      batchedEffect = this;
    }
  }

  trigger(): void {
    if (this.scheduler) {
      this.scheduler();
    } else {
      this.run();
    }
  }

  stop(): void {
    if (this.flags & EffectFlags.ACTIVE) {
      this.flags &= ~EffectFlags.ACTIVE;
    }
  }
}
"#;

const VUE_WATCH_PARENT_TS: &str = r#"
import { EffectFlags, type EffectScheduler, ReactiveEffect } from './effect';

export interface WatchOptions {
  immediate?: boolean;
  deep?: boolean;
  once?: boolean;
  scheduler?: (job: () => void, isFirstRun: boolean) => void;
}

const hasChanged = (value: any, oldValue: any): boolean => !Object.is(value, oldValue);

export function watch<T>(
  source: () => T,
  cb: ((newValue: T, oldValue: T | undefined) => any) | null,
  options: WatchOptions = {},
): () => void {
  const { immediate, deep, once, scheduler } = options;

  let watchHandle: () => void;
  if (cb && once) {
    const _cb = cb;
    cb = (...args) => {
      try {
        return _cb(...args);
      } finally {
        watchHandle();
      }
    };
  }

  const effect = new ReactiveEffect(source);
  let oldValue: T | undefined = undefined;

  const job = (immediateFirstRun?: boolean) => {
    if (!(effect.flags & EffectFlags.ACTIVE) || (!immediateFirstRun && !cb)) {
      return;
    }
    if (cb) {
      const newValue = effect.run();
      if (deep || hasChanged(newValue, oldValue)) {
        const prev = oldValue;
        oldValue = newValue;
        cb(newValue, prev);
      }
    }
  };

  effect.scheduler = scheduler ? () => scheduler(job, false) : (job as EffectScheduler);

  watchHandle = () => {
    effect.stop();
  };

  if (immediate) {
    job(true);
  } else {
    oldValue = effect.run();
  }

  return watchHandle;
}
"#;

const VUE_WATCH_FIXED_TS: &str = r#"
import { EffectFlags, type EffectScheduler, ReactiveEffect } from './effect';

export interface WatchOptions {
  immediate?: boolean;
  deep?: boolean;
  once?: boolean;
  scheduler?: (job: () => void, isFirstRun: boolean) => void;
}

const hasChanged = (value: any, oldValue: any): boolean => !Object.is(value, oldValue);

export function watch<T>(
  source: () => T,
  cb: ((newValue: T, oldValue: T | undefined) => any) | null,
  options: WatchOptions = {},
): () => void {
  const { immediate, deep, once, scheduler } = options;

  let watchHandle: () => void;
  let onceCallbackInvoked = false;
  if (cb && once) {
    const _cb = cb;
    cb = (...args) => {
      onceCallbackInvoked = true;
      try {
        return _cb(...args);
      } finally {
        watchHandle();
      }
    };
  }

  const effect = new ReactiveEffect(source);
  let oldValue: T | undefined = undefined;

  const job = (immediateFirstRun?: boolean) => {
    if (onceCallbackInvoked || !(effect.flags & EffectFlags.ACTIVE) || (!immediateFirstRun && !cb)) {
      return;
    }
    if (cb) {
      const newValue = effect.run();
      if (deep || hasChanged(newValue, oldValue)) {
        const prev = oldValue;
        oldValue = newValue;
        cb(newValue, prev);
      }
    }
  };

  effect.scheduler = scheduler ? () => scheduler(job, false) : (job as EffectScheduler);

  watchHandle = () => {
    effect.stop();
  };

  if (immediate) {
    job(true);
  } else {
    oldValue = effect.run();
  }

  return watchHandle;
}
"#;

const RENAMED_SIGNAL_TS: &str = r#"
export enum NodeBits {
  LIVE = 1 << 0,
  BUSY = 1 << 1,
  QUEUED = 1 << 2,
}

export type NotifyHook = (...args: any[]) => any;

let pendingHead: SignalNode | undefined;

export function flushPending(): void {
  while (pendingHead) {
    let cur: SignalNode | undefined = pendingHead;
    pendingHead = undefined;
    while (cur) {
      const nxt = cur.nextNode;
      cur.nextNode = undefined;
      cur.bits &= ~NodeBits.QUEUED;
      if (cur.bits & NodeBits.LIVE) {
        cur.fire();
      }
      cur = nxt;
    }
  }
}

export class SignalNode<T = any> {
  bits: NodeBits = NodeBits.LIVE;
  onNotify?: NotifyHook;
  nextNode?: SignalNode;
  getter: () => T;

  constructor(getter: () => T) {
    this.getter = getter;
  }

  evaluate(): T {
    if (!(this.bits & NodeBits.LIVE)) {
      return this.getter();
    }
    this.bits |= NodeBits.BUSY;
    try {
      return this.getter();
    } finally {
      this.bits &= ~NodeBits.BUSY;
    }
  }

  fire(): void {
    if (this.onNotify) {
      this.onNotify();
    } else {
      this.evaluate();
    }
  }

  halt(): void {
    if (this.bits & NodeBits.LIVE) {
      this.bits &= ~NodeBits.LIVE;
    }
  }
}
"#;

const RENAMED_OBSERVER_PARENT_TS: &str = r#"
import { NodeBits, type NotifyHook, SignalNode } from './signalNode';

export interface ObserveConfig {
  eager?: boolean;
  singleShot?: boolean;
  queueFn?: (dispatch: () => void, first: boolean) => void;
}

const differed = (a: unknown, b: unknown): boolean => !Object.is(a, b);

export function observe<T>(
  read: () => T,
  handler: ((cur: T, prev: T | undefined) => any) | null,
  cfg: ObserveConfig = {},
): () => void {
  const { eager, singleShot, queueFn } = cfg;

  let dispose: () => void;
  if (handler && singleShot) {
    const orig = handler;
    handler = (...params) => {
      try {
        return orig(...params);
      } finally {
        dispose();
      }
    };
  }

  const tracker = new SignalNode(read);
  let prevVal: T | undefined = undefined;

  const dispatch = (first?: boolean) => {
    if (!(tracker.bits & NodeBits.LIVE) || (!first && !handler)) {
      return;
    }
    if (handler) {
      const nextVal = tracker.evaluate();
      if (differed(nextVal, prevVal)) {
        const snapshot = prevVal;
        prevVal = nextVal;
        handler(nextVal, snapshot);
      }
    }
  };

  tracker.onNotify = queueFn ? () => queueFn(dispatch, false) : (dispatch as NotifyHook);

  dispose = () => {
    tracker.halt();
  };

  if (eager) {
    dispatch(true);
  } else {
    prevVal = tracker.evaluate();
  }

  return dispose;
}
"#;

const RENAMED_OBSERVER_FIXED_TS: &str = r#"
import { NodeBits, type NotifyHook, SignalNode } from './signalNode';

export interface ObserveConfig {
  eager?: boolean;
  singleShot?: boolean;
  queueFn?: (dispatch: () => void, first: boolean) => void;
}

const differed = (a: unknown, b: unknown): boolean => !Object.is(a, b);

export function observe<T>(
  read: () => T,
  handler: ((cur: T, prev: T | undefined) => any) | null,
  cfg: ObserveConfig = {},
): () => void {
  const { eager, singleShot, queueFn } = cfg;

  let dispose: () => void;
  let alreadyRan = false;
  if (handler && singleShot) {
    const orig = handler;
    handler = (...params) => {
      alreadyRan = true;
      try {
        return orig(...params);
      } finally {
        dispose();
      }
    };
  }

  const tracker = new SignalNode(read);
  let prevVal: T | undefined = undefined;

  const dispatch = (first?: boolean) => {
    if (alreadyRan || !(tracker.bits & NodeBits.LIVE) || (!first && !handler)) {
      return;
    }
    if (handler) {
      const nextVal = tracker.evaluate();
      if (differed(nextVal, prevVal)) {
        const snapshot = prevVal;
        prevVal = nextVal;
        handler(nextVal, snapshot);
      }
    }
  };

  tracker.onNotify = queueFn ? () => queueFn(dispatch, false) : (dispatch as NotifyHook);

  dispose = () => {
    tracker.halt();
  };

  if (eager) {
    dispatch(true);
  } else {
    prevVal = tracker.evaluate();
  }

  return dispose;
}
"#;

fn run_once_json(dir: &Path, extra_args: &[&str]) -> Value {
    let mut args = vec!["--study", "once", "--format", "json"];
    args.extend_from_slice(extra_args);
    let out = slopzero(dir, &args);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    serde_json::from_slice(&out.stdout).expect("valid JSON study report")
}

fn metric<'a>(case: &'a Value, label: &str) -> &'a str {
    case["summary_metrics"]
        .as_array()
        .unwrap()
        .iter()
        .find(|m| m[0].as_str() == Some(label))
        .and_then(|m| m[1].as_str())
        .unwrap_or_else(|| panic!("missing metric `{label}` in {case}"))
}

fn strip_timings(mut value: Value) -> Value {
    value["analysis_ms"] = serde_json::json!(0);
    value["study_ms"] = serde_json::json!(0);
    value
}

fn extract_script<'a>(html: &'a str, tag_open: &str) -> &'a str {
    html.split_once(tag_open).unwrap_or_else(|| panic!("missing {tag_open}")).1.split_once("</script>").unwrap().0
}

fn decode_gzip_base64_json(encoded: &str) -> Value {
    let gz = STANDARD.decode(encoded).expect("valid base64");
    serde_json::from_reader(GzDecoder::new(gz.as_slice())).expect("valid gzipped JSON")
}

#[test]
fn vue_shape_parent_fixed_and_claim_mutations() {
    // 1. Parent (`try { return _cb(...args) } finally { watchHandle() }`): exact 464/484 (232 + 232), 20/20 controls clean.
    let td_parent = TempDir::new().unwrap();
    write(td_parent.path(), "package.json", r#"{"name":"vue-once-parent","private":true,"type":"module"}"#);
    write(td_parent.path(), "src/effect.ts", VUE_EFFECT_TS);
    write(td_parent.path(), "src/watch.ts", VUE_WATCH_PARENT_TS);

    let p_report = run_once_json(td_parent.path(), &[]);
    assert_eq!(p_report["study"], "once");
    let p_cases = p_report["cases"].as_array().unwrap();
    assert_eq!(p_cases.len(), 1, "expected 1 case: {p_report}");
    let pc = &p_cases[0];
    assert_eq!(pc["study"], "once");
    assert_eq!(pc["status"], "witness");
    assert!(pc["interactive"].is_null());
    assert_eq!(metric(pc, "Duplicate invocations"), "464/484");
    assert_eq!(metric(pc, "Normal / throwing duplicates"), "232 / 232");
    assert_eq!(metric(pc, "Controls clean"), "20/20");
    assert_eq!(metric(pc, "Post-cleanup fires"), "0");

    let input_str = pc["input"].as_str().unwrap();
    assert!(input_str.contains("0 -> 1 -> 0"), "expected shortest witness 0 -> 1 -> 0: {input_str}");
    let site_paths: Vec<&str> = pc["sites"].as_array().unwrap().iter().filter_map(|s| s["path"].as_str()).collect();
    assert!(site_paths.iter().any(|p| p.ends_with("src/watch.ts")), "missing watch.ts site: {site_paths:?}");
    assert!(site_paths.iter().any(|p| p.ends_with("src/effect.ts")), "missing effect.ts site: {site_paths:?}");

    // 2. Fixed (`onceCallbackInvoked = true` before `try`, tested at job entrance): exact 0/484 ExhaustiveWithinScope.
    let td_fixed = TempDir::new().unwrap();
    write(td_fixed.path(), "package.json", r#"{"name":"vue-once-fixed","private":true,"type":"module"}"#);
    write(td_fixed.path(), "src/effect.ts", VUE_EFFECT_TS);
    write(td_fixed.path(), "src/watch.ts", VUE_WATCH_FIXED_TS);

    let f_report = run_once_json(td_fixed.path(), &[]);
    let f_cases = f_report["cases"].as_array().unwrap();
    assert_eq!(f_cases.len(), 1, "expected 1 case: {f_report}");
    let fc = &f_cases[0];
    assert_eq!(fc["status"], "exhaustive_within_scope");
    assert_eq!(metric(fc, "Duplicate invocations"), "0/484");
    assert_eq!(metric(fc, "Normal / throwing duplicates"), "0 / 0");
    assert_eq!(metric(fc, "Controls clean"), "20/20");
    assert_eq!(metric(fc, "Post-cleanup fires"), "0");

    // 3. Safe mutation (`onceCallbackInvoked = !false`): still exact 0/484 ExhaustiveWithinScope.
    let td_safe = TempDir::new().unwrap();
    write(td_safe.path(), "package.json", r#"{"name":"vue-once-safe","private":true,"type":"module"}"#);
    write(td_safe.path(), "src/effect.ts", VUE_EFFECT_TS);
    write(td_safe.path(), "src/watch.ts", &VUE_WATCH_FIXED_TS.replace("onceCallbackInvoked = true", "onceCallbackInvoked = !false"));

    let s_report = run_once_json(td_safe.path(), &[]);
    let sc = &s_report["cases"].as_array().unwrap()[0];
    assert_eq!(sc["status"], "exhaustive_within_scope");
    assert_eq!(metric(sc, "Duplicate invocations"), "0/484");

    // 4. Broken mutation (`onceCallbackInvoked = false`): restores exact 464/484 Witness.
    let td_bad = TempDir::new().unwrap();
    write(td_bad.path(), "package.json", r#"{"name":"vue-once-bad","private":true,"type":"module"}"#);
    write(td_bad.path(), "src/effect.ts", VUE_EFFECT_TS);
    write(td_bad.path(), "src/watch.ts", &VUE_WATCH_FIXED_TS.replace("onceCallbackInvoked = true", "onceCallbackInvoked = false"));

    let b_report = run_once_json(td_bad.path(), &[]);
    let bc = &b_report["cases"].as_array().unwrap()[0];
    assert_eq!(bc["status"], "witness");
    assert_eq!(metric(bc, "Duplicate invocations"), "464/484");
    assert_eq!(metric(bc, "Normal / throwing duplicates"), "232 / 232");
    assert_eq!(metric(bc, "Controls clean"), "20/20");
}

#[test]
fn pre_callout_stop_and_wrapper_entrance_guard_prove_zero_duplicates() {
    // Variant A: pre-callout stop (`watchHandle()` before `_cb(...args)`).
    let pre_stop_watch = VUE_WATCH_PARENT_TS.replace(
        "try {\n        return _cb(...args);\n      } finally {\n        watchHandle();\n      }",
        "watchHandle();\n      return _cb(...args);",
    );
    let td_pre = TempDir::new().unwrap();
    write(td_pre.path(), "package.json", r#"{"name":"pre-stop","private":true,"type":"module"}"#);
    write(td_pre.path(), "src/effect.ts", VUE_EFFECT_TS);
    write(td_pre.path(), "src/watch.ts", &pre_stop_watch);

    let pre_report = run_once_json(td_pre.path(), &[]);
    let pre_case = &pre_report["cases"].as_array().unwrap()[0];
    assert_eq!(pre_case["status"], "exhaustive_within_scope");
    assert_eq!(metric(pre_case, "Duplicate invocations"), "0/484");

    // Variant B: wrapper-local entrance guard (`if (done) return; done = true; try { ... } finally { watchHandle(); }`).
    let wrap_guard_watch = VUE_WATCH_PARENT_TS.replace(
        "const _cb = cb;\n    cb = (...args) => {\n      try {",
        "const _cb = cb;\n    let done = false;\n    cb = (...args) => {\n      if (done) return;\n      done = true;\n      try {",
    );
    let td_wg = TempDir::new().unwrap();
    write(td_wg.path(), "package.json", r#"{"name":"wrap-guard","private":true,"type":"module"}"#);
    write(td_wg.path(), "src/effect.ts", VUE_EFFECT_TS);
    write(td_wg.path(), "src/watch.ts", &wrap_guard_watch);

    let wg_report = run_once_json(td_wg.path(), &[]);
    let wg_case = &wg_report["cases"].as_array().unwrap()[0];
    assert_eq!(wg_case["status"], "exhaustive_within_scope");
    assert_eq!(metric(wg_case, "Duplicate invocations"), "0/484");
}

#[test]
fn renamed_files_and_identifiers_preserve_exact_verdicts() {
    let td_p = TempDir::new().unwrap();
    write(td_p.path(), "package.json", r#"{"name":"renamed-parent","private":true,"type":"module"}"#);
    write(td_p.path(), "src/signalNode.ts", RENAMED_SIGNAL_TS);
    write(td_p.path(), "src/observer.ts", RENAMED_OBSERVER_PARENT_TS);

    let p = run_once_json(td_p.path(), &[]);
    let pc = &p["cases"].as_array().unwrap()[0];
    assert_eq!(pc["status"], "witness");
    assert_eq!(metric(pc, "Duplicate invocations"), "464/484");
    assert_eq!(metric(pc, "Normal / throwing duplicates"), "232 / 232");
    assert_eq!(metric(pc, "Controls clean"), "20/20");

    let td_f = TempDir::new().unwrap();
    write(td_f.path(), "package.json", r#"{"name":"renamed-fixed","private":true,"type":"module"}"#);
    write(td_f.path(), "src/signalNode.ts", RENAMED_SIGNAL_TS);
    write(td_f.path(), "src/observer.ts", RENAMED_OBSERVER_FIXED_TS);

    let f = run_once_json(td_f.path(), &[]);
    let fc = &f["cases"].as_array().unwrap()[0];
    assert_eq!(fc["status"], "exhaustive_within_scope");
    assert_eq!(metric(fc, "Duplicate invocations"), "0/484");

    // Safe mutation (`alreadyRan = !false`) and broken mutation (`alreadyRan = false`) on renamed tree.
    let td_safe = TempDir::new().unwrap();
    write(td_safe.path(), "package.json", r#"{"name":"renamed-safe","private":true,"type":"module"}"#);
    write(td_safe.path(), "src/signalNode.ts", RENAMED_SIGNAL_TS);
    write(td_safe.path(), "src/observer.ts", &RENAMED_OBSERVER_FIXED_TS.replace("alreadyRan = true", "alreadyRan = !false"));
    let s = run_once_json(td_safe.path(), &[]);
    assert_eq!(s["cases"][0]["status"], "exhaustive_within_scope");
    assert_eq!(metric(&s["cases"][0], "Duplicate invocations"), "0/484");

    let td_bad = TempDir::new().unwrap();
    write(td_bad.path(), "package.json", r#"{"name":"renamed-bad","private":true,"type":"module"}"#);
    write(td_bad.path(), "src/signalNode.ts", RENAMED_SIGNAL_TS);
    write(td_bad.path(), "src/observer.ts", &RENAMED_OBSERVER_FIXED_TS.replace("alreadyRan = true", "alreadyRan = false"));
    let b = run_once_json(td_bad.path(), &[]);
    assert_eq!(b["cases"][0]["status"], "witness");
    assert_eq!(metric(&b["cases"][0], "Duplicate invocations"), "464/484");
}

#[test]
fn soundness_blockers_emit_unknown() {
    // 1. Async/microtask-only scheduler (`Promise.resolve().then(job)`).
    let async_watch = VUE_WATCH_PARENT_TS.replace(
        "effect.scheduler = scheduler ? () => scheduler(job, false) : (job as EffectScheduler);",
        "effect.scheduler = () => Promise.resolve().then(() => job());",
    );
    let td_async = TempDir::new().unwrap();
    write(td_async.path(), "package.json", r#"{"name":"async-sched","private":true,"type":"module"}"#);
    write(td_async.path(), "src/effect.ts", VUE_EFFECT_TS);
    write(td_async.path(), "src/watch.ts", &async_watch);

    let a_report = run_once_json(td_async.path(), &[]);
    let ac = &a_report["cases"].as_array().unwrap()[0];
    assert_eq!(ac["status"], "unknown", "expected Unknown for async-only scheduler: {ac}");
    assert!(ac["unknown_reason"].as_str().unwrap().contains("async-only"), "unexpected reason: {ac}");

    // 2. Unresolved external scheduler without synchronous fallback.
    let unres_sched_watch = VUE_WATCH_PARENT_TS.replace(
        "effect.scheduler = scheduler ? () => scheduler(job, false) : (job as EffectScheduler);",
        "effect.scheduler = () => scheduler!(job, false);",
    );
    let td_unres = TempDir::new().unwrap();
    write(td_unres.path(), "package.json", r#"{"name":"unres-sched","private":true,"type":"module"}"#);
    write(td_unres.path(), "src/effect.ts", VUE_EFFECT_TS);
    write(td_unres.path(), "src/watch.ts", &unres_sched_watch);

    let u_report = run_once_json(td_unres.path(), &[]);
    let uc = &u_report["cases"].as_array().unwrap()[0];
    assert_eq!(uc["status"], "unknown", "expected Unknown for unresolved scheduler: {uc}");

    // 3. Dynamic handler replacement (`cb` overwritten outside one-shot wrapper).
    let dyn_watch = VUE_WATCH_PARENT_TS.replace("return watchHandle;", "if (deep) { cb = () => undefined; }\n  return watchHandle;");
    let td_dyn = TempDir::new().unwrap();
    write(td_dyn.path(), "package.json", r#"{"name":"dyn-cb","private":true,"type":"module"}"#);
    write(td_dyn.path(), "src/effect.ts", VUE_EFFECT_TS);
    write(td_dyn.path(), "src/watch.ts", &dyn_watch);

    let d_report = run_once_json(td_dyn.path(), &[]);
    let dc = &d_report["cases"].as_array().unwrap()[0];
    assert_eq!(dc["status"], "unknown", "expected Unknown for dynamic handler replacement: {dc}");
    assert!(dc["unknown_reason"].as_str().unwrap().contains("dynamic handler replacement"), "unexpected reason: {dc}");

    // 4. Opaque non-constant claim assignment.
    let opaque_claim_watch = VUE_WATCH_FIXED_TS.replace("onceCallbackInvoked = true;", "onceCallbackInvoked = Boolean(options.deep);");
    let td_opaque = TempDir::new().unwrap();
    write(td_opaque.path(), "package.json", r#"{"name":"opaque-claim","private":true,"type":"module"}"#);
    write(td_opaque.path(), "src/effect.ts", VUE_EFFECT_TS);
    write(td_opaque.path(), "src/watch.ts", &opaque_claim_watch);

    let o_report = run_once_json(td_opaque.path(), &[]);
    let oc = &o_report["cases"].as_array().unwrap()[0];
    assert_eq!(oc["status"], "unknown", "expected Unknown for opaque claim expression: {oc}");

    // 5. Unresolved effect class import.
    let unres_effect_watch = VUE_WATCH_PARENT_TS.replace("./effect", "external-reactivity");
    let td_unres_eff = TempDir::new().unwrap();
    write(td_unres_eff.path(), "package.json", r#"{"name":"unres-effect","private":true,"type":"module"}"#);
    write(td_unres_eff.path(), "src/watch.ts", &unres_effect_watch);

    let ue_report = run_once_json(td_unres_eff.path(), &[]);
    let uec = &ue_report["cases"].as_array().unwrap()[0];
    assert_eq!(uec["status"], "unknown", "expected Unknown for unresolved effect import: {uec}");

    // 6. Async cleanup inside finally.
    let async_cleanup_watch = VUE_WATCH_PARENT_TS.replace("watchHandle();", "queueMicrotask(watchHandle);");
    let td_async_clean = TempDir::new().unwrap();
    write(td_async_clean.path(), "package.json", r#"{"name":"async-cleanup","private":true,"type":"module"}"#);
    write(td_async_clean.path(), "src/effect.ts", VUE_EFFECT_TS);
    write(td_async_clean.path(), "src/watch.ts", &async_cleanup_watch);

    let ac_report = run_once_json(td_async_clean.path(), &[]);
    let acc = &ac_report["cases"].as_array().unwrap()[0];
    assert_eq!(acc["status"], "unknown", "expected Unknown for async cleanup: {acc}");
}

#[test]
fn diff_contrast_replays_witness_for_fix_and_regression() {
    // Base = vulnerable parent (464/484) -> Head = fixed (0/484).
    let td = repo(&[
        ("package.json", r#"{"name":"once-diff","private":true,"type":"module"}"#),
        ("src/effect.ts", VUE_EFFECT_TS),
        ("src/watch.ts", VUE_WATCH_PARENT_TS),
    ]);
    write(td.path(), "src/watch.ts", VUE_WATCH_FIXED_TS);
    commit(td.path(), "fix reentrant once watcher");

    let resolved = run_once_json(td.path(), &["--diff", "HEAD~1..HEAD"]);
    let rc = &resolved["cases"].as_array().unwrap()[0];
    assert_eq!(rc["status"], "exhaustive_within_scope");
    let contrast = metric(rc, "Diff contrast");
    assert!(contrast.contains("resolved: 464/484 -> 0/484"), "unexpected contrast: {contrast}");
    let obs = rc["observations"].as_array().unwrap().iter().filter_map(Value::as_str).collect::<Vec<_>>().join("\n");
    assert!(
        obs.contains("Witness replay on trace 0 -> 1 -> 0") && obs.contains("base invoked 2x, head invoked 1x"),
        "missing witness replay in observations: {obs}"
    );

    // Reverse: commit regression back to parent -> Diff contrast reports regression 0/484 -> 464/484.
    write(td.path(), "src/watch.ts", VUE_WATCH_PARENT_TS);
    commit(td.path(), "revert once claim");

    let regressed = run_once_json(td.path(), &["--diff", "HEAD~1..HEAD"]);
    let regc = &regressed["cases"].as_array().unwrap()[0];
    assert_eq!(regc["status"], "witness");
    let reg_contrast = metric(regc, "Diff contrast");
    assert!(reg_contrast.contains("regression: 0/484 -> 464/484"), "unexpected regression contrast: {reg_contrast}");
}

#[test]
fn text_json_html_compact_round_trip_study_all_and_thread_determinism() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"once-formats","private":true,"type":"module"}"#);
    write(td.path(), "src/effect.ts", VUE_EFFECT_TS);
    write(td.path(), "src/watch.ts", VUE_WATCH_PARENT_TS);

    // Text output.
    let text_out = slopzero(td.path(), &["--study", "once"]);
    assert_eq!(code(&text_out), 0, "stderr: {}", String::from_utf8_lossy(&text_out.stderr));
    let text = String::from_utf8(text_out.stdout).unwrap();
    assert!(text.contains("slopzero study (once): 1 case"), "unexpected text: {text}");
    assert!(text.contains("464/484"), "missing 464/484 in text: {text}");

    // JSON output.
    let json_val = run_once_json(td.path(), &[]);
    assert_eq!(json_val["cases"].as_array().unwrap().len(), 1);

    // HTML output round-trips identical JSON payload with `interactive: null`.
    let html_out = slopzero(td.path(), &["--study", "once", "--format", "html"]);
    assert_eq!(code(&html_out), 0, "stderr: {}", String::from_utf8_lossy(&html_out.stderr));
    let html = String::from_utf8(html_out.stdout).unwrap();
    let embedded = extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#);
    let html_val: Value = serde_json::from_str(embedded).unwrap();
    assert_eq!(strip_timings(html_val), strip_timings(json_val.clone()));

    // Compact HTML round-trips identical JSON payload.
    let compact_out = slopzero(td.path(), &["--study", "once", "--format", "html", "--compact"]);
    assert_eq!(code(&compact_out), 0, "stderr: {}", String::from_utf8_lossy(&compact_out.stderr));
    let compact = String::from_utf8(compact_out.stdout).unwrap();
    let gz = extract_script(&compact, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    assert_eq!(strip_timings(decode_gzip_base64_json(gz)), strip_timings(json_val.clone()));

    // `--study all` includes the `once` case.
    let all_out = slopzero(td.path(), &["--study", "all", "--format", "json"]);
    assert_eq!(code(&all_out), 0, "stderr: {}", String::from_utf8_lossy(&all_out.stderr));
    let all_val: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    assert!(
        all_val["cases"].as_array().unwrap().iter().any(|c| c["study"] == "once" && c["status"] == "witness"),
        "expected `--study all` to include once witness: {all_val}"
    );

    // 1-vs-4 thread determinism.
    let bin = env!("CARGO_BIN_EXE_slopzero");
    let run_threads = |n: &str| -> Value {
        let out =
            Command::new(bin).env("RAYON_NUM_THREADS", n).args(["--study", "once", "--format", "json"]).arg(td.path()).output().unwrap();
        assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
        strip_timings(serde_json::from_slice(&out.stdout).unwrap())
    };
    assert_eq!(run_threads("1"), run_threads("4"));
}
