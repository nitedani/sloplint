//! End-to-end and library-level proof tests for `thenable-slot-release`
//! (Bounded Thenable-Admission Safety Prover for concurrency-limiting semaphores/queues).

mod support;

use serde_json::Value;
use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, json, repo, run_proof_study, write};
use tempfile::TempDir;

const RAL_TS: &str = r#"
export interface Runtime {
  readonly timer: {
    setImmediate(callback: () => void): void
  }
}

let current: Runtime = {
  timer: {
    setImmediate(callback: () => void): void {
      setImmediate(callback)
    },
  },
}

export default function RAL(): Runtime {
  return current
}
"#;

const JSONRPC_SEMAPHORE_PARENT: &str = r#"
import RAL from './ral'

interface Waiting<T> {
  thunk: () => PromiseLike<T> | T
  resolve: (value: T | PromiseLike<T>) => void
  reject: (reason?: any) => void
}

export class Semaphore<T = void> {
  private _capacity: number
  private _active: number
  private _waiting: Waiting<T>[]

  public constructor(capacity: number = 1) {
    if (capacity <= 0) {
      throw new Error('Illegal argument: capacity must be greater than 0')
    }
    this._capacity = capacity
    this._active = 0
    this._waiting = []
  }

  public lock(thunk: () => PromiseLike<T> | T): Promise<T> {
    return new Promise((resolve, reject) => {
      this._waiting.push({ thunk, resolve, reject })
      this.runNext()
    })
  }

  public get active(): number {
    return this._active
  }

  private runNext(): void {
    if (this._waiting.length === 0 || this._active === this._capacity) {
      return
    }
    RAL().timer.setImmediate(() => this.doRunNext())
  }

  private doRunNext(): void {
    if (this._waiting.length === 0 || this._active === this._capacity) {
      return
    }
    const next = this._waiting.shift()!
    this._active++
    if (this._active > this._capacity) {
      throw new Error('Too many thunks active')
    }
    try {
      const result = next.thunk()
      if (result instanceof Promise) {
        result.then(
          (value) => {
            this._active--
            next.resolve(value)
            this.runNext()
          },
          (err) => {
            this._active--
            next.reject(err)
            this.runNext()
          },
        )
      } else {
        this._active--
        next.resolve(result)
        this.runNext()
      }
    } catch (err) {
      this._active--
      next.reject(err)
      this.runNext()
    }
  }
}
"#;

const JSONRPC_SEMAPHORE_FIX: &str = r#"
import RAL from './ral'

interface Waiting<T> {
  thunk: () => PromiseLike<T> | T
  resolve: (value: T | PromiseLike<T>) => void
  reject: (reason?: any) => void
}

export class Semaphore<T = void> {
  private _capacity: number
  private _active: number
  private _waiting: Waiting<T>[]

  public constructor(capacity: number = 1) {
    if (capacity <= 0) {
      throw new Error('Illegal argument: capacity must be greater than 0')
    }
    this._capacity = capacity
    this._active = 0
    this._waiting = []
  }

  public lock(thunk: () => PromiseLike<T> | T): Promise<T> {
    return new Promise((resolve, reject) => {
      this._waiting.push({ thunk, resolve, reject })
      this.runNext()
    })
  }

  public get active(): number {
    return this._active
  }

  private runNext(): void {
    if (this._waiting.length === 0 || this._active === this._capacity) {
      return
    }
    RAL().timer.setImmediate(() => this.doRunNext())
  }

  private doRunNext(): void {
    if (this._waiting.length === 0 || this._active === this._capacity) {
      return
    }
    const next = this._waiting.shift()!
    this._active++
    if (this._active > this._capacity) {
      throw new Error('Too many thunks active')
    }
    try {
      Promise.resolve(next.thunk()).then(
        (value) => {
          this._active--
          next.resolve(value)
          this.runNext()
        },
        (err) => {
          this._active--
          next.reject(err)
          this.runNext()
        },
      )
    } catch (err) {
      this._active--
      next.reject(err)
      this.runNext()
    }
  }
}
"#;

fn single_case(doc: &Value) -> Value {
    let cases = doc["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "expected 1 thenable-slot case, got: {doc}");
    cases[0].clone()
}

fn setup_dir(ral_path: &str, ral_src: &str, sem_path: &str, sem_src: &str) -> TempDir {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"thenable-slot-test","private":true,"type":"module"}"#);
    write(td.path(), ral_path, ral_src);
    write(td.path(), sem_path, sem_src);
    td
}

#[test]
fn jsonrpc_parent_reproduces_exact_4440_over_admissions_and_default_cli_roundtrip() {
    let td = setup_dir("src/ral.ts", RAL_TS, "src/semaphore.ts", JSONRPC_SEMAPHORE_PARENT);

    let doc = run_proof_study(td.path(), "thenable-slot", None);
    let case = single_case(&doc);
    assert_eq!(case["status"], "witness", "case: {case}");
    let inter = &case["interactive"];
    assert_eq!(inter["total_schedules"], 9_324);
    assert_eq!(inter["over_admission_schedules"], 4_440);
    assert_eq!(inter["per_capacity_total"], serde_json::json!([3_108, 3_108, 3_108]));
    assert_eq!(inter["per_capacity_failures"], serde_json::json!([2_088, 1_680, 672]));
    assert_eq!(inter["per_length_failures"], serde_json::json!([0, 24, 384, 4_032]));
    assert_eq!(inter["witness"]["capacity"], 1);
    assert_eq!(inter["witness"]["starts"], 2);
    assert_eq!(inter["witness"]["jobs"], serde_json::json!(["FulfillingThenable", "SyncValue"]));
    assert_eq!(inter["witness"]["policy"], "oldest-first");
    assert_eq!(inter["witness"]["pending_at_violation"], 1);
    assert_eq!(inter["witness"]["active_at_violation"], 0);

    // Default `slopzero` CLI (zero flags) emits `thenable-slot-release` as P1 + 1-vs-4 thread determinism.
    let (exit, findings) = default_cli_proof_findings(td.path(), "thenable-slot-release", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1, "expected 1 finding: {findings:?}");
    assert_eq!(findings[0]["priority"], "P1");
    assert_eq!(findings[0]["path"], "src/semaphore.ts");
    assert!(findings[0]["message"].as_str().unwrap().contains("4,440"), "finding: {}", findings[0]);
    assert!(findings[0]["message"].as_str().unwrap().contains("FulfillingThenable"), "finding: {}", findings[0]);

    assert_default_cli_proof_rule_roundtrip(td.path(), "thenable-slot-release", None);
}

#[test]
fn promise_resolve_fix_generic_and_structural_thenable_check_score_zero() {
    // 1. Direct `Promise.resolve(next.thunk())` fix.
    let td_fix = setup_dir("src/ral.ts", RAL_TS, "src/semaphore.ts", JSONRPC_SEMAPHORE_FIX);
    let fix_case = single_case(&run_proof_study(td_fix.path(), "thenable-slot", None));
    assert_eq!(fix_case["status"], "exhaustive_within_scope");
    assert_eq!(fix_case["interactive"]["total_schedules"], 9_324);
    assert_eq!(fix_case["interactive"]["over_admission_schedules"], 0);
    assert_eq!(fix_case["interactive"]["per_capacity_failures"], serde_json::json!([0, 0, 0]));
    let (_, fix_findings) = default_cli_proof_findings(td_fix.path(), "thenable-slot-release", None);
    assert!(fix_findings.is_empty(), "fixed semaphore must emit 0 findings: {fix_findings:?}");

    // 2. Explicit generic `Promise.resolve<T>(next.thunk())`.
    let generic_src = JSONRPC_SEMAPHORE_FIX.replace("Promise.resolve(next.thunk())", "Promise.resolve<T>(next.thunk())");
    let td_gen = setup_dir("src/ral.ts", RAL_TS, "src/semaphore.ts", &generic_src);
    let gen_case = single_case(&run_proof_study(td_gen.path(), "thenable-slot", None));
    assert_eq!(gen_case["status"], "exhaustive_within_scope");
    assert_eq!(gen_case["interactive"]["over_admission_schedules"], 0);
    let (_, gen_findings) = default_cli_proof_findings(td_gen.path(), "thenable-slot-release", None);
    assert!(gen_findings.is_empty(), "Promise.resolve<T> must emit 0 findings: {gen_findings:?}");

    // 3. Structural `typeof (result as any)?.then === 'function'` guard.
    let structural_src = JSONRPC_SEMAPHORE_PARENT
        .replace("if (result instanceof Promise)", "if (result !== null && typeof (result as any)?.then === 'function')");
    let td_struct = setup_dir("src/ral.ts", RAL_TS, "src/semaphore.ts", &structural_src);
    let struct_case = single_case(&run_proof_study(td_struct.path(), "thenable-slot", None));
    assert_eq!(struct_case["status"], "exhaustive_within_scope");
    assert_eq!(struct_case["interactive"]["over_admission_schedules"], 0);
    let (_, struct_findings) = default_cli_proof_findings(td_struct.path(), "thenable-slot-release", None);
    assert!(struct_findings.is_empty(), "structural then check must emit 0 findings: {struct_findings:?}");
}

#[test]
fn broken_void_drop_result_mutation_catches_exact_5808_over_admissions() {
    let void_src = JSONRPC_SEMAPHORE_FIX.replace("Promise.resolve(next.thunk())", "Promise.resolve(void next.thunk())");
    let td = setup_dir("src/ral.ts", RAL_TS, "src/semaphore.ts", &void_src);

    let doc = run_proof_study(td.path(), "thenable-slot", None);
    let case = single_case(&doc);
    assert_eq!(case["status"], "witness", "case: {case}");
    let inter = &case["interactive"];
    assert_eq!(inter["total_schedules"], 9_324);
    assert_eq!(inter["over_admission_schedules"], 5_808);
    assert_eq!(inter["per_capacity_failures"], serde_json::json!([2_928, 2_112, 768]));
    assert_eq!(inter["witness"]["capacity"], 1);
    assert_eq!(inter["witness"]["starts"], 2);
    assert_eq!(inter["witness"]["jobs"], serde_json::json!(["FulfillingNativePromise", "SyncValue"]));

    let (exit, findings) = default_cli_proof_findings(td.path(), "thenable-slot-release", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1, "expected 1 finding on void mutation: {findings:?}");
    assert!(findings[0]["message"].as_str().unwrap().contains("5,808"), "finding: {}", findings[0]);
}

#[test]
fn renamed_files_and_identifiers_preserve_exact_counts() {
    let rename = |s: &str| {
        s.replace("./ral", "./platformClock")
            .replace("Semaphore", "PermitGate")
            .replace("_active", "_inFlight")
            .replace("_capacity", "_limit")
            .replace("_waiting", "_backlog")
            .replace("timer", "clock")
            .replace("runNext", "schedulePump")
            .replace("doRunNext", "pumpOne")
            .replace("thunk", "operation")
            .replace("const next", "const item")
            .replace("next.", "item.")
            .replace("const result", "const outcome")
            .replace("result.", "outcome.")
            .replace("result instanceof", "outcome instanceof")
            .replace("(result)", "(outcome)")
            .replace("(value)", "(resolved)")
            .replace("(value)", "(resolved)")
            .replace("resolve(value)", "resolve(resolved)")
            .replace("(err)", "(failure)")
            .replace("reject(err)", "reject(failure)")
    };

    let ral_r = rename(RAL_TS);
    let parent_r = rename(JSONRPC_SEMAPHORE_PARENT);
    let fix_r = rename(JSONRPC_SEMAPHORE_FIX);
    let generic_r = rename(&JSONRPC_SEMAPHORE_FIX.replace("Promise.resolve(next.thunk())", "Promise.resolve<T>(next.thunk())"));
    let void_r = rename(&JSONRPC_SEMAPHORE_FIX.replace("Promise.resolve(next.thunk())", "Promise.resolve(void next.thunk())"));

    let td_p = setup_dir("src/platformClock.ts", &ral_r, "src/permitGate.ts", &parent_r);
    let p_case = single_case(&run_proof_study(td_p.path(), "thenable-slot", None));
    assert_eq!(p_case["status"], "witness");
    assert_eq!(p_case["interactive"]["over_admission_schedules"], 4_440);
    assert_eq!(p_case["interactive"]["per_capacity_failures"], serde_json::json!([2_088, 1_680, 672]));
    assert_eq!(p_case["interactive"]["witness"]["jobs"], serde_json::json!(["FulfillingThenable", "SyncValue"]));

    let td_f = setup_dir("src/platformClock.ts", &ral_r, "src/permitGate.ts", &fix_r);
    let f_case = single_case(&run_proof_study(td_f.path(), "thenable-slot", None));
    assert_eq!(f_case["status"], "exhaustive_within_scope");
    assert_eq!(f_case["interactive"]["over_admission_schedules"], 0);

    let td_g = setup_dir("src/platformClock.ts", &ral_r, "src/permitGate.ts", &generic_r);
    let g_case = single_case(&run_proof_study(td_g.path(), "thenable-slot", None));
    assert_eq!(g_case["status"], "exhaustive_within_scope");
    assert_eq!(g_case["interactive"]["over_admission_schedules"], 0);

    let td_v = setup_dir("src/platformClock.ts", &ral_r, "src/permitGate.ts", &void_r);
    let v_case = single_case(&run_proof_study(td_v.path(), "thenable-slot", None));
    assert_eq!(v_case["status"], "witness");
    assert_eq!(v_case["interactive"]["over_admission_schedules"], 5_808);
    assert_eq!(v_case["interactive"]["per_capacity_failures"], serde_json::json!([2_928, 2_112, 768]));
}

#[test]
fn diff_mode_contrasts_parent_to_fix_over_admission_reduction() {
    let td = repo(&[
        ("package.json", r#"{"name":"slot-diff","private":true,"type":"module"}"#),
        ("src/ral.ts", RAL_TS),
        ("src/semaphore.ts", JSONRPC_SEMAPHORE_PARENT),
    ]);
    write(td.path(), "src/semaphore.ts", JSONRPC_SEMAPHORE_FIX);
    commit(td.path(), "normalize semaphore thunk return via Promise.resolve");

    let doc = run_proof_study(td.path(), "thenable-slot", Some("main..HEAD"));
    let case = single_case(&doc);
    assert_eq!(case["status"], "exhaustive_within_scope");
    assert_eq!(case["interactive"]["diff_contrast"]["base_over_admissions"], 4_440);
    assert_eq!(case["interactive"]["diff_contrast"]["head_over_admissions"], 0);
    assert_eq!(case["interactive"]["diff_contrast"]["base_per_capacity"], serde_json::json!([2_088, 1_680, 672]));
    assert_eq!(case["interactive"]["diff_contrast"]["head_per_capacity"], serde_json::json!([0, 0, 0]));

    let (_, findings) = default_cli_proof_findings(td.path(), "thenable-slot-release", Some("main..HEAD"));
    assert!(findings.is_empty(), "fixed head in --diff must emit 0 findings: {findings:?}");
}

#[test]
fn closure_factory_semaphore_proves_bug_and_fix_without_class() {
    let closure_bug = r#"
export function createLimiter<T>(limit: number) {
  let running = 0
  const queue: Array<{ work: () => PromiseLike<T> | T; ok: (v: T | PromiseLike<T>) => void; fail: (e: unknown) => void }> = []

  function pump() {
    if (queue.length === 0 || running >= limit) return
    queueMicrotask(step)
  }

  function step() {
    if (queue.length === 0 || running >= limit) return
    const item = queue.shift()!
    running++
    try {
      const out = item.work()
      if (out instanceof Promise) {
        out.then(
          (v) => {
            running--
            item.ok(v)
            pump()
          },
          (e) => {
            running--
            item.fail(e)
            pump()
          },
        )
      } else {
        running--
        item.ok(out)
        pump()
      }
    } catch (e) {
      running--
      item.fail(e)
      pump()
    }
  }

  function acquire(work: () => PromiseLike<T> | T): Promise<T> {
    return new Promise((ok, fail) => {
      queue.push({ work, ok, fail })
      pump()
    })
  }

  return { acquire }
}
"#;

    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"closure-sem","private":true,"type":"module"}"#);
    write(td.path(), "src/limiter.ts", closure_bug);

    let case = single_case(&run_proof_study(td.path(), "thenable-slot", None));
    assert_eq!(case["status"], "witness", "case: {case}");
    assert_eq!(case["interactive"]["over_admission_schedules"], 4_440);

    let (exit, findings) = default_cli_proof_findings(td.path(), "thenable-slot-release", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1);
}

#[test]
fn unknown_soundness_blockers_and_unrelated_code_emit_zero_cli_findings() {
    // 1. Synchronous-only limiter (`thunk: () => number`).
    let sync_only = JSONRPC_SEMAPHORE_PARENT
        .replace("thunk: () => PromiseLike<T> | T", "thunk: () => number")
        .replace("resolve: (value: T | PromiseLike<T>) => void", "resolve: (value: number) => void")
        .replace("public lock(thunk: () => PromiseLike<T> | T): Promise<T>", "public lock(thunk: () => number): Promise<number>");
    let td_sync = setup_dir("src/ral.ts", RAL_TS, "src/semaphore.ts", &sync_only);
    let sync_case = single_case(&run_proof_study(td_sync.path(), "thenable-slot", None));
    assert_eq!(sync_case["status"], "unknown", "case: {sync_case}");
    assert!(sync_case["unknown_reason"].as_str().unwrap().contains("synchronous-only"));
    let (_, sync_findings) = default_cli_proof_findings(td_sync.path(), "thenable-slot-release", None);
    assert!(sync_findings.is_empty(), "sync-only limiter must emit 0 CLI findings: {sync_findings:?}");

    // 2. Opaque executor (`this._executor.run(next.thunk, ...)`).
    let opaque_exec = r#"
export class OpaqueGate<T> {
  private _capacity = 1
  private _active = 0
  private _waiting: Array<{ thunk: () => PromiseLike<T> | T; resolve: (v: T) => void; reject: (e: unknown) => void }> = []
  constructor(private readonly _executor: { run: (fn: () => PromiseLike<T> | T, done: () => void) => void }) {}
  public lock(thunk: () => PromiseLike<T> | T): Promise<T> {
    return new Promise((resolve, reject) => {
      this._waiting.push({ thunk, resolve, reject })
      this.doRunNext()
    })
  }
  private doRunNext(): void {
    if (this._waiting.length === 0 || this._active === this._capacity) return
    const next = this._waiting.shift()!
    this._active++
    this._executor.run(next.thunk, () => {
      this._active--
      this.doRunNext()
    })
  }
}
"#;
    let td_opaque = TempDir::new().unwrap();
    write(td_opaque.path(), "package.json", r#"{"name":"opaque","private":true,"type":"module"}"#);
    write(td_opaque.path(), "src/gate.ts", opaque_exec);
    let opaque_case = single_case(&run_proof_study(td_opaque.path(), "thenable-slot", None));
    assert_eq!(opaque_case["status"], "unknown", "case: {opaque_case}");
    assert!(opaque_case["unknown_reason"].as_str().unwrap().contains("opaque executor"));
    let (_, opaque_findings) = default_cli_proof_findings(td_opaque.path(), "thenable-slot-release", None);
    assert!(opaque_findings.is_empty(), "opaque executor must emit 0 CLI findings: {opaque_findings:?}");

    // 3. Custom `[Symbol.hasInstance]`.
    let custom_has_instance = format!(
        "Object.defineProperty(Promise, Symbol.hasInstance, {{ value: (x: any) => typeof x?.then === 'function' }})\n{JSONRPC_SEMAPHORE_PARENT}"
    );
    let td_hi = setup_dir("src/ral.ts", RAL_TS, "src/semaphore.ts", &custom_has_instance);
    let hi_case = single_case(&run_proof_study(td_hi.path(), "thenable-slot", None));
    assert_eq!(hi_case["status"], "unknown", "case: {hi_case}");
    assert!(hi_case["unknown_reason"].as_str().unwrap().contains("Symbol.hasInstance"));
    let (_, hi_findings) = default_cli_proof_findings(td_hi.path(), "thenable-slot-release", None);
    assert!(hi_findings.is_empty(), "custom Symbol.hasInstance must emit 0 CLI findings: {hi_findings:?}");

    // 4. Shadowed `Promise` intrinsic.
    let shadowed_promise = format!("declare const Promise: any\n{JSONRPC_SEMAPHORE_PARENT}");
    let td_shad = setup_dir("src/ral.ts", RAL_TS, "src/semaphore.ts", &shadowed_promise);
    let shad_case = single_case(&run_proof_study(td_shad.path(), "thenable-slot", None));
    assert_eq!(shad_case["status"], "unknown", "case: {shad_case}");
    assert!(shad_case["unknown_reason"].as_str().unwrap().contains("shadowed"));
    let (_, shad_findings) = default_cli_proof_findings(td_shad.path(), "thenable-slot-release", None);
    assert!(shad_findings.is_empty(), "shadowed Promise must emit 0 CLI findings: {shad_findings:?}");

    // 5. Slot released by external completion token (`acquire(): Promise<() => void>`).
    let token_sem = r#"
export class TokenSemaphore {
  private _capacity = 1
  private _active = 0
  private _waiting: Array<{ resolve: (release: () => void) => void }> = []

  public acquire(): Promise<() => void> {
    return new Promise((resolve) => {
      this._waiting.push({ resolve })
      this.dispatch()
    })
  }

  private dispatch(): void {
    if (this._waiting.length === 0 || this._active === this._capacity) return
    const next = this._waiting.shift()!
    this._active++
    let released = false
    const release = () => {
      if (released) return
      released = true
      this._active--
      this.dispatch()
    }
    next.resolve(release)
  }
}
"#;
    let td_tok = TempDir::new().unwrap();
    write(td_tok.path(), "package.json", r#"{"name":"tok","private":true,"type":"module"}"#);
    write(td_tok.path(), "src/token.ts", token_sem);
    let tok_case = single_case(&run_proof_study(td_tok.path(), "thenable-slot", None));
    assert_eq!(tok_case["status"], "unknown", "case: {tok_case}");
    assert!(tok_case["unknown_reason"].as_str().unwrap().contains("external completion token"));
    let (_, tok_findings) = default_cli_proof_findings(td_tok.path(), "thenable-slot-release", None);
    assert!(tok_findings.is_empty(), "external completion token must emit 0 CLI findings: {tok_findings:?}");

    // 6. Ordinary unrelated code: 0 cases, 0 CLI findings.
    let td_plain = TempDir::new().unwrap();
    write(td_plain.path(), "package.json", r#"{"name":"plain","private":true,"type":"module"}"#);
    write(td_plain.path(), "src/util.ts", "export function isNativePromise(v: unknown): boolean { return v instanceof Promise }\n");
    let plain_doc = run_proof_study(td_plain.path(), "thenable-slot", None);
    assert!(plain_doc["cases"].as_array().unwrap().is_empty());
    let (_, plain_findings) = default_cli_proof_findings(td_plain.path(), "thenable-slot-release", None);
    assert!(plain_findings.is_empty());
}

#[test]
fn only_and_ignore_filter_thenable_slot_release() {
    let td = setup_dir("src/ral.ts", RAL_TS, "src/semaphore.ts", JSONRPC_SEMAPHORE_PARENT);

    let (exit_only, report_only) = json(td.path(), &["--only", "thenable-slot-release"]);
    assert_eq!(exit_only, 1);
    let rules_only: Vec<&str> = report_only["findings"].as_array().unwrap().iter().map(|f| f["rule"].as_str().unwrap()).collect();
    assert_eq!(rules_only, ["thenable-slot-release"]);

    let (_, report_ignore) = json(td.path(), &["--ignore", "thenable-slot-release", "--fail-on", "none"]);
    assert!(
        !report_ignore["findings"].as_array().unwrap().iter().any(|f| f["rule"] == "thenable-slot-release"),
        "ignored rule must not appear: {report_ignore}"
    );
}
