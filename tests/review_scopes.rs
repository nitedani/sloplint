//! End-to-end integration tests for `--study scopes` (Concurrent Scope Ownership &
//! Predecessor-Chain Prover).

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use support::{code, commit, repo, slopzero, write};
use tempfile::TempDir;

const VUE_BROKEN_EFFECT_SCOPE: &str = r#"
export let activeEffectScope: EffectScope | undefined

export class EffectScope {
  private _active = true
  private _on = 0
  cleanups: (() => void)[] = []
  parent: EffectScope | undefined
  private prevScope: EffectScope | undefined

  constructor(public detached = false) {
    this.parent = activeEffectScope
  }

  run<T>(fn: () => T): T | undefined {
    if (this._active) {
      const currentEffectScope = activeEffectScope
      try {
        activeEffectScope = this
        return fn()
      } finally {
        activeEffectScope = currentEffectScope
      }
    }
  }

  on(): void {
    if (++this._on === 1) {
      this.prevScope = activeEffectScope
      activeEffectScope = this
    }
  }

  off(): void {
    if (this._on > 0 && --this._on === 0) {
      activeEffectScope = this.prevScope
      this.prevScope = undefined
    }
  }

  stop(): void {
    if (this._active) {
      for (let i = 0; i < this.cleanups.length; i++) {
        this.cleanups[i]()
      }
      this._active = false
    }
  }
}

export function getCurrentScope(): EffectScope | undefined {
  return activeEffectScope
}

export function onScopeDispose(fn: () => void): void {
  if (activeEffectScope) {
    activeEffectScope.cleanups.push(fn)
  }
}
"#;

const VUE_FIXED_EFFECT_SCOPE: &str = r#"
export let activeEffectScope: EffectScope | undefined

export class EffectScope {
  private _active = true
  private _on = 0
  cleanups: (() => void)[] = []
  parent: EffectScope | undefined
  private prevScope: EffectScope | undefined

  constructor(public detached = false) {
    this.parent = activeEffectScope
  }

  run<T>(fn: () => T): T | undefined {
    if (this._active) {
      const currentEffectScope = activeEffectScope
      try {
        activeEffectScope = this
        return fn()
      } finally {
        activeEffectScope = currentEffectScope
      }
    }
  }

  on(): void {
    if (++this._on === 1) {
      this.prevScope = activeEffectScope
      activeEffectScope = this
    }
  }

  off(): void {
    if (this._on > 0 && --this._on === 0) {
      if (activeEffectScope === this) {
        activeEffectScope = this.prevScope
      } else {
        let current = activeEffectScope
        while (current) {
          if (current.prevScope === this) {
            current.prevScope = this.prevScope
            break
          }
          current = current.prevScope
        }
      }
      this.prevScope = undefined
    }
  }

  stop(): void {
    if (this._active) {
      for (let i = 0; i < this.cleanups.length; i++) {
        this.cleanups[i]()
      }
      this._active = false
    }
  }
}

export function getCurrentScope(): EffectScope | undefined {
  return activeEffectScope
}

export function onScopeDispose(fn: () => void): void {
  if (activeEffectScope) {
    activeEffectScope.cleanups.push(fn)
  }
}
"#;

const RENAMED_BROKEN_CONTEXT: &str = r#"
let currentTaskOwner: TaskBucket | null = null

export class TaskBucket {
  teardowns: Array<() => void> = []
  priorBucket: TaskBucket | null = null

  activate(): void {
    this.priorBucket = currentTaskOwner
    currentTaskOwner = this
  }

  deactivate(): void {
    currentTaskOwner = this.priorBucket
    this.priorBucket = null
  }
}

export function registerTeardown(cb: () => void): void {
  if (currentTaskOwner) {
    currentTaskOwner.teardowns.push(cb)
  }
}
"#;

const STACK_TOP_ONLY_GUARDED: &str = r#"
let activeLane: LaneScope | undefined

export class LaneScope {
  hooks: (() => void)[] = []
  prev: LaneScope | undefined

  enter(): void {
    this.prev = activeLane
    activeLane = this
  }

  exit(): void {
    if (activeLane === this) {
      activeLane = this.prev
      this.prev = undefined
    }
  }
}

export function onLaneClose(cb: () => void): void {
  if (activeLane) {
    activeLane.hooks.push(cb)
  }
}
"#;

const ARRAY_STACK_SPLICE_CLEAN: &str = r#"
const liveFrames: FrameScope[] = []
let activeFrame: FrameScope | undefined

export class FrameScope {
  cleanups: (() => void)[] = []

  enter(): void {
    liveFrames.push(this)
    activeFrame = this
  }

  exit(): void {
    const idx = liveFrames.lastIndexOf(this)
    if (idx !== -1) {
      liveFrames.splice(idx, 1)
    }
    activeFrame = liveFrames[liveFrames.length - 1]
  }
}

export function onFrameCleanup(cb: () => void): void {
  if (activeFrame) {
    activeFrame.cleanups.push(cb)
  }
}
"#;

const ARRAY_STACK_POP_BROKEN: &str = r#"
const liveFrames: FrameScope[] = []
let activeFrame: FrameScope | undefined

export class FrameScope {
  cleanups: (() => void)[] = []

  enter(): void {
    liveFrames.push(this)
    activeFrame = this
  }

  exit(): void {
    liveFrames.pop()
    activeFrame = liveFrames[liveFrames.length - 1]
  }
}

export function onFrameCleanup(cb: () => void): void {
  if (activeFrame) {
    activeFrame.cleanups.push(cb)
  }
}
"#;

const ASYNC_OVERLAP_HELPER: &str = r#"
import { EffectScope, getCurrentScope } from './effectScope'

export function withAsyncTask(scope: EffectScope, work: () => Promise<void>) {
  scope.on()
  const promise = work()
  const restore = () => {
    scope.off()
  }
  return [promise.finally(() => getCurrentScope()), restore] as const
}
"#;

const TWO_INDEPENDENT_CONTEXTS: &str = r#"
let activeAlpha: AlphaScope | undefined
let activeBeta: BetaScope | undefined

export class AlphaScope {
  cleanups: (() => void)[] = []
  prev: AlphaScope | undefined

  on(): void {
    this.prev = activeAlpha
    activeAlpha = this
  }

  off(): void {
    activeAlpha = this.prev
    this.prev = undefined
  }
}

export class BetaScope {
  cleanups: (() => void)[] = []
  prev: BetaScope | undefined

  on(): void {
    this.prev = activeBeta
    activeBeta = this
  }

  off(): void {
    if (activeBeta === this) {
      activeBeta = this.prev
    } else {
      let cur = activeBeta
      while (cur) {
        if (cur.prev === this) {
          cur.prev = this.prev
          break
        }
        cur = cur.prev
      }
    }
    this.prev = undefined
  }
}

export function onAlphaDispose(cb: () => void): void {
  if (activeAlpha) activeAlpha.cleanups.push(cb)
}

export function onBetaDispose(cb: () => void): void {
  if (activeBeta) activeBeta.cleanups.push(cb)
}
"#;

const NON_SCOPE_VARIABLE: &str = r#"
let currentUser: { name: string } | null = null

export function setCurrentUser(user: { name: string }): void {
  currentUser = user
}

export function clearCurrentUser(): void {
  currentUser = null
}

export function getCurrentUser() {
  return currentUser
}
"#;

const LEXICAL_TRY_FINALLY_ONLY: &str = r#"
let activeCtx: LexicalCtx | undefined

export class LexicalCtx {
  cleanups: (() => void)[] = []

  run<T>(fn: () => T): T {
    const saved = activeCtx
    try {
      activeCtx = this
      return fn()
    } finally {
      activeCtx = saved
    }
  }
}

export function onLexicalCleanup(cb: () => void): void {
  if (activeCtx) activeCtx.cleanups.push(cb)
}
"#;

const OPAQUE_RESTORE_SCOPE: &str = r#"
import { resolveExternalParent } from './external'

let activeOpaque: OpaqueScope | undefined

export class OpaqueScope {
  cleanups: (() => void)[] = []
  prev: OpaqueScope | undefined

  on(): void {
    this.prev = activeOpaque
    activeOpaque = this
  }

  off(): void {
    activeOpaque = resolveExternalParent(this)
  }
}

export function onOpaqueDispose(cb: () => void): void {
  if (activeOpaque) activeOpaque.cleanups.push(cb)
}
"#;

fn metric<'a>(case: &'a Value, key: &str) -> &'a str {
    case["summary_metrics"]
        .as_array()
        .expect("summary_metrics array")
        .iter()
        .find_map(|pair| {
            let arr = pair.as_array()?;
            (arr[0].as_str()? == key).then(|| arr[1].as_str())?
        })
        .unwrap_or_else(|| panic!("missing metric `{key}` in {case}"))
}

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
fn vue_broken_effect_scope_proves_exact_552_1728_432_120_0_counts() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"vue-shape","private":true,"type":"module"}"#);
    write(td.path(), "packages/reactivity/src/effectScope.ts", VUE_BROKEN_EFFECT_SCOPE);
    write(td.path(), "packages/reactivity/src/asyncHelper.ts", ASYNC_OVERLAP_HELPER);

    let out = slopzero(td.path(), &["--study", "scopes", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["study"], "scopes");
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1, "cases: {cases:?}");

    let c = &cases[0];
    assert_eq!(c["status"], "witness");
    assert_eq!(metric(c, "Wrong disposal schedules"), "552/576");
    assert_eq!(metric(c, "Wrong intermediate owners"), "1728/2304");
    assert_eq!(metric(c, "Wrong final owners"), "432/576");
    assert_eq!(metric(c, "Quiescence-hidden schedules"), "120");
    assert_eq!(metric(c, "LIFO controls wrong"), "0/24");
    assert_eq!(metric(c, "Nested re-entry control"), "clean (ref-counted)");

    // Async overlap caller evidence extracted across files.
    let sites = c["sites"].as_array().unwrap();
    assert!(
        sites.iter().any(|s| s["path"].as_str() == Some("packages/reactivity/src/asyncHelper.ts")),
        "expected async overlap site in {sites:?}"
    );

    // Interactive widget JSON payload.
    let interactive = &c["interactive"];
    assert_eq!(interactive["kind"], "scopes");
    let scenarios = interactive["scenarios"].as_array().unwrap();
    assert_eq!(scenarios.len(), 3);
    assert_eq!(scenarios[0]["id"], "out_of_order");
    assert_eq!(scenarios[0]["breaks"], true);
    assert_eq!(scenarios[0]["final_owner"], "A");
    assert_eq!(scenarios[1]["id"], "quiescence_hidden");
    assert_eq!(scenarios[1]["quiescence_hidden"], true);
    assert_eq!(scenarios[1]["final_owner"], "P");
    assert_eq!(scenarios[2]["id"], "lifo_control");
    assert_eq!(scenarios[2]["breaks"], false);

    // Advisory splice alternative proves 0/576.
    let alts = c["alternatives"].as_array().unwrap();
    let splice_alt = alts.iter().find(|a| a["id"] == "splice-predecessor").expect("splice-predecessor alternative");
    assert_eq!(splice_alt["breaks"], false);
    assert!(splice_alt["summary"].as_str().unwrap().contains("0/576"));
}

#[test]
fn vue_fixed_predecessor_splice_proves_zero_of_576_exhaustive_within_scope() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"vue-fixed","private":true,"type":"module"}"#);
    write(td.path(), "packages/reactivity/src/effectScope.ts", VUE_FIXED_EFFECT_SCOPE);

    let out = slopzero(td.path(), &["--study", "scopes", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1);
    let c = &cases[0];
    assert_eq!(c["status"], "exhaustive_within_scope");
    assert_eq!(metric(c, "Wrong disposal schedules"), "0/576");
    assert_eq!(metric(c, "Wrong intermediate owners"), "0/2304");
    assert_eq!(metric(c, "Wrong final owners"), "0/576");
    assert_eq!(metric(c, "Quiescence-hidden schedules"), "0");
    assert_eq!(metric(c, "LIFO controls wrong"), "0/24");
}

#[test]
fn renamed_identifiers_and_stack_top_guard_work_without_hardcoding() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"generic-scopes","private":true,"type":"module"}"#);
    write(td.path(), "src/taskBucket.ts", RENAMED_BROKEN_CONTEXT);
    write(td.path(), "src/laneGuard.ts", STACK_TOP_ONLY_GUARDED);

    let out = slopzero(td.path(), &["--study", "scopes", "--format", "json"]);
    assert_eq!(code(&out), 0, "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    let cases = report["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 2, "cases: {cases:?}");

    let bucket = cases.iter().find(|c| c["title"].as_str().unwrap().contains("TaskBucket")).unwrap();
    assert_eq!(bucket["status"], "witness");
    assert_eq!(metric(bucket, "Wrong disposal schedules"), "552/576");
    assert_eq!(metric(bucket, "Quiescence-hidden schedules"), "120");

    let lane = cases.iter().find(|c| c["title"].as_str().unwrap().contains("LaneScope")).unwrap();
    assert_eq!(lane["status"], "witness");
    assert_eq!(metric(lane, "LIFO controls wrong"), "0/24");
    assert_ne!(metric(lane, "Wrong disposal schedules"), "0/576");
}

#[test]
fn array_stack_splice_is_clean_and_array_pop_is_witness() {
    let td_clean = TempDir::new().unwrap();
    write(td_clean.path(), "package.json", r#"{"name":"arr-clean","private":true,"type":"module"}"#);
    write(td_clean.path(), "src/frame.ts", ARRAY_STACK_SPLICE_CLEAN);

    let out_clean = slopzero(td_clean.path(), &["--study", "scopes", "--format", "json"]);
    assert_eq!(code(&out_clean), 0);
    let rep_clean: Value = serde_json::from_slice(&out_clean.stdout).unwrap();
    let c_clean = &rep_clean["cases"][0];
    assert_eq!(c_clean["status"], "exhaustive_within_scope");
    assert_eq!(metric(c_clean, "Wrong disposal schedules"), "0/576");

    let td_pop = TempDir::new().unwrap();
    write(td_pop.path(), "package.json", r#"{"name":"arr-pop","private":true,"type":"module"}"#);
    write(td_pop.path(), "src/frame.ts", ARRAY_STACK_POP_BROKEN);

    let out_pop = slopzero(td_pop.path(), &["--study", "scopes", "--format", "json"]);
    assert_eq!(code(&out_pop), 0);
    let rep_pop: Value = serde_json::from_slice(&out_pop.stdout).unwrap();
    let c_pop = &rep_pop["cases"][0];
    assert_eq!(c_pop["status"], "witness");
    assert_eq!(metric(c_pop, "Wrong disposal schedules"), "552/576");
    assert_eq!(metric(c_pop, "Wrong final owners"), "0/576");
    assert_eq!(metric(c_pop, "Quiescence-hidden schedules"), "552");
}

#[test]
fn two_independent_contexts_and_negative_and_opaque_controls() {
    // Two independent contexts in one file.
    let td_two = TempDir::new().unwrap();
    write(td_two.path(), "package.json", r#"{"name":"two-ctx","private":true,"type":"module"}"#);
    write(td_two.path(), "src/contexts.ts", TWO_INDEPENDENT_CONTEXTS);
    let out_two = slopzero(td_two.path(), &["--study", "scopes", "--format", "json"]);
    assert_eq!(code(&out_two), 0);
    let rep_two: Value = serde_json::from_slice(&out_two.stdout).unwrap();
    let cases = rep_two["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 2);
    let alpha = cases.iter().find(|c| c["title"].as_str().unwrap().contains("AlphaScope")).unwrap();
    let beta = cases.iter().find(|c| c["title"].as_str().unwrap().contains("BetaScope")).unwrap();
    assert_eq!(alpha["status"], "witness");
    assert_eq!(beta["status"], "exhaustive_within_scope");

    // Non-scope module variable & purely lexical try/finally produce 0 cases.
    let td_neg = TempDir::new().unwrap();
    write(td_neg.path(), "package.json", r#"{"name":"neg-ctrl","private":true,"type":"module"}"#);
    write(td_neg.path(), "src/user.ts", NON_SCOPE_VARIABLE);
    write(td_neg.path(), "src/lexical.ts", LEXICAL_TRY_FINALLY_ONLY);
    let out_neg = slopzero(td_neg.path(), &["--study", "scopes", "--format", "json"]);
    assert_eq!(code(&out_neg), 0);
    let rep_neg: Value = serde_json::from_slice(&out_neg.stdout).unwrap();
    assert_eq!(rep_neg["cases"].as_array().unwrap().len(), 0);

    // Opaque restoration produces explicit Unknown.
    let td_opaque = TempDir::new().unwrap();
    write(td_opaque.path(), "package.json", r#"{"name":"opaque-ctrl","private":true,"type":"module"}"#);
    write(td_opaque.path(), "src/opaque.ts", OPAQUE_RESTORE_SCOPE);
    let out_opaque = slopzero(td_opaque.path(), &["--study", "scopes", "--format", "json"]);
    assert_eq!(code(&out_opaque), 0);
    let rep_opaque: Value = serde_json::from_slice(&out_opaque.stdout).unwrap();
    let c_opaque = &rep_opaque["cases"][0];
    assert_eq!(c_opaque["status"], "unknown");
    assert!(c_opaque["unknown_reason"].as_str().is_some());
}

#[test]
fn diff_contrast_tracks_resolution_and_regression_and_formats_round_trip() {
    let td = repo(&[("src/effectScope.ts", VUE_BROKEN_EFFECT_SCOPE)]);
    write(td.path(), "src/effectScope.ts", VUE_FIXED_EFFECT_SCOPE);
    commit(td.path(), "splice predecessor chain");

    // Broken base -> fixed head: resolved!
    let resolved = slopzero(td.path(), &["--diff", "HEAD~1..HEAD", "--study", "scopes", "--format", "json"]);
    assert_eq!(code(&resolved), 0, "stderr: {}", String::from_utf8_lossy(&resolved.stderr));
    let j_res: Value = serde_json::from_slice(&resolved.stdout).unwrap();
    let c_res = &j_res["cases"][0];
    assert_eq!(c_res["status"], "exhaustive_within_scope");
    let contrast_res = metric(c_res, "Diff contrast");
    assert!(contrast_res.starts_with("resolved:") && contrast_res.contains("552/576 to 0/576"), "{contrast_res}");

    // Reverse diff (fixed base -> broken head): regression!
    let regressed = slopzero(td.path(), &["--diff", "HEAD..HEAD~1", "--study", "scopes", "--format", "json"]);
    assert_eq!(code(&regressed), 0, "stderr: {}", String::from_utf8_lossy(&regressed.stderr));
    let j_reg: Value = serde_json::from_slice(&regressed.stdout).unwrap();
    let c_reg = &j_reg["cases"][0];
    assert_eq!(c_reg["status"], "witness");
    assert!(c_reg["headline"].as_str().unwrap().starts_with("Regression:"));
    let contrast_reg = metric(c_reg, "Diff contrast");
    assert!(contrast_reg.starts_with("regression:") && contrast_reg.contains("0/576 to 552/576"), "{contrast_reg}");

    // Deterministic JSON / HTML / compact HTML round-trip + `--study all`.
    let j1_out = slopzero(td.path(), &["--study", "scopes", "--format", "json"]);
    let j2_out = slopzero(td.path(), &["--study", "scopes", "--format", "json"]);
    let j1: Value = serde_json::from_slice(&j1_out.stdout).unwrap();
    let j2: Value = serde_json::from_slice(&j2_out.stdout).unwrap();
    assert_eq!(strip_timings(j1.clone()), strip_timings(j2));

    let html_out = slopzero(td.path(), &["--study", "scopes", "--format", "html"]);
    assert_eq!(code(&html_out), 0);
    let html = String::from_utf8(html_out.stdout).unwrap();
    assert!(html.contains("buildScopesLab"));
    let embedded = extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#);
    assert_eq!(strip_timings(serde_json::from_str(embedded).unwrap()), strip_timings(j1.clone()));

    let compact_out = slopzero(td.path(), &["--study", "scopes", "--format", "html", "--compact"]);
    assert_eq!(code(&compact_out), 0);
    let compact = String::from_utf8(compact_out.stdout).unwrap();
    let gz = extract_script(&compact, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    assert_eq!(strip_timings(decode_gzip_base64_json(gz)), strip_timings(j1));

    let all_out = slopzero(td.path(), &["--study", "all", "--format", "json"]);
    assert_eq!(code(&all_out), 0);
    let all_json: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    assert!(all_json["cases"].as_array().unwrap().iter().any(|c| c["study"] == "scopes"), "expected scopes case inside --study all");
}
