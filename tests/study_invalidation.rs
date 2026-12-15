//! End-to-end integration tests for `--study invalidation`
//! (Reactive Array-Length Invalidation Prover).

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use std::path::Path;
use std::process::Command;
use support::{code, commit, repo, slopzero, write};
use tempfile::TempDir;

const VUE_SHARED_TS: &str = r#"
export const isArray = Array.isArray;

export const toNumber = (val: any): any => {
  const n = parseFloat(val);
  return isNaN(n) ? val : n;
};

export const hasOwn = (val: object, key: string | symbol): boolean =>
  Object.prototype.hasOwnProperty.call(val, key);

export const hasChanged = (value: any, oldValue: any): boolean =>
  !Object.is(value, oldValue);

export const isSymbol = (val: unknown): val is symbol => typeof val === 'symbol';
"#;

const VUE_BASE_HANDLERS_TS: &str = r#"
import { track, trigger } from './effect';
import { hasChanged, hasOwn, isArray } from './shared';

declare function toRaw<T>(observed: T): T;

const enum TrackOpTypes {
  GET = 'get',
}

const enum TriggerOpTypes {
  SET = 'set',
  ADD = 'add',
}

function createGetter(isReadonly = false) {
  return function get(target: object, key: string | symbol, receiver: object) {
    const res = Reflect.get(target, key, receiver);
    if (!isReadonly) {
      track(target, TrackOpTypes.GET, key);
    }
    return res;
  };
}

function createSetter(shallow = false) {
  return function set(
    target: Record<string | symbol, unknown>,
    key: string | symbol,
    value: unknown,
    receiver: object,
  ): boolean {
    let oldValue = target[key];
    if (!shallow) {
      value = toRaw(value);
      oldValue = toRaw(oldValue);
    }
    const hadKey = isArray(target) ? Number(key) < target.length : hasOwn(target, key);
    const result = Reflect.set(target, key, value, receiver);
    if (!hadKey) {
      trigger(target, TriggerOpTypes.ADD, key, value);
    } else if (hasChanged(value, oldValue)) {
      trigger(target, TriggerOpTypes.SET, key, value, oldValue);
    }
    return result;
  };
}

export const mutableHandlers: ProxyHandler<object> = {
  get: createGetter(),
  set: createSetter(),
};
"#;

const VUE_EFFECT_PARENT_TS: &str = r#"
import { isArray } from './shared';

type Dep = Set<() => void>;
type KeyToDepMap = Map<any, Dep>;
const targetMap = new WeakMap<any, KeyToDepMap>();

let activeEffect: (() => void) | undefined;

export function track(target: object, _type: string, key: unknown) {
  if (!activeEffect) return;
  let depsMap = targetMap.get(target);
  if (!depsMap) {
    targetMap.set(target, (depsMap = new Map()));
  }
  let dep = depsMap.get(key);
  if (!dep) {
    depsMap.set(key, (dep = new Set()));
  }
  dep.add(activeEffect);
}

export function trigger(
  target: object,
  _type: string,
  key?: unknown,
  newValue?: unknown,
  _oldValue?: unknown,
) {
  const depsMap = targetMap.get(target);
  if (!depsMap) {
    return;
  }
  const deps: (Dep | undefined)[] = [];
  if (key === 'length' && isArray(target)) {
    depsMap.forEach((dep, key) => {
      if (key === 'length' || key >= (newValue as number)) {
        deps.push(dep);
      }
    });
  } else if (key !== undefined) {
    deps.push(depsMap.get(key));
  }
  for (const dep of deps) {
    dep?.forEach(fn => fn());
  }
}
"#;

const VUE_EFFECT_FIXED_TONUMBER_TS: &str = r#"
import { isArray, toNumber } from './shared';

type Dep = Set<() => void>;
type KeyToDepMap = Map<any, Dep>;
const targetMap = new WeakMap<any, KeyToDepMap>();

let activeEffect: (() => void) | undefined;

export function track(target: object, _type: string, key: unknown) {
  if (!activeEffect) return;
  let depsMap = targetMap.get(target);
  if (!depsMap) {
    targetMap.set(target, (depsMap = new Map()));
  }
  let dep = depsMap.get(key);
  if (!dep) {
    depsMap.set(key, (dep = new Set()));
  }
  dep.add(activeEffect);
}

export function trigger(
  target: object,
  _type: string,
  key?: unknown,
  newValue?: unknown,
  _oldValue?: unknown,
) {
  const depsMap = targetMap.get(target);
  if (!depsMap) {
    return;
  }
  const deps: (Dep | undefined)[] = [];
  if (key === 'length' && isArray(target)) {
    const newLength = toNumber(newValue);
    depsMap.forEach((dep, key) => {
      if (key === 'length' || key >= newLength) {
        deps.push(dep);
      }
    });
  } else if (key !== undefined) {
    deps.push(depsMap.get(key));
  }
  for (const dep of deps) {
    dep?.forEach(fn => fn());
  }
}
"#;

fn run_invalidation_json(dir: &Path, extra_args: &[&str]) -> Value {
    let mut args = vec!["--study", "invalidation", "--format", "json"];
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
fn vue_shape_parent_fixed_number_and_strict_gt_mutation() {
    // 1. Parent (`newValue as number`): exact 9,880 missed + 9,880 excess, 89,440/89,440 numeric clean.
    let td_parent = TempDir::new().unwrap();
    write(td_parent.path(), "package.json", r#"{"name":"vue-parent","private":true,"type":"module"}"#);
    write(td_parent.path(), "src/shared.ts", VUE_SHARED_TS);
    write(td_parent.path(), "src/effect.ts", VUE_EFFECT_PARENT_TS);
    write(td_parent.path(), "src/baseHandlers.ts", VUE_BASE_HANDLERS_TS);

    let p_report = run_invalidation_json(td_parent.path(), &[]);
    assert_eq!(p_report["study"], "invalidation");
    let p_cases = p_report["cases"].as_array().unwrap();
    assert_eq!(p_cases.len(), 1, "expected 1 case: {p_report}");
    let pc = &p_cases[0];
    assert_eq!(pc["study"], "invalidation");
    assert_eq!(pc["status"], "witness");
    assert_eq!(metric(pc, "Missed deletions (string)"), "9880");
    assert_eq!(metric(pc, "Excess invalidations (string)"), "9880");
    assert_eq!(metric(pc, "Correct decisions (string)"), "69680/89440");
    assert_eq!(metric(pc, "Numeric controls clean"), "89440/89440");
    assert_eq!(metric(pc, "Missed deletions (numeric)"), "0");
    assert_eq!(metric(pc, "Excess invalidations (numeric)"), "0");
    assert_eq!(metric(pc, "Deleted / surviving reads"), "45760 / 43680");
    assert_eq!(metric(pc, "Total decisions"), "178880/200000");

    let obs = pc["observations"].as_array().unwrap().iter().filter_map(Value::as_str).collect::<Vec<_>>().join("\n");
    assert!(
        obs.contains("length 11") && obs.contains("index 10") && obs.contains("length = \"2\""),
        "missing minimal missed witness (11, \"2\", 10): {obs}"
    );
    assert!(
        obs.contains("length 11") && obs.contains("index 2") && obs.contains("length = \"10\""),
        "missing minimal excess witness (11, \"10\", 2): {obs}"
    );
    assert!(pc["interactive"].is_null(), "interactive must be None");

    // 2. Fixed with `toNumber(newValue)` across files: 0 missed, 0 excess -> ExhaustiveWithinScope.
    let td_fixed = TempDir::new().unwrap();
    write(td_fixed.path(), "package.json", r#"{"name":"vue-fixed","private":true,"type":"module"}"#);
    write(td_fixed.path(), "src/shared.ts", VUE_SHARED_TS);
    write(td_fixed.path(), "src/effect.ts", VUE_EFFECT_FIXED_TONUMBER_TS);
    write(td_fixed.path(), "src/baseHandlers.ts", VUE_BASE_HANDLERS_TS);

    let f_report = run_invalidation_json(td_fixed.path(), &[]);
    let f_cases = f_report["cases"].as_array().unwrap();
    assert_eq!(f_cases.len(), 1, "expected 1 case: {f_report}");
    let fc = &f_cases[0];
    assert_eq!(fc["status"], "exhaustive_within_scope");
    assert_eq!(metric(fc, "Missed deletions (string)"), "0");
    assert_eq!(metric(fc, "Excess invalidations (string)"), "0");
    assert_eq!(metric(fc, "Correct decisions (string)"), "89440/89440");
    assert_eq!(metric(fc, "Numeric controls clean"), "89440/89440");

    // 3. Fixed with `Number(newValue)` inline + `!isSymbol(key)` guard: 0 missed, 0 excess.
    let td_num = TempDir::new().unwrap();
    write(td_num.path(), "package.json", r#"{"name":"vue-number","private":true,"type":"module"}"#);
    write(td_num.path(), "src/shared.ts", VUE_SHARED_TS);
    write(
        td_num.path(),
        "src/effect.ts",
        &VUE_EFFECT_FIXED_TONUMBER_TS
            .replace("import { isArray, toNumber } from './shared';", "import { isArray, isSymbol } from './shared';")
            .replace("const newLength = toNumber(newValue);", "const newLength = Number(newValue);")
            .replace("key >= newLength", "(!isSymbol(key) && key >= newLength)"),
    );
    write(td_num.path(), "src/baseHandlers.ts", VUE_BASE_HANDLERS_TS);

    let n_report = run_invalidation_json(td_num.path(), &[]);
    let nc = &n_report["cases"].as_array().unwrap()[0];
    assert_eq!(nc["status"], "exhaustive_within_scope");
    assert_eq!(metric(nc, "Missed deletions (string)"), "0");
    assert_eq!(metric(nc, "Excess invalidations (string)"), "0");
    assert_eq!(metric(nc, "Numeric controls clean"), "89440/89440");

    // 4. Strict `>` mutation (`key > newLength`): 2,080 missed equal-index deletions per representation, witness (1, 0, 0).
    let td_gt = TempDir::new().unwrap();
    write(td_gt.path(), "package.json", r#"{"name":"vue-gt","private":true,"type":"module"}"#);
    write(td_gt.path(), "src/shared.ts", VUE_SHARED_TS);
    write(td_gt.path(), "src/effect.ts", &VUE_EFFECT_FIXED_TONUMBER_TS.replace("key >= newLength", "key > newLength"));
    write(td_gt.path(), "src/baseHandlers.ts", VUE_BASE_HANDLERS_TS);

    let gt_report = run_invalidation_json(td_gt.path(), &[]);
    let gtc = &gt_report["cases"].as_array().unwrap()[0];
    assert_eq!(gtc["status"], "witness");
    assert_eq!(metric(gtc, "Missed deletions (string)"), "2080");
    assert_eq!(metric(gtc, "Excess invalidations (string)"), "0");
    assert_eq!(metric(gtc, "Missed deletions (numeric)"), "2080");
    assert_eq!(metric(gtc, "Excess invalidations (numeric)"), "0");
    let gt_obs = gtc["observations"].as_array().unwrap().iter().filter_map(Value::as_str).collect::<Vec<_>>().join("\n");
    assert!(
        gt_obs.contains("length 1") && gt_obs.contains("index 0") && gt_obs.contains("length = \"0\""),
        "missing shortest strict-> witness (1, \"0\", 0): {gt_obs}"
    );
}

#[test]
fn renamed_files_functions_helpers_and_for_of_preserve_exact_verdicts() {
    let make_renamed = |coerced: bool| -> TempDir {
        let td = TempDir::new().unwrap();
        write(td.path(), "package.json", r#"{"name":"custom-reactive","private":true,"type":"module"}"#);
        write(
            td.path(),
            "packages/helpers/src/index.ts",
            r#"
export const checkArr = Array.isArray;
export const coerceDecimal = (raw: unknown): any => {
  const parsed = parseFloat(raw as string);
  return Number.isNaN(parsed) ? raw : parsed;
};
"#,
        );
        let pred = if coerced { "subKey >= coerceDecimal(nextVal)" } else { "subKey >= (nextVal as number)" };
        write(
            td.path(),
            "packages/core/src/registry.ts",
            &format!(
                r#"
import {{ checkArr, coerceDecimal }} from '@custom/helpers';

const registry = new WeakMap<object, Map<unknown, Set<() => void>>>();
let currentSubscriber: (() => void) | undefined;

export function registerDep(obj: object, prop: unknown) {{
  if (!currentSubscriber) return;
  let bucket = registry.get(obj);
  if (!bucket) {{
    bucket = new Map();
    registry.set(obj, bucket);
  }}
  let group = bucket.get(prop);
  if (!group) {{
    group = new Set();
    bucket.set(prop, group);
  }}
  group.add(currentSubscriber);
}}

export function notifyDeps(obj: object, prop: unknown, nextVal: unknown) {{
  const bucket = registry.get(obj);
  if (!bucket) return;
  const pending: Set<() => void>[] = [];
  if (prop === 'length' && checkArr(obj)) {{
    for (const [subKey, group] of bucket.entries()) {{
      if (subKey === 'length' || {pred}) {{
        pending.push(group);
      }}
    }}
  }}
  for (const g of pending) {{
    g.forEach(cb => cb());
  }}
}}
"#
            ),
        );
        write(
            td.path(),
            "packages/core/src/proxyTraps.ts",
            r#"
import { registerDep, notifyDeps } from './registry';

export function wrapReactive<T extends object>(source: T): T {
  return new Proxy(source, {
    get(obj, prop, recv) {
      const out = Reflect.get(obj, prop, recv);
      registerDep(obj, prop);
      return out;
    },
    set(obj, prop, nextVal, recv) {
      const ok = Reflect.set(obj, prop, nextVal, recv);
      notifyDeps(obj, prop, nextVal);
      return ok;
    },
  });
}
"#,
        );
        td
    };

    let td_raw = make_renamed(false);
    let r_raw = run_invalidation_json(td_raw.path(), &[]);
    let c_raw = &r_raw["cases"].as_array().unwrap()[0];
    assert_eq!(c_raw["status"], "witness");
    assert_eq!(metric(c_raw, "Missed deletions (string)"), "9880");
    assert_eq!(metric(c_raw, "Excess invalidations (string)"), "9880");
    assert_eq!(metric(c_raw, "Numeric controls clean"), "89440/89440");

    let td_fixed = make_renamed(true);
    let r_fixed = run_invalidation_json(td_fixed.path(), &[]);
    let c_fixed = &r_fixed["cases"].as_array().unwrap()[0];
    assert_eq!(c_fixed["status"], "exhaustive_within_scope");
    assert_eq!(metric(c_fixed, "Missed deletions (string)"), "0");
    assert_eq!(metric(c_fixed, "Excess invalidations (string)"), "0");
    assert_eq!(metric(c_fixed, "Numeric controls clean"), "89440/89440");
}

#[test]
fn soundness_blockers_emit_unknown_and_plain_proxy_has_zero_false_positives() {
    // 1. Opaque coercion helper body -> Unknown
    let td_opaque = TempDir::new().unwrap();
    write(td_opaque.path(), "package.json", r#"{"name":"opaque-helper","private":true,"type":"module"}"#);
    write(
        td_opaque.path(),
        "src/shared.ts",
        r#"
export const isArray = Array.isArray;
export const hasOwn = (o: object, k: PropertyKey) => Object.prototype.hasOwnProperty.call(o, k);
export const hasChanged = (a: unknown, b: unknown) => !Object.is(a, b);
declare function externalConvert(v: unknown): number;
export const toNumber = (val: unknown): number => {
  return externalConvert(val);
};
"#,
    );
    write(td_opaque.path(), "src/effect.ts", VUE_EFFECT_FIXED_TONUMBER_TS);
    write(td_opaque.path(), "src/baseHandlers.ts", VUE_BASE_HANDLERS_TS);

    let r_opaque = run_invalidation_json(td_opaque.path(), &[]);
    let c_opaque = &r_opaque["cases"].as_array().unwrap()[0];
    assert_eq!(c_opaque["status"], "unknown");
    assert!(c_opaque["unknown_reason"].as_str().unwrap().contains("toNumber"), "got: {c_opaque}");

    // 2. Custom `Symbol.toPrimitive` override -> Unknown
    let td_prim = TempDir::new().unwrap();
    write(td_prim.path(), "package.json", r#"{"name":"custom-primitive","private":true,"type":"module"}"#);
    write(
        td_prim.path(),
        "src/shared.ts",
        &format!("{VUE_SHARED_TS}\nexport const customBox = {{ [Symbol.toPrimitive]() {{ return 42; }} }};\n"),
    );
    write(td_prim.path(), "src/effect.ts", VUE_EFFECT_FIXED_TONUMBER_TS);
    write(td_prim.path(), "src/baseHandlers.ts", VUE_BASE_HANDLERS_TS);

    let r_prim = run_invalidation_json(td_prim.path(), &[]);
    let c_prim = &r_prim["cases"].as_array().unwrap()[0];
    assert_eq!(c_prim["status"], "unknown");
    assert!(c_prim["unknown_reason"].as_str().unwrap().contains("Symbol.toPrimitive"), "got: {c_prim}");

    // 3. Non-array custom trap semantics (manual splice in `set` instead of `Reflect.set`) -> Unknown
    let td_custom = TempDir::new().unwrap();
    write(td_custom.path(), "package.json", r#"{"name":"custom-trap","private":true,"type":"module"}"#);
    write(td_custom.path(), "src/shared.ts", VUE_SHARED_TS);
    write(td_custom.path(), "src/effect.ts", VUE_EFFECT_FIXED_TONUMBER_TS);
    write(
        td_custom.path(),
        "src/baseHandlers.ts",
        r#"
import { track, trigger } from './effect';

export const customHandlers: ProxyHandler<any> = {
  get(target, key, receiver) {
    const res = Reflect.get(target, key, receiver);
    track(target, 'get', key);
    return res;
  },
  set(target, key, value, receiver) {
    if (key === 'length') {
      target.splice(Number(value));
      trigger(target, 'set', key, value);
      return true;
    }
    const ok = Reflect.set(target, key, value, receiver);
    trigger(target, 'set', key, value);
    return ok;
  },
};
"#,
    );

    let r_custom = run_invalidation_json(td_custom.path(), &[]);
    let c_custom = &r_custom["cases"].as_array().unwrap()[0];
    assert_eq!(c_custom["status"], "unknown");
    assert!(c_custom["unknown_reason"].as_str().unwrap().contains("non-standard array-length"), "got: {c_custom}");

    // 4. Unresolved trigger target (with verified read-trap `track`) -> Unknown
    let td_unres = TempDir::new().unwrap();
    write(td_unres.path(), "package.json", r#"{"name":"unresolved-trigger","private":true,"type":"module"}"#);
    write(
        td_unres.path(),
        "src/track.ts",
        r#"
const targetMap = new WeakMap<object, Map<unknown, Set<() => void>>>();
export function track(target: object, key: unknown) {
  let depsMap = targetMap.get(target);
  if (!depsMap) targetMap.set(target, (depsMap = new Map()));
  if (!depsMap.get(key)) depsMap.set(key, new Set());
}
"#,
    );
    write(
        td_unres.path(),
        "src/handlers.ts",
        r#"
import { track } from './track';
import { dispatchMissing } from 'external-reactivity';

export const handlers: ProxyHandler<object> = {
  get(target, key, receiver) {
    track(target, key);
    return Reflect.get(target, key, receiver);
  },
  set(target, key, value, receiver) {
    const ok = Reflect.set(target, key, value, receiver);
    dispatchMissing(target, key, value);
    return ok;
  },
};
"#,
    );

    let r_unres = run_invalidation_json(td_unres.path(), &[]);
    let c_unres = &r_unres["cases"].as_array().unwrap()[0];
    assert_eq!(c_unres["status"], "unknown");
    assert!(c_unres["unknown_reason"].as_str().unwrap().contains("unresolved trigger target"), "got: {c_unres}");

    // 5. Plain logging Proxy without dependency tracking -> 0 cases (no false positives).
    let td_plain = TempDir::new().unwrap();
    write(td_plain.path(), "package.json", r#"{"name":"plain-proxy","private":true,"type":"module"}"#);
    write(
        td_plain.path(),
        "src/logger.ts",
        r#"
import { logAccess, logWrite } from 'external-logger';
export function wrapLog<T extends object>(x: T): T {
  return new Proxy(x, {
    get(target, key, receiver) {
      logAccess(target, key);
      return Reflect.get(target, key, receiver);
    },
    set(target, key, value, receiver) {
      logWrite(target, key, value);
      return Reflect.set(target, key, value, receiver);
    },
  });
}
"#,
    );
    let r_plain = run_invalidation_json(td_plain.path(), &[]);
    assert_eq!(r_plain["cases"].as_array().unwrap().len(), 0, "unexpected case on plain proxy: {r_plain}");
}

#[test]
fn diff_contrast_both_directions_formats_all_study_and_thread_determinism() {
    // 1. --diff base..head (parent -> fixed)
    let td = repo(&[
        ("package.json", r#"{"name":"vue-diff","private":true,"type":"module"}"#),
        ("src/shared.ts", VUE_SHARED_TS),
        ("src/effect.ts", VUE_EFFECT_PARENT_TS),
        ("src/baseHandlers.ts", VUE_BASE_HANDLERS_TS),
    ]);
    write(td.path(), "src/effect.ts", VUE_EFFECT_FIXED_TONUMBER_TS);
    commit(td.path(), "fix: coerce array length via toNumber in trigger");

    let diff_report = run_invalidation_json(td.path(), &["--diff", "HEAD~1..HEAD"]);
    assert!(diff_report["base"].is_string());
    assert!(diff_report["head"].is_string());
    let dc = &diff_report["cases"].as_array().unwrap()[0];
    assert_eq!(dc["status"], "exhaustive_within_scope");
    let diff_metric = metric(dc, "Diff contrast");
    assert!(
        diff_metric.contains("resolved") && diff_metric.contains("9880 -> 0"),
        "expected resolved 9880 -> 0 contrast, got: {diff_metric}"
    );
    let obs_joined = dc["observations"].as_array().unwrap().iter().filter_map(Value::as_str).collect::<Vec<_>>().join("\n");
    assert!(
        obs_joined.contains("Witness replay on length 11 -> \"2\" at index 10")
            && obs_joined.contains("Excess witness replay on length 11 -> \"10\" at index 2"),
        "missing witness replays: {obs_joined}"
    );

    // 2. Reverse --diff direction (fixed -> parent regression)
    let td_rev = repo(&[
        ("package.json", r#"{"name":"vue-rev","private":true,"type":"module"}"#),
        ("src/shared.ts", VUE_SHARED_TS),
        ("src/effect.ts", VUE_EFFECT_FIXED_TONUMBER_TS),
        ("src/baseHandlers.ts", VUE_BASE_HANDLERS_TS),
    ]);
    write(td_rev.path(), "src/effect.ts", VUE_EFFECT_PARENT_TS);
    commit(td_rev.path(), "regression: drop toNumber coercion");

    let rev_report = run_invalidation_json(td_rev.path(), &["--diff", "HEAD~1..HEAD"]);
    let rc = &rev_report["cases"].as_array().unwrap()[0];
    assert_eq!(rc["status"], "witness");
    let rev_metric = metric(rc, "Diff contrast");
    assert!(rev_metric.contains("regression") && rev_metric.contains("0 -> 9880"), "got: {rev_metric}");

    // 3. Text / JSON / HTML / compact HTML round-trip + --study all inclusion
    let text_out = slopzero(td.path(), &["--study", "invalidation", "--format", "text"]);
    assert_eq!(code(&text_out), 0);
    let text = String::from_utf8(text_out.stdout).unwrap();
    assert!(text.contains("[invalidation]") && text.contains("89440/89440"), "{text}");

    let json_head = run_invalidation_json(td.path(), &[]);
    let html_out = slopzero(td.path(), &["--study", "invalidation", "--format", "html"]);
    assert_eq!(code(&html_out), 0);
    let html = String::from_utf8(html_out.stdout).unwrap();
    let embedded: Value = serde_json::from_str(extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#)).unwrap();
    assert_eq!(strip_timings(embedded), strip_timings(json_head.clone()));

    let compact_out = slopzero(td.path(), &["--study", "invalidation", "--format", "html", "--compact"]);
    assert_eq!(code(&compact_out), 0);
    let compact_html = String::from_utf8(compact_out.stdout).unwrap();
    let gz = extract_script(&compact_html, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    assert_eq!(strip_timings(decode_gzip_base64_json(gz)), strip_timings(json_head));

    let all_out = slopzero(td.path(), &["--study", "all", "--format", "json"]);
    assert_eq!(code(&all_out), 0);
    let all_json: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    assert!(all_json["cases"].as_array().unwrap().iter().any(|c| c["study"] == "invalidation"), "expected invalidation in --study all");

    // 4. 1-vs-4 thread determinism
    let run_threads = |n: &str| -> Value {
        let bin = env!("CARGO_BIN_EXE_slopzero");
        let out = Command::new(bin)
            .current_dir(td.path())
            .env("RAYON_NUM_THREADS", n)
            .args(["--study", "invalidation", "--format", "json"])
            .output()
            .unwrap();
        assert_eq!(code(&out), 0);
        strip_timings(serde_json::from_slice(&out.stdout).unwrap())
    };
    assert_eq!(run_threads("1"), run_threads("4"));
}
