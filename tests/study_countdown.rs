//! End-to-end integration tests for `--study countdown`
//! (Clamped Timer Countdown & Progress Prover).

mod support;

use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::read::GzDecoder;
use serde_json::Value;
use std::path::Path;
use std::process::Command;
use support::{code, commit, repo, slopzero, write};
use tempfile::TempDir;

const NUXT_COOKIE_PARENT_TS: &str = r#"
const MAX_TIMEOUT = 2_147_483_647;

interface CookieOptions {
  maxAge?: number;
  expires?: Date;
}

declare function customRef<T>(factory: (track: () => void, trigger: () => void) => { get(): T; set(v: T): void }): { value: T };

export function useCookie(name: string, opts?: CookieOptions) {
  let delay: number | undefined;
  if (opts?.maxAge) {
    delay = opts.maxAge * 1000;
  } else if (opts?.expires) {
    delay = opts.expires.getTime() - Date.now();
  }

  let value: string | undefined = name;
  let timeout: ReturnType<typeof setTimeout> | undefined;
  let elapsed = 0;

  const ref = customRef<string | undefined>((track, trigger) => {
    function schedule() {
      elapsed = 0;
      clearTimeout(timeout);
      const remaining = delay! - elapsed;
      const wait = remaining < MAX_TIMEOUT ? remaining : MAX_TIMEOUT;
      timeout = setTimeout(() => {
        elapsed += wait;
        if (elapsed < delay!) {
          return schedule();
        }
        value = undefined;
        trigger();
      }, wait);
    }

    return {
      get() {
        track();
        return value;
      },
      set(next) {
        value = next;
        if (delay !== undefined && delay > 0) {
          schedule();
        }
        trigger();
      },
    };
  });

  return ref;
}
"#;

const NUXT_COOKIE_FIXED_TS: &str = r#"
const MAX_TIMEOUT = 2_147_483_647;

interface CookieOptions {
  maxAge?: number;
  expires?: Date;
}

declare function customRef<T>(factory: (track: () => void, trigger: () => void) => { get(): T; set(v: T): void }): { value: T };

export function useCookie(name: string, opts?: CookieOptions) {
  let delay: number | undefined;
  if (opts?.maxAge) {
    delay = opts.maxAge * 1000;
  } else if (opts?.expires) {
    delay = opts.expires.getTime() - Date.now();
  }

  let value: string | undefined = name;
  let timeout: ReturnType<typeof setTimeout> | undefined;
  let elapsed = 0;

  const ref = customRef<string | undefined>((track, trigger) => {
    function schedule() {
      const remaining = delay! - elapsed;
      const wait = remaining < MAX_TIMEOUT ? remaining : MAX_TIMEOUT;
      timeout = setTimeout(() => {
        elapsed += wait;
        if (elapsed < delay!) {
          return schedule();
        }
        value = undefined;
        trigger();
      }, wait);
    }

    function start() {
      elapsed = 0;
      clearTimeout(timeout);
      schedule();
    }

    return {
      get() {
        track();
        return value;
      },
      set(next) {
        value = next;
        if (delay !== undefined && delay > 0) {
          start();
        }
        trigger();
      },
    };
  });

  return ref;
}
"#;

fn run_countdown_json(dir: &Path, extra_args: &[&str]) -> Value {
    let mut args = vec!["--study", "countdown", "--format", "json"];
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
fn nuxt_cookie_expiry_parent_fixed_tie_and_repointed_variants() {
    // 1. Parent: inline elapsed = 0 reset inside schedule() -> 19/24 cycling, 5/5 <= H clean, witness D = 2,147,483,648 ms
    let td_parent = TempDir::new().unwrap();
    write(td_parent.path(), "package.json", r#"{"name":"cookie-parent","private":true,"type":"module"}"#);
    write(td_parent.path(), "src/cookie.ts", NUXT_COOKIE_PARENT_TS);

    let p_report = run_countdown_json(td_parent.path(), &[]);
    assert_eq!(p_report["study"], "countdown");
    let p_cases = p_report["cases"].as_array().unwrap();
    assert_eq!(p_cases.len(), 1, "expected 1 case: {p_report}");
    let pc = &p_cases[0];
    assert_eq!(pc["study"], "countdown");
    assert_eq!(pc["status"], "witness");
    assert!(pc["interactive"].is_null(), "interactive must be None");
    assert_eq!(metric(pc, "Timer cap (H)"), "2147483647 ms");
    assert_eq!(metric(pc, "Cycling deadlines"), "19/24");
    assert_eq!(metric(pc, "Safe <= cap controls"), "5/5 clean");
    assert_eq!(metric(pc, "Shortest witness"), "D = 2147483648 ms (1 callback)");
    assert_eq!(metric(pc, "First integer seconds crossing"), "2147484 s");

    // 2. Fixed: start() resets elapsed = 0 and delegates to schedule(); continuation calls schedule() -> 0/24 ExhaustiveWithinScope
    let td_fixed = TempDir::new().unwrap();
    write(td_fixed.path(), "package.json", r#"{"name":"cookie-fixed","private":true,"type":"module"}"#);
    write(td_fixed.path(), "src/cookie.ts", NUXT_COOKIE_FIXED_TS);

    let f_report = run_countdown_json(td_fixed.path(), &[]);
    let f_cases = f_report["cases"].as_array().unwrap();
    assert_eq!(f_cases.len(), 1, "expected 1 case: {f_report}");
    let fc = &f_cases[0];
    assert_eq!(fc["status"], "exhaustive_within_scope");
    assert_eq!(metric(fc, "Timer cap (H)"), "2147483647 ms");
    assert_eq!(metric(fc, "Cycling deadlines"), "0/24");
    assert_eq!(metric(fc, "Safe <= cap controls"), "5/5 clean");
    assert_eq!(metric(fc, "Shortest witness"), "none (all terminate)");

    // 3. `<=` clamp tie variant on fixed -> still 0/24 ExhaustiveWithinScope
    let tie_ts = NUXT_COOKIE_FIXED_TS.replace("remaining < MAX_TIMEOUT", "remaining <= MAX_TIMEOUT");
    assert_ne!(tie_ts, NUXT_COOKIE_FIXED_TS);
    let td_tie = TempDir::new().unwrap();
    write(td_tie.path(), "package.json", r#"{"name":"cookie-tie","private":true,"type":"module"}"#);
    write(td_tie.path(), "src/cookie.ts", &tie_ts);

    let t_report = run_countdown_json(td_tie.path(), &[]);
    let tc = &t_report["cases"].as_array().unwrap()[0];
    assert_eq!(tc["status"], "exhaustive_within_scope");
    assert_eq!(metric(tc, "Cycling deadlines"), "0/24");

    // 4. Re-pointing continuation on fixed to reset wrapper `start()` -> restores all 19/24 cycling failures
    let repointed_ts = NUXT_COOKIE_FIXED_TS.replace("return schedule();", "return start();");
    assert_ne!(repointed_ts, NUXT_COOKIE_FIXED_TS);
    let td_repointed = TempDir::new().unwrap();
    write(td_repointed.path(), "package.json", r#"{"name":"cookie-repointed","private":true,"type":"module"}"#);
    write(td_repointed.path(), "src/cookie.ts", &repointed_ts);

    let r_report = run_countdown_json(td_repointed.path(), &[]);
    let rc = &r_report["cases"].as_array().unwrap()[0];
    assert_eq!(rc["status"], "witness");
    assert_eq!(metric(rc, "Cycling deadlines"), "19/24");
    assert_eq!(metric(rc, "Safe <= cap controls"), "5/5 clean");
    assert_eq!(metric(rc, "Shortest witness"), "D = 2147483648 ms (1 callback)");
}

#[test]
fn renamed_identifiers_and_constant_expressions_preserve_verdict() {
    // Variant A: hex literal `0x7fffffff`, `Math.min`, completely renamed identifiers, broken continuation reset
    let hex_broken = r#"
const LIM = 0x7fffffff;

export function makeScheduler(targetMs: number, onDone: () => void) {
  let acc = 0;
  let handle: ReturnType<typeof setTimeout> | undefined;

  const arm = () => {
    const rem = targetMs - acc;
    const step = Math.min(rem, LIM);
    handle = setTimeout(() => {
      acc += step;
      if (acc < targetMs) {
        return begin();
      }
      onDone();
    }, step);
  };

  const begin = () => {
    acc = 0;
    if (handle) clearTimeout(handle);
    arm();
  };

  return { trigger: () => begin() };
}
"#;

    let td_hex = TempDir::new().unwrap();
    write(td_hex.path(), "package.json", r#"{"name":"hex-renamed","private":true,"type":"module"}"#);
    write(td_hex.path(), "src/alpha.ts", hex_broken);

    let r_hex = run_countdown_json(td_hex.path(), &[]);
    let c_hex = &r_hex["cases"].as_array().unwrap()[0];
    assert_eq!(c_hex["status"], "witness");
    assert_eq!(metric(c_hex, "Timer cap (H)"), "2147483647 ms");
    assert_eq!(metric(c_hex, "Cycling deadlines"), "19/24");
    assert_eq!(metric(c_hex, "Shortest witness"), "D = 2147483648 ms (1 callback)");

    // Variant B: imported `2 ** 31 - 1` constant, `rem > H ? H : rem` clamp, clean continuation -> ExhaustiveWithinScope
    let td_pow = TempDir::new().unwrap();
    write(td_pow.path(), "package.json", r#"{"name":"pow-imported","private":true,"type":"module"}"#);
    write(td_pow.path(), "src/constants.ts", "export const CAP_EXPR = 2 ** 31 - 1;\n");
    write(
        td_pow.path(),
        "src/beta.ts",
        r#"
import { CAP_EXPR as BOUND } from './constants';

export function runDelayed(ms: number, finish: () => void) {
  let done = 0;
  let tid: ReturnType<typeof setTimeout> | undefined;

  function tick() {
    const left = ms - done;
    const chunk = left > BOUND ? BOUND : left;
    tid = setTimeout(() => {
      done = done + chunk;
      if (ms - done > 0) {
        tick();
      } else {
        finish();
      }
    }, chunk);
  }

  function resetAndRun() {
    done = 0;
    clearTimeout(tid);
    tick();
  }

  resetAndRun();
}
"#,
    );

    let r_pow = run_countdown_json(td_pow.path(), &[]);
    let c_pow = &r_pow["cases"].as_array().unwrap()[0];
    assert_eq!(c_pow["status"], "exhaustive_within_scope");
    assert_eq!(metric(c_pow, "Timer cap (H)"), "2147483647 ms");
    assert_eq!(metric(c_pow, "Cycling deadlines"), "0/24");
    assert_eq!(c_pow["source_digests"].as_array().unwrap().len(), 2, "expected both beta.ts and constants.ts digests");
}

#[test]
fn unmodeled_hazards_emit_unknown_and_ordinary_timers_stay_clean() {
    // 1. Hidden external write to elapsed accumulator -> Unknown
    let td_hidden = TempDir::new().unwrap();
    write(td_hidden.path(), "package.json", r#"{"name":"hidden-write","private":true,"type":"module"}"#);
    write(
        td_hidden.path(),
        "src/hidden.ts",
        r#"
const H = 2147483647;
export function createTimer(delay: number, done: () => void) {
  let elapsed = 0;
  let t: ReturnType<typeof setTimeout> | undefined;
  function step() {
    const rem = delay - elapsed;
    const chunk = Math.min(rem, H);
    t = setTimeout(() => {
      elapsed += chunk;
      if (elapsed < delay) return step();
      done();
    }, chunk);
  }
  function start() {
    elapsed = 0;
    clearTimeout(t);
    step();
  }
  function tamper() {
    elapsed = 500;
  }
  return { start, tamper };
}
"#,
    );
    let r_hidden = run_countdown_json(td_hidden.path(), &[]);
    let c_hidden = &r_hidden["cases"].as_array().unwrap()[0];
    assert_eq!(c_hidden["status"], "unknown");
    assert!(c_hidden["unknown_reason"].as_str().unwrap().contains("hidden external write"), "{c_hidden}");

    // 2. Wall-clock recurrence (`Date.now()` inside scheduling step) -> Unknown
    let td_wall = TempDir::new().unwrap();
    write(td_wall.path(), "package.json", r#"{"name":"wall-clock","private":true,"type":"module"}"#);
    write(
        td_wall.path(),
        "src/wall.ts",
        r#"
const H = 2147483647;
export function scheduleUntil(targetTs: number, done: () => void) {
  let handle: ReturnType<typeof setTimeout> | undefined;
  function arm() {
    const remaining = targetTs - Date.now();
    const wait = Math.min(remaining, H);
    handle = setTimeout(() => {
      if (targetTs - Date.now() > 0) return arm();
      done();
    }, wait);
  }
  arm();
}
"#,
    );
    let r_wall = run_countdown_json(td_wall.path(), &[]);
    let c_wall = &r_wall["cases"].as_array().unwrap()[0];
    assert_eq!(c_wall["status"], "unknown");
    assert!(c_wall["unknown_reason"].as_str().unwrap().contains("wall-clock"), "{c_wall}");

    // 3. Non-integer arithmetic cap (`1000.5`) -> Unknown
    let td_float = TempDir::new().unwrap();
    write(td_float.path(), "package.json", r#"{"name":"float-cap","private":true,"type":"module"}"#);
    write(
        td_float.path(),
        "src/float.ts",
        r#"
const CAP = 1000.5;
export function runFloat(delay: number, done: () => void) {
  let elapsed = 0;
  function step() {
    const wait = Math.min(delay - elapsed, CAP);
    setTimeout(() => {
      elapsed += wait;
      if (elapsed < delay) return step();
      done();
    }, wait);
  }
  step();
}
"#,
    );
    let r_float = run_countdown_json(td_float.path(), &[]);
    let c_float = &r_float["cases"].as_array().unwrap()[0];
    assert_eq!(c_float["status"], "unknown");
    assert!(c_float["unknown_reason"].as_str().unwrap().contains("non-integer"), "{c_float}");

    // 4. Ordinary setTimeout and exponential backoff retry -> 0 cases (no false positives)
    let td_plain = TempDir::new().unwrap();
    write(td_plain.path(), "package.json", r#"{"name":"plain-timers","private":true,"type":"module"}"#);
    write(
        td_plain.path(),
        "src/retry.ts",
        r#"
const MAX_BACKOFF = 30_000;
export function retryWithBackoff(fn: () => void, attempt: number) {
  const wait = Math.min(100 * 2 ** attempt, MAX_BACKOFF);
  setTimeout(() => {
    if (attempt < 5) retryWithBackoff(fn, attempt + 1);
    else fn();
  }, wait);
}
export function delayMs(ms: number) {
  return new Promise((resolve) => setTimeout(resolve, ms));
}
"#,
    );
    let r_plain = run_countdown_json(td_plain.path(), &[]);
    assert_eq!(r_plain["cases"].as_array().unwrap().len(), 0, "unexpected cases: {r_plain}");

    // 5. Overlapping uncancelled timer owners -> Unknown
    let td_overlap = TempDir::new().unwrap();
    write(td_overlap.path(), "package.json", r#"{"name":"overlap-timers","private":true,"type":"module"}"#);
    write(
        td_overlap.path(),
        "src/overlap.ts",
        r#"
const H = 2147483647;
export function dualTimers(delay: number, done: () => void) {
  let elapsed = 0;
  let t: ReturnType<typeof setTimeout> | undefined;
  function step() {
    const wait = Math.min(delay - elapsed, H);
    t = setTimeout(() => {
      elapsed += wait;
      if (elapsed < delay) return step();
      done();
    }, wait);
    setTimeout(() => {
      elapsed += 1;
    }, 10);
  }
  step();
}
"#,
    );
    let r_overlap = run_countdown_json(td_overlap.path(), &[]);
    let c_overlap = &r_overlap["cases"].as_array().unwrap()[0];
    assert_eq!(c_overlap["status"], "unknown");
    assert!(c_overlap["unknown_reason"].as_str().unwrap().contains("overlapping"), "{c_overlap}");
}

#[test]
fn class_and_parameter_remaining_styles_and_reverse_diff_regression() {
    // 1. Class-based countdown: fixed vs cycling
    let td_cls = TempDir::new().unwrap();
    write(td_cls.path(), "package.json", r#"{"name":"class-timer","private":true,"type":"module"}"#);
    write(
        td_cls.path(),
        "src/class_timer.ts",
        r#"
const CAP = Math.pow(2, 31) - 1;
export class DeadlineTimer {
  delay: number;
  elapsed = 0;
  timer: ReturnType<typeof setTimeout> | undefined;

  constructor(delay: number) {
    this.delay = delay;
  }

  start() {
    this.elapsed = 0;
    clearTimeout(this.timer);
    this.schedule();
  }

  schedule() {
    const rem = this.delay - this.elapsed;
    let wait = rem;
    if (wait > CAP) {
      wait = CAP;
    }
    this.timer = setTimeout(() => {
      this.elapsed += wait;
      if (this.elapsed < this.delay) {
        return this.schedule();
      }
      this.onExpire();
    }, wait);
  }

  onExpire() {}
}
"#,
    );
    let r_cls = run_countdown_json(td_cls.path(), &[]);
    let c_cls = &r_cls["cases"].as_array().unwrap()[0];
    assert_eq!(c_cls["status"], "exhaustive_within_scope");
    assert_eq!(metric(c_cls, "Cycling deadlines"), "0/24");

    // 2. Parameter-remaining style: clean `step(rem - chunk)` vs buggy `step(total)`
    let td_param = TempDir::new().unwrap();
    write(td_param.path(), "package.json", r#"{"name":"param-timer","private":true,"type":"module"}"#);
    write(
        td_param.path(),
        "src/param_clean.ts",
        r#"
const CAP = 0x7fffffff;
export function afterDelay(total: number, cb: () => void) {
  function step(rem: number) {
    const chunk = Math.min(rem, CAP);
    setTimeout(() => {
      if (rem > CAP) {
        return step(rem - chunk);
      }
      cb();
    }, chunk);
  }
  step(total);
}
"#,
    );
    write(
        td_param.path(),
        "src/param_buggy.ts",
        r#"
const CAP = 0x7fffffff;
export function afterDelayBuggy(total: number, cb: () => void) {
  function step(rem: number) {
    const chunk = Math.min(rem, CAP);
    setTimeout(() => {
      if (rem > CAP) {
        return step(total);
      }
      cb();
    }, chunk);
  }
  step(total);
}
"#,
    );
    let r_param = run_countdown_json(td_param.path(), &[]);
    let param_cases = r_param["cases"].as_array().unwrap();
    assert_eq!(param_cases.len(), 2, "expected 2 cases: {r_param}");
    let buggy = param_cases.iter().find(|c| c["id"].as_str().unwrap().contains("param_buggy.ts")).unwrap();
    let clean = param_cases.iter().find(|c| c["id"].as_str().unwrap().contains("param_clean.ts")).unwrap();
    assert_eq!(buggy["status"], "witness");
    assert_eq!(metric(buggy, "Cycling deadlines"), "19/24");
    assert_eq!(clean["status"], "exhaustive_within_scope");
    assert_eq!(metric(clean, "Cycling deadlines"), "0/24");

    // 3. Reverse --diff direction: fixed -> repointed regression
    let td_rev =
        repo(&[("package.json", r#"{"name":"nuxt-rev-diff","private":true,"type":"module"}"#), ("src/cookie.ts", NUXT_COOKIE_FIXED_TS)]);
    write(td_rev.path(), "src/cookie.ts", &NUXT_COOKIE_FIXED_TS.replace("return schedule();", "return start();"));
    commit(td_rev.path(), "regression: repoint continuation to resetting wrapper");

    let rev_report = run_countdown_json(td_rev.path(), &["--diff", "HEAD~1..HEAD"]);
    let rc = &rev_report["cases"].as_array().unwrap()[0];
    assert_eq!(rc["status"], "witness");
    let diff_metric = metric(rc, "Diff contrast");
    assert!(diff_metric.contains("regression") && diff_metric.contains("0/24") && diff_metric.contains("19/24"), "got: {diff_metric}");
    let obs_joined = rc["observations"].as_array().unwrap().iter().filter_map(Value::as_str).collect::<Vec<_>>().join("\n");
    assert!(obs_joined.contains("Replayed head witness D = 2147483648 ms on base"), "missing reverse replay: {obs_joined}");
}

#[test]
fn diff_contrast_formats_all_study_and_thread_determinism() {
    // 1. --diff base..head (parent -> fixed)
    let td = repo(&[("package.json", r#"{"name":"nuxt-diff","private":true,"type":"module"}"#), ("src/cookie.ts", NUXT_COOKIE_PARENT_TS)]);
    write(td.path(), "src/cookie.ts", NUXT_COOKIE_FIXED_TS);
    commit(td.path(), "fix: avoid resetting elapsed on timer continuation");

    let diff_report = run_countdown_json(td.path(), &["--diff", "HEAD~1..HEAD"]);
    assert!(diff_report["base"].is_string());
    assert!(diff_report["head"].is_string());
    let dc = &diff_report["cases"].as_array().unwrap()[0];
    assert_eq!(dc["status"], "exhaustive_within_scope");
    let diff_metric = metric(dc, "Diff contrast");
    assert!(diff_metric.contains("resolved") && diff_metric.contains("19/24") && diff_metric.contains("0/24"), "got: {diff_metric}");
    let obs_joined = dc["observations"].as_array().unwrap().iter().filter_map(Value::as_str).collect::<Vec<_>>().join("\n");
    assert!(obs_joined.contains("Replayed base witness D = 2147483648 ms"), "missing witness replay: {obs_joined}");

    // 2. Text / JSON / HTML / compact HTML round-trip + --study all inclusion
    let text_out = slopzero(td.path(), &["--study", "countdown", "--format", "text"]);
    assert_eq!(code(&text_out), 0);
    let text = String::from_utf8(text_out.stdout).unwrap();
    assert!(text.contains("[countdown]") && text.contains("0/24"), "{text}");

    let json_head = run_countdown_json(td.path(), &[]);
    let html_out = slopzero(td.path(), &["--study", "countdown", "--format", "html"]);
    assert_eq!(code(&html_out), 0);
    let html = String::from_utf8(html_out.stdout).unwrap();
    let embedded: Value = serde_json::from_str(extract_script(&html, r#"<script type="application/json" id="slopzero-data">"#)).unwrap();
    assert_eq!(strip_timings(embedded), strip_timings(json_head.clone()));

    let compact_out = slopzero(td.path(), &["--study", "countdown", "--format", "html", "--compact"]);
    assert_eq!(code(&compact_out), 0);
    let compact_html = String::from_utf8(compact_out.stdout).unwrap();
    let gz = extract_script(&compact_html, r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#);
    assert_eq!(strip_timings(decode_gzip_base64_json(gz)), strip_timings(json_head));

    let all_out = slopzero(td.path(), &["--study", "all", "--format", "json"]);
    assert_eq!(code(&all_out), 0);
    let all_json: Value = serde_json::from_slice(&all_out.stdout).unwrap();
    assert!(all_json["cases"].as_array().unwrap().iter().any(|c| c["study"] == "countdown"), "expected countdown in --study all");

    // 3. 1-vs-4 thread determinism
    let run_threads = |n: &str| -> Value {
        let bin = env!("CARGO_BIN_EXE_slopzero");
        let out = Command::new(bin)
            .current_dir(td.path())
            .env("RAYON_NUM_THREADS", n)
            .args(["--study", "countdown", "--format", "json"])
            .output()
            .unwrap();
        assert_eq!(code(&out), 0);
        strip_timings(serde_json::from_slice(&out.stdout).unwrap())
    };
    assert_eq!(run_threads("1"), run_threads("4"));
}
