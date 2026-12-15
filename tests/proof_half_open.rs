//! End-to-end integration tests for `half-open-range-rounding`
//! (Default-ON Binary64 Half-Open Range Rounding Prover).

mod support;

use serde_json::Value;
use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, json, repo, run_proof_study, write};
use tempfile::TempDir;

const EFFECT_RANDOM_PARENT_TS: &str = r#"export interface Effect<A> {
  readonly run: () => A;
}

const Effect = {
  sync<A>(thunk: () => A): Effect<A> {
    return { run: thunk };
  },
};

export interface RandomService {
  nextIntUnsafe(): number;
  nextDoubleUnsafe(): number;
  /**
   * Generates a random floating-point number in the half-open range [min, max).
   */
  nextRange(min: number, max: number): Effect<number>;
}

const makeSeeded = (seed: number): RandomService => {
  let state = seed >>> 0;
  const nextIntUnsafe = (): number => {
    state = (Math.imul(state, 1664525) + 1013904223) >>> 0;
    return state;
  };
  const nextDoubleUnsafe = (): number => {
    const high = nextIntUnsafe() & 0x1fffff;
    const low = nextIntUnsafe() >>> 0;
    return (high * 2 ** 32 + low) / 2 ** 53;
  };
  return {
    nextIntUnsafe,
    nextDoubleUnsafe,
    nextRange: (min: number, max: number): Effect<number> => Effect.sync(() => nextDoubleUnsafe() * (max - min) + min),
  };
};

const defaultRandom = makeSeeded(42);

const useRandom = <A>(f: (random: RandomService) => A): Effect<A> => Effect.sync(() => f(defaultRandom));

/**
 * Generates a random floating-point number in the range [min, max).
 */
export const nextRange = (min: number, max: number): Effect<number> =>
  useRandom((random) => random.nextDoubleUnsafe() * (max - min) + min);
"#;

const EFFECT_CRYPTO_PARENT_TS: &str = r#"export interface Effect<A> {
  readonly run: () => A;
}

const Effect = {
  sync<A>(thunk: () => A): Effect<A> {
    return { run: thunk };
  },
};

declare function randomBytes(length: number): Uint8Array;

const readUint53 = (bytes: Uint8Array): number =>
  (bytes[0] & 0x1f) * 2 ** 48 +
  bytes[1] * 2 ** 40 +
  bytes[2] * 2 ** 32 +
  bytes[3] * 2 ** 24 +
  bytes[4] * 2 ** 16 +
  bytes[5] * 2 ** 8 +
  bytes[6];

const nextDouble = (): number => readUint53(randomBytes(7)) / 2 ** 53;

/**
 * Generates a cryptographically random number in the half-open interval [min, max).
 */
export const nextRange = (min: number, max: number): Effect<number> => Effect.sync(() => nextDouble() * (max - min) + min);
"#;

const EFFECT_INTERNAL_RANDOM_FIXED_TS: &str = r#"export const nextBetween = (min: number, max: number, draw: number): number => {
  const value = draw * (max - min) + min;
  if (value !== max || min >= max || !Number.isFinite(max)) {
    return value;
  }
  if (max === 0) {
    return -Number.MIN_VALUE;
  }
  const view = new DataView(new ArrayBuffer(8));
  view.setFloat64(0, max);
  const bits = view.getBigUint64(0);
  view.setBigUint64(0, max > 0 ? bits - BigInt(1) : bits + BigInt(1));
  return view.getFloat64(0);
};
"#;

const EFFECT_RANDOM_FIXED_TS: &str = r#"import * as internalRandom from './internal/random';

export interface Effect<A> {
  readonly run: () => A;
}

const Effect = {
  sync<A>(thunk: () => A): Effect<A> {
    return { run: thunk };
  },
};

export interface RandomService {
  nextIntUnsafe(): number;
  nextDoubleUnsafe(): number;
  /**
   * Generates a random floating-point number in the half-open range [min, max).
   */
  nextRange(min: number, max: number): Effect<number>;
}

const makeSeeded = (seed: number): RandomService => {
  let state = seed >>> 0;
  const nextIntUnsafe = (): number => {
    state = (Math.imul(state, 1664525) + 1013904223) >>> 0;
    return state;
  };
  const nextDoubleUnsafe = (): number => {
    const high = nextIntUnsafe() & 0x1fffff;
    const low = nextIntUnsafe() >>> 0;
    return (high * 2 ** 32 + low) / 2 ** 53;
  };
  return {
    nextIntUnsafe,
    nextDoubleUnsafe,
    nextRange: (min: number, max: number): Effect<number> =>
      Effect.sync(() => internalRandom.nextBetween(min, max, nextDoubleUnsafe())),
  };
};

const defaultRandom = makeSeeded(42);

const useRandom = <A>(f: (random: RandomService) => A): Effect<A> => Effect.sync(() => f(defaultRandom));

/**
 * Generates a random floating-point number in the range [min, max).
 */
export const nextRange = (min: number, max: number): Effect<number> =>
  useRandom((random) => internalRandom.nextBetween(min, max, random.nextDoubleUnsafe()));
"#;

const EFFECT_CRYPTO_FIXED_TS: &str = r#"import * as internalRandom from './internal/random';

export interface Effect<A> {
  readonly run: () => A;
}

const Effect = {
  sync<A>(thunk: () => A): Effect<A> {
    return { run: thunk };
  },
};

declare function randomBytes(length: number): Uint8Array;

const readUint53 = (bytes: Uint8Array): number =>
  (bytes[0] & 0x1f) * 2 ** 48 +
  bytes[1] * 2 ** 40 +
  bytes[2] * 2 ** 32 +
  bytes[3] * 2 ** 24 +
  bytes[4] * 2 ** 16 +
  bytes[5] * 2 ** 8 +
  bytes[6];

const nextDouble = (): number => readUint53(randomBytes(7)) / 2 ** 53;

/**
 * Generates a cryptographically random number in the half-open interval [min, max).
 */
export const nextRange = (min: number, max: number): Effect<number> =>
  Effect.sync(() => internalRandom.nextBetween(min, max, nextDouble()));
"#;

fn metric<'a>(case: &'a Value, key: &str) -> &'a str {
    case["summary_metrics"]
        .as_array()
        .unwrap()
        .iter()
        .find_map(|pair| (pair[0].as_str() == Some(key)).then(|| pair[1].as_str().unwrap()))
        .unwrap_or_else(|| panic!("missing metric `{key}` in {case}"))
}

#[test]
fn default_cli_reports_effect_two_file_fixture_and_is_clean_on_fixed() {
    // Parent: 2-file fixture (Random.ts + Crypto.ts) -> 2 P1 findings with [1, 2) and k = 9007199254740991
    let td_parent = TempDir::new().unwrap();
    write(td_parent.path(), "package.json", r#"{"name":"effect-range-parent","private":true,"type":"module"}"#);
    write(td_parent.path(), "src/Random.ts", EFFECT_RANDOM_PARENT_TS);
    write(td_parent.path(), "src/Crypto.ts", EFFECT_CRYPTO_PARENT_TS);

    let (exit, report) = json(td_parent.path(), &["--fail-on", "none"]);
    assert_eq!(exit, 0);
    let findings: Vec<&Value> = report["findings"].as_array().unwrap().iter().filter(|f| f["rule"] == "half-open-range-rounding").collect();
    assert!(!findings.is_empty(), "expected half-open-range-rounding findings: {report}");
    let paths: Vec<&str> = findings.iter().map(|f| f["path"].as_str().unwrap()).collect();
    assert!(paths.contains(&"src/Random.ts"), "missing Random.ts finding: {findings:?}");
    assert!(paths.contains(&"src/Crypto.ts"), "missing Crypto.ts finding: {findings:?}");
    for f in &findings {
        assert_eq!(f["priority"], "P1");
        let msg = f["message"].as_str().unwrap();
        assert!(msg.contains("[1, 2)"), "expected [1, 2) in message: {msg}");
        assert!(msg.contains("9007199254740991"), "expected k = 9007199254740991 in message: {msg}");
    }

    // Round-trip across text, JSON, SARIF, HTML, compact HTML, and 1-vs-4 threads determinism.
    assert_default_cli_proof_rule_roundtrip(td_parent.path(), "half-open-range-rounding", None);

    // Library-level exact counts on exported APIs (one per file, ignoring internal object method if duplicated).
    let study_parent = run_proof_study(td_parent.path(), "half-open", None);
    let cases = study_parent["cases"].as_array().unwrap();
    let exported_cases: Vec<&Value> = cases
        .iter()
        .filter(|c| {
            c["id"].as_str().is_some_and(|id| id == "half-open:src/Random.ts:nextRange" || id == "half-open:src/Crypto.ts:nextRange")
        })
        .collect();
    assert_eq!(exported_cases.len(), 2, "expected 2 exported API cases: {cases:?}");
    let mut total_wrong_draws = 0u64;
    for c in &exported_cases {
        assert_eq!(c["status"], "witness");
        assert_eq!(metric(c, "Grid pairs"), "528");
        assert_eq!(metric(c, "Grid decisions"), "4755801206503243776");
        assert_eq!(metric(c, "Failing grid pairs"), "142");
        assert_eq!(metric(c, "Failing grid draws"), "388");
        assert!(c["input"].as_str().unwrap().contains("[1, 2)"));
        assert!(c["input"].as_str().unwrap().contains("9007199254740991"));
        total_wrong_draws += metric(c, "Failing grid draws").parse::<u64>().unwrap();
    }
    assert_eq!(total_wrong_draws, 776);

    // Fixed: internal/random.ts nextDown repair -> 0 CLI findings and ExhaustiveWithinScope
    let td_fixed = TempDir::new().unwrap();
    write(td_fixed.path(), "package.json", r#"{"name":"effect-range-fixed","private":true,"type":"module"}"#);
    write(td_fixed.path(), "src/internal/random.ts", EFFECT_INTERNAL_RANDOM_FIXED_TS);
    write(td_fixed.path(), "src/Random.ts", EFFECT_RANDOM_FIXED_TS);
    write(td_fixed.path(), "src/Crypto.ts", EFFECT_CRYPTO_FIXED_TS);

    let (_, fixed_findings) = default_cli_proof_findings(td_fixed.path(), "half-open-range-rounding", None);
    assert!(fixed_findings.is_empty(), "expected 0 findings on fixed Effect range code: {fixed_findings:?}");

    let study_fixed = run_proof_study(td_fixed.path(), "half-open", None);
    let fixed_cases = study_fixed["cases"].as_array().unwrap();
    assert!(fixed_cases.len() >= 2, "expected >= 2 verified cases: {fixed_cases:?}");
    for c in fixed_cases {
        assert_eq!(c["status"], "exhaustive_within_scope", "case: {c}");
        assert_eq!(metric(c, "Failing grid pairs"), "0");
        assert_eq!(metric(c, "Failing grid draws"), "0");
        assert_eq!(metric(c, "Failing boundary draws"), "0");
    }
}

#[test]
fn renamed_files_and_identifiers_preserve_exact_verdicts() {
    let td_bug = TempDir::new().unwrap();
    write(td_bug.path(), "package.json", r#"{"name":"renamed-bug","private":true,"type":"module"}"#);
    write(
        td_bug.path(),
        "src/alpha_rng.ts",
        r#"/** Returns a uniform float in [lo, hi) */
export function sampleFloat(lo: number, hi: number): number {
  return Math.random() * (hi - lo) + lo;
}
"#,
    );
    write(
        td_bug.path(),
        "src/beta_entropy.ts",
        r#"declare function grabBytes(n: number): Uint8Array;
const pack53 = (buf: Uint8Array): number =>
  (buf[0] & 0x1f) * 2 ** 48 + buf[1] * 2 ** 40 + buf[2] * 2 ** 32 +
  buf[3] * 2 ** 24 + buf[4] * 2 ** 16 + buf[5] * 2 ** 8 + buf[6];
const unitFrac = (): number => pack53(grabBytes(7)) / 2 ** 53;

export function pickSpan(low: number, high: number): number {
  if (low >= high) throw new RangeError('empty');
  return low + (high - low) * unitFrac();
}
"#,
    );

    let study_bug = run_proof_study(td_bug.path(), "half-open", None);
    let cases = study_bug["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 2, "{cases:?}");
    let total_draws: u64 = cases.iter().map(|c| metric(c, "Failing grid draws").parse::<u64>().unwrap()).sum();
    assert_eq!(total_draws, 776);
    for c in cases {
        assert_eq!(c["status"], "witness");
        assert_eq!(metric(c, "Failing grid pairs"), "142");
        assert_eq!(metric(c, "Failing grid draws"), "388");
    }

    // Renamed fixed versions: rejection loop + flipped `0 < hi` predecessor helper
    let td_ok = TempDir::new().unwrap();
    write(td_ok.path(), "package.json", r#"{"name":"renamed-ok","private":true,"type":"module"}"#);
    write(
        td_ok.path(),
        "src/retry_sampler.ts",
        r#"/** Returns a float in [a, b) */
export function drawUntilBelow(a: number, b: number): number {
  if (a >= b) throw new RangeError('invalid');
  while (true) {
    const candidate = Math.random() * (b - a) + a;
    if (candidate < b) return candidate;
  }
}
"#,
    );
    write(
        td_ok.path(),
        "src/step_down.ts",
        r#"function stepPrev(limit: number): number {
  if (limit === 0) return -Number.MIN_VALUE;
  const dv = new DataView(new ArrayBuffer(8));
  dv.setFloat64(0, limit);
  const raw = dv.getBigUint64(0);
  dv.setBigUint64(0, 0 < limit ? raw - 1n : raw + 1n);
  return dv.getFloat64(0);
}

export function boundedUnit(start: number, end: number): number {
  if (start >= end) throw new RangeError('invalid');
  const out = Math.random() * (end - start) + start;
  return out < end ? out : stepPrev(end);
}
"#,
    );

    let (_, ok_cli) = default_cli_proof_findings(td_ok.path(), "half-open-range-rounding", None);
    assert!(ok_cli.is_empty(), "expected 0 CLI findings on renamed fixed code: {ok_cli:?}");

    let study_ok = run_proof_study(td_ok.path(), "half-open", None);
    let ok_cases = study_ok["cases"].as_array().unwrap();
    assert_eq!(ok_cases.len(), 2, "{ok_cases:?}");
    for c in ok_cases {
        assert_eq!(c["status"], "exhaustive_within_scope", "{c}");
        assert_eq!(metric(c, "Failing grid draws"), "0");
        assert_eq!(metric(c, "Failing boundary draws"), "0");
    }
}

#[test]
fn broken_clamps_and_wrong_bit_adjustments_still_fail() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"broken-fixes","private":true,"type":"module"}"#);
    write(
        td.path(),
        "src/broken_clamp.ts",
        r#"/** Returns a float in [min, max) */
export function clampToMax(min: number, max: number): number {
  const value = Math.random() * (max - min) + min;
  return Math.min(value, max);
}

/** Returns a float in [min, max) */
export function branchReturnMax(min: number, max: number): number {
  const value = Math.random() * (max - min) + min;
  if (value >= max) return max;
  return value;
}

/** Returns a float in [min, max) */
export function subtractEpsilon(min: number, max: number): number {
  const value = Math.random() * (max - min) + min;
  if (value >= max) return max - Number.EPSILON;
  return value;
}

/** Returns a float in [min, max) */
export function wrongBitDir(min: number, max: number): number {
  const value = Math.random() * (max - min) + min;
  if (value !== max || min >= max || !Number.isFinite(max)) return value;
  if (max === 0) return -Number.MIN_VALUE;
  const view = new DataView(new ArrayBuffer(8));
  view.setFloat64(0, max);
  const bits = view.getBigUint64(0);
  view.setBigUint64(0, max > 0 ? bits + BigInt(1) : bits + BigInt(1));
  return view.getFloat64(0);
}
"#,
    );

    let (exit, cli_findings) = default_cli_proof_findings(td.path(), "half-open-range-rounding", None);
    assert_eq!(exit, 1);
    assert_eq!(cli_findings.len(), 4, "all 4 broken guards must emit findings: {cli_findings:?}");

    let study = run_proof_study(td.path(), "half-open", None);
    let cases = study["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 4, "{cases:?}");
    let wrong_dir = cases.iter().find(|c| c["id"].as_str().unwrap().ends_with(":wrongBitDir")).unwrap();
    assert_eq!(wrong_dir["status"], "witness");
    assert_eq!(metric(wrong_dir, "Failing grid pairs"), "85");
    assert_eq!(metric(wrong_dir, "Failing grid draws"), "215");
}

#[test]
fn ambiguous_closed_and_non53_controls_emit_unknown_and_zero_cli_findings() {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{"name":"unknown-controls","private":true,"type":"module"}"#);
    write(
        td.path(),
        "src/controls.ts",
        r#"/** Returns a float in the closed interval [min, max]. */
export function closedInterval(min: number, max: number): number {
  return Math.random() * (max - min) + min;
}

export function ambiguousJitter(a: number, b: number): number {
  return Math.random() * (b - a) + a;
}

let seed = 1;
const draw32 = (): number => {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return seed / 2 ** 32;
};

/** Returns a float in [min, max) using a 32-bit PRNG. */
export function rng32Range(min: number, max: number): number {
  if (min >= max) throw new RangeError('empty');
  return draw32() * (max - min) + min;
}

/** Returns a quadratic-biased float in [min, max). */
export function nonAffineRange(min: number, max: number): number {
  if (min >= max) throw new RangeError('empty');
  return Math.pow(Math.random(), 2) * (max - min) + min;
}

/** Uses convex combination in [min, max). */
export function convexOrder(min: number, max: number): number {
  if (min >= max) throw new RangeError('empty');
  const d = Math.random();
  return (1 - d) * min + d * max;
}
"#,
    );

    // Zero CLI findings on all Unknown soundness-blocker controls!
    let (_, cli_findings) = default_cli_proof_findings(td.path(), "half-open-range-rounding", None);
    assert!(cli_findings.is_empty(), "Unknown controls must emit 0 CLI findings: {cli_findings:?}");

    // Library-level study reports Unknown for all 5 controls.
    let study = run_proof_study(td.path(), "half-open", None);
    let cases = study["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 5, "expected 5 Unknown control cases: {cases:?}");
    for c in cases {
        assert_eq!(c["status"], "unknown", "expected Unknown status: {c}");
        assert!(c["unknown_reason"].as_str().is_some_and(|r| !r.is_empty()), "missing unknown_reason: {c}");
    }
}

#[test]
fn diff_mode_contrasts_parent_to_fixed_resolution() {
    let td = repo(&[
        ("package.json", r#"{"name":"effect-diff","private":true,"type":"module"}"#),
        ("src/Random.ts", EFFECT_RANDOM_PARENT_TS),
        ("src/Crypto.ts", EFFECT_CRYPTO_PARENT_TS),
    ]);
    write(td.path(), "src/internal/random.ts", EFFECT_INTERNAL_RANDOM_FIXED_TS);
    write(td.path(), "src/Random.ts", EFFECT_RANDOM_FIXED_TS);
    write(td.path(), "src/Crypto.ts", EFFECT_CRYPTO_FIXED_TS);
    commit(td.path(), "fix half-open range upper endpoint rounding");

    let study_diff = run_proof_study(td.path(), "half-open", Some("main..HEAD"));
    let cases = study_diff["cases"].as_array().unwrap();
    let exported: Vec<&Value> = cases
        .iter()
        .filter(|c| {
            c["id"].as_str().is_some_and(|id| id == "half-open:src/Random.ts:nextRange" || id == "half-open:src/Crypto.ts:nextRange")
        })
        .collect();
    assert_eq!(exported.len(), 2, "{cases:?}");
    for c in exported {
        assert_eq!(c["status"], "exhaustive_within_scope");
        let diff_metric = metric(c, "Diff");
        assert!(diff_metric.contains("resolved: 388 failing draws (142 pairs) -> 0"), "unexpected diff metric: {diff_metric}");
    }
}
