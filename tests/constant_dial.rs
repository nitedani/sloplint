//! E2E tests for `under-tested-threshold-constant` (constant sensitivity interval prover and
//! boundary pinning synthesis).

mod support;

use serde_json::Value;
use support::{json, write};

fn scan(files: &[(&str, &str)]) -> Vec<Value> {
    let td = tempfile::tempdir().unwrap();
    write(td.path(), "package.json", r#"{"name":"dial-test","private":true,"type":"module"}"#);
    for &(path, content) in files {
        write(td.path(), path, content);
    }
    let (_, report) = json(td.path(), &["--only", "under-tested-threshold-constant", "--fail-on", "none"]);
    report["findings"].as_array().cloned().unwrap_or_default()
}

const QUOTA_BAR_TS: &str = r#"
const NEAR_BAND = 5;

export function quotaTone(used: number, expected: number): 'ok' | 'near' | 'over' {
  if (used <= expected) return 'ok';
  if (used - expected <= NEAR_BAND) return 'near';
  return 'over';
}
"#;

const QUOTA_BAR_TEST_TS: &str = r#"
import { describe, it, expect } from 'vitest';
import { quotaTone } from './quota-bar';

describe('quotaTone', () => {
  it('classifies usage relative to expected pace', () => {
    expect(quotaTone(0, 50)).toBe('ok');
    expect(quotaTone(40, 40)).toBe('ok');
    expect(quotaTone(43, 43)).toBe('ok');
    expect(quotaTone(44, 43)).toBe('near');
    expect(quotaTone(46, 43)).toBe('near');
    expect(quotaTone(60, 43)).toBe('over');
    expect(quotaTone(95, 50)).toBe('over');
  });
});
"#;

#[test]
fn openagent_near_band_proves_exact_3_to_16_interval_and_pins() {
    let findings = scan(&[("src/quota-bar.ts", QUOTA_BAR_TS), ("src/quota-bar.test.ts", QUOTA_BAR_TEST_TS)]);
    assert_eq!(findings.len(), 1, "{findings:?}");

    let f = &findings[0];
    assert_eq!(f["rule"], "under-tested-threshold-constant");
    assert_eq!(f["priority"], "P3");
    assert_eq!(f["path"], "src/quota-bar.ts");

    let msg = f["message"].as_str().unwrap();
    assert!(msg.contains("`NEAR_BAND = 5` can move across `3..=16` and all 7 tests still pass"), "{msg}");
    assert!(msg.contains("changes from `'near'` to `'over'` at `NEAR_BAND = 3`"), "{msg}");
    assert!(msg.contains("`expect(quotaTone(48, 43)).toBe('near')`"), "{msg}");
    assert!(msg.contains("`expect(quotaTone(49, 43)).toBe('over')`"), "{msg}");

    let witnesses = f["witness"].as_array().unwrap();
    assert!(witnesses.iter().any(|w| w["path"] == "src/quota-bar.ts"), "{witnesses:?}");
    assert!(witnesses.iter().any(|w| w["path"] == "src/quota-bar.test.ts"), "{witnesses:?}");
}

#[test]
fn adding_the_two_pinning_assertions_clears_the_finding() {
    let pinned_test = QUOTA_BAR_TEST_TS.replace(
        "expect(quotaTone(95, 50)).toBe('over');",
        "expect(quotaTone(95, 50)).toBe('over');\n    expect(quotaTone(48, 43)).toBe('near');\n    expect(quotaTone(49, 43)).toBe('over');",
    );
    let findings = scan(&[("src/quota-bar.ts", QUOTA_BAR_TS), ("src/quota-bar.test.ts", &pinned_test)]);
    assert!(findings.is_empty(), "tightly pinned constant must emit 0 findings: {findings:?}");
}

#[test]
fn default_parameter_threshold_ignores_explicit_override_calls() {
    let src = r#"
export function quotaTone(used: number, expected: number, band = 5): 'ok' | 'near' | 'over' {
  if (used <= expected) return 'ok';
  if (used - expected <= band) return 'near';
  return 'over';
}
"#;
    // The explicit override `quotaTone(48, 43, 5)` would pin `band >= 5` if mistakenly included,
    // and `quotaTone(49, 43, 5)` would pin `band <= 5`. Both pass explicit 3rd args and must be ignored.
    let test = r#"
import assert from 'node:assert/strict';
import { quotaTone } from './quota';

assert.strictEqual(quotaTone(40, 40), 'ok');
assert.strictEqual(quotaTone(46, 43), 'near');
assert.strictEqual(quotaTone(60, 43), 'over');
assert.strictEqual(quotaTone(48, 43, 5), 'near');
assert.strictEqual(quotaTone(49, 43, 5), 'over');
"#;
    let findings = scan(&[("src/quota.ts", src), ("src/quota.test.ts", test)]);
    assert_eq!(findings.len(), 1, "{findings:?}");
    let msg = findings[0]["message"].as_str().unwrap();
    assert!(msg.contains("`band = 5` can move across `3..=16` and all 3 tests still pass"), "{msg}");
}

#[test]
fn ternary_chain_and_addition_expression_work() {
    let src = r#"
const LIMIT = 20;
export const bucket = (a: number, b: number) => (a + b <= LIMIT ? 'low' : 'high');
"#;
    let test = r#"
import { expect, test } from 'vitest';
import { bucket } from './bucket';

test('bucket', () => {
  expect(bucket(5, 10)).toEqual('low');
  expect(bucket(20, 10)).toEqual('high');
});
"#;
    let findings = scan(&[("src/bucket.ts", src), ("src/bucket.test.ts", test)]);
    assert_eq!(findings.len(), 1, "{findings:?}");
    let msg = findings[0]["message"].as_str().unwrap();
    assert!(msg.contains("`LIMIT = 20` can move across `15..=29` and all 2 tests still pass"), "{msg}");
}

#[test]
fn fewer_than_two_literal_tests_is_silent() {
    let test = r#"
import { expect, test } from 'vitest';
import { quotaTone } from './quota-bar';

test('single assertion', () => {
  expect(quotaTone(44, 43)).toBe('near');
});
"#;
    let findings = scan(&[("src/quota-bar.ts", QUOTA_BAR_TS), ("src/quota-bar.test.ts", test)]);
    assert!(findings.is_empty(), "{findings:?}");
}

#[test]
fn impure_function_with_side_effects_is_silent() {
    let src = r#"
const NEAR_BAND = 5;
let hits = 0;

export function quotaTone(used: number, expected: number): 'ok' | 'near' | 'over' {
  hits += 1;
  console.log(hits);
  if (used <= expected) return 'ok';
  if (used - expected <= NEAR_BAND) return 'near';
  return 'over';
}
"#;
    let findings = scan(&[("src/quota-bar.ts", src), ("src/quota-bar.test.ts", QUOTA_BAR_TEST_TS)]);
    assert!(findings.is_empty(), "{findings:?}");
}

#[test]
fn default_param_referencing_top_level_const_matches_openagent_quota_bar() {
    let src = r#"
const NEAR_BAND = 5
export function quotaTone(percentUsed: number, boundaryPercent: number, band = NEAR_BAND) {
  if (percentUsed >= 100) return 'full'
  if (percentUsed > boundaryPercent + band) return 'over'
  if (percentUsed >= boundaryPercent - band) return 'near'
  return 'under'
}
"#;
    let test = r#"
import { quotaTone } from './quota-bar'
test('quotaTone', () => {
  expect(quotaTone(10, 43)).toBe('under')
  expect(quotaTone(41, 43)).toBe('near')
  expect(quotaTone(46, 43)).toBe('near')
  expect(quotaTone(60, 43)).toBe('over')
  expect(quotaTone(100, 43)).toBe('full')
  expect(quotaTone(100, 100)).toBe('full')
  expect(quotaTone(99, 100)).toBe('near')
})
"#;
    let findings = scan(&[("src/quota-bar.ts", src), ("src/quota-bar.test.ts", test)]);
    assert_eq!(findings.len(), 1, "{findings:?}");
    let msg = findings[0]["message"].as_str().unwrap();
    assert!(msg.contains("NEAR_BAND = 5") && msg.contains("3..=16") && msg.contains("all 7 tests"), "msg={msg}");
}
