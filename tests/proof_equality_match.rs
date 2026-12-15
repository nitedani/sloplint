//! End-to-end and library-level proof tests for `reused-equality-match`
//! (Exhaustive Structural Set/Map Multiset-Equality Prover).

mod support;

use serde_json::Value;
use support::{assert_default_cli_proof_rule_roundtrip, commit, default_cli_proof_findings, repo, run_proof_study, write};
use tempfile::TempDir;

const EFFECT_EQUAL_HEADER: &str = r#"
declare function dual<F>(arity: number, body: F): F

export const symbol = Symbol.for("app/Equal")
export const hashSymbol = Symbol.for("app/Hash")

export interface Equal {
  readonly [symbol]: (that: Equal) => boolean
  readonly [hashSymbol]: () => number
}

const isEqual = (u: unknown): u is Equal =>
  typeof u === "object" && u !== null && symbol in u

const Hash = {
  hash(u: unknown): number {
    if (typeof u === "object" && u !== null && hashSymbol in u) {
      return (u as Equal)[hashSymbol]()
    }
    return 0
  },
}

export const equals = dual(2, (self: unknown, that: unknown): boolean => {
  if (self === that) {
    return true
  }
  if (typeof self === "object" && self !== null && typeof that === "object" && that !== null) {
    if (Hash.hash(self) !== Hash.hash(that)) {
      return false
    }
    if (self instanceof Set && that instanceof Set) {
      return compareSets(self, that)
    }
    if (self instanceof Map && that instanceof Map) {
      return compareMaps(self, that)
    }
    if (isEqual(self) && isEqual(that)) {
      return self[symbol](that)
    }
  }
  return false
})
"#;

const EFFECT_PARENT_COMPARATORS: &str = r#"
function compareSets(a: Set<unknown>, b: Set<unknown>): boolean {
  if (a.size !== b.size) {
    return false
  }
  for (const valueA of a) {
    let found = false
    for (const valueB of b) {
      if (equals(valueA, valueB)) {
        found = true
        break
      }
    }
    if (!found) {
      return false
    }
  }
  return true
}

function compareMaps(a: Map<unknown, unknown>, b: Map<unknown, unknown>): boolean {
  if (a.size !== b.size) {
    return false
  }
  for (const [keyA, valueA] of a) {
    let found = false
    for (const [keyB, valueB] of b) {
      if (equals(keyA, keyB) && equals(valueA, valueB)) {
        found = true
        break
      }
    }
    if (!found) {
      return false
    }
  }
  return true
}
"#;

const EFFECT_SWAP_AND_POP_FIX: &str = r#"
function compareSets(a: Set<unknown>, b: Set<unknown>): boolean {
  if (a.size !== b.size) {
    return false
  }
  const remaining = Array.from(b)
  for (const valueA of a) {
    let found = false
    for (let i = 0; i < remaining.length; i++) {
      if (equals(valueA, remaining[i])) {
        remaining[i] = remaining[remaining.length - 1]
        remaining.pop()
        found = true
        break
      }
    }
    if (!found) {
      return false
    }
  }
  return true
}

function compareMaps(a: Map<unknown, unknown>, b: Map<unknown, unknown>): boolean {
  if (a.size !== b.size) {
    return false
  }
  const remaining = Array.from(b.entries())
  for (const [keyA, valueA] of a) {
    let found = false
    for (let i = 0; i < remaining.length; i++) {
      const [keyB, valueB] = remaining[i]
      if (equals(keyA, keyB) && equals(valueA, valueB)) {
        remaining[i] = remaining[remaining.length - 1]
        remaining.pop()
        found = true
        break
      }
    }
    if (!found) {
      return false
    }
  }
  return true
}
"#;

const EFFECT_SPLICE_CONTROL: &str = r#"
function compareSets(a: Set<unknown>, b: Set<unknown>): boolean {
  if (a.size !== b.size) {
    return false
  }
  const remaining = Array.from(b)
  for (const valueA of a) {
    let found = false
    for (let i = 0; i < remaining.length; i++) {
      if (equals(valueA, remaining[i])) {
        remaining.splice(i, 1)
        found = true
        break
      }
    }
    if (!found) {
      return false
    }
  }
  return true
}

function compareMaps(a: Map<unknown, unknown>, b: Map<unknown, unknown>): boolean {
  if (a.size !== b.size) {
    return false
  }
  const remaining = Array.from(b.entries())
  for (const [keyA, valueA] of a) {
    let found = false
    for (let i = 0; i < remaining.length; i++) {
      if (equals(keyA, remaining[i][0]) && equals(valueA, remaining[i][1])) {
        remaining.splice(i, 1)
        found = true
        break
      }
    }
    if (!found) {
      return false
    }
  }
  return true
}
"#;

const EFFECT_POP_TAIL_WITHOUT_SWAP: &str = r#"
function compareSets(a: Set<unknown>, b: Set<unknown>): boolean {
  if (a.size !== b.size) {
    return false
  }
  const remaining = Array.from(b)
  for (const valueA of a) {
    let found = false
    for (let i = 0; i < remaining.length; i++) {
      if (equals(valueA, remaining[i])) {
        remaining.pop()
        found = true
        break
      }
    }
    if (!found) {
      return false
    }
  }
  return true
}

function compareMaps(a: Map<unknown, unknown>, b: Map<unknown, unknown>): boolean {
  if (a.size !== b.size) {
    return false
  }
  const remaining = Array.from(b.entries())
  for (const [keyA, valueA] of a) {
    let found = false
    for (let i = 0; i < remaining.length; i++) {
      const [keyB, valueB] = remaining[i]
      if (equals(keyA, keyB) && equals(valueA, valueB)) {
        remaining.pop()
        found = true
        break
      }
    }
    if (!found) {
      return false
    }
  }
  return true
}
"#;

fn make_fixture(body: &str) -> String {
    format!("{EFFECT_EQUAL_HEADER}\n{body}")
}

fn fixture_dir(path: &str, source: &str) -> TempDir {
    let td = TempDir::new().unwrap();
    write(td.path(), "package.json", r#"{ "name": "eq-fixture", "private": true }"#);
    write(td.path(), path, source);
    td
}

fn rename_all_identifiers(src: &str) -> String {
    let pairs = [
        ("compareSets", "matchBags"),
        ("compareMaps", "matchTables"),
        ("hashSymbol", "digestTag"),
        ("remaining", "pool"),
        ("isEqual", "hasProtocol"),
        ("valueA", "leftVal"),
        ("valueB", "rightVal"),
        ("keyA", "leftKey"),
        ("keyB", "rightKey"),
        ("equals", "deepMatch"),
        ("Equal", "Matchable"),
        ("Hash", "Digest"),
        ("self", "lhs"),
        ("that", "rhs"),
        ("found", "hit"),
    ];
    let mut out = src.to_string();
    for (from, to) in pairs {
        out = out.replace(from, to);
    }
    out
}

#[test]
fn effect_parent_reproduces_exact_counts_witness_and_default_cli_roundtrip() {
    let td = fixture_dir("src/Equal.ts", &make_fixture(EFFECT_PARENT_COMPARATORS));
    let study = run_proof_study(td.path(), "equality-match", None);
    let cases = study["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "study: {study}");

    let case = &cases[0];
    assert_eq!(case["status"].as_str(), Some("witness"));
    let inter = &case["interactive"];
    assert_eq!(inter["total_comparisons"].as_u64(), Some(77_286));
    assert_eq!(inter["wrong_decisions"].as_u64(), Some(20_328));
    assert_eq!(inter["set_total"].as_u64(), Some(7_381));
    assert_eq!(inter["set_wrong"].as_u64(), Some(3_180));
    assert_eq!(inter["map_total"].as_u64(), Some(69_905));
    assert_eq!(inter["map_wrong"].as_u64(), Some(17_148));

    let witness = &inter["witness"];
    assert_eq!(witness["collection"].as_str(), Some("Set"));
    assert_eq!(witness["cardinality"].as_u64(), Some(2));
    assert_eq!(witness["left"].as_str(), Some("[A, A]"));
    assert_eq!(witness["right"].as_str(), Some("[A, B]"));
    assert_eq!(witness["actual"].as_bool(), Some(true));
    assert_eq!(witness["expected"].as_bool(), Some(false));
    assert_eq!(witness["deficient_class"].as_str(), Some("A"));
    assert_eq!(witness["matched_left_positions"], serde_json::json!([0, 1]));
    assert_eq!(witness["reused_right_position"].as_u64(), Some(0));

    let (exit, findings) = default_cli_proof_findings(td.path(), "reused-equality-match", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1, "findings: {findings:?}");
    assert_eq!(findings[0]["priority"].as_str(), Some("P1"));
    assert!(findings[0]["message"].as_str().unwrap().contains("[A, A]"));

    // Verifies text, JSON, SARIF, HTML, compact HTML, and 1-vs-4 thread determinism.
    assert_default_cli_proof_rule_roundtrip(td.path(), "reused-equality-match", None);
}

#[test]
fn effect_swap_and_pop_fix_and_splice_control_score_zero_and_emit_no_findings() {
    for (label, body) in [("swap-and-pop", EFFECT_SWAP_AND_POP_FIX), ("splice", EFFECT_SPLICE_CONTROL)] {
        let td = fixture_dir("src/Equal.ts", &make_fixture(body));
        let study = run_proof_study(td.path(), "equality-match", None);
        let cases = study["cases"].as_array().expect("cases array");
        assert_eq!(cases.len(), 1, "{label}: {study}");
        let case = &cases[0];
        assert_eq!(case["status"].as_str(), Some("exhaustive_within_scope"), "{label}: {case}");
        assert_eq!(case["interactive"]["total_comparisons"].as_u64(), Some(77_286), "{label}");
        assert_eq!(case["interactive"]["wrong_decisions"].as_u64(), Some(0), "{label}");
        assert_eq!(case["interactive"]["set_wrong"].as_u64(), Some(0), "{label}");
        assert_eq!(case["interactive"]["map_wrong"].as_u64(), Some(0), "{label}");

        let (_exit, findings) = default_cli_proof_findings(td.path(), "reused-equality-match", None);
        assert!(findings.is_empty(), "{label} should emit 0 findings, got: {findings:?}");
    }
}

#[test]
fn diff_contrast_shows_parent_20328_to_fix_0() {
    let td =
        repo(&[("package.json", r#"{ "name": "eq-diff", "private": true }"#), ("src/Equal.ts", &make_fixture(EFFECT_PARENT_COMPARATORS))]);
    write(td.path(), "src/Equal.ts", &make_fixture(EFFECT_SWAP_AND_POP_FIX));
    commit(td.path(), "fix: swap-and-pop right entries");

    let study = run_proof_study(td.path(), "equality-match", Some("main..HEAD"));
    let cases = study["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1);
    let diff = &cases[0]["interactive"]["diff"];
    assert_eq!(diff["base_wrong_decisions"].as_u64(), Some(20_328));
    assert_eq!(diff["head_wrong_decisions"].as_u64(), Some(0));
    assert_eq!(diff["base_set_wrong"].as_u64(), Some(3_180));
    assert_eq!(diff["head_set_wrong"].as_u64(), Some(0));
    assert_eq!(diff["base_map_wrong"].as_u64(), Some(17_148));
    assert_eq!(diff["head_map_wrong"].as_u64(), Some(0));
    assert_eq!(diff["delta"].as_i64(), Some(-20_328));

    let (_exit, findings) = default_cli_proof_findings(td.path(), "reused-equality-match", Some("main..HEAD"));
    assert!(findings.is_empty(), "fixed head should emit 0 findings: {findings:?}");
}

#[test]
fn broken_pop_tail_without_swap_reproduces_6522_errors() {
    let td = fixture_dir("src/Equal.ts", &make_fixture(EFFECT_POP_TAIL_WITHOUT_SWAP));
    let study = run_proof_study(td.path(), "equality-match", None);
    let cases = study["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "study: {study}");

    let case = &cases[0];
    assert_eq!(case["status"].as_str(), Some("witness"));
    let inter = &case["interactive"];
    assert_eq!(inter["total_comparisons"].as_u64(), Some(77_286));
    assert_eq!(inter["set_wrong"].as_u64(), Some(1_230));
    assert_eq!(inter["map_wrong"].as_u64(), Some(5_292));
    assert_eq!(inter["wrong_decisions"].as_u64(), Some(6_522));

    let (_exit, findings) = default_cli_proof_findings(td.path(), "reused-equality-match", None);
    assert_eq!(findings.len(), 1, "expected 1 finding for pop-tail-without-swap: {findings:?}");
}

#[test]
fn renamed_files_and_identifiers_preserve_exact_counts() {
    let renamed = rename_all_identifiers(&make_fixture(EFFECT_PARENT_COMPARATORS));
    let td = fixture_dir("src/core/multiset_comparator.ts", &renamed);
    let study = run_proof_study(td.path(), "equality-match", None);
    let cases = study["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "study: {study}");
    let inter = &cases[0]["interactive"];
    assert_eq!(inter["total_comparisons"].as_u64(), Some(77_286));
    assert_eq!(inter["set_wrong"].as_u64(), Some(3_180));
    assert_eq!(inter["map_wrong"].as_u64(), Some(17_148));
    assert_eq!(inter["wrong_decisions"].as_u64(), Some(20_328));
    assert_eq!(inter["witness"]["left"].as_str(), Some("[A, A]"));
    assert_eq!(inter["witness"]["right"].as_str(), Some("[A, B]"));

    let (_exit, findings) = default_cli_proof_findings(td.path(), "reused-equality-match", None);
    assert_eq!(findings.len(), 1);
}

#[test]
fn subset_identity_and_unique_key_controls_emit_zero_findings() {
    let controls = r#"
function structuralEq(a: unknown, b: unknown): boolean {
  return a === b
}

export function isSubset(a: Set<unknown>, b: Set<unknown>): boolean {
  if (a.size > b.size) return false
  for (const x of a) {
    let found = false
    for (const y of b) {
      if (structuralEq(x, y)) {
        found = true
        break
      }
    }
    if (!found) return false
  }
  return true
}

export function identitySetEquals(a: Set<unknown>, b: Set<unknown>): boolean {
  if (a.size !== b.size) return false
  for (const x of a) {
    let found = false
    for (const y of b) {
      if (Object.is(x, y)) {
        found = true
        break
      }
    }
    if (!found) return false
  }
  return true
}

export function primitiveSetEquals(a: Set<string>, b: Set<string>): boolean {
  if (a.size !== b.size) return false
  for (const x of a) {
    let found = false
    for (const y of b) {
      if (structuralEq(x, y)) {
        found = true
        break
      }
    }
    if (!found) return false
  }
  return true
}

export function primitiveKeyMapEquals(a: Map<string, unknown>, b: Map<string, unknown>): boolean {
  if (a.size !== b.size) return false
  for (const [kA, vA] of a) {
    let found = false
    for (const [kB, vB] of b) {
      if (structuralEq(kA, kB) && structuralEq(vA, vB)) {
        found = true
        break
      }
    }
    if (!found) return false
  }
  return true
}

export function identityKeyMapEquals(a: Map<unknown, unknown>, b: Map<unknown, unknown>): boolean {
  if (a.size !== b.size) return false
  for (const [kA, vA] of a) {
    let found = false
    for (const [kB, vB] of b) {
      if (kA === kB && structuralEq(vA, vB)) {
        found = true
        break
      }
    }
    if (!found) return false
  }
  return true
}
"#;
    let td = fixture_dir("src/controls.ts", controls);
    let study = run_proof_study(td.path(), "equality-match", None);
    let cases = study["cases"].as_array().expect("cases array");
    assert!(cases.is_empty(), "expected 0 cases for skipped controls, got: {study}");

    let (_exit, findings) = default_cli_proof_findings(td.path(), "reused-equality-match", None);
    assert!(findings.is_empty(), "expected 0 CLI findings for controls, got: {findings:?}");
}

#[test]
fn unknown_blockers_emit_unknown_status_and_zero_cli_findings() {
    let cases_src: &[(&str, &str)] = &[
        (
            "callback",
            r#"
export function customSetEquals<T>(a: Set<T>, b: Set<T>, eq: (x: T, y: T) => boolean): boolean {
  if (a.size !== b.size) return false
  for (const x of a) {
    let found = false
    for (const y of b) {
      if (eq(x, y)) {
        found = true
        break
      }
    }
    if (!found) return false
  }
  return true
}
"#,
        ),
        (
            "inconsistent-hash",
            r#"
let counter = 0
function randomHash(_u: unknown): number {
  counter += 1
  return counter + Math.random()
}

export function equals(a: unknown, b: unknown): boolean {
  if (a === b) return true
  if (randomHash(a) !== randomHash(b)) return false
  if (a instanceof Set && b instanceof Set) {
    if (a.size !== b.size) return false
    for (const x of a) {
      let found = false
      for (const y of b) {
        if (equals(x, y)) {
          found = true
          break
        }
      }
      if (!found) return false
    }
    return true
  }
  return false
}
"#,
        ),
        (
            "iterator-mutation",
            r#"
export function equals(a: unknown, b: unknown): boolean {
  if (a === b) return true
  if (a instanceof Set && b instanceof Set) {
    if (a.size !== b.size) return false
    for (const x of a) {
      let found = false
      for (const y of b) {
        if (equals(x, y)) {
          b.delete(y)
          found = true
          break
        }
      }
      if (!found) return false
    }
    return true
  }
  return false
}
"#,
        ),
        (
            "preseeded-cache",
            r#"
const sharedCache = new Map<unknown, boolean>()
sharedCache.set({}, true)

export function equals(a: unknown, b: unknown): boolean {
  if (sharedCache.has(a)) return sharedCache.get(a)!
  if (a instanceof Set && b instanceof Set) {
    if (a.size !== b.size) return false
    for (const x of a) {
      let found = false
      for (const y of b) {
        if (equals(x, y)) {
          found = true
          break
        }
      }
      if (!found) return false
    }
    return true
  }
  return false
}
"#,
        ),
        (
            "cyclic-inputs",
            r#"
export function equals(a: unknown, b: unknown, visited: Set<unknown>): boolean {
  if (a === b) return true
  if (a instanceof Set && b instanceof Set) {
    if (a.size !== b.size) return false
    for (const x of a) {
      let found = false
      for (const y of b) {
        if (visited.has(y)) return true
        if (equals(x, y, visited)) {
          found = true
          break
        }
      }
      if (!found) return false
    }
    return true
  }
  return false
}
"#,
        ),
    ];

    for &(name, src) in cases_src {
        let td = fixture_dir(&format!("src/{name}.ts"), src);
        let study = run_proof_study(td.path(), "equality-match", None);
        let cases = study["cases"].as_array().expect("cases array");
        assert_eq!(cases.len(), 1, "{name}: expected 1 Unknown case, got {study}");
        assert_eq!(cases[0]["status"].as_str(), Some("unknown"), "{name}: {cases:?}");
        assert!(cases[0]["unknown_reason"].as_str().is_some_and(|r| !r.is_empty()), "{name}");

        let (_exit, findings) = default_cli_proof_findings(td.path(), "reused-equality-match", None);
        assert!(findings.is_empty(), "{name}: Unknown must emit 0 CLI findings, got {findings:?}");
    }
}

#[test]
fn safe_cloned_set_and_used_tracker_variants_emit_zero_findings() {
    let safe_variants = r#"
export function equals(a: unknown, b: unknown): boolean {
  if (a === b) return true
  if (a instanceof Set && b instanceof Set) {
    if (a.size !== b.size) return false
    const copy = new Set(b)
    for (const x of a) {
      let found = false
      for (const y of copy) {
        if (equals(x, y)) {
          copy.delete(y)
          found = true
          break
        }
      }
      if (!found) return false
    }
    return true
  }
  if (a instanceof Map && b instanceof Map) {
    if (a.size !== b.size) return false
    const rem = Array.from(b.entries())
    const used = new Uint8Array(rem.length)
    for (const [kA, vA] of a) {
      let found = false
      for (let i = 0; i < rem.length; i++) {
        if (used[i]) continue
        if (equals(kA, rem[i][0]) && equals(vA, rem[i][1])) {
          used[i] = 1
          found = true
          break
        }
      }
      if (!found) return false
    }
    return true
  }
  return false
}
"#;
    let td = fixture_dir("src/safe_variants.ts", safe_variants);
    let study = run_proof_study(td.path(), "equality-match", None);
    let cases = study["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "study: {study}");
    assert_eq!(cases[0]["status"].as_str(), Some("exhaustive_within_scope"));
    assert_eq!(cases[0]["interactive"]["wrong_decisions"].as_u64(), Some(0));

    let (_exit, findings) = default_cli_proof_findings(td.path(), "reused-equality-match", None);
    assert!(findings.is_empty(), "safe variants should emit 0 findings: {findings:?}");
}

#[test]
fn labeled_continue_and_every_some_idioms_are_caught() {
    let src = r#"
export function equals(a: unknown, b: unknown): boolean {
  if (a === b) return true
  if (a instanceof Set && b instanceof Set) {
    if (a.size !== b.size) return false
    outer: for (const x of a) {
      for (const y of b) {
        if (equals(x, y)) {
          continue outer
        }
      }
      return false
    }
    return true
  }
  if (a instanceof Map && b instanceof Map) {
    if (a.size !== b.size) return false
    return Array.from(a.entries()).every(([kA, vA]) =>
      Array.from(b.entries()).some(([kB, vB]) => equals(kA, kB) && equals(vA, vB)),
    )
  }
  return false
}
"#;
    let td = fixture_dir("src/idioms.ts", src);
    let study = run_proof_study(td.path(), "equality-match", None);
    let cases = study["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "study: {study}");
    let inter: &Value = &cases[0]["interactive"];
    assert_eq!(inter["set_wrong"].as_u64(), Some(3_180));
    assert_eq!(inter["map_wrong"].as_u64(), Some(17_148));
    assert_eq!(inter["wrong_decisions"].as_u64(), Some(20_328));
}
