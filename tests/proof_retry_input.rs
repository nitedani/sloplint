//! End-to-end integration tests for default-ON `exhausted-retry-input` (Astra Wave 22C):
//! - Effect-shape parent (`1,712 / 6,270` = `168 + 28 + 200 + 1,232 + 84`, shortest `[2, 2]` vs `[0, 2]`,
//!   default `slopzero` emits `exhausted-retry-input` across text/JSON/SARIF/HTML/compact-HTML + 1-vs-4 threads)
//! - Effect-shape fix (`0 / 6,270` -> `0` CLI findings) & safe shallow-copy control (`0 / 6,270`)
//! - Partial mutations (`200` removal-only, `84` queue-only)
//! - Completely renamed spelling/filename control (`1,712 / 6,270` -> `0 / 6,270`)
//! - 4-file Judge + independent symbolic 800-trace refactor on repaired & renamed trees:
//!   - Clean 4-file refactor: `0` Judge regressions, `0 / 800` trace diffs, idempotent, `0` proof findings after apply
//!   - Same-type `snapshot.slice(1)`: `0` Judge regressions, caught with exact `351 / 800` (`117 × 3`)
//!   - Same-type `snapshot.slice().reverse()`: `0` Judge regressions, caught with exact `234 / 800` (`72 + 72 + 90`)
//!   - Type-invalid `false`: blocked by Judge (`TS2345` + `TS6133`) and independent verifier
//!   - Parent unrepaired tree: equivalence refactor strictly refused
//! - Fresh-factory `() => Iterable`, incremental `Iterator`/`.next()`, non-retried sync, and shadowed intrinsic
//!   controls all emit `0` CLI findings.

mod support;

use slopzero::config::{Filters, Policy};
use slopzero::front::rewrite::retry_snapshot::{
    RetrySnapshotProofError, RetrySnapshotVerification, detect_retry_snapshot_groups, synthesize_retry_snapshot_plan,
};
use slopzero::model::{RepoPath, RetrySnapshotSiteKind};
use slopzero::plan::patch::Patch;
use slopzero::plan::retry_snapshot::{build_retry_snapshot_patch, judge_and_verify_retry_snapshot};
use slopzero::program;
use slopzero::snapshot::Snapshot;
use support::{assert_default_cli_proof_rule_roundtrip, default_cli_proof_findings, run_proof_study, write};
use tempfile::TempDir;

const PKG_JSON: &str = r#"{
  "name": "@effect-shape/tx",
  "private": true,
  "type": "module",
  "exports": {
    "./*": "./src/*.ts",
    "./internal/*": null
  },
  "publishConfig": {
    "exports": {
      "./*": "./dist/*.js",
      "./internal/*": null
    }
  }
}"#;

const TSCONFIG_JSON: &str = r#"{
  "compilerOptions": {
    "strict": true,
    "noUnusedLocals": true,
    "noUnusedParameters": true,
    "allowImportingTsExtensions": true,
    "noEmit": true,
    "target": "ES2022",
    "module": "ESNext",
    "moduleResolution": "Bundler"
  }
}"#;

const EFFECT_TS: &str = r#"export interface Effect<A> {
  readonly _A: () => A
}

export interface TxState {
  retry: boolean
  journal: Map<object, { value: unknown; written: boolean }>
}

function clearTransaction(state: TxState): void {
  state.retry = false
  state.journal.clear()
}

export const runTransaction = <A>(effect: Effect<A>, commit: (state: TxState) => boolean): A => {
  const state: TxState = { retry: false, journal: new Map() }
  while (true) {
    const out = effect._A()
    if (state.retry || !commit(state)) {
      clearTransaction(state)
      continue
    }
    return out
  }
}

export const gen = <A>(body: () => Generator<Effect<any>, A, any>): Effect<A> => ({
  _A: () => body().next().value as A
})
"#;

const HASHMAP_TS: &str = r#"export interface HashMap<K, V> {
  readonly entries: ReadonlyArray<readonly [K, V]>
}

export const fromIterable = <K, V>(entries: Iterable<readonly [K, V]>): HashMap<K, V> => {
  const out: Array<readonly [K, V]> = []
  for (const [k, v] of entries) {
    out.push([k, v])
  }
  return { entries: out }
}

export const removeMany = <K, V>(map: HashMap<K, V>, keys: Iterable<K>): HashMap<K, V> => {
  const drop = new Set<K>()
  for (const k of keys) {
    drop.add(k)
  }
  return { entries: map.entries.filter(([k]) => !drop.has(k)) }
}

export const setMany = <K, V>(map: HashMap<K, V>, entries: Iterable<readonly [K, V]>): HashMap<K, V> => {
  const out = map.entries.slice()
  for (const [k, v] of entries) {
    out.push([k, v])
  }
  return { entries: out }
}
"#;

const HASHSET_TS: &str = r#"export interface HashSet<A> {
  readonly values: ReadonlyArray<A>
}

export const fromIterable = <A>(values: Iterable<A>): HashSet<A> => {
  const out: Array<A> = []
  for (const v of values) {
    out.push(v)
  }
  return { values: out }
}
"#;

const TXREF_TS: &str = r#"import type * as Effect from "./Effect.ts"

export interface TxRef<A> {
  value: A
  written: boolean
}

export const make = <A>(initial: A): Effect.Effect<TxRef<A>> => ({
  _A: () => ({ value: initial, written: false })
})

export const modify = <A, R>(ref: TxRef<A>, f: (current: A) => readonly [R, A]): Effect.Effect<R> => ({
  _A: () => {
    const [result, next] = f(ref.value)
    ref.value = next
    ref.written = true
    return result
  }
})

export const update = <A>(ref: TxRef<A>, f: (current: A) => A): Effect.Effect<void> =>
  modify(ref, (current) => [void 0, f(current)])
"#;

const TXHASHMAP_PARENT_TS: &str = r#"import * as Effect from "./Effect.ts"
import * as HashMap from "./HashMap.ts"
import * as TxRef from "./TxRef.ts"

export interface TxHashMap<K, V> {
  readonly ref: TxRef.TxRef<HashMap.HashMap<K, V>>
}

const makeTxHashMap = <K, V>(ref: TxRef.TxRef<HashMap.HashMap<K, V>>): TxHashMap<K, V> => ({ ref })

export const fromHashMap = <K, V>(hashMap: HashMap.HashMap<K, V>): Effect.Effect<TxHashMap<K, V>> =>
  Effect.gen(function*() {
    const ref = yield* TxRef.make(hashMap)
    return makeTxHashMap(ref)
  })

export const fromIterable = <K, V>(entries: Iterable<readonly [K, V]>): Effect.Effect<TxHashMap<K, V>> =>
  Effect.gen(function*() {
    const hashMap = HashMap.fromIterable(entries)
    const ref = yield* TxRef.make(hashMap)
    return makeTxHashMap(ref)
  })

export const removeMany = <K, V>(self: TxHashMap<K, V>, keys: Iterable<K>): Effect.Effect<void> =>
  TxRef.update(self.ref, (map) => HashMap.removeMany(map, keys))

export const setMany = <K, V>(self: TxHashMap<K, V>, entries: Iterable<readonly [K, V]>): Effect.Effect<void> =>
  TxRef.update(self.ref, (map) => HashMap.setMany(map, entries))
"#;

const TXHASHSET_PARENT_TS: &str = r#"import * as Effect from "./Effect.ts"
import * as HashSet from "./HashSet.ts"
import * as TxRef from "./TxRef.ts"

export interface TxHashSet<A> {
  readonly ref: TxRef.TxRef<HashSet.HashSet<A>>
}

const makeTxHashSet = <A>(ref: TxRef.TxRef<HashSet.HashSet<A>>): TxHashSet<A> => ({ ref })

export const fromHashSet = <A>(hashSet: HashSet.HashSet<A>): Effect.Effect<TxHashSet<A>> =>
  Effect.gen(function*() {
    const ref = yield* TxRef.make(hashSet)
    return makeTxHashSet(ref)
  })

export const fromIterable = <A>(values: Iterable<A>): Effect.Effect<TxHashSet<A>> =>
  Effect.gen(function*() {
    const hashSet = HashSet.fromIterable(values)
    const ref = yield* TxRef.make(hashSet)
    return makeTxHashSet(ref)
  })
"#;

const TXQUEUE_PARENT_TS: &str = r#"import * as Effect from "./Effect.ts"
import * as TxRef from "./TxRef.ts"

export interface TxPriorityQueue<A> {
  readonly ref: TxRef.TxRef<Array<A>>
  readonly ord: (a: A, b: A) => number
}

const mergeSorted = <A>(chunk: Array<A>, sorted: Array<A>, ord: (a: A, b: A) => number): Array<A> =>
  chunk.concat(sorted).sort(ord)

export const offerAll = <A>(self: TxPriorityQueue<A>, values: Iterable<A>): Effect.Effect<void> =>
  TxRef.update(self.ref, (chunk) => mergeSorted(chunk, Array.from(values).sort(self.ord), self.ord))
"#;

const TXHASHMAP_FIXED_TS: &str = r#"import * as Effect from "./Effect.ts"
import * as HashMap from "./HashMap.ts"
import * as TxRef from "./TxRef.ts"

export interface TxHashMap<K, V> {
  readonly ref: TxRef.TxRef<HashMap.HashMap<K, V>>
}

const makeTxHashMap = <K, V>(ref: TxRef.TxRef<HashMap.HashMap<K, V>>): TxHashMap<K, V> => ({ ref })

export const fromHashMap = <K, V>(hashMap: HashMap.HashMap<K, V>): Effect.Effect<TxHashMap<K, V>> =>
  Effect.gen(function*() {
    const ref = yield* TxRef.make(hashMap)
    return makeTxHashMap(ref)
  })

export const fromIterable = <K, V>(entries: Iterable<readonly [K, V]>): Effect.Effect<TxHashMap<K, V>> => {
  const hashMap = HashMap.fromIterable(entries)
  return Effect.gen(function*() {
    const ref = yield* TxRef.make(hashMap)
    return makeTxHashMap(ref)
  })
}

export const removeMany = <K, V>(self: TxHashMap<K, V>, keys: Iterable<K>): Effect.Effect<void> => {
  const snapshot = Array.from(keys)
  return TxRef.update(self.ref, (map) => HashMap.removeMany(map, snapshot))
}

export const setMany = <K, V>(self: TxHashMap<K, V>, entries: Iterable<readonly [K, V]>): Effect.Effect<void> => {
  const snapshot = Array.from(entries)
  return TxRef.update(self.ref, (map) => HashMap.setMany(map, snapshot))
}
"#;

const TXHASHSET_FIXED_TS: &str = r#"import * as Effect from "./Effect.ts"
import * as HashSet from "./HashSet.ts"
import * as TxRef from "./TxRef.ts"

export interface TxHashSet<A> {
  readonly ref: TxRef.TxRef<HashSet.HashSet<A>>
}

const makeTxHashSet = <A>(ref: TxRef.TxRef<HashSet.HashSet<A>>): TxHashSet<A> => ({ ref })

export const fromHashSet = <A>(hashSet: HashSet.HashSet<A>): Effect.Effect<TxHashSet<A>> =>
  Effect.gen(function*() {
    const ref = yield* TxRef.make(hashSet)
    return makeTxHashSet(ref)
  })

export const fromIterable = <A>(values: Iterable<A>): Effect.Effect<TxHashSet<A>> => {
  const hashSet = HashSet.fromIterable(values)
  return Effect.gen(function*() {
    const ref = yield* TxRef.make(hashSet)
    return makeTxHashSet(ref)
  })
}
"#;

const TXQUEUE_FIXED_TS: &str = r#"import * as Effect from "./Effect.ts"
import * as TxRef from "./TxRef.ts"

export interface TxPriorityQueue<A> {
  readonly ref: TxRef.TxRef<Array<A>>
  readonly ord: (a: A, b: A) => number
}

const mergeSorted = <A>(chunk: Array<A>, sorted: Array<A>, ord: (a: A, b: A) => number): Array<A> =>
  chunk.concat(sorted).sort(ord)

export const offerAll = <A>(self: TxPriorityQueue<A>, values: Iterable<A>): Effect.Effect<void> => {
  const sorted = Array.from(values).sort(self.ord)
  return TxRef.update(self.ref, (chunk) => mergeSorted(chunk, sorted, self.ord))
}
"#;

fn write_suite(dir: &std::path::Path, map_ts: &str, set_ts: &str, queue_ts: &str) {
    write(dir, "package.json", PKG_JSON);
    write(dir, "tsconfig.json", TSCONFIG_JSON);
    write(dir, "src/Effect.ts", EFFECT_TS);
    write(dir, "src/HashMap.ts", HASHMAP_TS);
    write(dir, "src/HashSet.ts", HASHSET_TS);
    write(dir, "src/TxRef.ts", TXREF_TS);
    write(dir, "src/TxHashMap.ts", map_ts);
    write(dir, "src/TxHashSet.ts", set_ts);
    write(dir, "src/TxPriorityQueue.ts", queue_ts);
}

fn rename_all(text: &str) -> String {
    let pairs = [
        ("TxPriorityQueue", "CellHeap"),
        ("TxHashMap", "CellDict"),
        ("TxHashSet", "CellBag"),
        ("TxRef", "Vault"),
        ("HashMap", "Dict"),
        ("HashSet", "Bag"),
        ("Effect", "Workflow"),
        ("makeTxHashMap", "wrapDict"),
        ("makeTxHashSet", "wrapBag"),
        ("fromHashMap", "ofDict"),
        ("fromHashSet", "ofBag"),
        ("fromIterable", "ofSeq"),
        ("removeMany", "dropAll"),
        ("setMany", "putAll"),
        ("offerAll", "enqueueBatch"),
        ("mergeSorted", "combineOrdered"),
        ("clearTransaction", "resetJournal"),
        ("update", "alter"),
        ("modify", "mutate"),
        ("snapshot", "copied"),
        ("sorted", "ordered"),
        ("entries", "pairs"),
        ("keys", "ids"),
        ("values", "items"),
        ("chunk", "buf"),
        ("self", "target"),
        ("ref", "slot"),
        ("ord", "cmp"),
    ];
    let mut out = text.to_string();
    for (from, to) in pairs {
        out = replace_word(&out, from, to);
    }
    out
}

fn replace_word(text: &str, from: &str, to: &str) -> String {
    let bytes = text.as_bytes();
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'$';
    let mut out = String::with_capacity(text.len());
    let mut last = 0usize;
    for (idx, _) in text.match_indices(from) {
        if idx < last {
            continue;
        }
        let left_ok = idx == 0 || !is_id(bytes[idx - 1]);
        let right = idx + from.len();
        let right_ok = right == bytes.len() || !is_id(bytes[right]);
        if left_ok && right_ok {
            out.push_str(&text[last..idx]);
            out.push_str(to);
            last = right;
        }
    }
    out.push_str(&text[last..]);
    out
}

fn mutate_patch_helper(program: &slopzero::model::Program, clean_patch: &Patch, helper_path: &RepoPath, from: &str, to: &str) -> Patch {
    let applied = clean_patch.apply(&program.snapshot).unwrap();
    let mut files: Vec<(String, String)> = applied
        .texts()
        .map(|(p, t)| {
            if p == helper_path {
                let mutated = t.replace(from, to);
                assert_ne!(mutated, t.as_ref(), "mutation `{from}` -> `{to}` must alter helper");
                (p.as_str().to_string(), mutated)
            } else {
                (p.as_str().to_string(), t.as_ref().to_string())
            }
        })
        .collect();
    files.sort_by(|a, b| a.0.cmp(&b.0));
    let refs: Vec<(&str, &str)> = files.iter().map(|(p, t)| (p.as_str(), t.as_str())).collect();
    let snap = Snapshot::from_texts(&refs);
    Patch::between(&program.snapshot, &snap).unwrap()
}

#[test]
fn effect_shape_parent_proves_1712_of_6270_and_default_cli_roundtrips_with_determinism() {
    let td = TempDir::new().unwrap();
    write_suite(td.path(), TXHASHMAP_PARENT_TS, TXHASHSET_PARENT_TS, TXQUEUE_PARENT_TS);

    // 1. Study oracle exact breakdown: 1,712 / 6,270 = 168 + 28 + 200 + 1,232 + 84.
    let doc = run_proof_study(td.path(), "retry-input", None);
    let cases = doc["cases"].as_array().expect("cases array");
    assert_eq!(cases.len(), 1, "cases: {cases:?}");
    let case = &cases[0];
    assert_eq!(case["status"], "witness");
    let info = &case["interactive"];
    assert_eq!(info["total_failures"], 1_712);
    assert_eq!(info["total_comparisons"], 6_270);
    assert_eq!(info["by_op"]["construct-map"]["failures"], 168);
    assert_eq!(info["by_op"]["construct-map"]["comparisons"], 510);
    assert_eq!(info["by_op"]["construct-set"]["failures"], 28);
    assert_eq!(info["by_op"]["construct-set"]["comparisons"], 90);
    assert_eq!(info["by_op"]["remove-keys"]["failures"], 200);
    assert_eq!(info["by_op"]["remove-keys"]["comparisons"], 810);
    assert_eq!(info["by_op"]["put-entries"]["failures"], 1_232);
    assert_eq!(info["by_op"]["put-entries"]["comparisons"], 4_590);
    assert_eq!(info["by_op"]["offer-sorted"]["failures"], 84);
    assert_eq!(info["by_op"]["offer-sorted"]["comparisons"], 270);

    // Shortest witness: construct-map, generator yielding [0, 0], commits [2, 2] vs expected [0, 2].
    let sw = &info["shortest_witness"];
    assert_eq!(sw["op"], "construct-map");
    assert_eq!(sw["retries"], 1);
    assert_eq!(sw["one_shot"], true);
    assert_eq!(sw["seed"], 0);
    assert_eq!(sw["input"], serde_json::json!([0]));
    assert_eq!(sw["actual"], serde_json::json!([2, 2]));
    assert_eq!(sw["expected"], serde_json::json!([0, 2]));

    // 2. Default CLI (`slopzero --format json`, zero extra flags) emits P1 `exhausted-retry-input`
    //    and matches identically across text, JSON, SARIF, HTML, compact HTML, and 1 vs 4 threads.
    let (exit, findings) = default_cli_proof_findings(td.path(), "exhausted-retry-input", None);
    assert_eq!(exit, 1);
    assert_eq!(findings.len(), 1, "{findings:?}");
    assert_eq!(findings[0]["priority"], "P1");
    assert_eq!(findings[0]["path"], "src/TxHashMap.ts");
    assert!(findings[0]["message"].as_str().unwrap().contains("1712 / 6270"));
    assert_default_cli_proof_rule_roundtrip(td.path(), "exhausted-retry-input", None);
}

#[test]
fn effect_shape_fix_and_safe_shallow_copy_prove_0_of_6270_and_emit_zero_cli_findings() {
    let td = TempDir::new().unwrap();
    write_suite(td.path(), TXHASHMAP_FIXED_TS, TXHASHSET_FIXED_TS, TXQUEUE_FIXED_TS);

    let doc = run_proof_study(td.path(), "retry-input", None);
    let cases = doc["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 1);
    assert_eq!(cases[0]["status"], "exhaustive_within_scope");
    assert_eq!(cases[0]["interactive"]["total_failures"], 0);
    assert_eq!(cases[0]["interactive"]["total_comparisons"], 6_270);

    let (_, findings) = default_cli_proof_findings(td.path(), "exhausted-retry-input", None);
    assert!(findings.is_empty(), "fixed code must emit 0 CLI findings: {findings:?}");

    // Safe shallow-copy control (`Array.from(keys).slice()`, renamed local `preloaded`).
    let td_safe = TempDir::new().unwrap();
    let safe_map = TXHASHMAP_FIXED_TS
        .replace("const snapshot = Array.from(keys)", "const preloaded = Array.from(keys).slice()")
        .replace("HashMap.removeMany(map, snapshot)", "HashMap.removeMany(map, preloaded)");
    write_suite(td_safe.path(), &safe_map, TXHASHSET_FIXED_TS, TXQUEUE_FIXED_TS);

    let safe_doc = run_proof_study(td_safe.path(), "retry-input", None);
    assert_eq!(safe_doc["cases"][0]["status"], "exhaustive_within_scope");
    assert_eq!(safe_doc["cases"][0]["interactive"]["total_failures"], 0);
    let (_, safe_findings) = default_cli_proof_findings(td_safe.path(), "exhausted-retry-input", None);
    assert!(safe_findings.is_empty());
}

#[test]
fn partial_mutations_catch_exact_200_removal_only_and_84_queue_only_failures() {
    // 1. Only removal left lazy inside callback -> exact 200 / 6,270 failures.
    let td_rem = TempDir::new().unwrap();
    let lazy_rem_map = TXHASHMAP_FIXED_TS.replace(
        "{\n  const snapshot = Array.from(keys)\n  return TxRef.update(self.ref, (map) => HashMap.removeMany(map, snapshot))\n}",
        "TxRef.update(self.ref, (map) => HashMap.removeMany(map, keys))",
    );
    write_suite(td_rem.path(), &lazy_rem_map, TXHASHSET_FIXED_TS, TXQUEUE_FIXED_TS);
    let doc_rem = run_proof_study(td_rem.path(), "retry-input", None);
    assert_eq!(doc_rem["cases"][0]["status"], "witness");
    assert_eq!(doc_rem["cases"][0]["interactive"]["total_failures"], 200);
    assert_eq!(doc_rem["cases"][0]["interactive"]["total_comparisons"], 6_270);
    let (exit_rem, f_rem) = default_cli_proof_findings(td_rem.path(), "exhausted-retry-input", None);
    assert_eq!(exit_rem, 1);
    assert_eq!(f_rem.len(), 1);

    // 2. Only priority-queue sorted snapshot delayed into callback -> exact 84 / 6,270 failures.
    let td_q = TempDir::new().unwrap();
    write_suite(td_q.path(), TXHASHMAP_FIXED_TS, TXHASHSET_FIXED_TS, TXQUEUE_PARENT_TS);
    let doc_q = run_proof_study(td_q.path(), "retry-input", None);
    assert_eq!(doc_q["cases"][0]["status"], "witness");
    assert_eq!(doc_q["cases"][0]["interactive"]["total_failures"], 84);
    assert_eq!(doc_q["cases"][0]["interactive"]["total_comparisons"], 6_270);
    let (exit_q, f_q) = default_cli_proof_findings(td_q.path(), "exhausted-retry-input", None);
    assert_eq!(exit_q, 1);
    assert_eq!(f_q.len(), 1);
}

#[test]
fn renamed_tree_matches_exact_prover_counts_and_4_file_dual_oracle_refactor() {
    let eff_r = rename_all(EFFECT_TS);
    let hm_r = rename_all(HASHMAP_TS);
    let hs_r = rename_all(HASHSET_TS);
    let ref_r = rename_all(TXREF_TS);
    let map_parent_r = rename_all(TXHASHMAP_PARENT_TS);
    let set_parent_r = rename_all(TXHASHSET_PARENT_TS);
    let q_parent_r = rename_all(TXQUEUE_PARENT_TS);
    let map_fixed_r = rename_all(TXHASHMAP_FIXED_TS);
    let set_fixed_r = rename_all(TXHASHSET_FIXED_TS);
    let q_fixed_r = rename_all(TXQUEUE_FIXED_TS);

    // 1. Renamed parent -> exact 1,712 / 6,270!
    let td_p = TempDir::new().unwrap();
    write(td_p.path(), "package.json", PKG_JSON);
    write(td_p.path(), "tsconfig.json", TSCONFIG_JSON);
    write(td_p.path(), "src/Workflow.ts", &eff_r);
    write(td_p.path(), "src/Dict.ts", &hm_r);
    write(td_p.path(), "src/Bag.ts", &hs_r);
    write(td_p.path(), "src/Vault.ts", &ref_r);
    write(td_p.path(), "src/CellDict.ts", &map_parent_r);
    write(td_p.path(), "src/CellBag.ts", &set_parent_r);
    write(td_p.path(), "src/CellHeap.ts", &q_parent_r);

    let doc_p = run_proof_study(td_p.path(), "retry-input", None);
    assert_eq!(doc_p["cases"][0]["status"], "witness");
    assert_eq!(doc_p["cases"][0]["interactive"]["total_failures"], 1_712);
    assert_eq!(doc_p["cases"][0]["interactive"]["total_comparisons"], 6_270);

    // 2. Renamed fixed -> 0 / 6,270 AND passes 4-file Judge + 800-trace independent symbolic oracle!
    let fixed_files = [
        ("package.json", PKG_JSON),
        ("tsconfig.json", TSCONFIG_JSON),
        ("src/Workflow.ts", eff_r.as_str()),
        ("src/Dict.ts", hm_r.as_str()),
        ("src/Bag.ts", hs_r.as_str()),
        ("src/Vault.ts", ref_r.as_str()),
        ("src/CellDict.ts", map_fixed_r.as_str()),
        ("src/CellBag.ts", set_fixed_r.as_str()),
        ("src/CellHeap.ts", q_fixed_r.as_str()),
    ];
    let snap = Snapshot::from_texts(&fixed_files);
    let policy = Policy::load(&snap, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
    let analysis = program::analyze(&snap, &policy).unwrap();

    let groups = detect_retry_snapshot_groups(&analysis.program);
    assert_eq!(groups.len(), 1);
    let g = &groups[0];
    let plan = synthesize_retry_snapshot_plan(&analysis.program, g).expect("renamed fixed tree must synthesize 4-file refactor");
    let clean_patch = build_retry_snapshot_patch(&analysis.program, &plan).unwrap();
    assert_eq!(clean_patch.files.len(), 4);

    let clean = judge_and_verify_retry_snapshot(&analysis.program, &policy, analysis.findings.clone(), &clean_patch).unwrap();
    assert!(clean.passed(), "renamed clean verdict failed: {clean:?}");
    assert_eq!(clean.symbolic, Ok(RetrySnapshotVerification { total_traces: 800, constructors: 2, batch_updates: 3, modified_files: 3 }));

    // Applying the 4-file refactor keeps 0 `exhausted-retry-input` failures and is idempotent!
    let refactored_snap = clean_patch.apply(&analysis.program.snapshot).unwrap();
    let td_ref = TempDir::new().unwrap();
    for (p, t) in refactored_snap.texts() {
        write(td_ref.path(), p.as_str(), t);
    }
    let ref_doc = run_proof_study(td_ref.path(), "retry-input", None);
    assert_eq!(ref_doc["cases"][0]["status"], "exhaustive_within_scope");
    assert_eq!(ref_doc["cases"][0]["interactive"]["total_failures"], 0);
    let (_, ref_findings) = default_cli_proof_findings(td_ref.path(), "exhausted-retry-input", None);
    assert!(ref_findings.is_empty());

    let ref_analysis = program::analyze(&refactored_snap, &policy).unwrap();
    assert!(detect_retry_snapshot_groups(&ref_analysis.program).is_empty(), "renamed refactor must be idempotent");

    // Same-type `snapshot.slice(1)` on renamed tree -> 0 Judge regressions, exact 351/800 caught!
    let drop_patch =
        mutate_patch_helper(&analysis.program, &clean_patch, &g.helper_path, "apply(state, snapshot)", "apply(state, snapshot.slice(1))");
    let drop = judge_and_verify_retry_snapshot(&analysis.program, &policy, analysis.findings.clone(), &drop_patch).unwrap();
    assert!(drop.judge_regressions.is_empty());
    assert!(!drop.composed_ok);
    assert!(matches!(drop.symbolic, Err(RetrySnapshotProofError::TraceMismatch { diffs: 351, total_traces: 800, .. })));

    // Same-type `snapshot.slice().reverse()` on renamed tree -> 0 Judge regressions, exact 234/800 caught!
    let swap_patch = mutate_patch_helper(
        &analysis.program,
        &clean_patch,
        &g.helper_path,
        "apply(state, snapshot)",
        "apply(state, snapshot.slice().reverse())",
    );
    let swap = judge_and_verify_retry_snapshot(&analysis.program, &policy, analysis.findings.clone(), &swap_patch).unwrap();
    assert!(swap.judge_regressions.is_empty());
    assert!(!swap.composed_ok);
    match swap.symbolic {
        Err(RetrySnapshotProofError::TraceMismatch { diffs, total_traces, by_kind, .. }) => {
            assert_eq!(diffs, 234);
            assert_eq!(total_traces, 800);
            assert_eq!(by_kind[&RetrySnapshotSiteKind::Keys], (72, 160));
            assert_eq!(by_kind[&RetrySnapshotSiteKind::Pairs], (72, 160));
            assert_eq!(by_kind[&RetrySnapshotSiteKind::Sorted], (90, 160));
        }
        other => panic!("expected TraceMismatch(234/800), got {other:?}"),
    }

    // Type-invalid `false` on renamed tree -> blocked by Judge (TS2345 + TS6133) AND independent verifier!
    let bad_patch = mutate_patch_helper(&analysis.program, &clean_patch, &g.helper_path, "apply(state, snapshot)", "apply(state, false)");
    let bad = judge_and_verify_retry_snapshot(&analysis.program, &policy, analysis.findings.clone(), &bad_patch).unwrap();
    assert!(
        bad.judge_regressions.iter().any(|(_, m)| m.contains("TS2345")) && bad.judge_regressions.iter().any(|(_, m)| m.contains("TS6133")),
        "Judge must block `false` on renamed tree: {:?}",
        bad.judge_regressions
    );
    assert!(!bad.composed_ok);
    assert!(matches!(bad.symbolic, Err(RetrySnapshotProofError::OutsideHelperGrammar { .. })));

    // Parent unrepaired tree MUST strictly refuse equivalence refactor.
    let parent_files = [
        ("package.json", PKG_JSON),
        ("tsconfig.json", TSCONFIG_JSON),
        ("src/Workflow.ts", eff_r.as_str()),
        ("src/Dict.ts", hm_r.as_str()),
        ("src/Bag.ts", hs_r.as_str()),
        ("src/Vault.ts", ref_r.as_str()),
        ("src/CellDict.ts", map_parent_r.as_str()),
        ("src/CellBag.ts", set_parent_r.as_str()),
        ("src/CellHeap.ts", q_parent_r.as_str()),
    ];
    let p_snap = Snapshot::from_texts(&parent_files);
    let p_analysis = program::analyze(&p_snap, &policy).unwrap();
    assert!(detect_retry_snapshot_groups(&p_analysis.program).is_empty());
}

#[test]
fn fresh_factory_incremental_iterator_non_retried_and_shadowed_controls_emit_zero_findings() {
    // 1. Fresh-iterator factory `() => Iterable<K>` allocates a fresh iterator on every retry -> Unknown, 0 CLI findings.
    let td_factory = TempDir::new().unwrap();
    write(td_factory.path(), "package.json", PKG_JSON);
    write(td_factory.path(), "tsconfig.json", TSCONFIG_JSON);
    write(td_factory.path(), "src/Effect.ts", EFFECT_TS);
    write(td_factory.path(), "src/HashMap.ts", HASHMAP_TS);
    write(td_factory.path(), "src/TxRef.ts", TXREF_TS);
    write(
        td_factory.path(),
        "src/FactoryTx.ts",
        r#"import * as Effect from "./Effect.ts"
import * as HashMap from "./HashMap.ts"
import * as TxRef from "./TxRef.ts"

export interface TxDict<K, V> {
  readonly ref: TxRef.TxRef<HashMap.HashMap<K, V>>
}

export const removeFromFactory = <K, V>(self: TxDict<K, V>, makeKeys: () => Iterable<K>): Effect.Effect<void> =>
  TxRef.update(self.ref, (map) => HashMap.removeMany(map, makeKeys()))
"#,
    );
    let doc_f = run_proof_study(td_factory.path(), "retry-input", None);
    assert_eq!(doc_f["cases"][0]["status"], "unknown");
    let (_, f_factory) = default_cli_proof_findings(td_factory.path(), "exhausted-retry-input", None);
    assert!(f_factory.is_empty(), "fresh factory must emit 0 CLI findings: {f_factory:?}");

    // 2. Intentional incremental `Iterator<K>` / `.next()` consumption -> Unknown, 0 CLI findings.
    let td_cursor = TempDir::new().unwrap();
    write(td_cursor.path(), "package.json", PKG_JSON);
    write(td_cursor.path(), "tsconfig.json", TSCONFIG_JSON);
    write(td_cursor.path(), "src/Effect.ts", EFFECT_TS);
    write(td_cursor.path(), "src/HashMap.ts", HASHMAP_TS);
    write(td_cursor.path(), "src/TxRef.ts", TXREF_TS);
    write(
        td_cursor.path(),
        "src/CursorTx.ts",
        r#"import * as Effect from "./Effect.ts"
import * as HashMap from "./HashMap.ts"
import * as TxRef from "./TxRef.ts"

export interface TxDict<K, V> {
  readonly ref: TxRef.TxRef<HashMap.HashMap<K, V>>
}

export const pullOne = <K, V>(self: TxDict<K, V>, cursor: Iterator<K>): Effect.Effect<void> =>
  TxRef.update(self.ref, (map) => {
    const step = cursor.next()
    return step.done ? map : HashMap.removeMany(map, [step.value])
  })
"#,
    );
    let doc_c = run_proof_study(td_cursor.path(), "retry-input", None);
    assert_eq!(doc_c["cases"][0]["status"], "unknown");
    let (_, f_cursor) = default_cli_proof_findings(td_cursor.path(), "exhausted-retry-input", None);
    assert!(f_cursor.is_empty(), "incremental cursor must emit 0 CLI findings: {f_cursor:?}");

    // 3. Non-retried plain synchronous function consuming Iterable<T> -> 0 cases, 0 CLI findings.
    let td_sync = TempDir::new().unwrap();
    write(td_sync.path(), "package.json", r#"{"name":"sync-only","private":true,"type":"module"}"#);
    write(
        td_sync.path(),
        "src/sync.ts",
        r#"export function sumAll(values: Iterable<number>): number {
  let total = 0
  for (const v of values) {
    total += v
  }
  return total
}
"#,
    );
    let doc_s = run_proof_study(td_sync.path(), "retry-input", None);
    assert!(doc_s["cases"].as_array().unwrap().is_empty());
    let (_, f_sync) = default_cli_proof_findings(td_sync.path(), "exhausted-retry-input", None);
    assert!(f_sync.is_empty());

    // 4. Shadowed intrinsic `const Array = ...` -> Unknown, 0 CLI findings.
    let td_shadow = TempDir::new().unwrap();
    write(td_shadow.path(), "package.json", PKG_JSON);
    write(td_shadow.path(), "tsconfig.json", TSCONFIG_JSON);
    write(td_shadow.path(), "src/Effect.ts", EFFECT_TS);
    write(td_shadow.path(), "src/HashMap.ts", HASHMAP_TS);
    write(td_shadow.path(), "src/TxRef.ts", TXREF_TS);
    let shadowed = format!("const Array = {{ from: <T>(x: Iterable<T>) => [...x] }}\n{TXHASHMAP_PARENT_TS}");
    write(td_shadow.path(), "src/TxHashMap.ts", &shadowed);
    let doc_sh = run_proof_study(td_shadow.path(), "retry-input", None);
    assert_eq!(doc_sh["cases"][0]["status"], "unknown");
    let (_, f_sh) = default_cli_proof_findings(td_shadow.path(), "exhausted-retry-input", None);
    assert!(f_sh.is_empty());
}
