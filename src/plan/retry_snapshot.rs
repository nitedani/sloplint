//! Planner solver (`ConsolidateRetrySnapshot`) and dual-oracle certification harness for
//! retried-transaction eager snapshot consolidation (`retry_snapshot`).
//!
//! Strictly separates behavioral bug-fixing from equivalence refactoring: refuses consolidation
//! whenever ANY site in the candidate family still consumes an `Iterable` lazily inside a retried
//! callback/generator. When all sites already snapshot eagerly before the retry boundary,
//! consolidates batch updates through a private type-only-import leaf (`internal/updateSnapshot.ts`)
//! and delegates alpha-equivalent constructors to existing converters, verified by BOTH
//! `Judge::judge` (TS 7.1 + full rule suite) AND the independent 800-trace symbolic oracle.

use super::patch::Patch;
use super::recheck::Judge;
use super::{Edit, Generator, Move, MoveKind, PlanCx, Proof, Step, syntax};
use crate::config::Policy;
use crate::finding::Finding;
use crate::front::rewrite::retry_snapshot::{
    RetrySnapshotPlan, RetrySnapshotProofError, RetrySnapshotVerification, detect_retry_snapshot_groups, synthesize_retry_snapshot_plan,
    verify_composed_patch, verify_retry_snapshot_equivalence,
};
use crate::model::{FileId, Program, RepoPath};
use crate::snapshot::Snapshot;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

pub struct ConsolidateRetrySnapshot;

impl Generator for ConsolidateRetrySnapshot {
    fn seeds(&self, cx: &PlanCx) -> Vec<Move> {
        let program = cx.program;
        if cx.reported.is_empty() {
            return Vec::new();
        }

        let mut moves = Vec::new();
        for group in detect_retry_snapshot_groups(program) {
            if cx.budget.expired() {
                break;
            }
            let group_files: BTreeSet<FileId> = group.files.iter().copied().collect();
            let mut aims = Vec::new();
            for (aim, rep) in cx.reported.iter().enumerate() {
                let Some(fid) = program.file(&rep.finding.path) else { continue };
                if !group_files.contains(&fid) {
                    continue;
                }
                let rs = &program.files[fid].retry_snapshot;
                let overlaps_site =
                    rs.constructors.iter().any(|c| spans_overlap(c.arrow_span, (rep.finding.span.start, rep.finding.span.end)))
                        || rs.batch_updates.iter().any(|b| spans_overlap(b.arrow_span, (rep.finding.span.start, rep.finding.span.end)));
                if overlaps_site {
                    aims.push(aim);
                }
            }
            if aims.is_empty() {
                continue;
            }

            let Some(plan) = synthesize_retry_snapshot_plan(program, &group) else {
                continue;
            };

            let mut edits = Vec::with_capacity(plan.candidate.edits.len() + 1);
            let mut first_at = None;
            let mut valid = true;
            for rep in plan.candidate.edits {
                let Some(src) = program.snapshot.text(&program.files[rep.file].path) else {
                    valid = false;
                    break;
                };
                let span = syntax::span(src, rep.start as usize..rep.end as usize);
                if first_at.is_none() {
                    first_at = Some((rep.file, span));
                }
                edits.push(Edit::Rewrite { file: rep.file, span, text: rep.text });
            }
            if !valid {
                continue;
            }
            let (helper_path, helper_text) = plan.created_file;
            edits.push(Edit::Create { path: helper_path, text: helper_text });

            moves.push(Move {
                kind: MoveKind::CleanArchitecture,
                edits,
                aims,
                proof: Proof::Semantic { strategy: plan.candidate.strategy, cascading: plan.candidate.cascading },
                steps: vec![Step { text: plan.candidate.step, at: first_at }],
                text: plan.candidate.text,
            });
        }
        moves
    }
}

fn spans_overlap(a: (u32, u32), b: (u32, u32)) -> bool {
    a.0 < b.1 && b.0 < a.1
}

/// Combined verdict from BOTH `Judge::judge` (TS 7.1 + full rule suite) AND the independent
/// 800-trace symbolic equivalence oracle on the exact same materialized `Patch` bytes.
#[derive(Debug)]
pub struct DualOracleVerdict {
    pub judge_regressions: Vec<(RepoPath, String)>,
    pub symbolic: Result<RetrySnapshotVerification, RetrySnapshotProofError>,
    pub composed_ok: bool,
}

impl DualOracleVerdict {
    pub fn passed(&self) -> bool {
        self.judge_regressions.is_empty() && self.symbolic.is_ok() && self.composed_ok
    }
}

/// Materialize a `RetrySnapshotPlan` into an exact in-memory `Patch` against `program.snapshot`.
pub fn build_retry_snapshot_patch(program: &Program, plan: &RetrySnapshotPlan) -> Option<Patch> {
    let mut files: Vec<(String, String)> = program
        .snapshot
        .texts()
        .map(|(p, t)| {
            if let Some(fid) = program.file(p)
                && let Some(after) = plan.modified_after.get(&fid)
            {
                (p.as_str().to_string(), after.as_ref().to_string())
            } else {
                (p.as_str().to_string(), t.as_ref().to_string())
            }
        })
        .collect();
    files.push((plan.created_file.0.as_str().to_string(), plan.created_file.1.clone()));
    files.sort_by(|a, b| a.0.cmp(&b.0));
    let refs: Vec<(&str, &str)> = files.iter().map(|(p, t)| (p.as_str(), t.as_str())).collect();
    let after_snap = Snapshot::from_texts(&refs);
    Patch::between(&program.snapshot, &after_snap).ok()
}

/// Run BOTH `Judge::judge` AND the independent 800-trace symbolic equivalence verifier on `patch`.
pub fn judge_and_verify_retry_snapshot(
    program: &Program,
    policy: &Policy,
    baseline: Vec<Finding>,
    patch: &Patch,
) -> Option<DualOracleVerdict> {
    let judge = Judge::at(program, policy, baseline);
    let judged = judge.judge(patch).ok()?;
    let composed_ok = verify_composed_patch(program, patch);

    let mut created_helper: Option<(RepoPath, String)> = None;
    let mut modified_after: BTreeMap<FileId, Arc<str>> = BTreeMap::new();
    for change in &patch.files {
        let Some(after) = &change.after else { continue };
        match program.file(&change.path) {
            Some(fid) => {
                modified_after.insert(fid, Arc::clone(after));
            }
            None => {
                created_helper = Some((change.path.clone(), after.as_ref().to_string()));
            }
        }
    }

    let symbolic = match created_helper {
        Some((ref hpath, ref htext)) => verify_retry_snapshot_equivalence(program, hpath, htext, &modified_after),
        None => Err(RetrySnapshotProofError::NoSitesVerified),
    };

    Some(DualOracleVerdict { judge_regressions: judged.regressions, symbolic, composed_ok })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::Filters;
    use crate::front::rewrite::retry_snapshot::{detect_retry_snapshot_groups, synthesize_retry_snapshot_plan};
    use crate::model::RetrySnapshotSiteKind;
    use crate::program;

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

    const EFFECT_STUB_TS: &str = r#"export interface Effect<A> {
  readonly _A: () => A
}

export const gen = <A>(body: () => Generator<Effect<any>, A, any>): Effect<A> => ({
  _A: () => body().next().value as A
})
"#;

    const HASHMAP_STUB_TS: &str = r#"export interface HashMap<K, V> {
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

    const HASHSET_STUB_TS: &str = r#"export interface HashSet<A> {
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

    fn mutate_patch_helper(program: &Program, clean_patch: &Patch, helper_path: &RepoPath, from: &str, to: &str) -> Patch {
        let applied = clean_patch.apply(&program.snapshot).unwrap();
        let mut files: Vec<(String, String)> = applied
            .texts()
            .map(|(p, t)| {
                if p == helper_path {
                    let mutated = t.replace(from, to);
                    assert_ne!(mutated, t.as_ref(), "mutation `{from}` -> `{to}` must change helper");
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
    fn dual_oracle_certifies_clean_4_file_refactor_and_catches_slice1_351_reverse_234_and_false_judge() {
        let files = [
            ("package.json", PKG_JSON),
            ("tsconfig.json", TSCONFIG_JSON),
            ("src/Effect.ts", EFFECT_STUB_TS),
            ("src/HashMap.ts", HASHMAP_STUB_TS),
            ("src/HashSet.ts", HASHSET_STUB_TS),
            ("src/TxRef.ts", TXREF_TS),
            ("src/TxHashMap.ts", TXHASHMAP_FIXED_TS),
            ("src/TxHashSet.ts", TXHASHSET_FIXED_TS),
            ("src/TxPriorityQueue.ts", TXQUEUE_FIXED_TS),
        ];

        let snapshot = Snapshot::from_texts(&files);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let analysis = program::analyze(&snapshot, &policy).unwrap();

        let groups = detect_retry_snapshot_groups(&analysis.program);
        assert_eq!(groups.len(), 1);
        let g = &groups[0];
        assert_eq!(g.ctor_count, 2);
        assert_eq!(g.batch_count, 3);
        assert_eq!(g.helper_path.as_str(), "src/internal/updateSnapshot.ts");

        let plan = synthesize_retry_snapshot_plan(&analysis.program, g).expect("clean fixed tree must synthesize 4-file refactor");
        assert_eq!(plan.verification.total_traces, 800);
        assert_eq!(plan.verification.constructors, 2);
        assert_eq!(plan.verification.batch_updates, 3);
        assert_eq!(plan.verification.modified_files, 3);
        assert!(plan.created_file.1.starts_with("import type * as Cell from \"../TxRef.ts\""));

        let clean_patch = build_retry_snapshot_patch(&analysis.program, &plan).expect("build patch");
        assert_eq!(clean_patch.files.len(), 4, "expected 4-file patch (3 modified + 1 new private leaf)");

        // 1. Clean 4-file patch: 0 Judge regressions + 0/800 trace diffs.
        let clean_verdict =
            judge_and_verify_retry_snapshot(&analysis.program, &policy, analysis.findings.clone(), &clean_patch).expect("dual oracle runs");
        assert!(clean_verdict.judge_regressions.is_empty(), "Judge regressions: {:?}", clean_verdict.judge_regressions);
        assert_eq!(
            clean_verdict.symbolic,
            Ok(RetrySnapshotVerification { total_traces: 800, constructors: 2, batch_updates: 3, modified_files: 3 })
        );
        assert!(clean_verdict.composed_ok);

        // Idempotence: re-analyzing the refactored snapshot yields 0 remaining groups to rewrite.
        let after_snap = clean_patch.apply(&analysis.program.snapshot).unwrap();
        let after_analysis = program::analyze(&after_snap, &policy).unwrap();
        assert!(detect_retry_snapshot_groups(&after_analysis.program).is_empty(), "refactor must be idempotent");

        // 2. Broken same-type `snapshot.slice(1)` mutation: 0 Judge regressions, CAUGHT with exact 351/800!
        let drop_patch = mutate_patch_helper(
            &analysis.program,
            &clean_patch,
            &g.helper_path,
            "apply(state, snapshot)",
            "apply(state, snapshot.slice(1))",
        );
        let drop_verdict = judge_and_verify_retry_snapshot(&analysis.program, &policy, analysis.findings.clone(), &drop_patch)
            .expect("dual oracle runs on slice(1)");
        assert!(
            drop_verdict.judge_regressions.is_empty(),
            "same-type slice(1) passes Judge, proving need for independent oracle: {:?}",
            drop_verdict.judge_regressions
        );
        assert!(!drop_verdict.composed_ok);
        match drop_verdict.symbolic {
            Err(RetrySnapshotProofError::TraceMismatch { diffs, total_traces, by_kind, .. }) => {
                assert_eq!(diffs, 351);
                assert_eq!(total_traces, 800);
                assert_eq!(by_kind[&RetrySnapshotSiteKind::Keys], (117, 160));
                assert_eq!(by_kind[&RetrySnapshotSiteKind::Pairs], (117, 160));
                assert_eq!(by_kind[&RetrySnapshotSiteKind::Sorted], (117, 160));
            }
            other => panic!("expected TraceMismatch(351/800), got {other:?}"),
        }

        // 3. Broken same-type `snapshot.slice().reverse()` mutation: 0 Judge regressions, CAUGHT with exact 234/800!
        let swap_patch = mutate_patch_helper(
            &analysis.program,
            &clean_patch,
            &g.helper_path,
            "apply(state, snapshot)",
            "apply(state, snapshot.slice().reverse())",
        );
        let swap_verdict = judge_and_verify_retry_snapshot(&analysis.program, &policy, analysis.findings.clone(), &swap_patch)
            .expect("dual oracle runs on reverse");
        assert!(swap_verdict.judge_regressions.is_empty(), "same-type reverse passes Judge: {:?}", swap_verdict.judge_regressions);
        assert!(!swap_verdict.composed_ok);
        match swap_verdict.symbolic {
            Err(RetrySnapshotProofError::TraceMismatch { diffs, total_traces, by_kind, .. }) => {
                assert_eq!(diffs, 234);
                assert_eq!(total_traces, 800);
                assert_eq!(by_kind[&RetrySnapshotSiteKind::Keys], (72, 160));
                assert_eq!(by_kind[&RetrySnapshotSiteKind::Pairs], (72, 160));
                assert_eq!(by_kind[&RetrySnapshotSiteKind::Sorted], (90, 160));
            }
            other => panic!("expected TraceMismatch(234/800), got {other:?}"),
        }

        // 4. Type-invalid `false` mutation: BLOCKED by Judge (TS2345 + TS6133) AND independent verifier!
        let false_patch =
            mutate_patch_helper(&analysis.program, &clean_patch, &g.helper_path, "apply(state, snapshot)", "apply(state, false)");
        let false_verdict = judge_and_verify_retry_snapshot(&analysis.program, &policy, analysis.findings.clone(), &false_patch)
            .expect("dual oracle runs on false");
        assert!(
            false_verdict.judge_regressions.iter().any(|(_, m)| m.contains("TS2345"))
                && false_verdict.judge_regressions.iter().any(|(_, m)| m.contains("TS6133")),
            "Judge must block `false` with TS2345 & TS6133: {:?}",
            false_verdict.judge_regressions
        );
        assert!(!false_verdict.composed_ok);
        assert!(matches!(false_verdict.symbolic, Err(RetrySnapshotProofError::OutsideHelperGrammar { .. })));

        // 5. Runtime import mutation & top-level side effect mutation rejected by independent verifier.
        let runtime_imp_patch =
            mutate_patch_helper(&analysis.program, &clean_patch, &g.helper_path, "import type * as Cell", "import * as Cell");
        let rt_verdict =
            judge_and_verify_retry_snapshot(&analysis.program, &policy, analysis.findings.clone(), &runtime_imp_patch).unwrap();
        assert!(matches!(rt_verdict.symbolic, Err(RetrySnapshotProofError::HelperRuntimeImport { .. })));
        assert!(!rt_verdict.composed_ok);

        let side_effect_patch = mutate_patch_helper(
            &analysis.program,
            &clean_patch,
            &g.helper_path,
            "export const updateSnapshot",
            "const __effect = 1\nexport const updateSnapshot",
        );
        let se_verdict =
            judge_and_verify_retry_snapshot(&analysis.program, &policy, analysis.findings.clone(), &side_effect_patch).unwrap();
        assert!(matches!(se_verdict.symbolic, Err(RetrySnapshotProofError::OutsideHelperGrammar { .. })));
        assert!(!se_verdict.composed_ok);
    }

    #[test]
    fn refuses_equivalence_refactor_on_unrepaired_lazy_parent() {
        let lazy_map = TXHASHMAP_FIXED_TS.replace(
            "  const snapshot = Array.from(keys)\n  return TxRef.update(self.ref, (map) => HashMap.removeMany(map, snapshot))",
            "  return TxRef.update(self.ref, (map) => HashMap.removeMany(map, keys))",
        );
        let files = [
            ("package.json", PKG_JSON),
            ("tsconfig.json", TSCONFIG_JSON),
            ("src/Effect.ts", EFFECT_STUB_TS),
            ("src/HashMap.ts", HASHMAP_STUB_TS),
            ("src/HashSet.ts", HASHSET_STUB_TS),
            ("src/TxRef.ts", TXREF_TS),
            ("src/TxHashMap.ts", lazy_map.as_str()),
            ("src/TxHashSet.ts", TXHASHSET_FIXED_TS),
            ("src/TxPriorityQueue.ts", TXQUEUE_FIXED_TS),
        ];
        let snapshot = Snapshot::from_texts(&files);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let analysis = program::analyze(&snapshot, &policy).unwrap();
        assert!(detect_retry_snapshot_groups(&analysis.program).is_empty(), "must refuse equivalence refactor when ANY site is lazy");
    }
}
