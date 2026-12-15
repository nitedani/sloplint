//! Pure Rust Exhaustive Retried-Transaction One-Shot Iterable Prover (`exhausted-retry-input`).
//!
//! Operates 100% on the parser-free `RetryInputProgramIr` produced by
//! `src/front/study_retry_input.rs`.
//!
//! Compares a one-shot generator/iterator against a repeatable sequence across `0..=2` retries,
//! batch lengths `0..=3`, and bounded initial collection states:
//! - Construct map: `1` initial state × `85` words over `4` pairs × `3` retries × `2` kinds = `510` (`168` lazy failures)
//! - Construct set: `1` initial state × `15` words over `2` values × `3` retries × `2` kinds = `90` (`28` lazy failures)
//! - Remove keys: `9` initial states × `15` words over `2` keys × `3` retries × `2` kinds = `810` (`200` lazy failures)
//! - Put entries: `9` initial states × `85` words over `4` pairs × `3` retries × `2` kinds = `4,590` (`1,232` lazy failures)
//! - Offer sorted: `3` initial states × `15` words over `2` values × `3` retries × `2` kinds = `270` (`84` lazy failures)
//!
//! Total full-suite domain: `6,270` comparisons (`1,712` parent failures -> `0` on eager snapshot).

use crate::front::study_retry_input::{self, RetryInputSite, RetryInputUnitIr, RetryOpKind, RetryOperationIr};
use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::collections::BTreeMap;

pub const MAX_RETRIES: usize = 2;
pub const MAX_WORD_LEN: usize = 3;
pub const CONSTRUCT_MAP_COMPARISONS: u64 = 510;
pub const CONSTRUCT_SET_COMPARISONS: u64 = 90;
pub const REMOVE_KEYS_COMPARISONS: u64 = 810;
pub const PUT_ENTRIES_COMPARISONS: u64 = 4_590;
pub const OFFER_SORTED_COMPARISONS: u64 = 270;
pub const FULL_SUITE_COMPARISONS: u64 = 6_270;

const MAX_CASES: usize = 64;

// ---------------------------------------------------------------------------
// Exact Finite Oracle
// ---------------------------------------------------------------------------

pub const fn alphabet_size(kind: RetryOpKind) -> usize {
    match kind {
        RetryOpKind::ConstructMap | RetryOpKind::PutEntries => 4,
        RetryOpKind::ConstructSet | RetryOpKind::RemoveKeys | RetryOpKind::OfferSorted => 2,
    }
}

pub const fn initial_state_count(kind: RetryOpKind) -> usize {
    match kind {
        RetryOpKind::ConstructMap | RetryOpKind::ConstructSet => 1,
        RetryOpKind::OfferSorted => 3,
        RetryOpKind::RemoveKeys | RetryOpKind::PutEntries => 9,
    }
}

/// Apply `op` starting from `seed` with the items in `input`.
/// Map cells encode `0`/`1` for values and `2` for absent. Set cells encode `0`/`1`.
/// Queue stores sorted element values.
pub fn apply_operation(kind: RetryOpKind, seed: usize, input: &[u8]) -> Vec<u8> {
    let mut vals = match kind {
        RetryOpKind::ConstructMap => vec![2, 2],
        RetryOpKind::ConstructSet => vec![0, 0],
        RetryOpKind::OfferSorted => {
            if seed == 0 {
                Vec::new()
            } else {
                vec![(seed - 1) as u8]
            }
        }
        RetryOpKind::RemoveKeys | RetryOpKind::PutEntries => vec![(seed % 3) as u8, (seed / 3) as u8],
    };

    for &v in input {
        match kind {
            RetryOpKind::ConstructMap | RetryOpKind::PutEntries => {
                vals[(v / 2) as usize] = v % 2;
            }
            RetryOpKind::ConstructSet => {
                vals[v as usize] = 1;
            }
            RetryOpKind::RemoveKeys => {
                vals[v as usize] = 2;
            }
            RetryOpKind::OfferSorted => {
                vals.push(v);
                vals.sort_unstable();
            }
        }
    }
    vals
}

fn enumerate_words(len: usize, alpha: usize) -> Vec<Vec<u8>> {
    let mut words = vec![Vec::with_capacity(len)];
    for _ in 0..len {
        let mut next = Vec::with_capacity(words.len() * alpha);
        for w in &words {
            for a in 0..alpha {
                let mut item = w.clone();
                item.push(a as u8);
                next.push(item);
            }
        }
        words = next;
    }
    words
}

// ---------------------------------------------------------------------------
// Proof Result Types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetryWitness {
    pub kind: RetryOpKind,
    pub fn_name: String,
    pub retries: usize,
    pub one_shot: bool,
    pub seed: usize,
    pub input: Vec<u8>,
    pub actual: Vec<u8>,
    pub expected: Vec<u8>,
}

impl RetryWitness {
    pub fn format_summary(&self) -> String {
        let input_desc = if matches!(self.kind, RetryOpKind::ConstructMap | RetryOpKind::PutEntries) {
            let pairs: Vec<String> = self.input.iter().map(|&v| format!("[{}, {}]", v / 2, v % 2)).collect();
            format!("[{}]", pairs.join(", "))
        } else {
            format!("{:?}", self.input)
        };
        format!(
            "{} retries={} one-shot={} seed={} input={} got={:?} expected={:?}",
            self.kind.slug(),
            self.retries,
            self.one_shot,
            self.seed,
            input_desc,
            self.actual,
            self.expected
        )
    }

    fn sort_key(&self) -> (usize, usize, u8, &[u8], usize, bool) {
        (self.retries, self.input.len(), self.kind.order(), self.input.as_slice(), self.seed, self.one_shot)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OperationProof {
    pub kind: RetryOpKind,
    pub fn_name: String,
    pub eager: bool,
    pub total_comparisons: u64,
    pub failing_comparisons: u64,
    pub shortest_witness: Option<RetryWitness>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnitProof {
    pub total_comparisons: u64,
    pub total_failures: u64,
    pub by_kind: BTreeMap<RetryOpKind, (u64, u64)>,
    pub operations: Vec<OperationProof>,
    pub shortest_witness: Option<(usize, RetryWitness)>,
}

pub fn prove_operation(op: &RetryOperationIr) -> OperationProof {
    let alpha = alphabet_size(op.kind);
    let seeds = initial_state_count(op.kind);
    let mut total_comparisons = 0u64;
    let mut failing_comparisons = 0u64;
    let mut shortest_witness: Option<RetryWitness> = None;

    for retries in 0..=MAX_RETRIES {
        for len in 0..=MAX_WORD_LEN {
            for w in enumerate_words(len, alpha) {
                for seed in 0..seeds {
                    for one_shot in [false, true] {
                        total_comparisons += 1;
                        let expected = apply_operation(op.kind, seed, &w);
                        let mut live: &[u8] = &w;
                        let mut actual = Vec::new();
                        for _attempt in 0..=retries {
                            actual = apply_operation(op.kind, seed, live);
                            if !op.eager && one_shot {
                                live = &[];
                            }
                        }
                        if actual != expected {
                            failing_comparisons += 1;
                            if shortest_witness.is_none() {
                                shortest_witness = Some(RetryWitness {
                                    kind: op.kind,
                                    fn_name: op.fn_name.clone(),
                                    retries,
                                    one_shot,
                                    seed,
                                    input: w.clone(),
                                    actual,
                                    expected,
                                });
                            }
                        }
                    }
                }
            }
        }
    }

    OperationProof { kind: op.kind, fn_name: op.fn_name.clone(), eager: op.eager, total_comparisons, failing_comparisons, shortest_witness }
}

pub fn prove_unit(unit: &RetryInputUnitIr) -> UnitProof {
    let mut total_comparisons = 0u64;
    let mut total_failures = 0u64;
    let mut by_kind: BTreeMap<RetryOpKind, (u64, u64)> = BTreeMap::new();
    let mut operations = Vec::with_capacity(unit.operations.len());
    let mut shortest_witness: Option<(usize, RetryWitness)> = None;

    for (idx, op) in unit.operations.iter().enumerate() {
        let proof = prove_operation(op);
        total_comparisons += proof.total_comparisons;
        total_failures += proof.failing_comparisons;
        let entry = by_kind.entry(op.kind).or_insert((0, 0));
        entry.0 += proof.failing_comparisons;
        entry.1 += proof.total_comparisons;

        if let Some(ref w) = proof.shortest_witness {
            let take = match &shortest_witness {
                None => true,
                Some((_, cur)) => w.sort_key() < cur.sort_key(),
            };
            if take {
                shortest_witness = Some((idx, w.clone()));
            }
        }
        operations.push(proof);
    }

    UnitProof { total_comparisons, total_failures, by_kind, operations, shortest_witness }
}

// ---------------------------------------------------------------------------
// Study Runner (`crate::study::retry_input::run`)
// ---------------------------------------------------------------------------

fn to_study_site(site: &RetryInputSite) -> StudySite {
    StudySite { path: site.path.clone(), line: site.line, column: site.column, label: site.label.clone(), excerpt: site.excerpt.clone() }
}

pub fn run(program: &Program, _base: Option<&Program>) -> Vec<StudyCase> {
    let ir = study_retry_input::extract_program(program);
    let mut cases = Vec::new();

    for unit in ir.units.into_iter().take(MAX_CASES) {
        let unit_id = if unit.package_dir.is_empty() { "root".to_string() } else { unit.package_dir.replace('/', "_") };

        if unit.operations.is_empty() {
            if !unit.unknown_reasons.is_empty() {
                cases.push(StudyCase {
                    study: "retry-input".to_string(),
                    id: format!("retry-input:{unit_id}:unknown"),
                    title: "Retried transaction iterable input".to_string(),
                    headline: "Abstained: iterable input uses a fresh factory, incremental iterator cursor, or unmodeled hazard"
                        .to_string(),
                    status: StudyStatus::Unknown,
                    scope: "0..=2 retries, batch lengths 0..=3, 1..=9 initial states, one-shot vs repeatable iterable".to_string(),
                    assumptions: vec![
                        "Transactional rollback clears journal writes while retaining outer closure bindings.".to_string(),
                        "A one-shot JS generator/iterator is exhausted after its first traversal.".to_string(),
                    ],
                    source_digests: unit.source_digests,
                    sites: Vec::new(),
                    summary_metrics: vec![
                        ("total_comparisons".to_string(), "0".to_string()),
                        ("total_failures".to_string(), "0".to_string()),
                    ],
                    input: String::new(),
                    observations: unit.unknown_reasons.clone(),
                    alternatives: Vec::new(),
                    interactive: None,
                    coverage: "abstained on non-applicable or unmodeled iterator contract".to_string(),
                    unknown_reason: Some(unit.unknown_reasons.join("; ")),
                });
            }
            continue;
        }

        let proof = prove_unit(&unit);
        let mut by_op_json = serde_json::Map::new();
        let mut summary_metrics = vec![
            ("total_failures".to_string(), proof.total_failures.to_string()),
            ("total_comparisons".to_string(), proof.total_comparisons.to_string()),
        ];

        for kind in [
            RetryOpKind::ConstructMap,
            RetryOpKind::ConstructSet,
            RetryOpKind::RemoveKeys,
            RetryOpKind::PutEntries,
            RetryOpKind::OfferSorted,
        ] {
            if let Some(&(fail, total)) = proof.by_kind.get(&kind) {
                summary_metrics.push((kind.slug().to_string(), format!("{fail}/{total}")));
                by_op_json.insert(kind.slug().to_string(), serde_json::json!({ "failures": fail, "comparisons": total }));
            }
        }

        if let Some((primary_idx, ref witness)) = proof.shortest_witness {
            let primary_op = &unit.operations[primary_idx];
            let mut sites = vec![to_study_site(&primary_op.site)];
            sites.push(to_study_site(&primary_op.consume_site));
            for (idx, op) in unit.operations.iter().enumerate() {
                if idx != primary_idx && !op.eager {
                    sites.push(to_study_site(&op.site));
                }
            }
            if let Some(ref loop_site) = unit.retry_loop_site {
                sites.push(to_study_site(loop_site));
            }
            if let Some(ref cell_site) = unit.cell_update_site {
                sites.push(to_study_site(cell_site));
            }

            let mut observations = vec![format!(
                "Shortest witness: {} (committed {:?} instead of {:?} after {} rollback)",
                witness.format_summary(),
                witness.actual,
                witness.expected,
                witness.retries
            )];
            for op_proof in &proof.operations {
                if op_proof.failing_comparisons > 0 {
                    observations.push(format!(
                        "{} (`{}`): {} / {} comparisons committed wrong collection after rollback",
                        op_proof.kind.slug(),
                        op_proof.fn_name,
                        op_proof.failing_comparisons,
                        op_proof.total_comparisons
                    ));
                }
            }

            let interactive = serde_json::json!({
                "total_failures": proof.total_failures,
                "total_comparisons": proof.total_comparisons,
                "by_op": by_op_json,
                "shortest_witness": {
                    "op": witness.kind.slug(),
                    "fn_name": witness.fn_name,
                    "retries": witness.retries,
                    "one_shot": witness.one_shot,
                    "seed": witness.seed,
                    "input": witness.input,
                    "actual": witness.actual,
                    "expected": witness.expected,
                }
            });

            cases.push(StudyCase {
                study: "retry-input".to_string(),
                id: format!("retry-input:{unit_id}:{}", primary_op.fn_name),
                title: format!("Exhausted one-shot Iterable across transaction retry in `{}`", primary_op.fn_name),
                headline: format!(
                    "One-shot Iterable consumed inside retried transaction boundary loses input after rollback ({} / {} wrong committed collections, shortest got {:?} vs expected {:?})",
                    proof.total_failures, proof.total_comparisons, witness.actual, witness.expected
                ),
                status: StudyStatus::Witness,
                scope: format!(
                    "exhaustive over 0..={MAX_RETRIES} retries, lengths 0..={MAX_WORD_LEN}, {} operations ({} comparisons)",
                    unit.operations.len(),
                    proof.total_comparisons
                ),
                assumptions: vec![
                    "Transaction rollback clears transactional cell writes without rewinding captured JavaScript iterators/generators.".to_string(),
                    "Repeatable arrays and one-shot generators must commit identical collections for the same supplied items.".to_string(),
                ],
                source_digests: unit.source_digests,
                sites,
                summary_metrics,
                input: witness.format_summary(),
                observations,
                alternatives: vec![
                    StudyAlternative {
                        id: "lazy-inside-callback".to_string(),
                        label: "Consume Iterable inside retried callback/generator".to_string(),
                        summary: format!("{} / {} wrong committed collections after rollback", proof.total_failures, proof.total_comparisons),
                        outcome: vec![format!("actual {:?} != expected {:?}", witness.actual, witness.expected)],
                        code: None,
                        highlight: None,
                        breaks: true,
                    },
                    StudyAlternative {
                        id: "eager-snapshot-before-boundary".to_string(),
                        label: "Snapshot Iterable eagerly before entering the suspended/update boundary".to_string(),
                        summary: format!("0 / {} failures across all retries and one-shot iterables", proof.total_comparisons),
                        outcome: vec![format!("actual {:?} == expected {:?}", witness.expected, witness.expected)],
                        code: Some("const snapshot = Array.from(items)\nreturn TxRef.update(self.ref, (state) => apply(state, snapshot))".to_string()),
                        highlight: None,
                        breaks: false,
                    },
                ],
                interactive: Some(interactive),
                coverage: format!("{} / {} comparisons checked exhaustively", proof.total_comparisons, proof.total_comparisons),
                unknown_reason: None,
            });
        } else {
            let sites: Vec<StudySite> = unit.operations.iter().map(|op| to_study_site(&op.site)).collect();
            let interactive = serde_json::json!({
                "total_failures": 0,
                "total_comparisons": proof.total_comparisons,
                "by_op": by_op_json,
                "shortest_witness": serde_json::Value::Null,
            });
            cases.push(StudyCase {
                study: "retry-input".to_string(),
                id: format!("retry-input:{unit_id}:verified"),
                title: "Retried transaction iterable input (eagerly snapshotted)".to_string(),
                headline: format!(
                    "All {} retried Iterable operations snapshot eagerly before rollback boundaries (0 / {} failures)",
                    unit.operations.len(),
                    proof.total_comparisons
                ),
                status: StudyStatus::ExhaustiveWithinScope,
                scope: format!(
                    "exhaustive over 0..={MAX_RETRIES} retries, lengths 0..={MAX_WORD_LEN}, {} operations ({} comparisons)",
                    unit.operations.len(),
                    proof.total_comparisons
                ),
                assumptions: vec![
                    "Eager snapshots materialize the Iterable before entering suspended generators or TxRef.update callbacks.".to_string(),
                ],
                source_digests: unit.source_digests,
                sites,
                summary_metrics,
                input: String::new(),
                observations: vec![format!("0 / {} differences between one-shot and repeatable iterables", proof.total_comparisons)],
                alternatives: Vec::new(),
                interactive: Some(interactive),
                coverage: format!("{} / {} comparisons checked exhaustively", proof.total_comparisons, proof.total_comparisons),
                unknown_reason: None,
            });
        }
    }

    cases
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_op(kind: RetryOpKind, eager: bool) -> RetryOperationIr {
        let dummy =
            RetryInputSite { path: "src/mod.ts".to_string(), line: 1, column: 1, label: kind.slug().to_string(), excerpt: String::new() };
        RetryOperationIr {
            kind,
            fn_name: kind.slug().to_string(),
            param_name: "items".to_string(),
            eager,
            site: dummy.clone(),
            consume_site: dummy,
            boundary_site: None,
        }
    }

    #[test]
    fn finite_oracle_matches_exact_effect_counts_and_shortest_witness() {
        let all_lazy = RetryInputUnitIr {
            package_dir: String::new(),
            source_digests: Vec::new(),
            retry_loop_site: None,
            cell_update_site: None,
            operations: vec![
                mk_op(RetryOpKind::ConstructMap, false),
                mk_op(RetryOpKind::ConstructSet, false),
                mk_op(RetryOpKind::RemoveKeys, false),
                mk_op(RetryOpKind::PutEntries, false),
                mk_op(RetryOpKind::OfferSorted, false),
            ],
            unknown_reasons: Vec::new(),
        };

        let p = prove_unit(&all_lazy);
        assert_eq!(p.total_comparisons, FULL_SUITE_COMPARISONS);
        assert_eq!(p.total_failures, 1_712);
        assert_eq!(p.by_kind[&RetryOpKind::ConstructMap], (168, 510));
        assert_eq!(p.by_kind[&RetryOpKind::ConstructSet], (28, 90));
        assert_eq!(p.by_kind[&RetryOpKind::RemoveKeys], (200, 810));
        assert_eq!(p.by_kind[&RetryOpKind::PutEntries], (1_232, 4_590));
        assert_eq!(p.by_kind[&RetryOpKind::OfferSorted], (84, 270));

        let (_, w) = p.shortest_witness.expect("must find shortest witness");
        assert_eq!(w.kind, RetryOpKind::ConstructMap);
        assert_eq!(w.retries, 1);
        assert!(w.one_shot);
        assert_eq!(w.seed, 0);
        assert_eq!(w.input, vec![0]);
        assert_eq!(w.actual, vec![2, 2]);
        assert_eq!(w.expected, vec![0, 2]);
    }

    #[test]
    fn eager_fix_and_partial_mutations_match_exact_counts() {
        let all_eager = RetryInputUnitIr {
            package_dir: String::new(),
            source_digests: Vec::new(),
            retry_loop_site: None,
            cell_update_site: None,
            operations: vec![
                mk_op(RetryOpKind::ConstructMap, true),
                mk_op(RetryOpKind::ConstructSet, true),
                mk_op(RetryOpKind::RemoveKeys, true),
                mk_op(RetryOpKind::PutEntries, true),
                mk_op(RetryOpKind::OfferSorted, true),
            ],
            unknown_reasons: Vec::new(),
        };
        let p_fix = prove_unit(&all_eager);
        assert_eq!(p_fix.total_comparisons, 6_270);
        assert_eq!(p_fix.total_failures, 0);
        assert!(p_fix.shortest_witness.is_none());

        // Partial mutation 1: only RemoveKeys left lazy -> 200 failures.
        let mut lazy_remove = all_eager.clone();
        lazy_remove.operations[2].eager = false;
        let p_rem = prove_unit(&lazy_remove);
        assert_eq!(p_rem.total_comparisons, 6_270);
        assert_eq!(p_rem.total_failures, 200);

        // Partial mutation 2: only OfferSorted left lazy -> 84 failures.
        let mut lazy_queue = all_eager;
        lazy_queue.operations[4].eager = false;
        let p_q = prove_unit(&lazy_queue);
        assert_eq!(p_q.total_comparisons, 6_270);
        assert_eq!(p_q.total_failures, 84);
    }
}
