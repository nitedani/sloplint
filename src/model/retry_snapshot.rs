//! Plain-data facts and pure-Rust 800-trace symbolic trace-equivalence algebra for
//! retried-transaction eager snapshot consolidation (`retry_snapshot`).
//!
//! Strictly separates behavioral bug-fixing from equivalence refactoring: consolidation is ONLY
//! permitted when every candidate site already snapshots its `Iterable` eagerly before entering
//! the suspended/retried boundary.
//!
//! Independent symbolic trace oracle:
//! - `40` words of lengths `0..=3` over 3 atoms `{0, 1, 2}` × `4` invocation counts (`0..=3`)
//!   = `160` traces per site (`800` traces across 2 constructor sites + 3 batch update sites).
//! - Clean identity helper (`apply(state, snapshot)`): `0 / 800` trace differences.
//! - Same-type drop-first mutation (`apply(state, snapshot.slice(1))`): `351 / 800` (`117 × 3`).
//! - Same-type reverse mutation (`apply(state, snapshot.slice().reverse())`): `234 / 800`
//!   (`72` keys + `72` pairs + `90` sorted).

use crate::finding::Span;
use std::collections::BTreeMap;

/// Exact number of words of lengths `0..=3` over 3 atoms: `1 + 3 + 9 + 27 = 40`.
pub const RETRY_SNAPSHOT_WORDS_PER_SITE: usize = 40;

/// Invocation counts tested per word (`0, 1, 2, 3`).
pub const RETRY_SNAPSHOT_TRIES: usize = 4;

/// Exact trace comparisons per site (`40 × 4 = 160`).
pub const RETRY_SNAPSHOT_TRACES_PER_SITE: usize = RETRY_SNAPSHOT_WORDS_PER_SITE * RETRY_SNAPSHOT_TRIES;

/// Exact trace comparisons across the canonical 5-site family (`160 × 5 = 800`).
pub const RETRY_SNAPSHOT_FIVE_SITE_TRACES: usize = RETRY_SNAPSHOT_TRACES_PER_SITE * 5;

/// Classification of one candidate site in the 800-trace symbolic equivalence oracle.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RetrySnapshotSiteKind {
    /// Constructor delegating to a same-file converter (`allocate`).
    Allocate,
    /// Unsorted key-removal batch update (`keys`).
    Keys,
    /// Unsorted key/value pair insertion batch update (`pairs`).
    Pairs,
    /// Sorted batch update (`sorted`).
    Sorted,
}

impl RetrySnapshotSiteKind {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Allocate => "allocate",
            Self::Keys => "keys",
            Self::Pairs => "pairs",
            Self::Sorted => "sorted",
        }
    }

    pub const fn is_batch_update(self) -> bool {
        !matches!(self, Self::Allocate)
    }
}

/// Operand transformation recognized inside the private `updateSnapshot` leaf helper.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HelperSliceTransform {
    /// `apply(state, snapshot)` — exact identity preservation (`0 / 800` diffs).
    Identity,
    /// `apply(state, snapshot.slice(1))` — drops first element (`351 / 800` diffs).
    DropFirst,
    /// `apply(state, snapshot.slice().reverse())` — reverses elements (`234 / 800` diffs).
    Reverse,
}

/// Extracted transactional constructor site (`(entries: Iterable<...>) => { const h = ...; return ... }`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RetryCtorSite {
    pub span: Span,
    /// Exact byte span `[start, end)` of the arrow expression.
    pub arrow_span: (u32, u32),
    /// Exact trimmed prefix up to and including `=>`.
    pub sig_prefix: String,
    /// Name of the eagerly materialized local binding (e.g. `hashMap` / `hashSet`).
    pub local_var: String,
    /// Exact trimmed eager materialization expression (e.g. `HashMap.fromIterable(entries)`).
    pub prep_expr: String,
    /// Exact trimmed return expression (e.g. `Effect.gen(function*() { ... })`).
    pub tail_expr: String,
    /// Unique same-file non-`Iterable` converter name with an alpha-equivalent suspended body.
    pub delegate_converter: Option<String>,
    /// True when the iterable is materialized BEFORE the suspended generator boundary.
    pub is_eager: bool,
    /// True when the parameter is `Iterable<readonly [K, V]>` or `Iterable<[K, V]>`.
    pub is_pair: bool,
}

/// Extracted transactional batch-update site (`(self, items: Iterable<...>) => { const snap = Array.from(items)[.sort(...)]; return Cell.update(...) }`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RetryBatchUpdateSite {
    pub span: Span,
    /// Exact byte span `[start, end)` of the arrow expression.
    pub arrow_span: (u32, u32),
    /// Exact trimmed prefix up to and including `=>`.
    pub sig_prefix: String,
    /// Name of the eagerly snapshotted array binding (e.g. `snapshot`, `sorted`).
    pub local_var: String,
    /// Exact trimmed eager preparation expression (e.g. `Array.from(keys)` or `Array.from(values).sort(self.ord)`).
    pub prep_expr: String,
    /// Namespace alias of the imported cell module (e.g. `TxRef`).
    pub update_ns: String,
    /// Exported update member name on `update_ns` (e.g. `update`).
    pub update_member: String,
    /// Relative import specifier of the cell module (e.g. `./TxRef.ts` or `./TxRef`).
    pub update_import_spec: String,
    /// Exported transactional cell type name referenced in this file (e.g. `TxRef` from `TxRef.TxRef<S>`).
    pub cell_type_name: String,
    /// Exact trimmed cell reference expression (e.g. `self.ref`).
    pub ref_expr: String,
    /// Callback state parameter name (e.g. `map`, `chunk`).
    pub state_param: String,
    /// Exact trimmed callback body expression (e.g. `HashMap.removeMany(map, snapshot)`).
    pub callback_body: String,
    /// Number of identifier occurrences of `local_var` inside `callback_body`.
    pub local_var_uses_in_body: usize,
    /// True when `Array.from(...)` is evaluated BEFORE `update(...)`.
    pub is_eager: bool,
    /// True when `.sort(...)` is applied to the eager snapshot.
    pub is_sorted: bool,
    /// True when the parameter is `Iterable<readonly [K, V]>` or `Iterable<[K, V]>`.
    pub is_pair: bool,
}

impl RetryBatchUpdateSite {
    pub fn site_kind(&self) -> RetrySnapshotSiteKind {
        if self.is_sorted {
            RetrySnapshotSiteKind::Sorted
        } else if self.is_pair {
            RetrySnapshotSiteKind::Pairs
        } else {
            RetrySnapshotSiteKind::Keys
        }
    }
}

/// All extracted retry-snapshot refactor candidates and safety metadata in one source file.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RetrySnapshotFacts {
    pub constructors: Vec<RetryCtorSite>,
    pub batch_updates: Vec<RetryBatchUpdateSite>,
    /// Number of lazy (unrepaired) retried `Iterable` sites in this file.
    pub lazy_sites: usize,
    /// True when shadowed intrinsics or `eval`/`with` prevent safe rewriting.
    pub has_hazard: bool,
}

/// Finite 800-trace symbolic equivalence check output across a set of rewritten sites.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RetryTraceCheckResult {
    pub total_traces: usize,
    pub diff_traces: usize,
    pub by_kind: BTreeMap<RetrySnapshotSiteKind, (usize, usize)>,
    pub first_witness: Option<String>,
}

/// Enumerate all `40` words of lengths `0..=3` over `{0, 1, 2}` in shortest-first order.
pub fn enumerate_trace_words() -> Vec<Vec<u8>> {
    let mut words = Vec::with_capacity(RETRY_SNAPSHOT_WORDS_PER_SITE);
    words.push(Vec::new());
    let mut prev_start = 0usize;
    for _len in 1..=3 {
        let prev_end = words.len();
        for idx in prev_start..prev_end {
            let base = words[idx].clone();
            for atom in 0u8..3 {
                let mut next = Vec::with_capacity(base.len() + 1);
                next.extend_from_slice(&base);
                next.push(atom);
                words.push(next);
            }
        }
        prev_start = prev_end;
    }
    words
}

/// Compare delivered operand traces across `40` words × `4` invocation counts (`160` traces per site)
/// for every site in `sites` under helper operand transform `transform`.
pub fn check_site_traces(sites: &[RetrySnapshotSiteKind], transform: HelperSliceTransform) -> RetryTraceCheckResult {
    let words = enumerate_trace_words();
    let mut res = RetryTraceCheckResult::default();

    for &kind in sites {
        for raw_w in &words {
            let mut w = raw_w.clone();
            if kind == RetrySnapshotSiteKind::Sorted {
                w.sort_unstable();
            }
            for tries in 0..RETRY_SNAPSHOT_TRIES {
                let expect = vec![w.clone(); tries];
                let mut got = expect.clone();
                if kind.is_batch_update() {
                    for x in &mut got {
                        match transform {
                            HelperSliceTransform::Identity => {}
                            HelperSliceTransform::DropFirst => {
                                if !x.is_empty() {
                                    x.remove(0);
                                }
                            }
                            HelperSliceTransform::Reverse => {
                                x.reverse();
                            }
                        }
                    }
                }
                let entry = res.by_kind.entry(kind).or_insert((0, 0));
                entry.1 += 1;
                res.total_traces += 1;
                if got != expect {
                    entry.0 += 1;
                    res.diff_traces += 1;
                    if res.first_witness.is_none() {
                        res.first_witness = Some(format!("{} {expect:?} -> {got:?}", kind.label()));
                    }
                }
            }
        }
    }

    res
}

#[cfg(test)]
mod tests {
    use super::*;

    const FIVE_SITES: [RetrySnapshotSiteKind; 5] = [
        RetrySnapshotSiteKind::Allocate,
        RetrySnapshotSiteKind::Allocate,
        RetrySnapshotSiteKind::Keys,
        RetrySnapshotSiteKind::Pairs,
        RetrySnapshotSiteKind::Sorted,
    ];

    #[test]
    fn trace_oracle_exact_800_and_mutation_counts() {
        assert_eq!(enumerate_trace_words().len(), RETRY_SNAPSHOT_WORDS_PER_SITE);

        let clean = check_site_traces(&FIVE_SITES, HelperSliceTransform::Identity);
        assert_eq!(clean.total_traces, RETRY_SNAPSHOT_FIVE_SITE_TRACES);
        assert_eq!(clean.diff_traces, 0);
        assert!(clean.first_witness.is_none());

        // Passing `snapshot.slice(1)` -> exact 351 / 800 trace differences (117 per batch site).
        let drop_first = check_site_traces(&FIVE_SITES, HelperSliceTransform::DropFirst);
        assert_eq!(drop_first.total_traces, 800);
        assert_eq!(drop_first.diff_traces, 351);
        assert_eq!(drop_first.by_kind[&RetrySnapshotSiteKind::Allocate], (0, 320));
        assert_eq!(drop_first.by_kind[&RetrySnapshotSiteKind::Keys], (117, 160));
        assert_eq!(drop_first.by_kind[&RetrySnapshotSiteKind::Pairs], (117, 160));
        assert_eq!(drop_first.by_kind[&RetrySnapshotSiteKind::Sorted], (117, 160));

        // Passing `snapshot.slice().reverse()` -> exact 234 / 800 (72 keys + 72 pairs + 90 sorted).
        let reverse = check_site_traces(&FIVE_SITES, HelperSliceTransform::Reverse);
        assert_eq!(reverse.total_traces, 800);
        assert_eq!(reverse.diff_traces, 234);
        assert_eq!(reverse.by_kind[&RetrySnapshotSiteKind::Allocate], (0, 320));
        assert_eq!(reverse.by_kind[&RetrySnapshotSiteKind::Keys], (72, 160));
        assert_eq!(reverse.by_kind[&RetrySnapshotSiteKind::Pairs], (72, 160));
        assert_eq!(reverse.by_kind[&RetrySnapshotSiteKind::Sorted], (90, 160));
    }
}
