//! Pure Rust Exhaustive Multiset-Equality Prover (`reused-equality-match`).
//!
//! Exhaustively enumerates equal-length `Set` pairs over 3 equivalence classes (`7,381` pairs
//! across cardinalities `0..=4`) and equal-length `Map` pairs over 4 `(keyClass, valClass)` pairs
//! (`69,905` pairs across cardinalities `0..=4`; total `77,286 <= 80,000`), comparing the
//! extracted right-hand consumption policy against exact class-frequency multiset equality.

use super::heap_flow::{self, Kind, Origin, Trace, Value};
use crate::model::{BinOp, FunctionId, Key, Op, Program, Term, Test};
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CollectionKind {
    Set,
    Map,
}

impl CollectionKind {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Set => "Set",
            Self::Map => "Map",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ConsumptionPolicy {
    /// Re-iterates the right collection (or an unmutated snapshot) without removing or marking
    /// matched right entries, letting multiple left entries reuse the same right entry.
    RestartUnconsumed,
    /// Snapshots the right collection into an array, overwrites the matched index with the tail,
    /// and pops (or decrements the active length bound).
    SwapAndPop,
    /// Removes the exact matched index (`splice(i, 1)`), deletes the matched entry from a cloned
    /// `Set`/`Map`, or marks the matched index/entry in a local per-call visited tracker.
    SpliceMatched,
    /// Snapshots the right collection into an array and calls `pop()` on match without moving the
    /// tail element into the matched index.
    PopTailWithoutSwap,
}

impl ConsumptionPolicy {
    pub const fn label(self) -> &'static str {
        match self {
            Self::RestartUnconsumed => "restart-unconsumed",
            Self::SwapAndPop => "swap-and-pop",
            Self::SpliceMatched => "splice-matched",
            Self::PopTailWithoutSwap => "pop-tail-without-swap",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CollectionComparatorIr {
    pub kind: CollectionKind,
    pub fn_name: String,
    pub site: StudySite,
    pub size_guard_site: Option<StudySite>,
    pub outer_loop_site: StudySite,
    pub inner_loop_site: StudySite,
    pub match_call_site: StudySite,
    pub mutation_site: Option<StudySite>,
    pub policy: ConsumptionPolicy,
    pub unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EqualityUnitIr {
    pub path: String,
    pub source_digest: String,
    pub entry_name: String,
    pub entry_site: StudySite,
    pub identity_guard_site: Option<StudySite>,
    pub hash_guard_site: Option<StudySite>,
    pub comparators: Vec<CollectionComparatorIr>,
    pub unknown_reasons: Vec<String>,
}

fn extract_program(p: &Program) -> Vec<EqualityUnitIr> {
    let mut dispatched = BTreeMap::new();
    let mut candidates = vec![];
    for (id, body) in heap_flow::functions(p) {
        let atoms = &p.files[p.calls.functions[id].0].atoms;
        if body.ops.iter().any(|op| matches!(op, Op::Load { key: Key::Static(k), .. } if atoms[*k as usize] == "size")) {
            candidates.push(id);
        }
        if body.blocks.iter().any(|b| matches!(b.term, Term::Branch { test: Test::InstanceOf(_), .. })) {
            for &target in p.calls.targets[id].iter().flatten() {
                dispatched.entry(target).or_insert(id);
            }
        }
    }
    let mut units: Vec<EqualityUnitIr> = vec![];
    let mut by_entry = BTreeMap::<FunctionId, usize>::new();
    for id in candidates {
        let tr = Trace::new(p, id);
        let mut guards = vec![];
        for &(test, at) in &tr.branches {
            if at.id != id {
                continue;
            }
            let Kind::Binary(BinOp::Eq | BinOp::StrictEq, a, b) = tr.values[test] else { continue };
            if let (Kind::Field(left, "size"), Kind::Field(right, "size")) = (&tr.values[a], &tr.values[b])
                && left != right
            {
                guards.push((at, *left, *right));
            }
        }
        guards.sort_by_key(|g| g.0.span.start);
        for (i, &(at, left, right)) in guards.iter().enumerate() {
            let end = guards.get(i + 1).map_or(u32::MAX, |g| g.0.span.start);
            let Some(comp) = comparator(&tr, at, left, right, end) else { continue };
            let entry = dispatched.get(&id).copied().unwrap_or(id);
            let index = by_entry.get(&entry).copied().filter(|&n| !units[n].comparators.iter().any(|c| c.kind == comp.kind));
            let index = index.unwrap_or_else(|| {
                let site = Origin::function(p, entry).site(p, "equality entry");
                let digest = heap_flow::digests(p, std::slice::from_ref(&site)).pop().unwrap().1;
                let index = units.len();
                by_entry.insert(entry, index);
                units.push(EqualityUnitIr {
                    path: site.path.clone(),
                    source_digest: digest,
                    entry_name: heap_flow::name(p, entry).into(),
                    entry_site: site,
                    identity_guard_site: None,
                    hash_guard_site: None,
                    comparators: vec![],
                    unknown_reasons: vec![],
                });
                index
            });
            units[index].comparators.push(comp);
        }
    }
    units
}

fn element(tr: &Trace, v: Value) -> Option<(Value, Option<Value>)> {
    match tr.values[v] {
        Kind::Element(base) => Some((base, None)),
        Kind::Index(base, index) => Some((base, Some(index))),
        Kind::Field(base, "value") => {
            let Kind::Call(i) = tr.values[base] else { return None };
            (tr.calls[i].name == "next").then_some((tr.calls[i].receiver, None))
        }
        _ => None,
    }
}

fn component(tr: &Trace, v: Value, entry: Value, key: f64) -> bool {
    matches!(tr.values[v], Kind::Index(base, i) if tr.same_slot(base, entry) && matches!(tr.values[i], Kind::Number(n) if n == key))
}

fn comparison(tr: &Trace, a: Value, b: Value) -> Option<Origin> {
    let pair = |x, y| (x == a && y == b) || (x == b && y == a);
    let tested = |value| {
        tr.branches.iter().any(|&(test, _)| test == value)
            || tr.calls.iter().filter_map(|c| c.callback_result).any(|v| tr.dependencies(v).contains(&value))
    };
    for c in &tr.calls {
        let compares = match &*c.args {
            [x, y, ..] => pair(*x, *y),
            [y] => pair(c.receiver, *y),
            _ => false,
        };
        if !compares || !tested(c.returned.unwrap_or(c.result)) || c.name == "is" && matches!(tr.values[c.receiver], Kind::Global("Object"))
        {
            continue;
        }
        if let Some(result) = c.returned {
            if matches!(tr.values[result], Kind::Binary(BinOp::Eq | BinOp::StrictEq, x, y) if pair(x, y)) {
                continue;
            }
            if matches!(tr.values[result], Kind::Call(i) if tr.calls[i].name == "is" && matches!(tr.values[tr.calls[i].receiver], Kind::Global("Object")))
            {
                continue;
            }
        }
        return Some(c.at);
    }
    tr.values.iter().enumerate().find_map(|(v, k)| {
        let Kind::Binary(BinOp::Eq | BinOp::StrictEq, x, y) = *k else { return None };
        if !tested(v) {
            return None;
        }
        match (&tr.values[x], &tr.values[y]) {
            (Kind::Field(l, f), Kind::Field(r, g)) if f == g && pair(*l, *r) => Some(tr.origins[v]),
            (Kind::Call(i), Kind::Call(j))
                if tr.calls[*i].name == tr.calls[*j].name
                    && tr.calls[*i].args.first().zip(tr.calls[*j].args.first()).is_some_and(|(&l, &r)| pair(l, r)) =>
            {
                Some(tr.origins[v])
            }
            _ => None,
        }
    })
}

fn comparator(tr: &Trace, guard: Origin, left: Value, right: Value, end: u32) -> Option<CollectionComparatorIr> {
    let p = tr.p;
    let f = p.function(tr.root);
    if f.params.iter().take(2).any(|param| {
        param.type_text.as_deref().is_some_and(|ty| {
            let first = ty.split_once('<').map(|(_, args)| args.split([',', '>']).next().unwrap_or_default());
            matches!(first, Some("string" | "number" | "boolean" | "bigint" | "symbol"))
        })
    }) {
        return None;
    }
    let mut lefts = vec![];
    let mut rights = vec![];
    for v in 1..tr.values.len() {
        let Some((base, index)) = element(tr, v) else { continue };
        let at = tr.origins[v];
        if at.id == tr.root && !(guard.span.start..end).contains(&at.span.start) {
            continue;
        }
        if tr.collection(base) == left {
            lefts.push(v)
        }
        if tr.collection(base) == right {
            rights.push((v, base, index))
        }
    }
    for a in lefts {
        for &(b, base, index) in &rights {
            let part = |entry, k| (1..tr.values.len()).find(|&v| component(tr, v, entry, k));
            let (kind, matched) = if let (Some(ka), Some(kb)) = (part(a, 0.), part(b, 0.)) {
                let Some(key) = comparison(tr, ka, kb) else { continue };
                let (Some(va), Some(vb)) = (part(a, 1.), part(b, 1.)) else { continue };
                if comparison(tr, va, vb).is_none() {
                    continue;
                }
                (CollectionKind::Map, key)
            } else if let Some(site) = comparison(tr, a, b) {
                (CollectionKind::Set, site)
            } else {
                continue;
            };
            let mut reasons = vec![];
            if tr.incomplete {
                reasons.push("incomplete comparison helper".into());
            }
            if tr.calls.iter().any(|c| c.at.span == matched.span && f.params.iter().any(|param| param.name.as_deref() == Some(c.name))) {
                reasons.push("arbitrary comparator callback has no established equivalence relation".into());
            }
            if tr.calls.iter().any(|c| {
                matches!(c.name, "random" | "now")
                    || (matches!(c.name, "has" | "get") && matches!(tr.values[c.receiver], Kind::Outer(_) | Kind::Input(_)))
            }) {
                reasons.push("comparison depends on mutable state or a non-deterministic hash".into());
            }
            let (policy, mutation_site) = consumption(tr, base, index, b, left, right, &mut reasons);
            return Some(CollectionComparatorIr {
                kind,
                fn_name: heap_flow::name(p, tr.root).to_string(),
                site: Origin::function(p, tr.root).site(p, "collection comparator"),
                size_guard_site: Some(guard.site(p, "equal cardinality")),
                outer_loop_site: tr.site(a, "left iteration"),
                inner_loop_site: tr.site(b, "right search"),
                match_call_site: matched.site(p, "structural match"),
                mutation_site,
                policy,
                unknown_reasons: reasons,
            });
        }
    }
    None
}

fn consumption(
    tr: &Trace,
    base: Value,
    index: Option<Value>,
    entry: Value,
    left: Value,
    right: Value,
    reasons: &mut Vec<String>,
) -> (ConsumptionPolicy, Option<StudySite>) {
    let matched = |v: Value| Some(v) == index || v == entry || component(tr, v, entry, 0.);
    let mut swap = false;
    let mut pop = None;
    let mut used = None;
    for w in &tr.writes {
        if let Kind::Index(array, key) = tr.values[w.cell]
            && matched(key)
        {
            if array == base {
                if let Kind::Index(src, tail) = tr.values[w.value]
                    && src == base
                    && let Kind::Binary(BinOp::Sub, len, one) = tr.values[tail]
                    && matches!(tr.values[len], Kind::Field(obj, "length") if obj == base)
                    && matches!(tr.values[one], Kind::Number(1.))
                {
                    swap = true;
                } else {
                    reasons.push("unmodeled replacement of a matched entry".into());
                }
            } else if tr.branches.iter().any(|&(v, _)| matches!(tr.values[v], Kind::Index(obj, k) if obj == array && k == key)) {
                used = Some(w.at);
            }
        }
    }
    for c in &tr.calls {
        if c.receiver == left || c.receiver == right {
            if matches!(c.name, "delete" | "add" | "set" | "clear") {
                reasons.push("mutation of an input collection while iterating".into());
            }
        } else if c.receiver == base {
            match (c.name, &*c.args) {
                ("pop", []) => pop = Some(c.at),
                ("splice", [i, n]) if matched(*i) && matches!(tr.values[*n], Kind::Number(1.)) => used = Some(c.at),
                ("delete", [v]) if matched(*v) => used = Some(c.at),
                ("splice" | "sort" | "shift" | "reverse" | "push" | "unshift", _) => {
                    reasons.push("unmodeled mutation of the right-hand snapshot".into())
                }
                _ => {}
            }
        } else if c.name == "add"
            && c.args.first().is_some_and(|&v| matched(v))
            && tr.calls.iter().any(|q| q.receiver == c.receiver && q.name == "has" && q.args == c.args)
        {
            used = Some(c.at);
        }
    }
    if let Some(site) = used {
        return (ConsumptionPolicy::SpliceMatched, Some(site.site(tr.p, "consume matched entry")));
    }
    if let Some(site) = pop {
        return (
            if swap { ConsumptionPolicy::SwapAndPop } else { ConsumptionPolicy::PopTailWithoutSwap },
            Some(site.site(tr.p, "remove tail")),
        );
    }
    (ConsumptionPolicy::RestartUnconsumed, None)
}

pub const MAX_CARDINALITY: usize = 4;
pub const SET_CLASSES: u8 = 3;
pub const MAP_CLASSES: u8 = 4;
pub const SET_TOTAL_COMPARISONS: u64 = 7_381;
pub const MAP_TOTAL_COMPARISONS: u64 = 69_905;
pub const MAX_COMPARISON_BUDGET: u64 = 80_000;

// ---------------------------------------------------------------------------
// Exact Multiset Oracle & Policy Simulation
// ---------------------------------------------------------------------------

#[inline]
pub fn multiset_equal(left: &[u8], right: &[u8]) -> bool {
    debug_assert_eq!(left.len(), right.len());
    let mut counts = [0i8; 4];
    for &x in left {
        counts[x as usize] += 1;
    }
    for &y in right {
        counts[y as usize] -= 1;
    }
    counts == [0; 4]
}

#[inline]
pub fn simulate_policy(policy: ConsumptionPolicy, left: &[u8], right: &[u8]) -> bool {
    debug_assert_eq!(left.len(), right.len());
    let n = right.len();
    let mut rem = [0u8; MAX_CARDINALITY];
    rem[..n].copy_from_slice(right);
    let mut rem_len = n;

    for &x in left {
        let mut matched_idx = None;
        for (i, &y) in rem[..rem_len].iter().enumerate() {
            if x == y {
                matched_idx = Some(i);
                break;
            }
        }
        let Some(i) = matched_idx else {
            return false;
        };
        match policy {
            ConsumptionPolicy::RestartUnconsumed => {}
            ConsumptionPolicy::SwapAndPop => {
                rem_len -= 1;
                rem[i] = rem[rem_len];
            }
            ConsumptionPolicy::SpliceMatched => {
                rem.copy_within((i + 1)..rem_len, i);
                rem_len -= 1;
            }
            ConsumptionPolicy::PopTailWithoutSwap => {
                rem_len -= 1;
            }
        }
    }
    true
}

fn decode_seq(mut code: u64, base: u64, len: usize, out: &mut [u8; MAX_CARDINALITY]) {
    for i in (0..len).rev() {
        out[i] = (code % base) as u8;
        code /= base;
    }
}

pub fn format_class(kind: CollectionKind, class: u8) -> &'static str {
    match kind {
        CollectionKind::Set => match class {
            0 => "A",
            1 => "B",
            2 => "C",
            _ => "?",
        },
        CollectionKind::Map => match class {
            0 => "(K0,V0)",
            1 => "(K0,V1)",
            2 => "(K1,V0)",
            3 => "(K1,V1)",
            _ => "?",
        },
    }
}

pub fn format_sequence(kind: CollectionKind, seq: &[u8]) -> String {
    let items: Vec<&'static str> = seq.iter().map(|&c| format_class(kind, c)).collect();
    format!("[{}]", items.join(", "))
}

// ---------------------------------------------------------------------------
// Proof Result Types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EqualityWitness {
    pub kind: CollectionKind,
    pub fn_name: String,
    pub policy: ConsumptionPolicy,
    pub cardinality: usize,
    pub left: Vec<u8>,
    pub right: Vec<u8>,
    pub actual: bool,
    pub expected: bool,
    pub deficient_class: u8,
    pub left_class_count: usize,
    pub right_class_count: usize,
    pub matched_left_positions: Vec<usize>,
    pub reused_right_position: Option<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CollectionProof {
    pub kind: CollectionKind,
    pub fn_name: String,
    pub policy: ConsumptionPolicy,
    pub total_comparisons: u64,
    pub wrong_decisions: u64,
    pub false_positives: u64,
    pub false_negatives: u64,
    pub shortest_witness: Option<EqualityWitness>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnitProof {
    pub total_comparisons: u64,
    pub wrong_decisions: u64,
    pub false_positives: u64,
    pub false_negatives: u64,
    pub set_total: u64,
    pub set_wrong: u64,
    pub map_total: u64,
    pub map_wrong: u64,
    pub collections: Vec<CollectionProof>,
    pub shortest_witness: Option<EqualityWitness>,
}

fn build_witness(
    kind: CollectionKind,
    fn_name: &str,
    policy: ConsumptionPolicy,
    left: &[u8],
    right: &[u8],
    actual: bool,
    expected: bool,
) -> EqualityWitness {
    let n = left.len();
    let mut rem_classes = [0u8; MAX_CARDINALITY];
    let mut rem_orig = [0usize; MAX_CARDINALITY];
    for i in 0..n {
        rem_classes[i] = right[i];
        rem_orig[i] = i;
    }
    let mut rem_len = n;
    let mut left_matched_orig: Vec<Option<usize>> = Vec::with_capacity(n);

    for &x in left {
        let mut found = None;
        for i in 0..rem_len {
            if rem_classes[i] == x {
                found = Some((i, rem_orig[i]));
                break;
            }
        }
        let Some((i, orig_r)) = found else {
            left_matched_orig.push(None);
            break;
        };
        left_matched_orig.push(Some(orig_r));
        match policy {
            ConsumptionPolicy::RestartUnconsumed => {}
            ConsumptionPolicy::SwapAndPop => {
                rem_len -= 1;
                rem_classes[i] = rem_classes[rem_len];
                rem_orig[i] = rem_orig[rem_len];
            }
            ConsumptionPolicy::SpliceMatched => {
                rem_classes.copy_within((i + 1)..rem_len, i);
                rem_orig.copy_within((i + 1)..rem_len, i);
                rem_len -= 1;
            }
            ConsumptionPolicy::PopTailWithoutSwap => {
                rem_len -= 1;
            }
        }
    }

    let mut left_counts = [0usize; 4];
    let mut right_counts = [0usize; 4];
    for &c in left {
        left_counts[c as usize] += 1;
    }
    for &c in right {
        right_counts[c as usize] += 1;
    }

    let deficient_class = (0u8..4)
        .find(|&c| left_counts[c as usize] > right_counts[c as usize])
        .or_else(|| (0u8..4).find(|&c| left_counts[c as usize] != right_counts[c as usize]))
        .unwrap_or(left[0]);

    let matched_left_positions: Vec<usize> = left
        .iter()
        .enumerate()
        .filter(|&(idx, &c)| c == deficient_class && left_matched_orig.get(idx).copied().flatten().is_some())
        .map(|(idx, _)| idx)
        .collect();

    let mut right_hits = [0usize; MAX_CARDINALITY];
    let mut reused_right_position = None;
    for &m in &left_matched_orig {
        if let Some(r_idx) = m {
            right_hits[r_idx] += 1;
            if right_hits[r_idx] >= 2 && reused_right_position.is_none() {
                reused_right_position = Some(r_idx);
            }
        }
    }

    EqualityWitness {
        kind,
        fn_name: fn_name.to_string(),
        policy,
        cardinality: n,
        left: left.to_vec(),
        right: right.to_vec(),
        actual,
        expected,
        deficient_class,
        left_class_count: left_counts[deficient_class as usize],
        right_class_count: right_counts[deficient_class as usize],
        matched_left_positions,
        reused_right_position,
    }
}

/// Exhaustively proves one collection comparator (`Set`: `7,381` pairs; `Map`: `69,905` pairs).
pub fn prove_collection(kind: CollectionKind, fn_name: &str, policy: ConsumptionPolicy) -> CollectionProof {
    let base = match kind {
        CollectionKind::Set => u64::from(SET_CLASSES),
        CollectionKind::Map => u64::from(MAP_CLASSES),
    };

    let mut total_comparisons = 0u64;
    let mut wrong_decisions = 0u64;
    let mut false_positives = 0u64;
    let mut false_negatives = 0u64;
    let mut shortest_witness = None;

    let mut left = [0u8; MAX_CARDINALITY];
    let mut right = [0u8; MAX_CARDINALITY];

    for n in 0..=MAX_CARDINALITY {
        let count = base.pow(n as u32);
        for l_code in 0..count {
            decode_seq(l_code, base, n, &mut left);
            for r_code in 0..count {
                decode_seq(r_code, base, n, &mut right);
                total_comparisons += 1;
                let actual = simulate_policy(policy, &left[..n], &right[..n]);
                let expected = multiset_equal(&left[..n], &right[..n]);
                if actual != expected {
                    wrong_decisions += 1;
                    if actual {
                        false_positives += 1;
                    } else {
                        false_negatives += 1;
                    }
                    if shortest_witness.is_none() {
                        shortest_witness = Some(build_witness(kind, fn_name, policy, &left[..n], &right[..n], actual, expected));
                    }
                }
            }
        }
    }

    CollectionProof {
        kind,
        fn_name: fn_name.to_string(),
        policy,
        total_comparisons,
        wrong_decisions,
        false_positives,
        false_negatives,
        shortest_witness,
    }
}

/// Proves an extracted `EqualityUnitIr` across all of its `Set`/`Map` comparators.
type ProofCache = BTreeMap<(CollectionKind, ConsumptionPolicy), CollectionProof>;

pub fn prove_unit(unit: &EqualityUnitIr) -> Result<UnitProof, String> {
    cached_proof(unit, &mut ProofCache::new())
}

fn cached_proof(unit: &EqualityUnitIr, cache: &mut ProofCache) -> Result<UnitProof, String> {
    if let Some(reason) = unit.unknown_reasons.first() {
        return Err(reason.clone());
    }
    for comp in &unit.comparators {
        if let Some(reason) = comp.unknown_reasons.first() {
            return Err(reason.clone());
        }
    }
    if unit.comparators.is_empty() {
        return Err("no structural Set/Map comparators extracted".to_string());
    }

    let mut total_comparisons = 0u64;
    let mut wrong_decisions = 0u64;
    let mut false_positives = 0u64;
    let mut false_negatives = 0u64;
    let mut set_total = 0u64;
    let mut set_wrong = 0u64;
    let mut map_total = 0u64;
    let mut map_wrong = 0u64;
    let mut collections = Vec::with_capacity(unit.comparators.len());
    let mut shortest_witness: Option<EqualityWitness> = None;

    for comp in &unit.comparators {
        let mut cp =
            cache.entry((comp.kind, comp.policy)).or_insert_with(|| prove_collection(comp.kind, &comp.fn_name, comp.policy)).clone();
        cp.fn_name.clone_from(&comp.fn_name);
        if let Some(w) = &mut cp.shortest_witness {
            w.fn_name.clone_from(&comp.fn_name);
        }
        total_comparisons += cp.total_comparisons;
        if total_comparisons > MAX_COMPARISON_BUDGET {
            return Err(format!("comparison count {total_comparisons} exceeded {MAX_COMPARISON_BUDGET} cap"));
        }
        wrong_decisions += cp.wrong_decisions;
        false_positives += cp.false_positives;
        false_negatives += cp.false_negatives;
        match comp.kind {
            CollectionKind::Set => {
                set_total += cp.total_comparisons;
                set_wrong += cp.wrong_decisions;
            }
            CollectionKind::Map => {
                map_total += cp.total_comparisons;
                map_wrong += cp.wrong_decisions;
            }
        }
        if let Some(ref w) = cp.shortest_witness {
            let take = match &shortest_witness {
                None => true,
                Some(prev) => (w.cardinality, w.kind) < (prev.cardinality, prev.kind),
            };
            if take {
                shortest_witness = Some(w.clone());
            }
        }
        collections.push(cp);
    }

    Ok(UnitProof {
        total_comparisons,
        wrong_decisions,
        false_positives,
        false_negatives,
        set_total,
        set_wrong,
        map_total,
        map_wrong,
        collections,
        shortest_witness,
    })
}

// ---------------------------------------------------------------------------
// Formatting & StudyCase Builder
// ---------------------------------------------------------------------------

fn format_u64(n: u64) -> String {
    let s = n.to_string();
    let mut out = String::with_capacity(s.len() + s.len() / 3);
    for (i, ch) in s.chars().rev().enumerate() {
        if i > 0 && i % 3 == 0 {
            out.push(',');
        }
        out.push(ch);
    }
    out.chars().rev().collect()
}

fn collect_sites(unit: &EqualityUnitIr, primary_comp: Option<&CollectionComparatorIr>) -> Vec<StudySite> {
    let mut raw = Vec::new();
    if let Some(comp) = primary_comp {
        raw.push(comp.inner_loop_site.clone());
        raw.push(comp.match_call_site.clone());
        if let Some(ref m) = comp.mutation_site {
            raw.push(m.clone());
        }
        raw.push(comp.outer_loop_site.clone());
        if let Some(ref sg) = comp.size_guard_site {
            raw.push(sg.clone());
        }
    }
    raw.push(unit.entry_site.clone());
    if let Some(ref id_site) = unit.identity_guard_site {
        raw.push(id_site.clone());
    }
    if let Some(ref h_site) = unit.hash_guard_site {
        raw.push(h_site.clone());
    }
    for comp in &unit.comparators {
        raw.push(comp.site.clone());
        raw.push(comp.inner_loop_site.clone());
        raw.push(comp.match_call_site.clone());
    }

    let mut seen = BTreeMap::<(String, u32, u32), ()>::new();
    let mut out = Vec::new();
    for site in raw {
        if seen.insert((site.path.clone(), site.line, site.column), ()).is_none() {
            out.push(site.clone());
        }
    }
    out
}

fn build_case(unit: &EqualityUnitIr, base_unit: Option<&EqualityUnitIr>, id: String, cache: &mut ProofCache) -> StudyCase {
    let source_digests = vec![(unit.path.clone(), unit.source_digest.clone())];
    let has_set = unit.comparators.iter().any(|c| c.kind == CollectionKind::Set);
    let has_map = unit.comparators.iter().any(|c| c.kind == CollectionKind::Map);
    let scope = match (has_set, has_map) {
        (true, true) => {
            "Equal-length collections of cardinality 0..=4: Sets over 3 equivalence classes (7,381 pairs) + Maps over 4 (keyClass, valClass) pairs (69,905 pairs) = 77,286 comparisons".to_string()
        }
        (true, false) => "Equal-length Sets of cardinality 0..=4 over 3 equivalence classes (7,381 pairs)".to_string(),
        (false, true) => "Equal-length Maps of cardinality 0..=4 over 4 (keyClass, valClass) pairs (69,905 pairs)".to_string(),
        (false, false) => "No Set/Map comparators extracted".to_string(),
    };
    let assumptions = vec![
        "Fresh acyclic objects with separate JavaScript identity and constant-0 component hashes (satisfying equal-size and hash prechecks)".to_string(),
        "Structural element/key comparator forms an equivalence relation over classes".to_string(),
        "Empty per-call comparison cache and read-only collection iteration".to_string(),
    ];

    match cached_proof(unit, cache) {
        Err(reason) => {
            let sites = collect_sites(unit, unit.comparators.first());
            StudyCase {
                study: "equality-match".to_string(),
                id,
                title: format!("{} ({})", unit.entry_name, unit.path),
                headline: format!("Structural equality in `{}` is outside proved scope: {reason}", unit.entry_name),
                status: StudyStatus::Unknown,
                scope,
                assumptions,
                source_digests,
                sites,
                summary_metrics: vec![("status".to_string(), "unknown".to_string())],
                input: String::new(),
                observations: vec![format!("Soundness blocker: {reason}")],
                alternatives: Vec::new(),
                interactive: Some(serde_json::json!({
                    "status": "unknown",
                    "reason": reason,
                })),
                coverage: "stopped at Unknown (soundness blocker)".to_string(),
                unknown_reason: Some(reason),
            }
        }
        Ok(proof) => {
            let primary_comp = proof
                .shortest_witness
                .as_ref()
                .and_then(|w| unit.comparators.iter().find(|c| c.kind == w.kind && c.fn_name == w.fn_name))
                .or_else(|| unit.comparators.first());
            let sites = collect_sites(unit, primary_comp);

            let mut observations = vec![format!(
                "Exhaustively compared {} / {} wrong decisions (Set: {} / {}, Map: {} / {}; {} false positives, {} false negatives).",
                format_u64(proof.wrong_decisions),
                format_u64(proof.total_comparisons),
                format_u64(proof.set_wrong),
                format_u64(proof.set_total),
                format_u64(proof.map_wrong),
                format_u64(proof.map_total),
                format_u64(proof.false_positives),
                format_u64(proof.false_negatives),
            )];

            let mut summary_metrics = vec![
                ("total_comparisons".to_string(), proof.total_comparisons.to_string()),
                ("wrong_decisions".to_string(), proof.wrong_decisions.to_string()),
                ("set_total".to_string(), proof.set_total.to_string()),
                ("set_wrong".to_string(), proof.set_wrong.to_string()),
                ("map_total".to_string(), proof.map_total.to_string()),
                ("map_wrong".to_string(), proof.map_wrong.to_string()),
                ("false_positives".to_string(), proof.false_positives.to_string()),
                ("false_negatives".to_string(), proof.false_negatives.to_string()),
            ];

            let mut diff_json = serde_json::Value::Null;
            if let Some(base) = base_unit {
                match cached_proof(base, cache) {
                    Ok(base_proof) => {
                        let delta = proof.wrong_decisions as i64 - base_proof.wrong_decisions as i64;
                        observations.push(format!(
                            "Base-to-head diff: {} -> {} wrong decisions (Set: {} -> {}, Map: {} -> {}).",
                            format_u64(base_proof.wrong_decisions),
                            format_u64(proof.wrong_decisions),
                            format_u64(base_proof.set_wrong),
                            format_u64(proof.set_wrong),
                            format_u64(base_proof.map_wrong),
                            format_u64(proof.map_wrong),
                        ));
                        summary_metrics.push(("base_wrong_decisions".to_string(), base_proof.wrong_decisions.to_string()));
                        summary_metrics.push(("diff_delta".to_string(), delta.to_string()));
                        diff_json = serde_json::json!({
                            "base_wrong_decisions": base_proof.wrong_decisions,
                            "head_wrong_decisions": proof.wrong_decisions,
                            "base_set_wrong": base_proof.set_wrong,
                            "head_set_wrong": proof.set_wrong,
                            "base_map_wrong": base_proof.map_wrong,
                            "head_map_wrong": proof.map_wrong,
                            "delta": delta,
                        });
                    }
                    Err(err) => {
                        observations.push(format!("Base-to-head diff: base was Unknown ({err}); head is now within proved scope."));
                    }
                }
            }

            let comps_json: Vec<serde_json::Value> = proof
                .collections
                .iter()
                .map(|c| {
                    serde_json::json!({
                        "kind": c.kind.label(),
                        "fn_name": c.fn_name,
                        "policy": c.policy.label(),
                        "total_comparisons": c.total_comparisons,
                        "wrong_decisions": c.wrong_decisions,
                        "false_positives": c.false_positives,
                        "false_negatives": c.false_negatives,
                    })
                })
                .collect();

            if let Some(ref w) = proof.shortest_witness {
                let left_str = format_sequence(w.kind, &w.left);
                let right_str = format_sequence(w.kind, &w.right);
                let def_label = format_class(w.kind, w.deficient_class);
                let pos_str = w.matched_left_positions.iter().map(usize::to_string).collect::<Vec<_>>().join(", ");

                let input = match w.reused_right_position {
                    Some(r_pos) => format!(
                        "{} {left_str} vs {right_str} => {} (expected {}): class {def_label} left positions [{pos_str}] both matched right position [{r_pos}]",
                        w.kind.label(),
                        w.actual,
                        w.expected,
                    ),
                    None => format!(
                        "{} {left_str} vs {right_str} => {} (expected {}): class {def_label} count {} vs {}",
                        w.kind.label(),
                        w.actual,
                        w.expected,
                        w.left_class_count,
                        w.right_class_count,
                    ),
                };

                observations.push(format!("Shortest counterexample (cardinality {}): {input}.", w.cardinality));

                let headline = match w.policy {
                    ConsumptionPolicy::RestartUnconsumed => format!(
                        "`{}` reuses matched right-hand {} entries without consuming them, giving {} / {} wrong equality decisions",
                        w.fn_name,
                        w.kind.label(),
                        format_u64(proof.wrong_decisions),
                        format_u64(proof.total_comparisons),
                    ),
                    ConsumptionPolicy::PopTailWithoutSwap => format!(
                        "`{}` pops the tail of the right-hand {} snapshot without swapping in the matched index, giving {} / {} wrong equality decisions",
                        w.fn_name,
                        w.kind.label(),
                        format_u64(proof.wrong_decisions),
                        format_u64(proof.total_comparisons),
                    ),
                    _ => format!(
                        "`{}` fails multiset equality on {} / {} comparisons",
                        w.fn_name,
                        format_u64(proof.wrong_decisions),
                        format_u64(proof.total_comparisons),
                    ),
                };

                let alternatives = vec![
                    StudyAlternative {
                        id: "current".to_string(),
                        label: format!("Current ({})", w.policy.label()),
                        summary: format!(
                            "{} / {} wrong decisions (Set: {} / {}, Map: {} / {})",
                            format_u64(proof.wrong_decisions),
                            format_u64(proof.total_comparisons),
                            format_u64(proof.set_wrong),
                            format_u64(proof.set_total),
                            format_u64(proof.map_wrong),
                            format_u64(proof.map_total),
                        ),
                        outcome: vec![input.clone()],
                        code: None,
                        highlight: None,
                        breaks: true,
                    },
                    StudyAlternative {
                        id: "swap-and-pop".to_string(),
                        label: "Snapshot right entries and swap-and-pop matched index".to_string(),
                        summary: format!(
                            "0 / {} wrong decisions: snapshot `remaining = Array.from(b)`, then on match at `i` run `remaining[i] = remaining[remaining.length - 1]; remaining.pop()`",
                            format_u64(proof.total_comparisons),
                        ),
                        outcome: vec![format!("{} {left_str} vs {right_str} => {}", w.kind.label(), w.expected)],
                        code: None,
                        highlight: None,
                        breaks: false,
                    },
                    StudyAlternative {
                        id: "splice-matched".to_string(),
                        label: "Remove matched index via `splice(i, 1)`".to_string(),
                        summary: format!(
                            "0 / {} wrong decisions: snapshot `remaining = Array.from(b)` and call `remaining.splice(i, 1)` on each match",
                            format_u64(proof.total_comparisons),
                        ),
                        outcome: vec![format!("{} {left_str} vs {right_str} => {}", w.kind.label(), w.expected)],
                        code: None,
                        highlight: None,
                        breaks: false,
                    },
                ];

                let interactive = serde_json::json!({
                    "status": "witness",
                    "total_comparisons": proof.total_comparisons,
                    "wrong_decisions": proof.wrong_decisions,
                    "set_total": proof.set_total,
                    "set_wrong": proof.set_wrong,
                    "map_total": proof.map_total,
                    "map_wrong": proof.map_wrong,
                    "false_positives": proof.false_positives,
                    "false_negatives": proof.false_negatives,
                    "comparators": comps_json,
                    "witness": {
                        "collection": w.kind.label(),
                        "fn_name": w.fn_name,
                        "policy": w.policy.label(),
                        "cardinality": w.cardinality,
                        "left": left_str,
                        "right": right_str,
                        "actual": w.actual,
                        "expected": w.expected,
                        "deficient_class": def_label,
                        "left_class_count": w.left_class_count,
                        "right_class_count": w.right_class_count,
                        "matched_left_positions": w.matched_left_positions,
                        "reused_right_position": w.reused_right_position,
                    },
                    "diff": diff_json,
                });

                StudyCase {
                    study: "equality-match".to_string(),
                    id,
                    title: format!("{} ({})", unit.entry_name, unit.path),
                    headline,
                    status: StudyStatus::Witness,
                    scope,
                    assumptions,
                    source_digests,
                    sites,
                    summary_metrics,
                    input,
                    observations,
                    alternatives,
                    interactive: Some(interactive),
                    coverage: format!(
                        "{} / {} decisions wrong (Set: {} / {}, Map: {} / {})",
                        format_u64(proof.wrong_decisions),
                        format_u64(proof.total_comparisons),
                        format_u64(proof.set_wrong),
                        format_u64(proof.set_total),
                        format_u64(proof.map_wrong),
                        format_u64(proof.map_total),
                    ),
                    unknown_reason: None,
                }
            } else {
                let interactive = serde_json::json!({
                    "status": "exhaustive_within_scope",
                    "total_comparisons": proof.total_comparisons,
                    "wrong_decisions": 0u64,
                    "set_total": proof.set_total,
                    "set_wrong": 0u64,
                    "map_total": proof.map_total,
                    "map_wrong": 0u64,
                    "false_positives": 0u64,
                    "false_negatives": 0u64,
                    "comparators": comps_json,
                    "diff": diff_json,
                });

                StudyCase {
                    study: "equality-match".to_string(),
                    id,
                    title: format!("{} ({})", unit.entry_name, unit.path),
                    headline: format!(
                        "`{}` consumes each matched right-hand entry once across all {} comparisons",
                        unit.entry_name,
                        format_u64(proof.total_comparisons),
                    ),
                    status: StudyStatus::ExhaustiveWithinScope,
                    scope,
                    assumptions,
                    source_digests,
                    sites,
                    summary_metrics,
                    input: String::new(),
                    observations,
                    alternatives: Vec::new(),
                    interactive: Some(interactive),
                    coverage: format!(
                        "0 / {} decisions wrong (Set: 0 / {}, Map: 0 / {})",
                        format_u64(proof.total_comparisons),
                        format_u64(proof.set_total),
                        format_u64(proof.map_total),
                    ),
                    unknown_reason: None,
                }
            }
        }
    }
}

/// Runs the exhaustive multiset-equality proof engine over `program` (with optional `before`
/// program for `--diff` contrast).
pub fn run(program: &Program, before: Option<&Program>) -> Vec<StudyCase> {
    let mut cache = ProofCache::new();
    let head_ir = extract_program(program);
    let base_map: BTreeMap<(String, String), EqualityUnitIr> = before
        .map(extract_program)
        .map(|ir| ir.into_iter().map(|u| ((u.path.clone(), u.entry_name.clone()), u)).collect())
        .unwrap_or_default();

    let mut id_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut cases = Vec::new();
    for unit in &head_ir {
        let base_id = format!("equality-match:{}:{}", unit.path, unit.entry_name);
        let count = id_counts.entry(base_id.clone()).or_insert(0);
        *count += 1;
        let id = if *count == 1 { base_id } else { format!("{base_id}:L{}", unit.entry_site.line) };
        let base_unit = base_map.get(&(unit.path.clone(), unit.entry_name.clone()));
        cases.push(build_case(unit, base_unit, id, &mut cache));
    }
    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_counts_for_all_four_policies() {
        let set_parent = prove_collection(CollectionKind::Set, "compareSets", ConsumptionPolicy::RestartUnconsumed);
        assert_eq!(set_parent.total_comparisons, 7_381);
        assert_eq!(set_parent.wrong_decisions, 3_180);
        assert_eq!(set_parent.false_positives, 3_180);
        assert_eq!(set_parent.false_negatives, 0);
        let sw = set_parent.shortest_witness.as_ref().unwrap();
        assert_eq!(sw.cardinality, 2);
        assert_eq!(format_sequence(sw.kind, &sw.left), "[A, A]");
        assert_eq!(format_sequence(sw.kind, &sw.right), "[A, B]");
        assert_eq!(sw.deficient_class, 0);
        assert_eq!(sw.matched_left_positions, vec![0, 1]);
        assert_eq!(sw.reused_right_position, Some(0));

        let map_parent = prove_collection(CollectionKind::Map, "compareMaps", ConsumptionPolicy::RestartUnconsumed);
        assert_eq!(map_parent.total_comparisons, 69_905);
        assert_eq!(map_parent.wrong_decisions, 17_148);
        assert_eq!(set_parent.total_comparisons + map_parent.total_comparisons, 77_286);
        assert_eq!(set_parent.wrong_decisions + map_parent.wrong_decisions, 20_328);

        let set_swap = prove_collection(CollectionKind::Set, "compareSets", ConsumptionPolicy::SwapAndPop);
        let map_swap = prove_collection(CollectionKind::Map, "compareMaps", ConsumptionPolicy::SwapAndPop);
        assert_eq!(set_swap.wrong_decisions, 0);
        assert_eq!(map_swap.wrong_decisions, 0);

        let set_splice = prove_collection(CollectionKind::Set, "compareSets", ConsumptionPolicy::SpliceMatched);
        let map_splice = prove_collection(CollectionKind::Map, "compareMaps", ConsumptionPolicy::SpliceMatched);
        assert_eq!(set_splice.wrong_decisions, 0);
        assert_eq!(map_splice.wrong_decisions, 0);

        let set_pop = prove_collection(CollectionKind::Set, "compareSets", ConsumptionPolicy::PopTailWithoutSwap);
        let map_pop = prove_collection(CollectionKind::Map, "compareMaps", ConsumptionPolicy::PopTailWithoutSwap);
        assert_eq!(set_pop.wrong_decisions, 1_230);
        assert_eq!(map_pop.wrong_decisions, 5_292);
        assert_eq!(set_pop.wrong_decisions + map_pop.wrong_decisions, 6_522);
    }
}
