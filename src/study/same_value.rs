//! Pure-Rust IEEE-754 Binary64 SameValue `-0` Constant-Folding Prover (`same-value-zero-folding`).
//!
//!
//! Compares exact IEEE-754 binary64 `SameValue` semantics (preserving `-0` vs `+0` via
//! `f64::to_bits` and canonicalizing all NaNs) against a constant-value-set evaluator storing
//! intermediate and final values in an ECMAScript `Set` (`SameValueZero` key canonicalization,
//! converting `-0` to `+0` unless tagged with a distinct sentinel `Symbol` on every insertion path
//! and restored on singleton readback).
//!
//! Memoizes level states by `(ref_bits, set_key, readback)` while retaining exact multiplicities
//! and minimum syntax trees across the finite depth-2 expression domain (`N_0 = 3`, `N_1 = 54`,
//! `N_2 = 14,691` under `{0, 1, 2}`, unary `-`, `Math.trunc`, `*`, `/`, `%`, `&&`, `??`) plus all
//! `2,916` ordered depth-1 conditional joins (`flag ? a : b`) = `17,607` decisions (`<= 20,000`
//! cap). Emits `StudyStatus::Witness` with shortest syntax-tree counterexamples and separating
//! reciprocal observer `1 / x`, `StudyStatus::ExhaustiveWithinScope` on zero errors, or
//! `StudyStatus::Unknown` on soundness blockers.

use super::value_flow;
use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::collections::BTreeMap;

pub const MAX_EXPRESSION_CAP: u64 = 20_000;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ExprSlot {
    Literal = 0,
    Unary = 1,
    Binary = 2,
    Logical = 3,
    Call = 4,
}

impl ExprSlot {
    pub const ALL: [Self; 5] = [Self::Literal, Self::Unary, Self::Binary, Self::Logical, Self::Call];

    pub const fn index(self) -> usize {
        self as usize
    }

    pub const fn label(self) -> &'static str {
        match self {
            Self::Literal => "Literal",
            Self::Unary => "UnaryExpression",
            Self::Binary => "BinaryExpression",
            Self::Logical => "LogicalExpression",
            Self::Call => "CallExpression",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum TagPolicy {
    /// Raw insertion into `Set` (ECMAScript `SameValueZero` converts `-0` to `+0`).
    Untagged,
    /// Exact `-0` check (`Object.is(v, -0)` in either operand order, or `v === 0 && 1 / v < 0`)
    /// substituting a distinct sentinel `Symbol`.
    ExactNegZeroSymbol,
    /// Broken `v === -0` / `v == -0` check that tags BOTH `+0` and `-0` as the sentinel.
    BrokenEqZeroSymbol,
    /// Unmodeled custom tagging or transformation.
    Unmodeled(String),
}

impl TagPolicy {
    pub fn label(&self) -> String {
        match self {
            Self::Untagged => "untagged (raw Set.add)".to_string(),
            Self::ExactNegZeroSymbol => "Object.is(-0) sentinel symbol".to_string(),
            Self::BrokenEqZeroSymbol => "broken === -0 sentinel (matches +0 too)".to_string(),
            Self::Unmodeled(reason) => format!("unmodeled tag ({reason})"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SlotExtractionIr {
    pub slot: ExprSlot,
    pub present: bool,
    pub tag: TagPolicy,
    pub supported_ops: Vec<String>,
    pub site: Option<StudySite>,
}

impl SlotExtractionIr {
    pub(super) fn absent(slot: ExprSlot) -> Self {
        Self { slot, present: false, tag: TagPolicy::Untagged, supported_ops: Vec::new(), site: None }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CollectionKind {
    /// Fresh built-in `new Set()` (`SameValueZero` key canonicalization).
    BuiltInSet,
    BuiltInMap,
    /// Parameterized / injected collection constructor or unverified collection parameter.
    Parameterized {
        detail: String,
    },
    /// Custom or non-`Set` collection.
    Custom {
        detail: String,
    },
}

impl CollectionKind {
    pub fn label(&self) -> String {
        match self {
            Self::BuiltInMap => "built-in Map keys (SameValueZero)".to_string(),
            Self::BuiltInSet => "built-in Set (SameValueZero)".to_string(),
            Self::Parameterized { detail } => format!("parameterized collection ({detail})"),
            Self::Custom { detail } => format!("custom collection ({detail})"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReadbackKind {
    /// Iterates the set to read `value`, then checks `size > 1` / `size === 1` for known constant.
    LoopAndSizeCheck { restores_sentinel: bool, sentinel_matches_tagger: bool },
    /// Checks `size === 1` and directly reads the singleton element (`[v] = set`, `next().value`, etc.).
    DirectSingleton { restores_sentinel: bool, sentinel_matches_tagger: bool },
    /// No singleton constant-result readback found.
    None,
}

impl ReadbackKind {
    pub fn has_constant_contract(&self) -> bool {
        !matches!(self, Self::None)
    }

    pub fn restores_matching_sentinel(&self) -> bool {
        match self {
            Self::LoopAndSizeCheck { restores_sentinel, sentinel_matches_tagger, .. }
            | Self::DirectSingleton { restores_sentinel, sentinel_matches_tagger } => *restores_sentinel && *sentinel_matches_tagger,
            Self::None => false,
        }
    }

    pub fn label(&self) -> &'static str {
        match self {
            Self::LoopAndSizeCheck { restores_sentinel: true, sentinel_matches_tagger: true, .. } => {
                "loop readback + size check (restores -0 sentinel)"
            }
            Self::LoopAndSizeCheck { .. } => "loop readback + size check (no -0 sentinel restore)",
            Self::DirectSingleton { restores_sentinel: true, sentinel_matches_tagger: true } => {
                "direct size === 1 readback (restores -0 sentinel)"
            }
            Self::DirectSingleton { .. } => "direct size === 1 readback (no -0 sentinel restore)",
            Self::None => "no singleton constant readback",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SameValueEvaluatorIr {
    pub path: String,
    pub source_digest: String,
    pub name: String,
    pub site: StudySite,
    pub collection_site: Option<StudySite>,
    pub tagger_site: Option<StudySite>,
    pub readback_site: Option<StudySite>,
    pub join_site: Option<StudySite>,
    pub collection: CollectionKind,
    pub slots: [SlotExtractionIr; 5],
    pub has_conditional_join: bool,
    pub conditional_merges_sets: bool,
    pub readback: ReadbackKind,
    pub unknown_reasons: Vec<String>,
}

const POS_ZERO_BITS: u64 = 0.0_f64.to_bits();
const NEG_ZERO_BITS: u64 = (-0.0_f64).to_bits();

// ---------------------------------------------------------------------------
// Exact IEEE-754 Binary64 SameValue & Set-Storage Model
// ---------------------------------------------------------------------------

#[inline]
pub fn canonical_same_value_bits(x: f64) -> u64 {
    if x.is_nan() { f64::NAN.to_bits() } else { x.to_bits() }
}

#[inline]
pub fn canonical_same_value_zero_bits(x: f64) -> u64 {
    if x.is_nan() {
        f64::NAN.to_bits()
    } else if x == 0.0 {
        POS_ZERO_BITS
    } else {
        x.to_bits()
    }
}

/// Key stored inside an ECMAScript `Set` (`SameValueZero` equality for numbers, distinct identity for sentinel).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SetKey {
    Number(u64),
    Sentinel,
}

/// Value observed on readback from the `Set` (and fed into parent expressions).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CandValue {
    Number(u64),
    UnrestoredSentinel,
}

#[inline]
fn store_in_set(val: CandValue, policy: &TagPolicy) -> SetKey {
    match val {
        CandValue::UnrestoredSentinel => SetKey::Sentinel,
        CandValue::Number(bits) => {
            let x = f64::from_bits(bits);
            let sv_bits = canonical_same_value_bits(x);
            let svz_bits = canonical_same_value_zero_bits(x);
            match policy {
                TagPolicy::Untagged => SetKey::Number(svz_bits),
                TagPolicy::ExactNegZeroSymbol => {
                    if sv_bits == NEG_ZERO_BITS {
                        SetKey::Sentinel
                    } else {
                        SetKey::Number(svz_bits)
                    }
                }
                TagPolicy::BrokenEqZeroSymbol => {
                    if sv_bits == POS_ZERO_BITS || sv_bits == NEG_ZERO_BITS {
                        SetKey::Sentinel
                    } else {
                        SetKey::Number(svz_bits)
                    }
                }
                TagPolicy::Unmodeled(_) => SetKey::Number(svz_bits),
            }
        }
    }
}

#[inline]
fn readback_from_set(key: SetKey, restores_sentinel: bool) -> CandValue {
    match key {
        SetKey::Number(bits) => CandValue::Number(bits),
        SetKey::Sentinel => {
            if restores_sentinel {
                CandValue::Number(NEG_ZERO_BITS)
            } else {
                CandValue::UnrestoredSentinel
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Minimum Syntax Tree & Memoized State Buckets
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExprAst {
    pub nodes: u16,
    pub depth: u8,
    pub op_rank: u8,
    pub left_nodes: u16,
    pub is_leaf: bool,
    pub text: String,
}

impl ExprAst {
    fn leaf(val: u8) -> Self {
        Self { nodes: 1, depth: 0, op_rank: 0, left_nodes: 0, is_leaf: true, text: val.to_string() }
    }

    fn unary_neg(inner: &Self) -> Self {
        let text = if inner.is_leaf { format!("-{}", inner.text) } else { format!("-({})", inner.text) };
        Self { nodes: inner.nodes + 1, depth: inner.depth + 1, op_rank: 1, left_nodes: inner.nodes, is_leaf: false, text }
    }

    fn math_trunc(inner: &Self) -> Self {
        Self {
            nodes: inner.nodes + 1,
            depth: inner.depth + 1,
            op_rank: 2,
            left_nodes: inner.nodes,
            is_leaf: false,
            text: format!("Math.trunc({})", inner.text),
        }
    }

    fn binary(op: &str, op_rank: u8, left: &Self, right: &Self) -> Self {
        let l = if left.is_leaf { left.text.clone() } else { format!("({})", left.text) };
        let r = if right.is_leaf { right.text.clone() } else { format!("({})", right.text) };
        Self {
            nodes: left.nodes + right.nodes + 1,
            depth: left.depth.max(right.depth) + 1,
            op_rank,
            left_nodes: left.nodes,
            is_leaf: false,
            text: format!("{l} {op} {r}"),
        }
    }

    fn sort_key(&self) -> (u16, u8, u8, u16, usize, &str) {
        (self.nodes, self.depth, self.op_rank, self.left_nodes, self.text.len(), self.text.as_str())
    }

    fn is_shorter_than(&self, other: &Self) -> bool {
        self.sort_key() < other.sort_key()
    }
}

#[derive(Debug, Clone)]
struct Bucket {
    count: u64,
    min_expr: ExprAst,
}

type StateKey = (u64, SetKey, CandValue);
type LevelMap = BTreeMap<StateKey, Bucket>;

fn insert_bucket(map: &mut LevelMap, key: StateKey, count: u64, expr: ExprAst) {
    map.entry(key)
        .and_modify(|b| {
            b.count += count;
            if expr.is_shorter_than(&b.min_expr) {
                b.min_expr = expr.clone();
            }
        })
        .or_insert(Bucket { count, min_expr: expr });
}

#[derive(Debug, Clone)]
struct ActiveOps {
    unary_neg: bool,
    math_trunc: bool,
    binary_ops: Vec<(&'static str, u8)>,
    logical_ops: Vec<(&'static str, u8)>,
    conditional_join: bool,
}

fn eval_binary_f64(op: &str, x: f64, y: f64) -> f64 {
    match op {
        "*" => x * y,
        "/" => x / y,
        "%" => x % y,
        "&&" => {
            if x != 0.0 && !x.is_nan() {
                y
            } else {
                x
            }
        }
        "??" => x,
        _ => x,
    }
}

fn eval_unary_cand(u: CandValue, op: fn(f64) -> f64) -> CandValue {
    match u {
        CandValue::Number(bits) => CandValue::Number(canonical_same_value_bits(op(f64::from_bits(bits)))),
        CandValue::UnrestoredSentinel => CandValue::UnrestoredSentinel,
    }
}

fn eval_binary_cand(op: &str, u: CandValue, v: CandValue) -> CandValue {
    match (u, v) {
        (CandValue::Number(ub), CandValue::Number(vb)) => {
            CandValue::Number(canonical_same_value_bits(eval_binary_f64(op, f64::from_bits(ub), f64::from_bits(vb))))
        }
        _ => CandValue::UnrestoredSentinel,
    }
}

fn step_level(prev: &LevelMap, ops: &ActiveOps, tags: &[TagPolicy; 5], restores_sentinel: bool) -> Result<LevelMap, String> {
    let mut next = LevelMap::new();
    let mut total: u64 = 0;

    // Leaves {0, 1, 2}
    for n in 0u8..=2u8 {
        let x = f64::from(n);
        let ref_bits = canonical_same_value_bits(x);
        let key = store_in_set(CandValue::Number(ref_bits), &tags[ExprSlot::Literal.index()]);
        let rb = readback_from_set(key, restores_sentinel);
        insert_bucket(&mut next, (ref_bits, key, rb), 1, ExprAst::leaf(n));
        total += 1;
    }

    // Unary & Call operations over previous level
    for (&(rx_bits, _, ux), bx) in prev {
        let rx = f64::from_bits(rx_bits);
        if ops.unary_neg {
            let r = canonical_same_value_bits(-rx);
            let raw_c = eval_unary_cand(ux, |v| -v);
            let key = store_in_set(raw_c, &tags[ExprSlot::Unary.index()]);
            let rb = readback_from_set(key, restores_sentinel);
            insert_bucket(&mut next, (r, key, rb), bx.count, ExprAst::unary_neg(&bx.min_expr));
            total += bx.count;
        }
        if ops.math_trunc {
            let r = canonical_same_value_bits(rx.trunc());
            let raw_c = eval_unary_cand(ux, f64::trunc);
            let key = store_in_set(raw_c, &tags[ExprSlot::Call.index()]);
            let rb = readback_from_set(key, restores_sentinel);
            insert_bucket(&mut next, (r, key, rb), bx.count, ExprAst::math_trunc(&bx.min_expr));
            total += bx.count;
        }
    }

    // Ordered pairs for binary and logical operators
    for (&(rx_bits, _, ux), bx) in prev {
        let rx = f64::from_bits(rx_bits);
        for (&(ry_bits, _, uy), by) in prev {
            let ry = f64::from_bits(ry_bits);
            let pair_count = bx.count.saturating_mul(by.count);
            for &(op, rank) in &ops.binary_ops {
                let r = canonical_same_value_bits(eval_binary_f64(op, rx, ry));
                let raw_c = eval_binary_cand(op, ux, uy);
                let key = store_in_set(raw_c, &tags[ExprSlot::Binary.index()]);
                let rb = readback_from_set(key, restores_sentinel);
                insert_bucket(&mut next, (r, key, rb), pair_count, ExprAst::binary(op, rank, &bx.min_expr, &by.min_expr));
                total += pair_count;
            }
            for &(op, rank) in &ops.logical_ops {
                let r = canonical_same_value_bits(eval_binary_f64(op, rx, ry));
                let raw_c = eval_binary_cand(op, ux, uy);
                let key = store_in_set(raw_c, &tags[ExprSlot::Logical.index()]);
                let rb = readback_from_set(key, restores_sentinel);
                insert_bucket(&mut next, (r, key, rb), pair_count, ExprAst::binary(op, rank, &bx.min_expr, &by.min_expr));
                total += pair_count;
            }
        }
    }

    if total > MAX_EXPRESSION_CAP {
        return Err(format!("expression domain size {total} exceeded {MAX_EXPRESSION_CAP}-expression cap"));
    }

    Ok(next)
}

// ---------------------------------------------------------------------------
// Public Proof Result Types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExprWitness {
    pub expr: String,
    pub ref_value: String,
    pub cand_value: String,
    pub observer: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JoinWitness {
    pub expr: String,
    pub is_false_singleton: bool,
    pub ref_summary: String,
    pub cand_summary: String,
    pub observer: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SameValueProof {
    pub level1_expressions: u64,
    pub level2_expressions: u64,
    pub join_decisions: u64,
    pub total_decisions: u64,
    pub wrong_expressions: u64,
    pub false_singletons: u64,
    pub wrong_constant_pairs: u64,
    pub total_wrong: u64,
    pub shortest_expr_witness: Option<ExprWitness>,
    pub shortest_join_witness: Option<JoinWitness>,
}

impl SameValueProof {
    pub fn has_bug(&self) -> bool {
        self.total_wrong > 0
    }
}

/// Pure proof kernel taking explicit slot policies and readback restoration flag.
pub fn prove_policies(
    tags: &[TagPolicy; 5],
    restores_sentinel: bool,
    ops_present: [bool; 5],
    binary_ops_list: &[&'static str],
    logical_ops_list: &[&'static str],
    conditional_join: bool,
) -> Result<SameValueProof, String> {
    for tag in tags {
        if let TagPolicy::Unmodeled(reason) = tag {
            return Err(format!("unmodeled tag policy: {reason}"));
        }
    }

    let ops = ActiveOps {
        unary_neg: ops_present[ExprSlot::Unary.index()],
        math_trunc: ops_present[ExprSlot::Call.index()],
        binary_ops: binary_ops_list
            .iter()
            .filter_map(|&op| match op {
                "*" => Some(("*", 3)),
                "/" => Some(("/", 4)),
                "%" => Some(("%", 5)),
                _ => None,
            })
            .collect(),
        logical_ops: logical_ops_list
            .iter()
            .filter_map(|&op| match op {
                "&&" => Some(("&&", 6)),
                "??" => Some(("??", 7)),
                _ => None,
            })
            .collect(),
        conditional_join,
    };

    let empty = LevelMap::new();
    let level0 = step_level(&empty, &ops, tags, restores_sentinel)?;
    let level1 = step_level(&level0, &ops, tags, restores_sentinel)?;
    let level2 = step_level(&level1, &ops, tags, restores_sentinel)?;

    let level1_expressions: u64 = level1.values().map(|b| b.count).sum();
    let level2_expressions: u64 = level2.values().map(|b| b.count).sum();

    let mut wrong_expressions: u64 = 0;
    let mut best_expr: Option<(ExprAst, u64, CandValue)> = None;

    for (&(ref_bits, _, cand_val), bucket) in &level2 {
        let wrong = cand_val != CandValue::Number(ref_bits);
        if wrong {
            wrong_expressions += bucket.count;
            let replace = match &best_expr {
                None => true,
                Some((prev_ast, _, _)) => bucket.min_expr.is_shorter_than(prev_ast),
            };
            if replace {
                best_expr = Some((bucket.min_expr.clone(), ref_bits, cand_val));
            }
        }
    }

    let mut join_decisions: u64 = 0;
    let mut false_singletons: u64 = 0;
    let mut wrong_constant_pairs: u64 = 0;
    let mut best_join: Option<((u16, u16, String, String), JoinWitness)> = None;

    if ops.conditional_join {
        for (&(rx_bits, kx, ux), bx) in &level1 {
            for (&(ry_bits, ky, _), by) in &level1 {
                let pair_count = bx.count.saturating_mul(by.count);
                join_decisions += pair_count;

                let ref_same = rx_bits == ry_bits;
                let set_singleton = kx == ky;
                let wrong_singleton = set_singleton && !ref_same;
                let wrong_const = set_singleton && ref_same && ux != CandValue::Number(rx_bits);

                if wrong_singleton || wrong_const {
                    if wrong_singleton {
                        false_singletons += pair_count;
                    } else {
                        wrong_constant_pairs += pair_count;
                    }
                    let rank_key =
                        (bx.min_expr.nodes + by.min_expr.nodes, bx.min_expr.nodes, bx.min_expr.text.clone(), by.min_expr.text.clone());
                    let replace = match &best_join {
                        None => true,
                        Some((prev_key, _)) => rank_key < *prev_key,
                    };
                    if replace {
                        let join_expr = format!("flag ? {} : {}", bx.min_expr.text, by.min_expr.text);
                        let witness = if wrong_singleton {
                            let ref_a = format_f64(f64::from_bits(rx_bits));
                            let ref_b = format_f64(f64::from_bits(ry_bits));
                            let cand_s = format_cand(ux);
                            JoinWitness {
                                expr: join_expr.clone(),
                                is_false_singleton: true,
                                ref_summary: format!("2 distinct values {{{ref_a}, {ref_b}}}"),
                                cand_summary: format!("collapsed to singleton {cand_s} (size === 1)"),
                                observer: format!(
                                    "1 / ({join_expr}): reference yields {} vs {}, folded constant yields {}",
                                    format_recip_f64(f64::from_bits(rx_bits)),
                                    format_recip_f64(f64::from_bits(ry_bits)),
                                    format_recip_cand(ux),
                                ),
                            }
                        } else {
                            let ref_s = format_f64(f64::from_bits(rx_bits));
                            let cand_s = format_cand(ux);
                            JoinWitness {
                                expr: join_expr.clone(),
                                is_false_singleton: false,
                                ref_summary: format!("constant {ref_s}"),
                                cand_summary: format!("folded to wrong constant {cand_s}"),
                                observer: format!(
                                    "1 / ({join_expr}): reference yields {}, folded constant yields {}",
                                    format_recip_f64(f64::from_bits(rx_bits)),
                                    format_recip_cand(ux),
                                ),
                            }
                        };
                        best_join = Some((rank_key, witness));
                    }
                }
            }
        }
    }

    let shortest_expr_witness = best_expr.map(|(ast, ref_bits, cand_val)| {
        let rx = f64::from_bits(ref_bits);
        let ref_s = format_f64(rx);
        let cand_s = format_cand(cand_val);
        let observer = match cand_val {
            CandValue::Number(ub) => {
                let u = f64::from_bits(ub);
                if rx == 0.0 && u == 0.0 {
                    format!("1 / ({}) => reference {} vs candidate {}", ast.text, format_recip_f64(rx), format_recip_f64(u),)
                } else {
                    format!("{} => reference {} vs candidate {}", ast.text, ref_s, cand_s)
                }
            }
            CandValue::UnrestoredSentinel => {
                format!("{} => reference {} vs candidate unrestored sentinel Symbol", ast.text, ref_s)
            }
        };
        ExprWitness { expr: ast.text, ref_value: ref_s, cand_value: cand_s, observer }
    });

    let total_decisions = level2_expressions + join_decisions;
    let total_wrong = wrong_expressions + false_singletons + wrong_constant_pairs;

    Ok(SameValueProof {
        level1_expressions,
        level2_expressions,
        join_decisions,
        total_decisions,
        wrong_expressions,
        false_singletons,
        wrong_constant_pairs,
        total_wrong,
        shortest_expr_witness,
        shortest_join_witness: best_join.map(|(_, w)| w),
    })
}

fn validate(ev: &SameValueEvaluatorIr) -> Result<(), String> {
    if let Some(reason) = ev.unknown_reasons.first() {
        return Err(reason.clone());
    }
    if !matches!(ev.collection, CollectionKind::BuiltInSet | CollectionKind::BuiltInMap) {
        return Err(ev.collection.label());
    }
    if !ev.readback.has_constant_contract() {
        return Err("no constant-result singleton readback contract".to_string());
    }

    Ok(())
}

pub fn prove_evaluator(ev: &SameValueEvaluatorIr) -> Result<SameValueProof, String> {
    validate(ev)?;
    let tags: [TagPolicy; 5] =
        [ev.slots[0].tag.clone(), ev.slots[1].tag.clone(), ev.slots[2].tag.clone(), ev.slots[3].tag.clone(), ev.slots[4].tag.clone()];
    let ops_present = [ev.slots[0].present, ev.slots[1].present, ev.slots[2].present, ev.slots[3].present, ev.slots[4].present];

    let mut binary_ops = Vec::new();
    for op in ["*", "/", "%"] {
        if ev.slots[ExprSlot::Binary.index()].supported_ops.iter().any(|s| s == op) {
            binary_ops.push(op);
        }
    }
    let mut logical_ops = Vec::new();
    for op in ["&&", "??"] {
        if ev.slots[ExprSlot::Logical.index()].supported_ops.iter().any(|s| s == op) {
            logical_ops.push(op);
        }
    }

    let restores_sentinel = ev.readback.restores_matching_sentinel();
    let conditional_join = ev.has_conditional_join && ev.conditional_merges_sets;

    prove_policies(&tags, restores_sentinel, ops_present, &binary_ops, &logical_ops, conditional_join)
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

fn format_f64(x: f64) -> String {
    if x.is_nan() {
        "NaN".to_string()
    } else if x.to_bits() == NEG_ZERO_BITS {
        "-0".to_string()
    } else if x.to_bits() == POS_ZERO_BITS {
        "+0".to_string()
    } else if x == f64::INFINITY {
        "+Infinity".to_string()
    } else if x == f64::NEG_INFINITY {
        "-Infinity".to_string()
    } else if x.fract() == 0.0 && x.abs() <= 1e15 {
        format!("{}", x as i64)
    } else {
        format!("{x}")
    }
}

fn format_cand(c: CandValue) -> String {
    match c {
        CandValue::Number(bits) => format_f64(f64::from_bits(bits)),
        CandValue::UnrestoredSentinel => "Symbol(negative-zero)".to_string(),
    }
}

fn format_recip_f64(x: f64) -> String {
    format_f64(1.0 / x)
}

fn format_recip_cand(c: CandValue) -> String {
    match c {
        CandValue::Number(bits) => format_recip_f64(f64::from_bits(bits)),
        CandValue::UnrestoredSentinel => "TypeError(Symbol)".to_string(),
    }
}

fn collect_sites(ev: &SameValueEvaluatorIr) -> Vec<StudySite> {
    let mut raw = Vec::new();
    // Put the first untagged failing insertion site (if any) or primary readback site first.
    if let Some(untagged_slot) = ev.slots.iter().find(|s| s.present && matches!(s.tag, TagPolicy::Untagged | TagPolicy::BrokenEqZeroSymbol))
        && let Some(ref site) = untagged_slot.site
    {
        raw.push(site.clone());
    }
    raw.push(ev.site.clone());
    if let Some(ref s) = ev.collection_site {
        raw.push(s.clone());
    }
    for slot in &ev.slots {
        if let Some(ref s) = slot.site {
            raw.push(s.clone());
        }
    }
    if let Some(ref s) = ev.join_site {
        raw.push(s.clone());
    }
    if let Some(ref s) = ev.tagger_site {
        raw.push(s.clone());
    }
    if let Some(ref s) = ev.readback_site {
        raw.push(s.clone());
    }

    let mut seen = BTreeMap::<(String, u32, u32), ()>::new();
    let mut out = Vec::new();
    for site in raw {
        if seen.insert((site.path.clone(), site.line, site.column), ()).is_none() {
            out.push(site);
        }
    }
    out
}

type Cache = BTreeMap<([(bool, TagPolicy, Vec<String>); 5], bool, bool), Result<SameValueProof, String>>;

fn cached(cache: &mut Cache, ev: &SameValueEvaluatorIr) -> Result<SameValueProof, String> {
    validate(ev)?;
    let slots = ev.slots.each_ref().map(|s| (s.present, s.tag.clone(), s.supported_ops.clone()));
    let key = (slots, ev.readback.restores_matching_sentinel(), ev.has_conditional_join && ev.conditional_merges_sets);
    cache.entry(key).or_insert_with(|| prove_evaluator(ev)).clone()
}

fn build_case(cache: &mut Cache, ev: &SameValueEvaluatorIr, base_ev: Option<&SameValueEvaluatorIr>, id: String) -> StudyCase {
    let sites = collect_sites(ev);
    let source_digests = vec![(ev.path.clone(), ev.source_digest.clone())];
    let scope = "IEEE-754 binary64 SameValue domain over leaves {0, 1, 2}, depth-1 (54) and depth-2 (14,691) expressions with unary -, Math.trunc, *, /, %, &&, ??, plus 2,916 depth-1 conditional joins (17,607 decisions, <= 20,000 cap)".to_string();
    let assumptions = vec![
        format!("Collection storage: {}.", ev.collection.label()),
        format!("Singleton readback: {}.", ev.readback.label()),
        "Reference semantics preserve signed zero (-0 vs +0) via IEEE-754 binary64 bits and merge all NaNs for SameValue.".to_string(),
    ];

    match cached(cache, ev) {
        Err(reason) => StudyCase {
            study: "same-value".to_string(),
            id,
            title: format!("{} ({})", ev.name, ev.path),
            headline: format!("SameValue `-0` constant-folding proof for `{}` is unknown: {reason}", ev.name),
            status: StudyStatus::Unknown,
            scope,
            assumptions,
            source_digests,
            sites,
            summary_metrics: vec![
                ("status".to_string(), "unknown".to_string()),
                ("collection".to_string(), ev.collection.label()),
                ("readback".to_string(), ev.readback.label().to_string()),
            ],
            input: String::new(),
            observations: vec![format!("Soundness blocker: {reason}")],
            alternatives: Vec::new(),
            interactive: Some(serde_json::json!({
                "status": "unknown",
                "reason": reason,
                "collection": ev.collection.label(),
                "readback": ev.readback.label(),
            })),
            coverage: "stopped at Unknown (soundness blocker)".to_string(),
            unknown_reason: Some(reason),
        },
        Ok(proof) => {
            let mut observations = vec![format!(
                "Evaluated {} decisions ({} depth-2 expressions + {} depth-1 conditional joins): {} wrong ({} expression values, {} false singletons, {} wrong constant pairs).",
                format_u64(proof.total_decisions),
                format_u64(proof.level2_expressions),
                format_u64(proof.join_decisions),
                format_u64(proof.total_wrong),
                format_u64(proof.wrong_expressions),
                format_u64(proof.false_singletons),
                format_u64(proof.wrong_constant_pairs),
            )];

            if let Some(ref ew) = proof.shortest_expr_witness {
                observations.push(format!("Shortest expression witness: `{}` — {}.", ew.expr, ew.observer));
            }
            if let Some(ref jw) = proof.shortest_join_witness {
                observations.push(format!(
                    "Shortest conditional join witness: `{}` — {} vs {}; {}.",
                    jw.expr, jw.ref_summary, jw.cand_summary, jw.observer
                ));
            }

            if let Some(base) = base_ev {
                match cached(cache, base) {
                    Ok(base_proof) => {
                        observations.push(format!(
                            "Base-to-head diff: {} -> {} wrong constant-folding decisions (out of {}).",
                            format_u64(base_proof.total_wrong),
                            format_u64(proof.total_wrong),
                            format_u64(proof.total_decisions),
                        ));
                    }
                    Err(err) => {
                        observations.push(format!("Base-to-head diff: base was Unknown ({err}); head is now within proved scope."));
                    }
                }
            }

            let summary_metrics = vec![
                ("total_decisions".to_string(), proof.total_decisions.to_string()),
                ("wrong_decisions".to_string(), proof.total_wrong.to_string()),
                ("level1_expressions".to_string(), proof.level1_expressions.to_string()),
                ("level2_expressions".to_string(), proof.level2_expressions.to_string()),
                ("wrong_expressions".to_string(), proof.wrong_expressions.to_string()),
                ("join_decisions".to_string(), proof.join_decisions.to_string()),
                ("false_singletons".to_string(), proof.false_singletons.to_string()),
                ("wrong_constant_pairs".to_string(), proof.wrong_constant_pairs.to_string()),
            ];

            let storage = if ev.collection == CollectionKind::BuiltInMap { "Map" } else { "Set" };
            if proof.has_bug() {
                let untagged_slots: Vec<&str> = ev
                    .slots
                    .iter()
                    .filter(|s| s.present && !matches!(s.tag, TagPolicy::ExactNegZeroSymbol))
                    .map(|s| s.slot.label())
                    .collect();

                let headline = if !untagged_slots.is_empty() && ev.readback.restores_matching_sentinel() {
                    format!(
                        "`{}` omits `-0` sentinel tagging on {} ({} / {} wrong constant-folding decisions)",
                        ev.name,
                        untagged_slots.join(", "),
                        format_u64(proof.total_wrong),
                        format_u64(proof.total_decisions),
                    )
                } else if untagged_slots.is_empty() && !ev.readback.restores_matching_sentinel() {
                    format!(
                        "`{}` tags `-0` into its {storage} without restoring the sentinel on singleton readback ({} / {} wrong decisions)",
                        ev.name,
                        format_u64(proof.total_wrong),
                        format_u64(proof.total_decisions),
                    )
                } else {
                    format!(
                        "`{}` stores constant values in a `{storage}` (`SameValueZero`) without preserving `-0` ({} / {} wrong constant-folding decisions)",
                        ev.name,
                        format_u64(proof.total_wrong),
                        format_u64(proof.total_decisions),
                    )
                };

                let input = if let Some(ref ew) = proof.shortest_expr_witness {
                    format!("`{}` -> {} (observer: {})", ew.expr, ew.cand_value, ew.observer)
                } else if let Some(ref jw) = proof.shortest_join_witness {
                    format!("`{}` -> {} (observer: {})", jw.expr, jw.cand_summary, jw.observer)
                } else {
                    String::new()
                };

                let alternatives = vec![
                    StudyAlternative {
                        id: "current".to_string(),
                        label: format!("Current {storage} storage"),
                        summary: format!(
                            "{} / {} wrong decisions ({} expressions, {} false singletons, {} wrong constant pairs)",
                            format_u64(proof.total_wrong),
                            format_u64(proof.total_decisions),
                            format_u64(proof.wrong_expressions),
                            format_u64(proof.false_singletons),
                            format_u64(proof.wrong_constant_pairs),
                        ),
                        outcome: vec![input.clone()],
                        code: None,
                        highlight: None,
                        breaks: true,
                    },
                    StudyAlternative {
                        id: "sentinel-tag-and-restore".to_string(),
                        label: "Tag `-0` with a private Symbol on every key insertion and restore on readback".to_string(),
                        summary: format!(
                            "0 / {} wrong decisions: wrap every numeric insertion with `Object.is(v, -0) ? NEGATIVE_ZERO : v` and restore `if (v === NEGATIVE_ZERO) v = -0` before singleton readback",
                            format_u64(proof.total_decisions),
                        ),
                        outcome: vec![
                            "`-0` stays `-0` (`1 / (-0) === -Infinity`), `0 * (-0)` stays `-0`, and `flag ? 0 : -0` has `size === 2` (not folded to a false constant)".to_string(),
                        ],
                        code: None,
                        highlight: None,
                        breaks: false,
                    },
                ];

                let interactive = serde_json::json!({
                    "status": "witness",
                    "total_decisions": proof.total_decisions,
                    "wrong_decisions": proof.total_wrong,
                    "level1_expressions": proof.level1_expressions,
                    "level2_expressions": proof.level2_expressions,
                    "wrong_expressions": proof.wrong_expressions,
                    "join_decisions": proof.join_decisions,
                    "false_singletons": proof.false_singletons,
                    "wrong_constant_pairs": proof.wrong_constant_pairs,
                    "shortest_expr_witness": proof.shortest_expr_witness.as_ref().map(|w| serde_json::json!({
                        "expr": w.expr,
                        "ref_value": w.ref_value,
                        "cand_value": w.cand_value,
                        "observer": w.observer,
                    })),
                    "shortest_join_witness": proof.shortest_join_witness.as_ref().map(|w| serde_json::json!({
                        "expr": w.expr,
                        "is_false_singleton": w.is_false_singleton,
                        "ref_summary": w.ref_summary,
                        "cand_summary": w.cand_summary,
                        "observer": w.observer,
                    })),
                });

                StudyCase {
                    study: "same-value".to_string(),
                    id,
                    title: format!("{} ({})", ev.name, ev.path),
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
                        "{} / {} decisions wrong ({} depth-2 expressions + {} conditional joins)",
                        format_u64(proof.total_wrong),
                        format_u64(proof.total_decisions),
                        format_u64(proof.level2_expressions),
                        format_u64(proof.join_decisions),
                    ),
                    unknown_reason: None,
                }
            } else {
                let interactive = serde_json::json!({
                    "status": "exhaustive_within_scope",
                    "total_decisions": proof.total_decisions,
                    "wrong_decisions": 0u64,
                    "level1_expressions": proof.level1_expressions,
                    "level2_expressions": proof.level2_expressions,
                    "wrong_expressions": 0u64,
                    "join_decisions": proof.join_decisions,
                    "false_singletons": 0u64,
                    "wrong_constant_pairs": 0u64,
                });

                StudyCase {
                    study: "same-value".to_string(),
                    id,
                    title: format!("{} ({})", ev.name, ev.path),
                    headline: format!(
                        "`{}` preserves `-0` across all {} constant-folding expression and join decisions",
                        ev.name,
                        format_u64(proof.total_decisions),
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
                        "0 / {} decisions wrong ({} depth-2 expressions + {} conditional joins)",
                        format_u64(proof.total_decisions),
                        format_u64(proof.level2_expressions),
                        format_u64(proof.join_decisions),
                    ),
                    unknown_reason: None,
                }
            }
        }
    }
}

/// Runs the exact binary64 SameValue `-0` constant-folding proof engine over `program` (with
/// optional `before` program for `--diff` comparison).
pub fn run(program: &Program, before: Option<&Program>) -> Vec<StudyCase> {
    let mut cache = Cache::new();
    let head_ir = value_flow::evaluators(program);
    let base_map: BTreeMap<(String, String), SameValueEvaluatorIr> = before
        .map(value_flow::evaluators)
        .map(|ir| ir.into_iter().map(|ev| ((ev.path.clone(), ev.name.clone()), ev)).collect())
        .unwrap_or_default();

    let mut id_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut cases = Vec::new();
    for ev in &head_ir {
        let base_id = format!("same-value:{}:{}", ev.path, ev.name);
        let count = id_counts.entry(base_id.clone()).or_insert(0);
        *count += 1;
        let id = if *count == 1 { base_id } else { format!("{base_id}:L{}", ev.site.line) };
        let base_ev = base_map.get(&(ev.path.clone(), ev.name.clone()));
        cases.push(build_case(&mut cache, ev, base_ev, id));
    }
    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

// ---------------------------------------------------------------------------
// Unit Tests (Exact IEEE-754 Binary64 Oracles & Brute-Force Cross-Check)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    const ALL_PRESENT: [bool; 5] = [true; 5];
    const BIN_OPS: [&str; 3] = ["*", "/", "%"];
    const LOG_OPS: [&str; 2] = ["&&", "??"];

    fn brute_force_counts(tags: [bool; 5]) -> (u64, u64, u64, u64, u64) {
        let store = |x: f64, tag: bool| -> f64 { if !tag && x == 0.0 { 0.0 } else { x } };
        let step = |xs: &[(f64, f64)]| -> Vec<(f64, f64)> {
            let mut out: Vec<(f64, f64)> = (0..=2).map(|i| (f64::from(i), store(f64::from(i), tags[0]))).collect();
            for &(x, u) in xs {
                out.push((-x, store(-u, tags[1])));
                out.push((x.trunc(), store(u.trunc(), tags[4])));
                for &(y, v) in xs {
                    for op in ["*", "/", "%", "&&", "??"] {
                        let t = tags[if op.len() == 1 { 2 } else { 3 }];
                        out.push((eval_binary_f64(op, x, y), store(eval_binary_f64(op, u, v), t)));
                    }
                }
            }
            out
        };
        let l0 = step(&[]);
        let l1 = step(&l0);
        let l2 = step(&l1);
        let wrong_expr = l2.iter().filter(|&&(x, u)| canonical_same_value_bits(x) != canonical_same_value_bits(u)).count() as u64;
        let mut false_sing = 0u64;
        let mut wrong_const = 0u64;
        for &(x, u) in &l1 {
            for &(y, v) in &l1 {
                let same = canonical_same_value_bits(x) == canonical_same_value_bits(y);
                let known = canonical_same_value_bits(u) == canonical_same_value_bits(v);
                if known && !same {
                    false_sing += 1;
                } else if known && same && canonical_same_value_bits(u) != canonical_same_value_bits(x) {
                    wrong_const += 1;
                }
            }
        }
        (l2.len() as u64, (l1.len() * l1.len()) as u64, wrong_expr, false_sing, wrong_const)
    }

    #[test]
    fn svelte_parent_exact_counts_and_shortest_witnesses() {
        let untagged = [TagPolicy::Untagged, TagPolicy::Untagged, TagPolicy::Untagged, TagPolicy::Untagged, TagPolicy::Untagged];
        let p = prove_policies(&untagged, false, ALL_PRESENT, &BIN_OPS, &LOG_OPS, true).unwrap();
        assert_eq!(p.level1_expressions, 54);
        assert_eq!(p.level2_expressions, 14_691);
        assert_eq!(p.join_decisions, 2_916);
        assert_eq!(p.total_decisions, 17_607);
        assert_eq!(p.wrong_expressions, 500);
        assert_eq!(p.false_singletons, 44);
        assert_eq!(p.wrong_constant_pairs, 1);
        assert_eq!(p.total_wrong, 545);

        let ew = p.shortest_expr_witness.as_ref().expect("expr witness");
        assert_eq!(ew.expr, "-0");
        assert_eq!(ew.ref_value, "-0");
        assert_eq!(ew.cand_value, "+0");
        assert!(ew.observer.contains("-Infinity") && ew.observer.contains("+Infinity"), "{}", ew.observer);

        let jw = p.shortest_join_witness.as_ref().expect("join witness");
        assert_eq!(jw.expr, "flag ? 0 : -0");
        assert!(jw.is_false_singleton);

        // Cross-check against unmemoized brute-force enumerator
        let (bf_l2, bf_j, bf_we, bf_fs, bf_wc) = brute_force_counts([false; 5]);
        assert_eq!(
            (p.level2_expressions, p.join_decisions, p.wrong_expressions, p.false_singletons, p.wrong_constant_pairs),
            (bf_l2, bf_j, bf_we, bf_fs, bf_wc)
        );
    }

    #[test]
    fn svelte_fix_scores_zero_and_partial_binary_omission_reintroduces_315_errors() {
        let full_fix = [
            TagPolicy::ExactNegZeroSymbol,
            TagPolicy::ExactNegZeroSymbol,
            TagPolicy::ExactNegZeroSymbol,
            TagPolicy::ExactNegZeroSymbol,
            TagPolicy::ExactNegZeroSymbol,
        ];
        let ok = prove_policies(&full_fix, true, ALL_PRESENT, &BIN_OPS, &LOG_OPS, true).unwrap();
        assert_eq!(ok.total_decisions, 17_607);
        assert_eq!(ok.total_wrong, 0);
        assert!(!ok.has_bug());
        assert!(ok.shortest_expr_witness.is_none());
        assert!(ok.shortest_join_witness.is_none());

        // Broken partial fix: omits binary-result `-0` tag only -> 315 errors, shortest witness `0 * (-0)`.
        let missing_binary = [
            TagPolicy::ExactNegZeroSymbol,
            TagPolicy::ExactNegZeroSymbol,
            TagPolicy::Untagged,
            TagPolicy::ExactNegZeroSymbol,
            TagPolicy::ExactNegZeroSymbol,
        ];
        let partial = prove_policies(&missing_binary, true, ALL_PRESENT, &BIN_OPS, &LOG_OPS, true).unwrap();
        assert_eq!(partial.total_decisions, 17_607);
        assert_eq!(partial.total_wrong, 315);
        assert_eq!(partial.wrong_expressions, 315);
        assert_eq!(partial.false_singletons, 0);
        assert_eq!(partial.wrong_constant_pairs, 0);
        let ew = partial.shortest_expr_witness.as_ref().expect("partial expr witness");
        assert_eq!(ew.expr, "0 * (-0)");
        assert_eq!(ew.ref_value, "-0");
        assert_eq!(ew.cand_value, "+0");

        let (_, _, bf_we, bf_fs, bf_wc) = brute_force_counts([true, true, false, true, true]);
        assert_eq!((partial.wrong_expressions, partial.false_singletons, partial.wrong_constant_pairs), (bf_we, bf_fs, bf_wc));
    }

    #[test]
    fn missing_readback_restore_and_broken_eq_zero_tag_fail() {
        let full_tags = [
            TagPolicy::ExactNegZeroSymbol,
            TagPolicy::ExactNegZeroSymbol,
            TagPolicy::ExactNegZeroSymbol,
            TagPolicy::ExactNegZeroSymbol,
            TagPolicy::ExactNegZeroSymbol,
        ];
        let no_restore = prove_policies(&full_tags, false, ALL_PRESENT, &BIN_OPS, &LOG_OPS, true).unwrap();
        assert!(no_restore.has_bug());
        assert_eq!(no_restore.shortest_expr_witness.as_ref().unwrap().expr, "-0");

        let broken_eq = [
            TagPolicy::BrokenEqZeroSymbol,
            TagPolicy::BrokenEqZeroSymbol,
            TagPolicy::BrokenEqZeroSymbol,
            TagPolicy::BrokenEqZeroSymbol,
            TagPolicy::BrokenEqZeroSymbol,
        ];
        let eq_proof = prove_policies(&broken_eq, true, ALL_PRESENT, &BIN_OPS, &LOG_OPS, true).unwrap();
        assert!(eq_proof.has_bug());
        assert!(eq_proof.false_singletons > 0);
    }
}
