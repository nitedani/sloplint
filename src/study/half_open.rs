//! Pure Rust Monotone IEEE-754 Binary64 Half-Open Range Rounding Prover.
//!
//! For each half-open float range mapping
//! `v(k) = round(round((k / 2^53) * round(hi - lo)) + lo)` over the 53-bit
//! fraction lattice `0 <= k < 2^53`:
//! - Exploits exact IEEE-754 monotonicity in `k` to locate the first draw `k_first`
//!   reaching `hi` in `O(53)` evaluations per interval and count the entire failing
//!   suffix `2^53 - k_first` in exact arithmetic.
//! - Exhausts all 528 ordered integer pairs `-16 <= lo < hi <= 16`
//!   (`4,755,801,206,503,243,776` decisions per API) plus 4 canonical boundary
//!   intervals (`[10, 20)`, `[1e16, 1e16 + 2)`, `[-1e16 - 2, -1e16)`, `[-Number.MIN_VALUE, 0)`).
//! - Verifies bit-level predecessor repairs against `f64::next_down(hi) < hi`.

use super::value_flow;
use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::collections::{BTreeMap, BTreeSet};

pub const LATTICE_BITS: u32 = 53;
pub const LATTICE_SIZE: u64 = 1u64 << LATTICE_BITS;
pub const GRID_MIN: i32 = -16;
pub const GRID_MAX: i32 = 16;
pub const GRID_PAIRS: u64 = 528;
pub const GRID_DECISIONS_PER_API: u128 = (GRID_PAIRS as u128) * (LATTICE_SIZE as u128);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FractionSource {
    /// Built-in `Math.random()` (IEEE-754 binary64 uniform 53-bit draw in `[0, 1)`).
    MathRandom,
    /// Verified 53-bit uniform integer assembly divided by `2^53`.
    Bits53 { detail: String },
    /// Custom RNG dividing by a non-53-bit scale or assembling a non-53-bit numerator.
    Non53Bit { detail: String },
    /// Unresolved or opaque fraction draw whose lattice precision cannot be proved.
    Unverified { reason: String },
}

impl FractionSource {
    pub fn is_53_bit(&self) -> bool {
        matches!(self, Self::MathRandom | Self::Bits53 { .. })
    }

    pub fn label(&self) -> String {
        match self {
            Self::MathRandom => "Math.random() (53-bit uniform [0, 1))".to_string(),
            Self::Bits53 { detail } => format!("53-bit uniform draw ({detail})"),
            Self::Non53Bit { detail } => format!("non-53-bit RNG ({detail})"),
            Self::Unverified { reason } => format!("unverified fraction source ({reason})"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExclusionContract {
    /// Leading doc comment explicitly specifies `[lo, hi)` or upper-bound exclusion.
    DocHalfOpen { detail: String },
    /// Runtime order guard enforces non-empty strict ordering (`lo >= hi` / `hi > lo`).
    RuntimeOrderGuard { detail: String },
    /// Strict upper-bound check on the mapped result (`v < hi` / `v >= hi` / `v === hi` / `v !== hi`).
    EndpointGuard { detail: String },
    /// Leading doc comment specifies a closed interval `[lo, hi]` or inclusive upper bound.
    ExplicitClosed { detail: String },
    /// No exclusion evidence found (ambiguous closed vs half-open contract).
    Ambiguous,
}

impl ExclusionContract {
    pub fn proves_exclusive(&self) -> bool {
        matches!(self, Self::DocHalfOpen { .. } | Self::RuntimeOrderGuard { .. } | Self::EndpointGuard { .. })
    }

    pub fn label(&self) -> String {
        match self {
            Self::DocHalfOpen { detail } => format!("doc half-open contract ({detail})"),
            Self::RuntimeOrderGuard { detail } => format!("runtime order guard ({detail})"),
            Self::EndpointGuard { detail } => format!("upper-endpoint guard ({detail})"),
            Self::ExplicitClosed { detail } => format!("explicit closed interval ({detail})"),
            Self::Ambiguous => "no upper-bound exclusion evidence".to_string(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TransformKind {
    /// Canonical `draw * (hi - lo) + lo` (or commutative equivalents).
    CanonicalAffine,
    /// Equivalent in real arithmetic but different IEEE-754 rounding order (e.g. `(1 - draw) * lo + draw * hi`).
    ChangedRoundingOrder { detail: String },
    /// Non-affine float transform applied to the draw (e.g. `Math.pow(draw, ...)`).
    NonAffine { detail: String },
}

impl TransformKind {
    pub fn label(&self) -> String {
        match self {
            Self::CanonicalAffine => "draw * (hi - lo) + lo".to_string(),
            Self::ChangedRoundingOrder { detail } => format!("changed rounding order ({detail})"),
            Self::NonAffine { detail } => format!("non-affine transform ({detail})"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BitStep {
    Sub1,
    Add1,
    Unchanged,
}

impl BitStep {
    pub fn label(self) -> &'static str {
        match self {
            Self::Sub1 => "bits - 1n",
            Self::Add1 => "bits + 1n",
            Self::Unchanged => "bits",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ZeroCase {
    /// Returns `-Number.MIN_VALUE` (exact `0.0_f64.next_down()`).
    NegMinValue,
    /// Returns `+Number.MIN_VALUE` (exceeds `0`).
    PosMinValue,
    /// Returns `0` / `-0` (still equals `0`).
    Zero,
    /// No zero special case: falls through to bit adjustment on `+0.0`.
    Fallthrough,
}

impl ZeroCase {
    pub fn label(self) -> &'static str {
        match self {
            Self::NegMinValue => "-Number.MIN_VALUE",
            Self::PosMinValue => "+Number.MIN_VALUE",
            Self::Zero => "0",
            Self::Fallthrough => "fallthrough (no max === 0 guard)",
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum EndpointPolicy {
    /// Unprotected `draw * (hi - lo) + lo`.
    Raw,
    /// Clamps back to `hi` (`Math.min(v, hi)` / `if (v >= hi) return hi`) — still emits `hi`.
    ClampedToMax,
    /// Clamps back to `lo` (`if (v >= hi) return lo`).
    ClampedToLo,
    /// IEEE-754 bit-level predecessor via `DataView` or `Float64Array`/`BigUint64Array`.
    PrevFloat { zero_case: ZeroCase, positive_step: BitStep, negative_step: BitStep, helper_name: Option<String> },
    /// Subtracts a constant delta from `hi` (`hi - Number.EPSILON`, etc.).
    SubtractConstant { delta: f64, expr: String },
    /// Rejection loop or recursive redraw while `v >= hi` with a fresh draw on each attempt.
    RejectionRetry { mechanism: String },
    /// Unrecognized upper-endpoint branch that cannot be soundly modeled.
    Opaque { reason: String },
}

impl EndpointPolicy {
    pub fn label(&self) -> String {
        match self {
            Self::Raw => "unprotected affine map".to_string(),
            Self::ClampedToMax => "broken clamp returning max".to_string(),
            Self::ClampedToLo => "fallback returning min".to_string(),
            Self::PrevFloat { zero_case, positive_step, negative_step, helper_name } => {
                let via = helper_name.as_deref().map_or_else(String::new, |h| format!(" via `{h}`"));
                format!(
                    "bit-level predecessor{via} (zero: {}, hi>0: {}, hi<0: {})",
                    zero_case.label(),
                    positive_step.label(),
                    negative_step.label(),
                )
            }
            Self::SubtractConstant { expr, .. } => format!("constant subtraction fallback ({expr})"),
            Self::RejectionRetry { mechanism } => format!("rejection retry ({mechanism})"),
            Self::Opaque { reason } => format!("opaque endpoint protection ({reason})"),
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct HalfOpenCandidateIr {
    pub path: String,
    pub fn_name: String,
    pub lo_param: String,
    pub hi_param: String,
    pub fraction_source: FractionSource,
    pub transform: TransformKind,
    pub contract: ExclusionContract,
    pub policy: EndpointPolicy,
    pub sites: Vec<StudySite>,
    pub source_digests: Vec<(String, String)>,
}

/// Four canonical boundary intervals kept separate from the 528-pair integer grid.
pub const BOUNDARY_INTERVALS: [(&str, f64, f64); 4] = [
    ("[10, 20)", 10.0, 20.0),
    ("[1e16, 1e16 + 2)", 1e16, 1e16 + 2.0),
    ("[-1e16 - 2, -1e16)", -1e16 - 2.0, -1e16),
    ("[-Number.MIN_VALUE, 0)", -f64::from_bits(1), 0.0),
];

// ---------------------------------------------------------------------------
// Public Proof Types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq)]
pub struct IntervalOutcome {
    pub label: String,
    pub lo: f64,
    pub hi: f64,
    pub k_first_hit: u64,
    pub raw_hits: u64,
    pub wrong_draws: u64,
    pub predecessor_mismatches: u64,
    pub emitted_at_hit: f64,
    pub expected_predecessor: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct HalfOpenWitness {
    pub interval_label: String,
    pub lo: f64,
    pub hi: f64,
    pub k_first: u64,
    pub wrong_draws_in_interval: u64,
    pub emitted_value: f64,
    pub neighbor_value: f64,
    pub expected_predecessor: f64,
    pub from_boundary_set: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub struct HalfOpenProof {
    pub grid_pairs: u64,
    pub grid_decisions: u128,
    pub failing_grid_pairs: u64,
    pub failing_grid_draws: u64,
    pub raw_grid_hit_pairs: u64,
    pub raw_grid_hits: u64,
    pub boundary_outcomes: Vec<IntervalOutcome>,
    pub failing_boundary_draws: u64,
    pub shortest_witness: Option<HalfOpenWitness>,
}

impl HalfOpenProof {
    pub fn has_bug(&self) -> bool {
        self.failing_grid_draws > 0 || self.failing_boundary_draws > 0
    }
}

// ---------------------------------------------------------------------------
// Exact IEEE-754 Binary64 Monotone Prover
// ---------------------------------------------------------------------------

/// Evaluates `round(round((k / 2^53) * round(hi - lo)) + lo)` in strict IEEE-754 binary64.
#[inline]
pub fn eval_affine_f64(lo: f64, hi: f64, k: u64) -> f64 {
    let frac = (k as f64) / (LATTICE_SIZE as f64);
    let width = hi - lo;
    let scaled = frac * width;
    scaled + lo
}

/// Evaluates a bit-level predecessor policy on `hi`.
pub fn eval_prev_float(hi: f64, zero_case: ZeroCase, positive_step: BitStep, negative_step: BitStep) -> f64 {
    if hi == 0.0 {
        return match zero_case {
            ZeroCase::NegMinValue => -f64::from_bits(1),
            ZeroCase::PosMinValue => f64::from_bits(1),
            ZeroCase::Zero => 0.0,
            ZeroCase::Fallthrough => apply_bit_step(0.0_f64.to_bits(), negative_step),
        };
    }
    let step = if hi > 0.0 { positive_step } else { negative_step };
    apply_bit_step(hi.to_bits(), step)
}

fn apply_bit_step(bits: u64, step: BitStep) -> f64 {
    let next = match step {
        BitStep::Sub1 => bits.wrapping_sub(1),
        BitStep::Add1 => bits.wrapping_add(1),
        BitStep::Unchanged => bits,
    };
    f64::from_bits(next)
}

/// Binary searches the monotone 53-bit fraction lattice `0..2^53` for interval `[lo, hi)`.
pub fn prove_interval(label: impl Into<String>, lo: f64, hi: f64, policy: &EndpointPolicy) -> IntervalOutcome {
    let label = label.into();
    let expected_predecessor = hi.next_down();
    let (mut l, mut r) = (0u64, LATTICE_SIZE);
    while l < r {
        let mid = l + (r - l) / 2;
        if eval_affine_f64(lo, hi, mid) < hi {
            l = mid + 1;
        } else {
            r = mid;
        }
    }
    if l == LATTICE_SIZE {
        return IntervalOutcome {
            label,
            lo,
            hi,
            k_first_hit: LATTICE_SIZE,
            raw_hits: 0,
            wrong_draws: 0,
            predecessor_mismatches: 0,
            emitted_at_hit: eval_affine_f64(lo, hi, LATTICE_SIZE - 1),
            expected_predecessor,
        };
    }

    let raw_hits = LATTICE_SIZE - l;
    let (emitted, wrong_draws, pred_mismatch) = match policy {
        EndpointPolicy::Raw | EndpointPolicy::ClampedToMax => (hi, raw_hits, raw_hits),
        EndpointPolicy::ClampedToLo => (lo, 0, 0),
        EndpointPolicy::RejectionRetry { .. } => (eval_affine_f64(lo, hi, l.saturating_sub(1)), 0, 0),
        EndpointPolicy::SubtractConstant { delta, .. } => {
            let y = hi - delta;
            let bad = !y.is_finite() || y < lo || y >= hi;
            (y, if bad { raw_hits } else { 0 }, if y != expected_predecessor { raw_hits } else { 0 })
        }
        EndpointPolicy::PrevFloat { zero_case, positive_step, negative_step, .. } => {
            let y = eval_prev_float(hi, *zero_case, *positive_step, *negative_step);
            let out_of_range = !y.is_finite() || y < lo || y >= hi;
            let mismatch = y != expected_predecessor;
            let wrong = if out_of_range || mismatch { raw_hits } else { 0 };
            (y, wrong, if mismatch { raw_hits } else { 0 })
        }
        EndpointPolicy::Opaque { .. } => (hi, raw_hits, raw_hits),
    };

    IntervalOutcome {
        label,
        lo,
        hi,
        k_first_hit: l,
        raw_hits,
        wrong_draws,
        predecessor_mismatches: pred_mismatch,
        emitted_at_hit: emitted,
        expected_predecessor,
    }
}

/// Runs the full 528-pair `-16..=16` integer grid proof plus the 4 canonical boundary intervals.
pub fn prove_policy(policy: &EndpointPolicy) -> HalfOpenProof {
    let mut grid_pairs = 0u64;
    let mut failing_grid_pairs = 0u64;
    let mut failing_grid_draws = 0u64;
    let mut raw_grid_hit_pairs = 0u64;
    let mut raw_grid_hits = 0u64;
    let mut shortest_witness: Option<HalfOpenWitness> = None;

    for width in 1..=(GRID_MAX - GRID_MIN) {
        for lo_i in (0..=GRID_MAX).chain((GRID_MIN..0).rev()) {
            let hi_i = lo_i + width;
            if hi_i > GRID_MAX {
                continue;
            }
            grid_pairs += 1;
            let label = format!("[{lo_i}, {hi_i})");
            let out = prove_interval(label, f64::from(lo_i), f64::from(hi_i), policy);
            if out.raw_hits > 0 {
                raw_grid_hit_pairs += 1;
                raw_grid_hits += out.raw_hits;
            }
            if out.wrong_draws > 0 {
                failing_grid_pairs += 1;
                failing_grid_draws += out.wrong_draws;
                if shortest_witness.is_none() {
                    let neighbor = eval_affine_f64(out.lo, out.hi, out.k_first_hit.saturating_sub(1));
                    shortest_witness = Some(HalfOpenWitness {
                        interval_label: out.label,
                        lo: out.lo,
                        hi: out.hi,
                        k_first: out.k_first_hit,
                        wrong_draws_in_interval: out.wrong_draws,
                        emitted_value: out.emitted_at_hit,
                        neighbor_value: neighbor,
                        expected_predecessor: out.expected_predecessor,
                        from_boundary_set: false,
                    });
                }
            }
        }
    }

    let mut boundary_outcomes = Vec::with_capacity(BOUNDARY_INTERVALS.len());
    let mut failing_boundary_draws = 0u64;
    for &(label, lo, hi) in &BOUNDARY_INTERVALS {
        let out = prove_interval(label, lo, hi, policy);
        if out.wrong_draws > 0 {
            failing_boundary_draws += out.wrong_draws;
            if shortest_witness.is_none() {
                let neighbor = eval_affine_f64(out.lo, out.hi, out.k_first_hit.saturating_sub(1));
                shortest_witness = Some(HalfOpenWitness {
                    interval_label: out.label.clone(),
                    lo: out.lo,
                    hi: out.hi,
                    k_first: out.k_first_hit,
                    wrong_draws_in_interval: out.wrong_draws,
                    emitted_value: out.emitted_at_hit,
                    neighbor_value: neighbor,
                    expected_predecessor: out.expected_predecessor,
                    from_boundary_set: true,
                });
            }
        }
        boundary_outcomes.push(out);
    }

    HalfOpenProof {
        grid_pairs,
        grid_decisions: u128::from(grid_pairs) * u128::from(LATTICE_SIZE),
        failing_grid_pairs,
        failing_grid_draws,
        raw_grid_hit_pairs,
        raw_grid_hits,
        boundary_outcomes,
        failing_boundary_draws,
        shortest_witness,
    }
}

fn validate(cand: &HalfOpenCandidateIr) -> Result<(), String> {
    if !cand.fraction_source.is_53_bit() {
        return Err(cand.fraction_source.label());
    }
    if !matches!(cand.transform, TransformKind::CanonicalAffine) {
        return Err(cand.transform.label());
    }
    if !cand.contract.proves_exclusive() {
        return Err(cand.contract.label());
    }
    if let EndpointPolicy::Opaque { ref reason } = cand.policy {
        return Err(format!("opaque endpoint protection: {reason}"));
    }
    Ok(())
}

pub fn prove_candidate(cand: &HalfOpenCandidateIr) -> Result<HalfOpenProof, String> {
    validate(cand)?;
    Ok(prove_policy(&cand.policy))
}

// ---------------------------------------------------------------------------
// Entry Point (`crate::rules::proofs` and library callers)
// ---------------------------------------------------------------------------

type BaseEntry<'a> = (&'a HalfOpenCandidateIr, Result<HalfOpenProof, String>);

pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let mut cache = Vec::<(EndpointPolicy, HalfOpenProof)>::new();
    let mut prove = |cand: &HalfOpenCandidateIr| {
        validate(cand)?;
        if let Some((_, proof)) = cache.iter().find(|(policy, _)| *policy == cand.policy) {
            return Ok(proof.clone());
        }
        let proof = prove_policy(&cand.policy);
        cache.push((cand.policy.clone(), proof.clone()));
        Ok(proof)
    };
    let head_ir = value_flow::ranges(head);
    if head_ir.is_empty() {
        return Vec::new();
    }

    let base_ir = base.map(value_flow::ranges);
    let mut base_by_key: BTreeMap<(String, String), BaseEntry<'_>> = BTreeMap::new();
    if let Some(bir) = &base_ir {
        for bc in bir {
            let res = prove(bc);
            base_by_key.insert((bc.path.clone(), bc.fn_name.clone()), (bc, res));
        }
    }

    let mut cases = Vec::new();
    let mut used_ids: BTreeSet<String> = BTreeSet::new();

    for cand in &head_ir {
        let base_id = format!("half-open:{}:{}", cand.path, cand.fn_name);
        let mut id = base_id.clone();
        let mut suffix = 2usize;
        while !used_ids.insert(id.clone()) {
            id = format!("{base_id}#{suffix}");
            suffix += 1;
        }

        let sites = collect_sites(&cand.sites);
        let title = format!("Half-open range rounding in {} ({})", cand.fn_name, cand.path);
        let base_match = base_by_key.get(&(cand.path.clone(), cand.fn_name.clone()));

        match prove(cand) {
            Ok(proof) => cases.push(build_proved_case(id, title, cand, &proof, sites, base.is_some(), base_match)),
            Err(reason) => cases.push(build_unknown_case(id, title, cand, reason, sites)),
        }
    }

    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

fn build_proved_case(
    id: String,
    title: String,
    cand: &HalfOpenCandidateIr,
    proof: &HalfOpenProof,
    sites: Vec<StudySite>,
    has_base: bool,
    base_match: Option<&BaseEntry<'_>>,
) -> StudyCase {
    let status = if proof.has_bug() { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };

    let headline = if proof.has_bug() {
        if proof.failing_grid_draws > 0 {
            format!(
                "Half-open range `{}` rounds to the excluded upper endpoint on {}/{} integer-grid pairs ({} failing draws across {} 53-bit decisions)",
                cand.fn_name, proof.failing_grid_pairs, proof.grid_pairs, proof.failing_grid_draws, proof.grid_decisions,
            )
        } else {
            format!(
                "Half-open range `{}` violates the excluded upper endpoint on boundary intervals ({} failing draws)",
                cand.fn_name, proof.failing_boundary_draws,
            )
        }
    } else {
        format!(
            "Half-open range `{}` stays strictly below its upper endpoint across all {} integer-grid pairs ({} 53-bit decisions) and 4 boundary intervals",
            cand.fn_name, proof.grid_pairs, proof.grid_decisions,
        )
    };

    let input = match &proof.shortest_witness {
        Some(w) => format!(
            "{} with k = {} (draw = {}/2^53, result = {}, expected < {})",
            w.interval_label,
            w.k_first,
            w.k_first,
            format_f64_exact(w.emitted_value),
            format_f64_exact(w.hi),
        ),
        None => String::new(),
    };

    let mut observations = Vec::new();
    if let Some(w) = &proof.shortest_witness {
        observations.push(format!(
            "Shortest witness: {} at k = {} emits {} (expected predecessor {} < {}); passing neighbor k = {} emits {}.",
            w.interval_label,
            w.k_first,
            format_f64_exact(w.emitted_value),
            format_f64_exact(w.expected_predecessor),
            format_f64_exact(w.hi),
            w.k_first.saturating_sub(1),
            format_f64_exact(w.neighbor_value),
        ));
    }
    observations.push(format!(
        "Integer grid -16..=16: {}/{} pairs fail ({} wrong draws / {} total decisions); control [0, 1) passes all 2^53 draws.",
        proof.failing_grid_pairs, proof.grid_pairs, proof.failing_grid_draws, proof.grid_decisions,
    ));
    let boundary_summary: Vec<String> =
        proof.boundary_outcomes.iter().map(|b| format!("{}: {} wrong / {} raw hits", b.label, b.wrong_draws, b.raw_hits)).collect();
    observations.push(format!("Boundary intervals: {}.", boundary_summary.join("; ")));

    let mut summary_metrics = vec![
        ("Grid pairs".to_string(), proof.grid_pairs.to_string()),
        ("Grid decisions".to_string(), proof.grid_decisions.to_string()),
        ("Failing grid pairs".to_string(), proof.failing_grid_pairs.to_string()),
        ("Failing grid draws".to_string(), proof.failing_grid_draws.to_string()),
        ("Failing boundary draws".to_string(), proof.failing_boundary_draws.to_string()),
        ("Fraction source".to_string(), cand.fraction_source.label()),
        ("Contract".to_string(), cand.contract.label()),
        ("Protection".to_string(), cand.policy.label()),
    ];

    if let Some(diff_note) = compute_diff_contrast(has_base, base_match, proof) {
        summary_metrics.push(("Diff".to_string(), diff_note.clone()));
        observations.push(format!("Diff contrast: {diff_note}."));
    }

    let alternatives = if proof.has_bug() {
        vec![
            StudyAlternative {
                id: "next-down".to_string(),
                label: "step down one IEEE-754 ULP when result === max".to_string(),
                summary: "when result >= max (with min < max and finite max), return -Number.MIN_VALUE for max === 0 else adjust IEEE-754 float64 bits by -1n (max > 0) or +1n (max < 0)".to_string(),
                outcome: vec![
                    "0 failing draws across all 528 integer-grid pairs (4,755,801,206,503,243,776 decisions)".to_string(),
                    "0 failing draws across all 4 boundary intervals, matching f64::next_down(max)".to_string(),
                ],
                code: None,
                highlight: None,
                breaks: false,
            },
            StudyAlternative {
                id: "rejection-loop".to_string(),
                label: "reject and redraw while result >= max".to_string(),
                summary: "loop on a fresh 53-bit draw until result < max".to_string(),
                outcome: vec!["0 failing draws; every returned value satisfies min <= result < max".to_string()],
                code: None,
                highlight: None,
                breaks: false,
            },
        ]
    } else {
        Vec::new()
    };

    StudyCase {
        study: "half-open".to_string(),
        id,
        title,
        headline,
        status,
        scope: format!(
            "53-bit uniform fraction lattice (2^53 = {LATTICE_SIZE}) · {GRID_PAIRS} integer pairs (-16..=16, {GRID_DECISIONS_PER_API} decisions) + 4 boundary intervals"
        ),
        assumptions: vec![
            format!("Fraction source: {}.", cand.fraction_source.label()),
            format!("Contract evidence: {}.", cand.contract.label()),
            format!("Endpoint protection: {}.", cand.policy.label()),
        ],
        source_digests: cand.source_digests.clone(),
        sites,
        summary_metrics,
        input,
        observations,
        alternatives,
        interactive: None,
        coverage: format!(
            "exhaustive over all {LATTICE_SIZE} 53-bit draws via monotone binary search on {GRID_PAIRS} grid pairs + 4 boundary intervals"
        ),
        unknown_reason: None,
    }
}

fn build_unknown_case(id: String, title: String, cand: &HalfOpenCandidateIr, reason: String, sites: Vec<StudySite>) -> StudyCase {
    StudyCase {
        study: "half-open".to_string(),
        id,
        title,
        headline: format!("Half-open range rounding proof for `{}` is unknown: {reason}.", cand.fn_name),
        status: StudyStatus::Unknown,
        scope: format!(
            "53-bit uniform fraction lattice (2^53 = {LATTICE_SIZE}) · {GRID_PAIRS} integer pairs (-16..=16, {GRID_DECISIONS_PER_API} decisions) + 4 boundary intervals"
        ),
        assumptions: vec![
            "Soundness requires a verified 53-bit uniform [0, 1) draw, canonical affine evaluation order draw * (hi - lo) + lo, explicit half-open exclusion evidence, and a modeled endpoint policy."
                .to_string(),
        ],
        source_digests: cand.source_digests.clone(),
        sites,
        summary_metrics: vec![
            ("Status".to_string(), "unknown".to_string()),
            ("Fraction source".to_string(), cand.fraction_source.label()),
            ("Transform".to_string(), cand.transform.label()),
            ("Contract".to_string(), cand.contract.label()),
            ("Protection".to_string(), cand.policy.label()),
        ],
        input: String::new(),
        observations: vec![format!("Half-open range rounding proof blocked: {reason}.")],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "unknown (soundness precondition unsatisfied)".to_string(),
        unknown_reason: Some(reason),
    }
}

fn compute_diff_contrast(has_base: bool, base_match: Option<&BaseEntry<'_>>, head_proof: &HalfOpenProof) -> Option<String> {
    if !has_base {
        return None;
    }
    let Some((_, base_res)) = base_match else {
        return Some(format!(
            "new in head ({} failing grid draws across {} pairs)",
            head_proof.failing_grid_draws, head_proof.failing_grid_pairs,
        ));
    };
    let Ok(base_proof) = base_res else {
        return Some(format!(
            "base unknown -> head ({} failing grid draws across {} pairs)",
            head_proof.failing_grid_draws, head_proof.failing_grid_pairs,
        ));
    };
    Some(match (base_proof.has_bug(), head_proof.has_bug()) {
        (true, false) => {
            format!("resolved: {} failing draws ({} pairs) -> 0", base_proof.failing_grid_draws, base_proof.failing_grid_pairs,)
        }
        (false, true) => {
            format!("regression: 0 -> {} failing draws ({} pairs)", head_proof.failing_grid_draws, head_proof.failing_grid_pairs,)
        }
        (true, true) => format!("still broken: {} -> {} failing draws", base_proof.failing_grid_draws, head_proof.failing_grid_draws,),
        (false, false) => "clean in both base and head (0 failing draws)".to_string(),
    })
}

fn format_f64_exact(v: f64) -> String {
    if v == -f64::from_bits(1) {
        "-Number.MIN_VALUE".to_string()
    } else if v == f64::from_bits(1) {
        "Number.MIN_VALUE".to_string()
    } else if v.fract() == 0.0 && v.abs() <= 1e15 {
        format!("{}", v as i64)
    } else {
        format!("{v}")
    }
}

fn collect_sites(raw: &[StudySite]) -> Vec<StudySite> {
    let mut out = Vec::with_capacity(raw.len());
    let mut seen = BTreeSet::new();
    for s in raw {
        let key = (s.path.clone(), s.line, s.column, s.label.clone());
        if seen.insert(key) {
            out.push(s.clone());
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Unit Tests (Exact IEEE-754 Binary64 Oracles)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unprotected_grid_exact_counts_and_shortest_witness() {
        let proof = prove_policy(&EndpointPolicy::Raw);
        assert_eq!(proof.grid_pairs, 528);
        assert_eq!(proof.grid_decisions, 4_755_801_206_503_243_776);
        assert_eq!(proof.failing_grid_pairs, 142);
        assert_eq!(proof.failing_grid_draws, 388);
        assert_eq!(proof.failing_grid_draws * 2, 776);

        let w = proof.shortest_witness.as_ref().expect("shortest witness");
        assert_eq!(w.interval_label, "[1, 2)");
        assert_eq!(w.k_first, 9_007_199_254_740_991);
        assert_eq!(w.emitted_value, 2.0);
        assert!(w.neighbor_value < 2.0);
        assert_eq!(w.expected_predecessor, 2.0_f64.next_down());

        // Exact boundary interval counts from Astra Round 11 #5
        let counts: Vec<u64> = proof.boundary_outcomes.iter().map(|b| b.wrong_draws).collect();
        assert_eq!(counts, vec![2, 4_503_599_627_370_495, 4_503_599_627_370_496, 4_503_599_627_370_495]);
    }

    #[test]
    fn exact_prev_float_and_retry_eliminate_all_wrong_draws() {
        let prev = EndpointPolicy::PrevFloat {
            zero_case: ZeroCase::NegMinValue,
            positive_step: BitStep::Sub1,
            negative_step: BitStep::Add1,
            helper_name: None,
        };
        let p_prev = prove_policy(&prev);
        assert!(!p_prev.has_bug());
        assert_eq!(p_prev.failing_grid_pairs, 0);
        assert_eq!(p_prev.failing_grid_draws, 0);
        assert_eq!(p_prev.failing_boundary_draws, 0);

        let retry = EndpointPolicy::RejectionRetry { mechanism: "while".to_string() };
        let p_retry = prove_policy(&retry);
        assert!(!p_retry.has_bug());
        assert_eq!(p_retry.failing_grid_draws, 0);
        assert_eq!(p_retry.failing_boundary_draws, 0);
    }

    #[test]
    fn broken_bit_step_and_missing_zero_case_and_epsilon_subtraction_fail() {
        // Incrementing bits for positive upper endpoints fails on 215 draws across 85 pairs.
        let bad_pos = EndpointPolicy::PrevFloat {
            zero_case: ZeroCase::NegMinValue,
            positive_step: BitStep::Add1,
            negative_step: BitStep::Add1,
            helper_name: None,
        };
        let p_bad_pos = prove_policy(&bad_pos);
        assert_eq!(p_bad_pos.failing_grid_pairs, 85);
        assert_eq!(p_bad_pos.failing_grid_draws, 215);

        // Missing max === 0 guard passes integer grid (no integer interval ends at 0 with hits)
        // but fails on [-Number.MIN_VALUE, 0) boundary!
        let missing_zero = EndpointPolicy::PrevFloat {
            zero_case: ZeroCase::Fallthrough,
            positive_step: BitStep::Sub1,
            negative_step: BitStep::Add1,
            helper_name: None,
        };
        let p_zero = prove_policy(&missing_zero);
        assert!(p_zero.has_bug());
        assert_eq!(p_zero.failing_boundary_draws, 4_503_599_627_370_495);

        // Subtracting Number.EPSILON rounds back to hi on [2, 3) (since below 3.0, ulp = 2 * EPSILON)!
        let eps = EndpointPolicy::SubtractConstant { delta: f64::EPSILON, expr: "max - Number.EPSILON".to_string() };
        let p_eps = prove_policy(&eps);
        assert!(p_eps.has_bug());
        assert_eq!(p_eps.shortest_witness.as_ref().unwrap().interval_label, "[2, 3)");
    }
}
