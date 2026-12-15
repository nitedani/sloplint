//! Pure Rust Exact Piecewise-Affine DST Elapsed-Time Arithmetic Prover (`dst-elapsed-time-drift`).
//!
//! Places an isolated offset transition at epoch `0` with post-transition offset `j` (`W(t) = t`
//! for `t < 0`, `W(t) = t + j` for `t >= 0`), splits `t ∈ [-2D, 2D]` (`345,600,001` integer ms)
//! into exact slope-1 affine intervals across `7` offset jumps × `4` elapsed units × `6` signed
//! amounts × `3` day shifts (`504` operations, `174,182,400,504` decisions evaluated in `3,793`
//! intervals), verifies exact slope-1 agreement on every interval endpoint, and reports either a
//! shortest concrete counterexample (`StudyStatus::Witness`), exhaustive soundness within scope
//! (`StudyStatus::ExhaustiveWithinScope`), or `StudyStatus::Unknown` on soundness blockers.

use super::value_flow;
use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::collections::BTreeMap;

const MAX_CUTS_PER_OP: usize = 64;
const MAX_INTERVAL_CELLS: usize = 8_192;
pub const MS_PER_DAY: i64 = 86_400_000;
pub const DOMAIN_LO: i64 = -2 * MS_PER_DAY;
pub const DOMAIN_HI_INCLUSIVE: i64 = 2 * MS_PER_DAY;
pub const DOMAIN_HI_EXCLUSIVE: i64 = DOMAIN_HI_INCLUSIVE + 1;
pub const DOMAIN_POINTS: u64 = (DOMAIN_HI_EXCLUSIVE - DOMAIN_LO) as u64;

pub const DAY_SHIFTS: [i64; 3] = [0, 1, -1];
pub const SIGNED_AMOUNTS: [i64; 6] = [1, -1, 2, -2, 24, -24];
pub const OFFSET_JUMPS: [i64; 7] = [-3_600_000, 3_600_000, -1_800_000, 1_800_000, -7_200_000, 7_200_000, 0];

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ElapsedUnit {
    Milliseconds,
    Seconds,
    Minutes,
    Hours,
    Days,
}

impl ElapsedUnit {
    pub const SUBDAY: [Self; 4] = [Self::Milliseconds, Self::Seconds, Self::Minutes, Self::Hours];

    pub const fn index(self) -> usize {
        match self {
            Self::Milliseconds => 0,
            Self::Seconds => 1,
            Self::Minutes => 2,
            Self::Hours => 3,
            Self::Days => 4,
        }
    }

    pub const fn canonical_ms(self) -> i64 {
        match self {
            Self::Milliseconds => 1,
            Self::Seconds => 1_000,
            Self::Minutes => 60_000,
            Self::Hours => 3_600_000,
            Self::Days => MS_PER_DAY,
        }
    }

    pub const fn label(self) -> &'static str {
        match self {
            Self::Milliseconds => "milliseconds",
            Self::Seconds => "seconds",
            Self::Minutes => "minutes",
            Self::Hours => "hours",
            Self::Days => "days",
        }
    }

    pub const fn short_label(self) -> &'static str {
        match self {
            Self::Milliseconds => "ms",
            Self::Seconds => "s",
            Self::Minutes => "min",
            Self::Hours => "h",
            Self::Days => "d",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum DisambiguationMode {
    Compatible,
    Earlier,
    Later,
    Reject,
}

impl DisambiguationMode {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Compatible => "compatible",
            Self::Earlier => "earlier",
            Self::Later => "later",
            Self::Reject => "reject",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ElapsedPlacement {
    /// Elapsed units execute inside the projected wall-clock wrapper alongside calendar parts:
    /// `inverse(W(t) + s + days * DAY)`.
    ProjectedWall,
    /// Elapsed units execute on UTC epoch first, returning immediately when no calendar part is
    /// present, otherwise projecting `t + s` onto wall clock for calendar parts.
    EpochThenConditionalWall,
    /// Elapsed units execute on UTC epoch first, then always run through the projected wall-clock
    /// wrapper even when no calendar part is present (corrupting instants inside repeated hours).
    EpochThenUnconditionalWall,
    /// Elapsed units execute directly on UTC epoch with no wall-clock wrapper.
    EpochOnly,
}

impl ElapsedPlacement {
    pub const fn label(self) -> &'static str {
        match self {
            Self::ProjectedWall => "projected-wall",
            Self::EpochThenConditionalWall => "epoch-then-conditional-wall",
            Self::EpochThenUnconditionalWall => "epoch-then-unconditional-wall",
            Self::EpochOnly => "epoch-only",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnitMultiplierIr {
    pub unit: ElapsedUnit,
    /// Extracted integer millisecond multiplier per unit (`None` if absent or non-constant).
    pub multiplier_ms: Option<i64>,
    /// True when this unit is applied inside a projected wall-clock wrapper rather than on UTC epoch.
    pub on_wall: bool,
    /// True when the source clips or rounds the elapsed amount before scaling.
    pub has_fractional_clipping: bool,
    pub site: Option<StudySite>,
}

impl UnitMultiplierIr {
    pub(super) fn absent(unit: ElapsedUnit) -> Self {
        Self { unit, multiplier_ms: None, on_wall: false, has_fractional_clipping: false, site: None }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElapsedArithmeticIr {
    pub path: String,
    pub source_digests: Vec<(String, String)>,
    pub fn_name: String,
    pub site: StudySite,
    pub elapsed_wrapper_site: Option<StudySite>,
    pub wall_wrapper_site: Option<StudySite>,
    pub projection_site: Option<StudySite>,
    pub inverse_site: Option<StudySite>,
    pub early_return_site: Option<StudySite>,
    pub placement: ElapsedPlacement,
    pub disambiguation: DisambiguationMode,
    pub units: Vec<UnitMultiplierIr>,
    pub handles_days: bool,
    pub day_site: Option<StudySite>,
    pub unknown_reasons: Vec<String>,
}

// ---------------------------------------------------------------------------
// Exact Piecewise-Affine Transition Model
// ---------------------------------------------------------------------------

/// Wall-clock projection `W(t)` around an isolated offset transition at epoch `0` where the
/// pre-transition offset is normalized to `0` and the post-transition offset is `j`.
#[inline]
pub const fn project_wall(t: i64, j: i64) -> i64 {
    t + if t < 0 { 0 } else { j }
}

/// Inverse wall-clock projection under the given disambiguation policy:
/// - In a fold (`j < 0`, both `x < 0` and `x - j >= 0` valid): `"compatible"` and `"earlier"` pick
///   the earlier instant `min(x, x - j)`; `"later"` picks `max(x, x - j)`.
/// - In a gap (`j > 0`, neither `x < 0` nor `x - j >= 0` valid): `"compatible"` and `"later"` pick
///   the later candidate `max(x, x - j)`; `"earlier"` picks `min(x, x - j)`.
#[inline]
pub fn invert_wall(x: i64, j: i64, mode: DisambiguationMode) -> i64 {
    let a = x;
    let b = x - j;
    match (a < 0, b >= 0) {
        (true, true) => match mode {
            DisambiguationMode::Compatible | DisambiguationMode::Earlier | DisambiguationMode::Reject => a.min(b),
            DisambiguationMode::Later => a.max(b),
        },
        (false, false) => match mode {
            DisambiguationMode::Compatible | DisambiguationMode::Later | DisambiguationMode::Reject => a.max(b),
            DisambiguationMode::Earlier => a.min(b),
        },
        (true, false) => a,
        (false, true) => b,
    }
}

#[inline]
pub fn apply_on_wall(t: i64, delta_wall: i64, j: i64, mode: DisambiguationMode) -> i64 {
    invert_wall(project_wall(t, j) + delta_wall, j, mode)
}

/// Duration contract reference: apply elapsed delta `d` on UTC epoch first; if there is no calendar
/// day shift, return `t + d` directly; otherwise project `t + d` onto wall clock, add `days * DAY`,
/// and invert with compatible disambiguation.
#[inline]
pub fn reference_instant(t: i64, d: i64, days: i64, j: i64) -> i64 {
    let elapsed = t + d;
    if days == 0 {
        return elapsed;
    }
    apply_on_wall(elapsed, days * MS_PER_DAY, j, DisambiguationMode::Compatible)
}

// ---------------------------------------------------------------------------
// Proof Result Types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElapsedWitness {
    pub start_ms: i64,
    pub jump_ms: i64,
    pub unit: ElapsedUnit,
    pub amount: i64,
    pub expected_delta_ms: i64,
    pub actual_delta_ms: i64,
    pub days: i64,
    pub actual_ms: i64,
    pub expected_ms: i64,
    pub drift_ms: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElapsedProof {
    pub total_decisions: u64,
    pub wrong_decisions: u64,
    pub intervals: u64,
    pub operations: usize,
    pub backward_elapsed_only: u64,
    pub backward_elapsed_plus_day: u64,
    pub forward_elapsed_only: u64,
    pub forward_elapsed_plus_day: u64,
    pub fixed_offset_wrong: u64,
    pub shortest_witness: Option<ElapsedWitness>,
}

impl ElapsedProof {
    pub fn has_bug(&self) -> bool {
        self.wrong_decisions > 0
    }
}

impl ElapsedArithmeticIr {
    fn active_units(&self) -> Vec<(ElapsedUnit, i64, bool)> {
        self.units.iter().filter_map(|u| u.multiplier_ms.map(|m| (u.unit, m, u.on_wall))).collect()
    }
}

/// Proves an extracted `ElapsedArithmeticIr` across all integer milliseconds `[-2D, 2D]` via exact
/// piecewise-affine interval splitting, returning `Err(reason)` if a soundness blocker applies.
pub fn prove_operation(op: &ElapsedArithmeticIr) -> Result<ElapsedProof, String> {
    if let Some(reason) = op.unknown_reasons.first() {
        return Err(reason.clone());
    }
    if op.disambiguation == DisambiguationMode::Reject {
        return Err("disambiguation mode `reject` throws on DST gaps/folds rather than selecting an instant".to_string());
    }

    let active_units = op.active_units();
    if active_units.is_empty() {
        return Err("no statically resolvable elapsed units extracted".to_string());
    }

    let day_shifts: &[i64] = if op.handles_days { &DAY_SHIFTS } else { &[0] };

    let mut proof = ElapsedProof {
        total_decisions: 0,
        wrong_decisions: 0,
        intervals: 0,
        operations: 0,
        backward_elapsed_only: 0,
        backward_elapsed_plus_day: 0,
        forward_elapsed_only: 0,
        forward_elapsed_plus_day: 0,
        fixed_offset_wrong: 0,
        shortest_witness: None,
    };

    let mut cuts = Vec::with_capacity(MAX_CUTS_PER_OP);

    for &days in day_shifts {
        for &(unit, extracted_mult, unit_on_wall) in &active_units {
            let canonical_mult = unit.canonical_ms();
            for &k in &SIGNED_AMOUNTS {
                let d = k.checked_mul(canonical_mult).ok_or_else(|| "integer overflow computing canonical elapsed delta".to_string())?;
                let s = k.checked_mul(extracted_mult).ok_or_else(|| "integer overflow computing extracted elapsed delta".to_string())?;
                let day_delta = days * MS_PER_DAY;

                for &j in &OFFSET_JUMPS {
                    proof.operations += 1;
                    cuts.clear();
                    cuts.push(DOMAIN_LO);
                    cuts.push(DOMAIN_HI_EXCLUSIVE);

                    for shift in [0i64, s, d] {
                        if let Some(neg) = shift.checked_neg() {
                            cuts.push(neg);
                        }
                        for o in [0i64, j] {
                            for threshold in [0i64, j] {
                                if let Some(cut) =
                                    threshold.checked_sub(o).and_then(|v| v.checked_sub(shift)).and_then(|v| v.checked_sub(day_delta))
                                {
                                    cuts.push(cut);
                                }
                            }
                        }
                    }

                    cuts.retain(|&x| (DOMAIN_LO..=DOMAIN_HI_EXCLUSIVE).contains(&x));
                    cuts.sort_unstable();
                    cuts.dedup();

                    if cuts.len() > MAX_CUTS_PER_OP {
                        return Err(format!("cut count {} exceeded {MAX_CUTS_PER_OP}-cut per-operation budget", cuts.len()));
                    }

                    let eval = |t: i64| -> (i64, i64) {
                        let actual = if unit_on_wall {
                            apply_on_wall(t, s + day_delta, j, op.disambiguation)
                        } else if op.placement == ElapsedPlacement::EpochThenUnconditionalWall {
                            apply_on_wall(t + s, day_delta, j, op.disambiguation)
                        } else if days == 0 {
                            t + s
                        } else {
                            apply_on_wall(t + s, day_delta, j, op.disambiguation)
                        };
                        let expected = reference_instant(t, d, days, j);
                        (actual, expected)
                    };

                    for w in cuts.windows(2) {
                        proof.intervals += 1;
                        if proof.intervals as usize > MAX_INTERVAL_CELLS {
                            return Err(format!("interval count {} exceeded {MAX_INTERVAL_CELLS}-cell budget", proof.intervals));
                        }
                        let t = w[0];
                        let y = w[1] - 1;
                        let span = y - t;
                        let (a, b) = eval(t);
                        let (ay, by) = eval(y);
                        if ay != a + span || by != b + span {
                            return Err(format!(
                                "non-affine interval [{t}, {y}] violated slope-1 invariant for unit={} k={k} days={days} jump={j}",
                                unit.label()
                            ));
                        }
                        let size = (span + 1) as u64;
                        proof.total_decisions += size;
                        if a != b {
                            proof.wrong_decisions += size;
                            match (days == 0, j.signum()) {
                                (_, 0) => proof.fixed_offset_wrong += size,
                                (true, -1) => proof.backward_elapsed_only += size,
                                (false, -1) => proof.backward_elapsed_plus_day += size,
                                (true, 1) => proof.forward_elapsed_only += size,
                                (false, 1) => proof.forward_elapsed_plus_day += size,
                                _ => {}
                            }
                            if proof.shortest_witness.is_none() {
                                let q = 0i64.clamp(t, y);
                                let (actual_ms, expected_ms) = eval(q);
                                proof.shortest_witness = Some(ElapsedWitness {
                                    start_ms: q,
                                    jump_ms: j,
                                    unit,
                                    amount: k,
                                    expected_delta_ms: d,
                                    actual_delta_ms: s,
                                    days,
                                    actual_ms,
                                    expected_ms,
                                    drift_ms: actual_ms - expected_ms,
                                });
                            }
                        }
                    }
                }
            }
        }
    }

    Ok(proof)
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

fn format_i64(n: i64) -> String {
    if n < 0 { format!("-{}", format_u64(n.unsigned_abs())) } else { format_u64(n as u64) }
}

fn format_signed_i64(n: i64) -> String {
    if n > 0 { format!("+{}", format_u64(n as u64)) } else { format_i64(n) }
}

fn jump_description(jump_ms: i64) -> String {
    let mins = jump_ms / 60_000;
    match jump_ms.cmp(&0) {
        std::cmp::Ordering::Less => format!("{}-minute fall-back transition", mins.abs()),
        std::cmp::Ordering::Greater => format!("{mins}-minute spring-forward transition"),
        std::cmp::Ordering::Equal => "fixed offset (0 ms jump)".to_string(),
    }
}

fn collect_sites(op: &ElapsedArithmeticIr) -> Vec<StudySite> {
    let mut raw = Vec::new();
    raw.push(op.site.clone());
    if let Some(ref s) = op.wall_wrapper_site {
        raw.push(s.clone());
    }
    if let Some(ref s) = op.elapsed_wrapper_site {
        raw.push(s.clone());
    }
    if let Some(ref s) = op.projection_site {
        raw.push(s.clone());
    }
    if let Some(ref s) = op.inverse_site {
        raw.push(s.clone());
    }
    if let Some(ref s) = op.early_return_site {
        raw.push(s.clone());
    }
    if let Some(ref s) = op.day_site {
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

type Cache = BTreeMap<(ElapsedPlacement, DisambiguationMode, bool, Vec<(ElapsedUnit, i64, bool)>), Result<ElapsedProof, String>>;

fn cached(cache: &mut Cache, op: &ElapsedArithmeticIr) -> Result<ElapsedProof, String> {
    if let Some(reason) = op.unknown_reasons.first() {
        return Err(reason.clone());
    }
    let key = (op.placement, op.disambiguation, op.handles_days, op.active_units());
    cache.entry(key).or_insert_with(|| prove_operation(op)).clone()
}

fn build_case(cache: &mut Cache, op: &ElapsedArithmeticIr, base_op: Option<&ElapsedArithmeticIr>, id: String) -> StudyCase {
    let sites = collect_sites(op);
    let source_digests = op.source_digests.clone();
    let scope = format!(
        "Isolated offset transition at epoch 0, integer ms t in [-2D, 2D] ({} points) x 7 offset jumps x {} elapsed units x 6 signed amounts x {} day shifts",
        format_u64(DOMAIN_POINTS),
        op.units.iter().filter(|u| u.multiplier_ms.is_some()).count(),
        if op.handles_days { 3 } else { 1 },
    );
    let assumptions = vec![
        "Isolated DST offset transition at epoch 0 (no second transition within ±2 days)".to_string(),
        "Exact IEEE-754 integer millisecond Date arithmetic and exact zone offset lookups".to_string(),
        "Duration contract applies elapsed units (ms/s/min/h) on UTC epoch before calendar days".to_string(),
    ];
    let rates_ms: Vec<Option<i64>> = op.units.iter().map(|u| u.multiplier_ms).collect();

    match cached(cache, op) {
        Err(reason) => StudyCase {
            study: "elapsed".to_string(),
            id,
            title: format!("{} ({})", op.fn_name, op.path),
            headline: format!("Elapsed-time DST arithmetic in `{}` is outside proved scope: {reason}", op.fn_name),
            status: StudyStatus::Unknown,
            scope,
            assumptions,
            source_digests,
            sites,
            summary_metrics: vec![
                ("status".to_string(), "unknown".to_string()),
                ("placement".to_string(), op.placement.label().to_string()),
            ],
            input: String::new(),
            observations: vec![format!("Soundness blocker: {reason}")],
            alternatives: Vec::new(),
            interactive: Some(serde_json::json!({
                "status": "unknown",
                "reason": reason,
                "placement": op.placement.label(),
                "disambiguation": op.disambiguation.label(),
                "rates_ms": rates_ms,
            })),
            coverage: "stopped at Unknown (soundness blocker)".to_string(),
            unknown_reason: Some(reason),
        },
        Ok(proof) => {
            let mut observations = vec![format!(
                "Evaluated {} decisions across {} piecewise-affine intervals ({} operations): {} wrong ({} backward elapsed-only, {} backward elapsed+day, {} forward elapsed-only, {} forward elapsed+day, {} fixed-offset).",
                format_u64(proof.total_decisions),
                format_u64(proof.intervals),
                proof.operations,
                format_u64(proof.wrong_decisions),
                format_u64(proof.backward_elapsed_only),
                format_u64(proof.backward_elapsed_plus_day),
                format_u64(proof.forward_elapsed_only),
                format_u64(proof.forward_elapsed_plus_day),
                format_u64(proof.fixed_offset_wrong),
            )];

            if let Some(base) = base_op {
                match cached(cache, base) {
                    Ok(base_proof) => {
                        observations.push(format!(
                            "Base-to-head diff: {} -> {} wrong decisions (out of {}).",
                            format_u64(base_proof.wrong_decisions),
                            format_u64(proof.wrong_decisions),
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
                ("wrong_decisions".to_string(), proof.wrong_decisions.to_string()),
                ("intervals".to_string(), proof.intervals.to_string()),
                ("operations".to_string(), proof.operations.to_string()),
                ("backward_elapsed_only".to_string(), proof.backward_elapsed_only.to_string()),
                ("backward_elapsed_plus_day".to_string(), proof.backward_elapsed_plus_day.to_string()),
                ("forward_elapsed_only".to_string(), proof.forward_elapsed_only.to_string()),
                ("forward_elapsed_plus_day".to_string(), proof.forward_elapsed_plus_day.to_string()),
                ("fixed_offset_wrong".to_string(), proof.fixed_offset_wrong.to_string()),
            ];

            if let Some(ref w) = proof.shortest_witness {
                let drift_abs = format_u64(w.drift_ms.unsigned_abs());
                let dir_word = if w.drift_ms > 0 { "overshoots" } else { "undershoots" };
                let headline = if proof.fixed_offset_wrong > 0 {
                    format!(
                        "`{}` scales `{}` by {} ms instead of {} ms, breaking {} decisions including {} fixed-offset controls",
                        op.fn_name,
                        w.unit.label(),
                        format_i64(w.actual_delta_ms / w.amount),
                        format_i64(w.unit.canonical_ms()),
                        format_u64(proof.wrong_decisions),
                        format_u64(proof.fixed_offset_wrong),
                    )
                } else if op.placement == ElapsedPlacement::EpochThenUnconditionalWall {
                    format!(
                        "`{}` re-projects an epoch-shifted instant through wall-clock disambiguation even with no calendar parts, drifting by {drift_abs} ms across a {}",
                        op.fn_name,
                        jump_description(w.jump_ms),
                    )
                } else {
                    format!(
                        "`{}` applies elapsed time (`{}`) on a projected wall-clock Date and {dir_word} by {drift_abs} ms across a {}",
                        op.fn_name,
                        w.unit.label(),
                        jump_description(w.jump_ms),
                    )
                };

                let input = format!(
                    "start={} ms, add {} {} ({} ms), days={}, jump={} ms => actual={} ms, expected={} ms (drift={} ms)",
                    w.start_ms,
                    w.amount,
                    w.unit.short_label(),
                    w.expected_delta_ms,
                    w.days,
                    w.jump_ms,
                    w.actual_ms,
                    w.expected_ms,
                    format_signed_i64(w.drift_ms),
                );

                let alternatives = vec![
                    StudyAlternative {
                        id: "current".to_string(),
                        label: format!("Current ({})", op.placement.label()),
                        summary: format!(
                            "{} / {} wrong decisions across {} intervals",
                            format_u64(proof.wrong_decisions),
                            format_u64(proof.total_decisions),
                            format_u64(proof.intervals),
                        ),
                        outcome: vec![input.clone()],
                        code: None,
                        highlight: None,
                        breaks: true,
                    },
                    StudyAlternative {
                        id: "epoch-first".to_string(),
                        label: "Apply elapsed units on UTC epoch first with early return".to_string(),
                        summary: format!(
                            "0 / {} wrong decisions: shift UTC epoch by exact elapsed ms, return immediately if no calendar parts, then apply calendar parts on wall clock",
                            format_u64(proof.total_decisions),
                        ),
                        outcome: vec![format!(
                            "start={} ms, add {} {} => {} ms (0 ms drift)",
                            w.start_ms,
                            w.amount,
                            w.unit.short_label(),
                            w.expected_ms,
                        )],
                        code: None,
                        highlight: None,
                        breaks: false,
                    },
                ];

                let interactive = serde_json::json!({
                    "status": "witness",
                    "placement": op.placement.label(),
                    "disambiguation": op.disambiguation.label(),
                    "rates_ms": rates_ms,
                    "total_decisions": proof.total_decisions,
                    "wrong_decisions": proof.wrong_decisions,
                    "intervals": proof.intervals,
                    "operations": proof.operations,
                    "backward_elapsed_only": proof.backward_elapsed_only,
                    "backward_elapsed_plus_day": proof.backward_elapsed_plus_day,
                    "forward_elapsed_only": proof.forward_elapsed_only,
                    "forward_elapsed_plus_day": proof.forward_elapsed_plus_day,
                    "fixed_offset_wrong": proof.fixed_offset_wrong,
                    "witness": {
                        "start_ms": w.start_ms,
                        "jump_ms": w.jump_ms,
                        "unit": w.unit.label(),
                        "amount": w.amount,
                        "expected_delta_ms": w.expected_delta_ms,
                        "actual_delta_ms": w.actual_delta_ms,
                        "days": w.days,
                        "actual_ms": w.actual_ms,
                        "expected_ms": w.expected_ms,
                        "drift_ms": w.drift_ms,
                    },
                });

                StudyCase {
                    study: "elapsed".to_string(),
                    id,
                    title: format!("{} ({})", op.fn_name, op.path),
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
                        "{} / {} decisions wrong across {} exact affine intervals",
                        format_u64(proof.wrong_decisions),
                        format_u64(proof.total_decisions),
                        format_u64(proof.intervals),
                    ),
                    unknown_reason: None,
                }
            } else {
                let interactive = serde_json::json!({
                    "status": "exhaustive_within_scope",
                    "placement": op.placement.label(),
                    "disambiguation": op.disambiguation.label(),
                    "rates_ms": rates_ms,
                    "total_decisions": proof.total_decisions,
                    "wrong_decisions": 0u64,
                    "intervals": proof.intervals,
                    "operations": proof.operations,
                    "backward_elapsed_only": 0u64,
                    "backward_elapsed_plus_day": 0u64,
                    "forward_elapsed_only": 0u64,
                    "forward_elapsed_plus_day": 0u64,
                    "fixed_offset_wrong": 0u64,
                });

                StudyCase {
                    study: "elapsed".to_string(),
                    id,
                    title: format!("{} ({})", op.fn_name, op.path),
                    headline: format!(
                        "`{}` matches the exact epoch-first elapsed-time contract across all {} decisions ({} intervals)",
                        op.fn_name,
                        format_u64(proof.total_decisions),
                        format_u64(proof.intervals),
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
                        "0 / {} decisions wrong across {} exact affine intervals",
                        format_u64(proof.total_decisions),
                        format_u64(proof.intervals),
                    ),
                    unknown_reason: None,
                }
            }
        }
    }
}

/// Runs the exact DST elapsed-time arithmetic proof engine over `program` (with optional `before`
/// program for `--diff` comparison).
pub fn run(program: &Program, before: Option<&Program>) -> Vec<StudyCase> {
    let mut cache = Cache::new();
    let head_ir = value_flow::elapsed(program);
    let base_map: BTreeMap<(String, String), ElapsedArithmeticIr> = before
        .map(value_flow::elapsed)
        .map(|ir| ir.into_iter().map(|op| ((op.path.clone(), op.fn_name.clone()), op)).collect())
        .unwrap_or_default();

    let mut id_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut cases = Vec::new();
    for op in &head_ir {
        let base_id = format!("elapsed:{}:{}", op.path, op.fn_name);
        let count = id_counts.entry(base_id.clone()).or_insert(0);
        *count += 1;
        let id = if *count == 1 { base_id } else { format!("{base_id}:L{}", op.site.line) };
        let base_op = base_map.get(&(op.path.clone(), op.fn_name.clone()));
        cases.push(build_case(&mut cache, op, base_op, id));
    }
    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_site(label: &str) -> StudySite {
        StudySite { path: "src/date.ts".to_string(), line: 10, column: 1, label: label.to_string(), excerpt: label.to_string() }
    }

    fn mk_op(placement: ElapsedPlacement, rates: [i64; 4], on_wall: bool) -> ElapsedArithmeticIr {
        let units = vec![
            UnitMultiplierIr {
                unit: ElapsedUnit::Milliseconds,
                multiplier_ms: Some(rates[0]),
                on_wall,
                has_fractional_clipping: false,
                site: Some(mk_site("ms")),
            },
            UnitMultiplierIr {
                unit: ElapsedUnit::Seconds,
                multiplier_ms: Some(rates[1]),
                on_wall,
                has_fractional_clipping: false,
                site: Some(mk_site("s")),
            },
            UnitMultiplierIr {
                unit: ElapsedUnit::Minutes,
                multiplier_ms: Some(rates[2]),
                on_wall,
                has_fractional_clipping: false,
                site: Some(mk_site("min")),
            },
            UnitMultiplierIr {
                unit: ElapsedUnit::Hours,
                multiplier_ms: Some(rates[3]),
                on_wall,
                has_fractional_clipping: false,
                site: Some(mk_site("h")),
            },
        ];
        ElapsedArithmeticIr {
            path: "src/date.ts".to_string(),
            source_digests: vec![("src/date.ts".into(), "fnv1a:0000000000000000".into())],
            fn_name: "add".to_string(),
            site: mk_site("add"),
            elapsed_wrapper_site: None,
            wall_wrapper_site: Some(mk_site("mutate")),
            projection_site: Some(mk_site("toDateUtc")),
            inverse_site: Some(mk_site("makeZonedFromAdjusted")),
            early_return_site: None,
            placement,
            disambiguation: DisambiguationMode::Compatible,
            units,
            handles_days: true,
            day_site: Some(mk_site("days")),
            unknown_reasons: Vec::new(),
        }
    }

    #[test]
    fn exact_counts_match_effect_parent_fix_and_minute_for_hour_mutation() {
        // Parent: elapsed units inside projected wall-clock wrapper.
        let parent = mk_op(ElapsedPlacement::ProjectedWall, [1, 1_000, 60_000, 3_600_000], true);
        let p = prove_operation(&parent).unwrap();
        assert_eq!(p.operations, 504);
        assert_eq!(p.total_decisions, 174_182_400_504);
        assert_eq!(p.intervals, 3_793);
        assert_eq!(p.wrong_decisions, 3_770_010_810);
        assert_eq!(p.backward_elapsed_only, 856_341_081);
        assert_eq!(p.backward_elapsed_plus_day, 1_186_164_324);
        assert_eq!(p.forward_elapsed_only, 553_941_081);
        assert_eq!(p.forward_elapsed_plus_day, 1_173_564_324);
        assert_eq!(p.fixed_offset_wrong, 0);

        let w = p.shortest_witness.as_ref().unwrap();
        assert_eq!(w.start_ms, -1);
        assert_eq!(w.jump_ms, -3_600_000);
        assert_eq!(w.unit, ElapsedUnit::Milliseconds);
        assert_eq!(w.amount, 1);
        assert_eq!(w.days, 0);
        assert_eq!(w.actual_ms, 3_600_000);
        assert_eq!(w.expected_ms, 0);
        assert_eq!(w.drift_ms, 3_600_000);

        // Fix: elapsed units on UTC epoch first with early return when no calendar part.
        let fixed = mk_op(ElapsedPlacement::EpochThenConditionalWall, [1, 1_000, 60_000, 3_600_000], false);
        let f = prove_operation(&fixed).unwrap();
        assert_eq!(f.operations, 504);
        assert_eq!(f.total_decisions, 174_182_400_504);
        assert_eq!(f.intervals, 3_793);
        assert_eq!(f.wrong_decisions, 0);
        assert!(f.shortest_witness.is_none());

        // Broken fix missing early return: fails inside a repeated hour (fold).
        let no_early = mk_op(ElapsedPlacement::EpochThenUnconditionalWall, [1, 1_000, 60_000, 3_600_000], false);
        let n = prove_operation(&no_early).unwrap();
        assert!(n.wrong_decisions > 0);
        assert_eq!(n.fixed_offset_wrong, 0);
        let nw = n.shortest_witness.as_ref().unwrap();
        assert_eq!(nw.days, 0);
        assert_eq!(nw.jump_ms, -3_600_000);
        assert_eq!(nw.drift_ms, -3_600_000);

        // Minute-for-hour multiplier mutation on fixed shape: 43,545,600,126 wrong, 6,220,800,018 fixed-offset!
        let bad_mult = mk_op(ElapsedPlacement::EpochThenConditionalWall, [1, 1_000, 60_000, 60_000], false);
        let m = prove_operation(&bad_mult).unwrap();
        assert_eq!(m.wrong_decisions, 43_545_600_126);
        assert_eq!(m.fixed_offset_wrong, 6_220_800_018);
    }
}
