//! Pure-Rust Histogram Bucket & Mass Conservation Prover (`histogram-bucket-conservation`).
//!
//! For each histogram producer joined to its reachable numeric (OTLP / OpenTelemetry) and text
//! (Prometheus) exporters:
//! 1. Lowers producer + exporter to exact integer affine maps over `k + 1` interval counts for
//!    every `k` in `1..=32` cuts and each reachable sentinel variant (`FiniteOnly`,
//!    `ExplicitInfinity`), proving equality on all nonnegative count vectors in `O(exporters * cuts^2)`
//!    exact coefficient comparisons.
//! 2. Cross-checks against the independent concrete sample grid (`n = 1..=4`, bounds `1..=n` with
//!    and without `+∞`, sample words of length `1..=4` over `1..=n+1`, giving `2,540` decisions
//!    per exporter and `7,620` across 3 exporters).
//! 3. Emits `StudyStatus::Witness` only on mathematically proved violations,
//!    `StudyStatus::ExhaustiveWithinScope` when every affine check and concrete grid cell passes,
//!    and `StudyStatus::Unknown` on soundness blockers (unsorted/duplicate boundaries, NaN,
//!    counter wrap, temporal delta resets, or unresolved custom aggregation).

use super::value_flow;
use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::collections::BTreeMap;

const MAX_CUTS: usize = 32;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum BucketAllocationKind {
    /// Allocates `boundaries.length + 1` count slots (finite buckets + overflow slot).
    BoundariesPlusOverflow,
    /// Allocates only `boundaries.length` count slots (no overflow slot).
    BoundariesOnly,
    /// Allocation length cannot be proved statically.
    Unmodeled(String),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum BucketUpdateKind {
    /// Increments the first bucket whose bound is `>= sample`, else the overflow slot, and increments total.
    FirstBoundAtLeastSample,
    /// Increments every bucket whose bound is `>= sample` directly (already cumulative), plus total.
    CumulativeOnWrite,
    /// Update behavior cannot be proved statically.
    Unmodeled(String),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum SnapshotShapeKind {
    /// Emits `[bound, cumulative]` pairs for every supplied boundary plus a separate total count.
    CumulativePairsWithTotal,
    /// Truncates the last boundary when producing the snapshot.
    CumulativeTruncatedLast,
    /// Emits non-cumulative `[bound, count]` pairs alongside total.
    NonCumulativePairsWithTotal,
    /// Snapshot shape cannot be proved statically.
    Unmodeled(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SentinelCapabilities {
    pub allows_finite_only: bool,
    pub allows_explicit_infinity: bool,
    pub finite_only_site: Option<StudySite>,
    pub explicit_infinity_site: Option<StudySite>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HistogramProducerIr {
    pub path: String,
    pub name: String,
    pub source_digest: String,
    pub buckets_prop: String,
    pub total_prop: String,
    pub allocation: BucketAllocationKind,
    pub update: BucketUpdateKind,
    pub snapshot: SnapshotShapeKind,
    pub sentinels: SentinelCapabilities,
    pub allocation_site: StudySite,
    pub update_site: Option<StudySite>,
    pub snapshot_site: StudySite,
    pub blockers: Vec<(String, Option<StudySite>)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum NumericBoundPolicy {
    /// Unconditionally drops the last entry's boundary (`i < len - 1`, `slice(0, -1)`).
    DropLastIndex,
    /// Skips `+Infinity` / non-finite boundaries and keeps every finite boundary.
    SkipPosInfinity,
    /// Emits every boundary unconditionally (including `+Infinity` if present).
    EmitAll,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum NumericCountStep {
    /// Emits per-bucket difference `count - prev` and updates `prev = count`.
    CumulativeDiff,
    /// Emits raw cumulative `count` without subtracting `prev`.
    RawCumulative,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum NumericTailPolicy {
    /// Appends no extra overflow bucket after the loop.
    None,
    /// Appends `total - prev` (remaining tail mass) after the loop.
    TotalMinusLastCumulative,
    /// Appends full `total` without subtracting `prev` (overstates mass whenever any finite bucket is non-zero).
    FullTotal,
    /// Appends literal `0` after the loop.
    ConstantZero,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct NumericLoopIr {
    pub bound_policy: NumericBoundPolicy,
    pub count_step: NumericCountStep,
    pub tail_policy: NumericTailPolicy,
    pub skip_count_when_bound_skipped: bool,
    pub loop_excludes_last_entry: bool,
    pub exports_total: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum TextBoundPolicy {
    /// Formats every input boundary directly (`le="${bound}"`, printing `le="Infinity"` for `+Infinity`).
    PrintAllRaw,
    /// Skips `+Infinity` / non-finite boundaries in the loop.
    SkipPosInfinity,
    /// Maps `+Infinity` / non-finite boundaries to `"+Inf"` inside the loop.
    MapPosInfinityToPlusInf,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum TextTailPolicy {
    /// Always appends a terminal `le="+Inf"` line carrying total count after the loop.
    AppendPlusInfTotal,
    /// Appends `le="+Inf"` after the loop only when no `+Infinity` entry was seen.
    AppendPlusInfIfMissing,
    /// Appends no terminal `le="+Inf"` line after the loop.
    None,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct TextLoopIr {
    pub bound_policy: TextBoundPolicy,
    pub tail_policy: TextTailPolicy,
    pub emits_cumulative: bool,
    pub exports_total: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum ExporterKind {
    Numeric(NumericLoopIr),
    Text(TextLoopIr),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HistogramExporterIr {
    pub path: String,
    pub name: String,
    pub source_digest: String,
    pub kind: ExporterKind,
    pub buckets_prop_hint: Option<String>,
    pub total_prop_hint: Option<String>,
    pub site: StudySite,
    pub loop_site: StudySite,
    pub tail_site: Option<StudySite>,
    pub blockers: Vec<(String, Option<StudySite>)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HistogramPipelineIr {
    pub producer: HistogramProducerIr,
    pub exporters: Vec<HistogramExporterIr>,
    pub source_digests: Vec<(String, String)>,
    pub blockers: Vec<(String, Option<StudySite>)>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct HistogramProgramIr {
    pub pipelines: Vec<HistogramPipelineIr>,
    /// Standalone exporters whose producer cannot be resolved or whose boundary ordering is outside any modeled producer.
    pub orphan_blockers: Vec<(HistogramExporterIr, String)>,
}

const STUDY_ID: &str = "histogram";
const GRID_MAX_CUTS: usize = 4;
const GRID_MAX_SAMPLES: usize = 4;

// ---------------------------------------------------------------------------
// Exact Symbolic Affine Domain (`cuts = 1..=32`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum SentinelVariant {
    FiniteOnly,
    ExplicitInfinity,
}

impl SentinelVariant {
    fn rank(self) -> u8 {
        match self {
            Self::FiniteOnly => 0,
            Self::ExplicitInfinity => 1,
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::FiniteOnly => "finite-only",
            Self::ExplicitInfinity => "explicit +Inf",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BoundLabel {
    Finite(usize),
    PosInfinity,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TextLabel {
    Finite(usize),
    JsInfinity,
    PlusInf,
}

fn prefix_row(dims: usize, upto: usize) -> Vec<i64> {
    (0..dims).map(|j| if j <= upto { 1 } else { 0 }).collect()
}

fn unit_row(dims: usize, idx: usize) -> Vec<i64> {
    (0..dims).map(|j| if j == idx { 1 } else { 0 }).collect()
}

fn sub_rows(a: &[i64], b: &[i64]) -> Vec<i64> {
    a.iter().zip(b.iter()).map(|(x, y)| x - y).collect()
}

/// Lowers the producer into `(snapshot_entries, total_row)` over `k + 1` interval counts.
fn producer_affine_snapshot(producer: &HistogramProducerIr, k: usize, variant: SentinelVariant) -> (Vec<(BoundLabel, Vec<i64>)>, Vec<i64>) {
    let dims = k + 1;
    let total_row = vec![1i64; dims];
    let has_overflow = matches!(producer.allocation, BucketAllocationKind::BoundariesPlusOverflow);

    let mut labels: Vec<BoundLabel> = (0..k).map(BoundLabel::Finite).collect();
    if variant == SentinelVariant::ExplicitInfinity {
        labels.push(BoundLabel::PosInfinity);
    }

    let snap_len = match producer.snapshot {
        SnapshotShapeKind::CumulativeTruncatedLast => labels.len().saturating_sub(1),
        _ => labels.len(),
    };

    let mut entries = Vec::with_capacity(snap_len);
    for (i, &label) in labels.iter().take(snap_len).enumerate() {
        let mut row = match (&producer.update, &producer.snapshot) {
            (BucketUpdateKind::FirstBoundAtLeastSample, SnapshotShapeKind::NonCumulativePairsWithTotal) => {
                if i < dims {
                    unit_row(dims, i)
                } else {
                    vec![0i64; dims]
                }
            }
            _ => {
                // Cumulative prefix sum over intervals `0..=i` (capped to dims - 1).
                let mut r = prefix_row(dims, i.min(dims - 1));
                if !has_overflow && variant == SentinelVariant::FiniteOnly {
                    // Without an overflow slot, interval `k` is dropped from bucket storage.
                    r[k] = 0;
                }
                r
            }
        };
        if !has_overflow && variant == SentinelVariant::ExplicitInfinity && i == k {
            // Explicit infinity is inside `boundaries`, so it holds the tail only when `i < labels.len()`.
            row[k] = 1;
        }
        entries.push((label, row));
    }

    (entries, total_row)
}

fn eval_numeric_affine(
    loop_ir: &NumericLoopIr,
    snap: &[(BoundLabel, Vec<i64>)],
    total_row: &[i64],
    dims: usize,
) -> (Vec<BoundLabel>, Vec<Vec<i64>>, Vec<i64>) {
    let entries = if loop_ir.loop_excludes_last_entry { &snap[..snap.len().saturating_sub(1)] } else { snap };

    let mut emitted_bounds = Vec::new();
    let mut emitted_rows = Vec::new();
    let mut prev_row = vec![0i64; dims];

    for (idx, (bound, cum_row)) in entries.iter().enumerate() {
        let skip_bound = match loop_ir.bound_policy {
            NumericBoundPolicy::DropLastIndex => !loop_ir.loop_excludes_last_entry && idx + 1 == entries.len(),
            NumericBoundPolicy::SkipPosInfinity => *bound == BoundLabel::PosInfinity,
            NumericBoundPolicy::EmitAll => false,
        };
        if !skip_bound {
            emitted_bounds.push(*bound);
        }
        let emit_count = !(skip_bound && loop_ir.skip_count_when_bound_skipped);
        if emit_count {
            match loop_ir.count_step {
                NumericCountStep::CumulativeDiff => {
                    emitted_rows.push(sub_rows(cum_row, &prev_row));
                    prev_row = cum_row.clone();
                }
                NumericCountStep::RawCumulative => {
                    emitted_rows.push(cum_row.clone());
                    prev_row = cum_row.clone();
                }
            }
        }
    }

    match loop_ir.tail_policy {
        NumericTailPolicy::None => {}
        NumericTailPolicy::TotalMinusLastCumulative => emitted_rows.push(sub_rows(total_row, &prev_row)),
        NumericTailPolicy::FullTotal => emitted_rows.push(total_row.to_vec()),
        NumericTailPolicy::ConstantZero => emitted_rows.push(vec![0i64; dims]),
    }

    let emitted_total = if loop_ir.exports_total { total_row.to_vec() } else { vec![0i64; dims] };
    (emitted_bounds, emitted_rows, emitted_total)
}

fn eval_text_affine(
    loop_ir: &TextLoopIr,
    snap: &[(BoundLabel, Vec<i64>)],
    total_row: &[i64],
    dims: usize,
) -> (Vec<(TextLabel, Vec<i64>)>, Vec<i64>) {
    let mut emitted_pairs = Vec::new();
    let mut prev_row = vec![0i64; dims];
    let mut saw_inf = false;

    for (bound, cum_row) in snap {
        let val_row = if loop_ir.emits_cumulative {
            cum_row.clone()
        } else {
            let diff = sub_rows(cum_row, &prev_row);
            prev_row = cum_row.clone();
            diff
        };
        match (bound, loop_ir.bound_policy) {
            (BoundLabel::Finite(i), _) => emitted_pairs.push((TextLabel::Finite(*i), val_row)),
            (BoundLabel::PosInfinity, TextBoundPolicy::PrintAllRaw) => {
                saw_inf = true;
                emitted_pairs.push((TextLabel::JsInfinity, val_row));
            }
            (BoundLabel::PosInfinity, TextBoundPolicy::SkipPosInfinity) => {
                saw_inf = true;
            }
            (BoundLabel::PosInfinity, TextBoundPolicy::MapPosInfinityToPlusInf) => {
                saw_inf = true;
                emitted_pairs.push((TextLabel::PlusInf, val_row));
            }
        }
    }

    match loop_ir.tail_policy {
        TextTailPolicy::AppendPlusInfTotal => emitted_pairs.push((TextLabel::PlusInf, total_row.to_vec())),
        TextTailPolicy::AppendPlusInfIfMissing => {
            if !saw_inf {
                emitted_pairs.push((TextLabel::PlusInf, total_row.to_vec()));
            }
        }
        TextTailPolicy::None => {}
    }

    let emitted_total = if loop_ir.exports_total { total_row.to_vec() } else { vec![0i64; dims] };
    (emitted_pairs, emitted_total)
}

#[derive(Debug, Clone, Default)]
struct AffineCheckResult {
    checked_configs: usize,
    checked_coefficients: usize,
    failing_configs: usize,
    finite_only_failed: bool,
    explicit_infinity_failed: bool,
}

fn check_exporter_affine(
    producer: &HistogramProducerIr,
    exporter: &HistogramExporterIr,
    variants: &[SentinelVariant],
) -> AffineCheckResult {
    let mut res = AffineCheckResult::default();
    for &variant in variants {
        for k in 1..=MAX_CUTS {
            let dims = k + 1;
            let (snap, total_row) = producer_affine_snapshot(producer, k, variant);
            res.checked_configs += 1;
            res.checked_coefficients += dims * dims;

            let ok = match &exporter.kind {
                ExporterKind::Numeric(nl) => {
                    let (bounds, rows, total) = eval_numeric_affine(nl, &snap, &total_row, dims);
                    let req_bounds: Vec<BoundLabel> = (0..k).map(BoundLabel::Finite).collect();
                    let req_rows: Vec<Vec<i64>> = (0..dims).map(|r| unit_row(dims, r)).collect();
                    let req_total = vec![1i64; dims];
                    bounds == req_bounds && rows == req_rows && total == req_total
                }
                ExporterKind::Text(tl) => {
                    let (pairs, total) = eval_text_affine(tl, &snap, &total_row, dims);
                    let mut req_pairs: Vec<(TextLabel, Vec<i64>)> = (0..k).map(|i| (TextLabel::Finite(i), prefix_row(dims, i))).collect();
                    req_pairs.push((TextLabel::PlusInf, vec![1i64; dims]));
                    let req_total = vec![1i64; dims];
                    pairs == req_pairs && total == req_total
                }
            };

            if !ok {
                res.failing_configs += 1;
                match variant {
                    SentinelVariant::FiniteOnly => res.finite_only_failed = true,
                    SentinelVariant::ExplicitInfinity => res.explicit_infinity_failed = true,
                }
            }
        }
    }
    res
}

// ---------------------------------------------------------------------------
// Independent Concrete Cross-Check Grid (`n = 1..=4`, `l = 1..=4`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConcreteWitness {
    pub cut_count: usize,
    pub variant: SentinelVariant,
    pub samples: Vec<usize>,
    pub observed: String,
    pub required: String,
    pub failure_kind: FailureKind,
}

impl ConcreteWitness {
    fn sort_key(&self) -> (usize, usize, u8, &[usize]) {
        (self.samples.len(), self.cut_count, self.variant.rank(), &self.samples)
    }

    fn format_bounds(&self) -> String {
        let mut parts: Vec<String> = (1..=self.cut_count).map(|i| i.to_string()).collect();
        if self.variant == SentinelVariant::ExplicitInfinity {
            parts.push("+∞".to_string());
        }
        format!("[{}]", parts.join(", "))
    }

    pub fn format_short(&self) -> String {
        let samples_str =
            if self.samples.len() == 1 { format!("sample {}", self.samples[0]) } else { format!("samples {:?}", self.samples) };
        format!("bounds {}, {} -> {} (required: {})", self.format_bounds(), samples_str, self.observed, self.required)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FailureKind {
    NumericCutLossMatchingTotal,
    NumericMassLoss,
    NumericMassOverstatement,
    NumericOther,
    TextDuplicateTerminalLabel,
    TextMissingTerminalLabel,
    TextOther,
}

#[derive(Debug, Clone, Default)]
pub struct ExporterGridSummary {
    pub is_text: bool,
    pub total_decisions: usize,
    pub failing_decisions: usize,
    pub finite_only_failures: usize,
    pub explicit_infinity_failures: usize,
    pub mass_loss_failures: usize,
    pub cut_loss_matching_total_failures: usize,
    pub mass_overstatement_failures: usize,
    pub duplicate_terminal_failures: usize,
    pub missing_terminal_failures: usize,
    pub all_overflow_controls_passed: usize,
    pub shortest_witness: Option<ConcreteWitness>,
    pub shortest_mass_loss_witness: Option<ConcreteWitness>,
    pub shortest_cut_loss_witness: Option<ConcreteWitness>,
    pub passing_neighbor: Option<String>,
}

/// Runs the producer's binary search and prefix sums on concrete `bounds` and `samples`.
fn run_concrete_producer(producer: &HistogramProducerIr, bounds: &[f64], samples: &[usize]) -> (Vec<(f64, i64)>, i64) {
    let has_overflow = matches!(producer.allocation, BucketAllocationKind::BoundariesPlusOverflow);
    let slot_count = if has_overflow { bounds.len() + 1 } else { bounds.len() };
    let mut values = vec![0i64; slot_count];
    let mut total = 0i64;

    for &sample in samples {
        let s = sample as f64;
        total += 1;
        match producer.update {
            BucketUpdateKind::FirstBoundAtLeastSample | BucketUpdateKind::Unmodeled(_) => {
                // Binary search for the first boundary >= sample.
                let mut low = 0usize;
                let mut high = bounds.len();
                while low < high {
                    let mid = (low + high) / 2;
                    if s <= bounds[mid] {
                        high = mid;
                    } else {
                        low = mid + 1;
                    }
                }
                if low < values.len() {
                    values[low] += 1;
                }
            }
            BucketUpdateKind::CumulativeOnWrite => {
                for (i, &b) in bounds.iter().enumerate() {
                    if s <= b && i < values.len() {
                        values[i] += 1;
                    }
                }
                if has_overflow && bounds.len() < values.len() {
                    values[bounds.len()] += 1;
                }
            }
        }
    }

    let snap_len = match producer.snapshot {
        SnapshotShapeKind::CumulativeTruncatedLast => bounds.len().saturating_sub(1),
        _ => bounds.len(),
    };
    let mut buckets = Vec::with_capacity(snap_len);
    let mut cum = 0i64;
    for (i, &b) in bounds.iter().take(snap_len).enumerate() {
        let val = match (&producer.update, &producer.snapshot) {
            (BucketUpdateKind::CumulativeOnWrite, _) => values.get(i).copied().unwrap_or(0),
            (_, SnapshotShapeKind::NonCumulativePairsWithTotal) => values.get(i).copied().unwrap_or(0),
            _ => {
                cum += values.get(i).copied().unwrap_or(0);
                cum
            }
        };
        buckets.push((b, val));
    }
    (buckets, total)
}

/// Independently counts raw samples into intervals `(-∞, 1], (1, 2], ..., (n-1, n], (n, +∞)`.
fn oracle_interval_counts(n: usize, samples: &[usize]) -> Vec<i64> {
    let mut counts = vec![0i64; n + 1];
    for &sample in samples {
        let idx = if sample <= n { sample - 1 } else { n };
        counts[idx] += 1;
    }
    counts
}

fn eval_concrete_numeric(loop_ir: &NumericLoopIr, snap: &[(f64, i64)], total: i64) -> (Vec<f64>, Vec<i64>, i64) {
    let entries = if loop_ir.loop_excludes_last_entry { &snap[..snap.len().saturating_sub(1)] } else { snap };

    let mut bounds = Vec::new();
    let mut counts = Vec::new();
    let mut prev = 0i64;

    for (idx, &(b, c)) in entries.iter().enumerate() {
        let skip_bound = match loop_ir.bound_policy {
            NumericBoundPolicy::DropLastIndex => !loop_ir.loop_excludes_last_entry && idx + 1 == entries.len(),
            NumericBoundPolicy::SkipPosInfinity => b.is_infinite() && b.is_sign_positive(),
            NumericBoundPolicy::EmitAll => false,
        };
        if !skip_bound {
            bounds.push(b);
        }
        let emit_count = !(skip_bound && loop_ir.skip_count_when_bound_skipped);
        if emit_count {
            match loop_ir.count_step {
                NumericCountStep::CumulativeDiff => {
                    counts.push(c - prev);
                    prev = c;
                }
                NumericCountStep::RawCumulative => {
                    counts.push(c);
                    prev = c;
                }
            }
        }
    }

    match loop_ir.tail_policy {
        NumericTailPolicy::None => {}
        NumericTailPolicy::TotalMinusLastCumulative => counts.push(total - prev),
        NumericTailPolicy::FullTotal => counts.push(total),
        NumericTailPolicy::ConstantZero => counts.push(0),
    }

    let out_total = if loop_ir.exports_total { total } else { 0 };
    (bounds, counts, out_total)
}

fn eval_concrete_text(loop_ir: &TextLoopIr, snap: &[(f64, i64)], total: i64) -> (Vec<(String, i64)>, i64) {
    let mut lines = Vec::new();
    let mut prev = 0i64;
    let mut saw_inf = false;

    for &(b, c) in snap {
        let val = if loop_ir.emits_cumulative {
            c
        } else {
            let d = c - prev;
            prev = c;
            d
        };
        let is_pos_inf = b.is_infinite() && b.is_sign_positive();
        match (is_pos_inf, loop_ir.bound_policy) {
            (false, _) => lines.push((format_js_number(b), val)),
            (true, TextBoundPolicy::PrintAllRaw) => {
                saw_inf = true;
                lines.push(("Infinity".to_string(), val));
            }
            (true, TextBoundPolicy::SkipPosInfinity) => {
                saw_inf = true;
            }
            (true, TextBoundPolicy::MapPosInfinityToPlusInf) => {
                saw_inf = true;
                lines.push(("+Inf".to_string(), val));
            }
        }
    }

    match loop_ir.tail_policy {
        TextTailPolicy::AppendPlusInfTotal => lines.push(("+Inf".to_string(), total)),
        TextTailPolicy::AppendPlusInfIfMissing => {
            if !saw_inf {
                lines.push(("+Inf".to_string(), total));
            }
        }
        TextTailPolicy::None => {}
    }

    let out_total = if loop_ir.exports_total { total } else { 0 };
    (lines, out_total)
}

fn format_js_number(n: f64) -> String {
    if n.is_infinite() {
        if n.is_sign_positive() { "Infinity".to_string() } else { "-Infinity".to_string() }
    } else if n.fract() == 0.0 {
        format!("{}", n as i64)
    } else {
        format!("{n}")
    }
}

fn format_bounds_f64(bounds: &[f64]) -> String {
    if bounds.is_empty() {
        "no finite boundary".to_string()
    } else {
        let items: Vec<String> = bounds.iter().map(|&b| format_js_number(b)).collect();
        format!("boundaries [{}]", items.join(", "))
    }
}

fn check_exporter_concrete_grid(
    producer: &HistogramProducerIr,
    exporter: &HistogramExporterIr,
    variants: &[SentinelVariant],
) -> ExporterGridSummary {
    let mut summary = ExporterGridSummary { is_text: matches!(exporter.kind, ExporterKind::Text(_)), ..Default::default() };

    for &variant in variants {
        for n in 1..=GRID_MAX_CUTS {
            let mut bounds: Vec<f64> = (1..=n).map(|i| i as f64).collect();
            if variant == SentinelVariant::ExplicitInfinity {
                bounds.push(f64::INFINITY);
            }
            let req_finite_bounds: Vec<f64> = (1..=n).map(|i| i as f64).collect();

            for len in 1..=GRID_MAX_SAMPLES {
                let mut word = vec![1usize; len];
                loop {
                    summary.total_decisions += 1;
                    let (snap, total) = run_concrete_producer(producer, &bounds, &word);
                    let oracle_counts = oracle_interval_counts(n, &word);
                    let oracle_total = len as i64;
                    let all_overflow = oracle_counts[..n].iter().all(|&c| c == 0);

                    match &exporter.kind {
                        ExporterKind::Numeric(nl) => {
                            let (out_bounds, out_counts, out_total) = eval_concrete_numeric(nl, &snap, total);
                            let matches_oracle =
                                out_bounds == req_finite_bounds && out_counts == oracle_counts && out_total == oracle_total;
                            if matches_oracle {
                                if all_overflow {
                                    summary.all_overflow_controls_passed += 1;
                                }
                                if summary.passing_neighbor.is_none() {
                                    summary.passing_neighbor = Some(format!(
                                        "{} bounds {:?}, sample {:?} -> {} and counts {:?}",
                                        variant.label(),
                                        bounds,
                                        word,
                                        format_bounds_f64(&out_bounds),
                                        out_counts
                                    ));
                                }
                            } else {
                                summary.failing_decisions += 1;
                                match variant {
                                    SentinelVariant::FiniteOnly => summary.finite_only_failures += 1,
                                    SentinelVariant::ExplicitInfinity => summary.explicit_infinity_failures += 1,
                                }
                                let out_sum: i64 = out_counts.iter().sum();
                                let failure_kind = if out_sum < oracle_total {
                                    summary.mass_loss_failures += 1;
                                    FailureKind::NumericMassLoss
                                } else if out_sum > oracle_total {
                                    summary.mass_overstatement_failures += 1;
                                    FailureKind::NumericMassOverstatement
                                } else if out_bounds != req_finite_bounds {
                                    summary.cut_loss_matching_total_failures += 1;
                                    FailureKind::NumericCutLossMatchingTotal
                                } else {
                                    FailureKind::NumericOther
                                };

                                let observed = if out_sum != oracle_total {
                                    format!("{} and counts {:?} despite total {}", format_bounds_f64(&out_bounds), out_counts, out_total)
                                } else {
                                    format!("{} and counts {:?}", format_bounds_f64(&out_bounds), out_counts)
                                };
                                let required = format!("{} with counts {:?}", format_bounds_f64(&req_finite_bounds), oracle_counts);
                                let witness =
                                    ConcreteWitness { cut_count: n, variant, samples: word.clone(), observed, required, failure_kind };
                                update_shortest(&mut summary.shortest_witness, &witness);
                                if failure_kind == FailureKind::NumericMassLoss {
                                    update_shortest(&mut summary.shortest_mass_loss_witness, &witness);
                                } else if failure_kind == FailureKind::NumericCutLossMatchingTotal {
                                    update_shortest(&mut summary.shortest_cut_loss_witness, &witness);
                                }
                            }
                        }
                        ExporterKind::Text(tl) => {
                            let (out_pairs, out_total) = eval_concrete_text(tl, &snap, total);
                            let mut req_pairs = Vec::with_capacity(n + 1);
                            let mut cum = 0i64;
                            for (i, &c) in oracle_counts.iter().take(n).enumerate() {
                                cum += c;
                                req_pairs.push(((i + 1).to_string(), cum));
                            }
                            req_pairs.push(("+Inf".to_string(), oracle_total));

                            let matches_oracle = out_pairs == req_pairs && out_total == oracle_total;
                            if matches_oracle {
                                if all_overflow {
                                    summary.all_overflow_controls_passed += 1;
                                }
                                if summary.passing_neighbor.is_none() {
                                    let labels: Vec<String> = out_pairs.iter().map(|(l, v)| format!("le=\"{l}\" {v}")).collect();
                                    summary.passing_neighbor =
                                        Some(format!("{} bounds [1..={n}], sample {:?} -> {}", variant.label(), word, labels.join(", ")));
                                }
                            } else {
                                summary.failing_decisions += 1;
                                match variant {
                                    SentinelVariant::FiniteOnly => summary.finite_only_failures += 1,
                                    SentinelVariant::ExplicitInfinity => summary.explicit_infinity_failures += 1,
                                }
                                let has_js_inf = out_pairs.iter().any(|(l, _)| l == "Infinity");
                                let plus_inf_count = out_pairs.iter().filter(|(l, _)| l == "+Inf").count();
                                let failure_kind = if (has_js_inf && plus_inf_count >= 1) || plus_inf_count > 1 {
                                    summary.duplicate_terminal_failures += 1;
                                    FailureKind::TextDuplicateTerminalLabel
                                } else if plus_inf_count == 0 {
                                    summary.missing_terminal_failures += 1;
                                    FailureKind::TextMissingTerminalLabel
                                } else {
                                    FailureKind::TextOther
                                };

                                let observed = if has_js_inf && plus_inf_count >= 1 {
                                    "text has both le=\"Infinity\" and le=\"+Inf\"".to_string()
                                } else if plus_inf_count > 1 {
                                    format!("text emits le=\"+Inf\" {plus_inf_count} times")
                                } else if plus_inf_count == 0 {
                                    "text omits terminal le=\"+Inf\" bucket".to_string()
                                } else {
                                    let labels: Vec<String> = out_pairs.iter().map(|(l, v)| format!("le=\"{l}\" {v}")).collect();
                                    format!("text emits [{}]", labels.join(", "))
                                };
                                let required = if failure_kind == FailureKind::TextDuplicateTerminalLabel {
                                    "only le=\"+Inf\" should represent the upper tail".to_string()
                                } else {
                                    let labels: Vec<String> = req_pairs.iter().map(|(l, v)| format!("le=\"{l}\" {v}")).collect();
                                    format!("ordered cumulative pairs [{}]", labels.join(", "))
                                };
                                let witness =
                                    ConcreteWitness { cut_count: n, variant, samples: word.clone(), observed, required, failure_kind };
                                update_shortest(&mut summary.shortest_witness, &witness);
                            }
                        }
                    }

                    if !next_sample_word(&mut word, n + 1) {
                        break;
                    }
                }
            }
        }
    }

    summary
}

fn next_sample_word(word: &mut [usize], max_val: usize) -> bool {
    for slot in word.iter_mut().rev() {
        if *slot < max_val {
            *slot += 1;
            return true;
        }
        *slot = 1;
    }
    false
}

fn update_shortest(slot: &mut Option<ConcreteWitness>, candidate: &ConcreteWitness) {
    let replace = match slot {
        None => true,
        Some(existing) => candidate.sort_key() < existing.sort_key(),
    };
    if replace {
        *slot = Some(candidate.clone());
    }
}

// ---------------------------------------------------------------------------
// Public Study Entry Point
// ---------------------------------------------------------------------------

pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let mut cache = Cache::new();
    let head_ir = value_flow::histograms(head);
    let base_ir = base.map(value_flow::histograms);

    let mut base_totals: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    if let Some(bir) = &base_ir {
        for pipe in &bir.pipelines {
            if let Some((failing, total)) = evaluate_pipeline_counts(&mut cache, pipe) {
                base_totals.insert(pipeline_key(pipe), (failing, total));
            }
        }
    }

    let mut cases = Vec::new();
    for (idx, pipe) in head_ir.pipelines.iter().enumerate() {
        let base_match = base_totals.get(&pipeline_key(pipe)).copied();
        cases.push(build_pipeline_case(&mut cache, idx + 1, pipe, base.is_some(), base_match));
    }

    for (idx, (orphan, reason)) in head_ir.orphan_blockers.iter().enumerate() {
        cases.push(build_orphan_unknown_case(idx + 1, orphan, reason));
    }

    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

fn pipeline_key(pipe: &HistogramPipelineIr) -> String {
    format!("{}::{}", pipe.producer.path, pipe.producer.name)
}

fn reachable_variants(producer: &HistogramProducerIr) -> Vec<SentinelVariant> {
    let mut v = Vec::new();
    if producer.sentinels.allows_finite_only {
        v.push(SentinelVariant::FiniteOnly);
    }
    if producer.sentinels.allows_explicit_infinity {
        v.push(SentinelVariant::ExplicitInfinity);
    }
    v
}

type Cache = BTreeMap<
    (BucketAllocationKind, BucketUpdateKind, SnapshotShapeKind, bool, bool, ExporterKind),
    (AffineCheckResult, ExporterGridSummary),
>;

fn cached(
    cache: &mut Cache,
    producer: &HistogramProducerIr,
    exp: &HistogramExporterIr,
    variants: &[SentinelVariant],
) -> (AffineCheckResult, ExporterGridSummary) {
    let key = (
        producer.allocation.clone(),
        producer.update.clone(),
        producer.snapshot.clone(),
        producer.sentinels.allows_finite_only,
        producer.sentinels.allows_explicit_infinity,
        exp.kind.clone(),
    );
    cache
        .entry(key)
        .or_insert_with(|| (check_exporter_affine(producer, exp, variants), check_exporter_concrete_grid(producer, exp, variants)))
        .clone()
}

fn evaluate_pipeline_counts(cache: &mut Cache, pipe: &HistogramPipelineIr) -> Option<(usize, usize)> {
    if !pipe.blockers.is_empty()
        || matches!(pipe.producer.allocation, BucketAllocationKind::Unmodeled(_))
        || matches!(pipe.producer.update, BucketUpdateKind::Unmodeled(_))
        || matches!(pipe.producer.snapshot, SnapshotShapeKind::Unmodeled(_))
    {
        return None;
    }
    let variants = reachable_variants(&pipe.producer);
    if variants.is_empty() {
        return None;
    }
    let mut total = 0usize;
    let mut failing = 0usize;
    for exp in &pipe.exporters {
        let (_, g) = cached(cache, &pipe.producer, exp, &variants);
        total += g.total_decisions;
        failing += g.failing_decisions;
    }
    Some((failing, total))
}

fn build_pipeline_case(
    cache: &mut Cache,
    index: usize,
    pipe: &HistogramPipelineIr,
    has_base: bool,
    base_counts: Option<(usize, usize)>,
) -> StudyCase {
    let id = format!("histogram:{}:{}:{}", index, pipe.producer.path, pipe.producer.name);
    let title = format!("Histogram conservation for `{}` ({} exporters)", pipe.producer.name, pipe.exporters.len());

    let mut sites: Vec<StudySite> = Vec::new();
    let mut push_site = |s: &StudySite| {
        let converted = s.clone();
        if !sites.iter().any(|e| e.path == converted.path && e.line == converted.line && e.column == converted.column) {
            sites.push(converted);
        }
    };

    // Check soundness blockers first -> Unknown (silent in CLI, detailed in study API).
    let mut blocker_reason: Option<String> = None;
    if let Some((reason, site)) = pipe.blockers.first() {
        blocker_reason = Some(reason.clone());
        if let Some(s) = site {
            push_site(s);
        }
    } else if let BucketAllocationKind::Unmodeled(r) = &pipe.producer.allocation {
        blocker_reason = Some(r.clone());
    } else if let BucketUpdateKind::Unmodeled(r) = &pipe.producer.update {
        blocker_reason = Some(r.clone());
    } else if let SnapshotShapeKind::Unmodeled(r) = &pipe.producer.snapshot {
        blocker_reason = Some(r.clone());
    }

    let variants = reachable_variants(&pipe.producer);
    if blocker_reason.is_none() && variants.is_empty() {
        blocker_reason = Some("no reachable boundary sentinel configuration extracted from producer".to_string());
    }

    if let Some(reason) = blocker_reason {
        push_site(&pipe.producer.allocation_site);
        push_site(&pipe.producer.snapshot_site);
        for exp in &pipe.exporters {
            push_site(&exp.loop_site);
        }
        return StudyCase {
            study: STUDY_ID.to_string(),
            id,
            title,
            headline: format!("Histogram conservation is Unknown: {reason}"),
            status: StudyStatus::Unknown,
            scope: format!("Affine verification (1..={MAX_CUTS} cuts) + concrete grid (n=1..={GRID_MAX_CUTS}, l=1..={GRID_MAX_SAMPLES})"),
            assumptions: default_assumptions(),
            source_digests: pipe.source_digests.clone(),
            sites,
            summary_metrics: vec![
                ("Exporters linked".to_string(), pipe.exporters.len().to_string()),
                ("Status".to_string(), "unknown".to_string()),
            ],
            input: String::new(),
            observations: vec![format!("Soundness blocker: {reason}")],
            alternatives: Vec::new(),
            interactive: None,
            coverage: "Blocked by soundness boundary; 0 decisions certified.".to_string(),
            unknown_reason: Some(reason),
        };
    }

    // Run both exact affine verification (`cuts = 1..=32`) and concrete cross-check grid (`n = 1..=4`).
    let mut total_affine_configs = 0usize;
    let mut total_affine_coeffs = 0usize;
    let mut total_affine_failures = 0usize;
    let mut total_grid_decisions = 0usize;
    let mut total_grid_failures = 0usize;

    let mut exporter_results: Vec<(&HistogramExporterIr, AffineCheckResult, ExporterGridSummary)> = Vec::new();
    for exp in &pipe.exporters {
        let (aff, grid) = cached(cache, &pipe.producer, exp, &variants);
        total_affine_configs += aff.checked_configs;
        total_affine_coeffs += aff.checked_coefficients;
        total_affine_failures += aff.failing_configs;
        total_grid_decisions += grid.total_decisions;
        total_grid_failures += grid.failing_decisions;
        exporter_results.push((exp, aff, grid));
    }

    // Put failing exporter sites FIRST so the CLI Finding anchors directly on the buggy exporter.
    for (exp, aff, grid) in &exporter_results {
        if aff.failing_configs > 0 || grid.failing_decisions > 0 {
            push_site(&exp.loop_site);
            if let Some(ts) = &exp.tail_site {
                push_site(ts);
            }
        }
    }
    push_site(&pipe.producer.allocation_site);
    if let Some(us) = &pipe.producer.update_site {
        push_site(us);
    }
    push_site(&pipe.producer.snapshot_site);
    if let Some(fs) = &pipe.producer.sentinels.finite_only_site {
        push_site(fs);
    }
    if let Some(is) = &pipe.producer.sentinels.explicit_infinity_site {
        push_site(is);
    }
    for (exp, aff, grid) in &exporter_results {
        if aff.failing_configs == 0 && grid.failing_decisions == 0 {
            push_site(&exp.loop_site);
        }
    }

    let status =
        if total_affine_failures > 0 || total_grid_failures > 0 { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };

    // Build deterministic observations and shortest counterexamples.
    let mut observations = Vec::new();
    let mut best_witness: Option<(String, ConcreteWitness)> = None;
    let mut metrics = vec![
        (
            "Concrete grid decisions".to_string(),
            format!(
                "{total_grid_decisions} ({total_grid_failures} failing, {} passing)",
                total_grid_decisions.saturating_sub(total_grid_failures)
            ),
        ),
        (
            "Affine coefficient checks".to_string(),
            format!("{total_affine_coeffs} across {total_affine_configs} configs ({total_affine_failures} failing)"),
        ),
        ("Exporters linked".to_string(), pipe.exporters.len().to_string()),
    ];

    for (exp, _aff, grid) in &exporter_results {
        if grid.is_text {
            metrics.push((
                format!("Exporter `{}` ({})", exp.name, exp.path),
                format!(
                    "{}/{} failing (finite-only: {}, explicit-+Inf: {}, duplicate-terminal: {})",
                    grid.failing_decisions,
                    grid.total_decisions,
                    grid.finite_only_failures,
                    grid.explicit_infinity_failures,
                    grid.duplicate_terminal_failures
                ),
            ));
        } else {
            metrics.push((
                format!("Exporter `{}` ({})", exp.name, exp.path),
                format!(
                    "{}/{} failing (finite-only: {} [{} mass loss, {} cut loss with matching total], explicit-+Inf: {}, mass-overstatement: {}, all-overflow-controls-passed: {})",
                    grid.failing_decisions,
                    grid.total_decisions,
                    grid.finite_only_failures,
                    grid.mass_loss_failures,
                    grid.cut_loss_matching_total_failures,
                    grid.explicit_infinity_failures,
                    grid.mass_overstatement_failures,
                    grid.all_overflow_controls_passed
                ),
            ));
        }

        if let Some(w) = &grid.shortest_witness {
            let replace = match &best_witness {
                None => true,
                Some((_, existing)) => w.sort_key() < existing.sort_key(),
            };
            if replace {
                best_witness = Some((exp.name.clone(), w.clone()));
            }
            observations.push(format!("{}: {}", exp.name, w.format_short()));
            if let Some(mw) = &grid.shortest_mass_loss_witness
                && mw != w
            {
                observations.push(format!("{} (mass loss): {}", exp.name, mw.format_short()));
            }
        } else if let Some(neighbor) = &grid.passing_neighbor {
            observations.push(format!("{} passes: {neighbor}", exp.name));
        }
    }

    if has_base && let Some((base_fail, base_tot)) = base_counts {
        let verdict = if base_fail > 0 && total_grid_failures == 0 {
            format!("resolved ({base_fail}/{base_tot} -> 0/{total_grid_decisions})")
        } else if base_fail == 0 && total_grid_failures > 0 {
            format!("regression (0/{base_tot} -> {total_grid_failures}/{total_grid_decisions})")
        } else {
            format!("unchanged ({base_fail}/{base_tot} -> {total_grid_failures}/{total_grid_decisions})")
        };
        metrics.push(("Diff contrast".to_string(), verdict));
    }

    let (headline, input, alternatives) = if status == StudyStatus::Witness {
        let input = best_witness.as_ref().map_or_else(String::new, |(ename, w)| format!("{ename}: {}", w.format_short()));
        let failing_exporters = exporter_results.iter().filter(|(_, a, g)| a.failing_configs > 0 || g.failing_decisions > 0).count();
        let headline = format!(
            "Histogram export breaks bucket/mass conservation in {failing_exporters}/{} exporter(s) ({total_grid_failures}/{total_grid_decisions} grid decisions fail)",
            pipe.exporters.len()
        );
        let alts = build_safe_alternatives(&exporter_results);
        (headline, input, alts)
    } else {
        (
            format!(
                "All {} histogram exporter(s) preserve every finite boundary, per-bucket count, and terminal label ({total_grid_decisions}/{total_grid_decisions} grid decisions & {total_affine_coeffs} affine checks pass)",
                pipe.exporters.len()
            ),
            String::new(),
            Vec::new(),
        )
    };

    let variant_labels: Vec<&str> = variants.iter().map(|v| v.label()).collect();
    StudyCase {
        study: STUDY_ID.to_string(),
        id,
        title,
        headline,
        status,
        scope: format!(
            "Affine exact proof over 1..={MAX_CUTS} cuts × [{}] + concrete cross-check grid (n=1..={GRID_MAX_CUTS}, l=1..={GRID_MAX_SAMPLES})",
            variant_labels.join(", ")
        ),
        assumptions: default_assumptions(),
        source_digests: pipe.source_digests.clone(),
        sites,
        summary_metrics: metrics,
        input,
        observations,
        alternatives,
        interactive: None,
        coverage: format!(
            "{total_affine_coeffs} exact affine coefficients ({total_affine_configs} configs) and {total_grid_decisions} concrete sample-word decisions checked"
        ),
        unknown_reason: None,
    }
}

fn build_orphan_unknown_case(index: usize, exp: &HistogramExporterIr, reason: &str) -> StudyCase {
    StudyCase {
        study: STUDY_ID.to_string(),
        id: format!("histogram:orphan:{index}:{}:{}", exp.path, exp.name),
        title: format!("Histogram exporter `{}` conservation (unmodeled producer)", exp.name),
        headline: format!("Histogram conservation is Unknown: {reason}"),
        status: StudyStatus::Unknown,
        scope: format!("Affine verification (1..={MAX_CUTS} cuts) + concrete grid (n=1..={GRID_MAX_CUTS}, l=1..={GRID_MAX_SAMPLES})"),
        assumptions: default_assumptions(),
        source_digests: vec![(exp.path.clone(), exp.source_digest.clone())],
        sites: vec![exp.loop_site.clone()],
        summary_metrics: vec![("Status".to_string(), "unknown".to_string())],
        input: String::new(),
        observations: vec![format!("Soundness blocker: {reason}")],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "Blocked by soundness boundary; 0 decisions certified.".to_string(),
        unknown_reason: Some(reason.to_string()),
    }
}

fn build_safe_alternatives(results: &[(&HistogramExporterIr, AffineCheckResult, ExporterGridSummary)]) -> Vec<StudyAlternative> {
    let mut alts = Vec::new();
    let any_numeric_fail = results.iter().any(|(_e, a, g)| !g.is_text && (a.failing_configs > 0 || g.failing_decisions > 0));
    let any_text_fail = results
        .iter()
        .any(|(e, a, g)| g.is_text && (a.failing_configs > 0 || g.failing_decisions > 0) && matches!(e.kind, ExporterKind::Text(_)));

    if any_numeric_fail {
        alts.push(StudyAlternative {
            id: "numeric-skip-inf-append-tail".to_string(),
            label: "Skip +Infinity and append total - prev".to_string(),
            summary: "Emit every finite boundary with `count - prev`, skip non-finite/+Infinity sentinels, and append `total - prev` as the overflow bucket count.".to_string(),
            outcome: vec!["Preserves all finite cuts and exact bucket mass for both finite-only and explicit-+Infinity inputs (0/2540 failures).".to_string()],
            code: Some("for (const [bound, count] of state.buckets) {\n  if (!Number.isFinite(bound)) continue;\n  explicitBounds.push(bound);\n  bucketCounts.push(count - prev);\n  prev = count;\n}\nbucketCounts.push(state.count - prev);".to_string()),
            highlight: Some("bucketCounts.push(state.count - prev)".to_string()),
            breaks: false,
        });
    }
    if any_text_fail {
        alts.push(StudyAlternative {
            id: "text-skip-inf-single-terminal".to_string(),
            label: "Skip +Infinity before appending le=\"+Inf\"".to_string(),
            summary: "Skip non-finite/+Infinity entries in the bucket loop so only the trailing `le=\"+Inf\"` line represents the upper tail.".to_string(),
            outcome: vec!["Eliminates duplicate `le=\"Infinity\"` and `le=\"+Inf\"` terminal labels (0/2540 failures).".to_string()],
            code: Some("for (const [bound, count] of state.buckets) {\n  if (!Number.isFinite(bound)) continue;\n  lines.push(`${name}_bucket{le=\"${bound}\"} ${count}`);\n}\nlines.push(`${name}_bucket{le=\"+Inf\"} ${state.count}`);".to_string()),
            highlight: Some("if (!Number.isFinite(bound)) continue;".to_string()),
            breaks: false,
        });
    }
    alts
}

fn default_assumptions() -> Vec<String> {
    vec![
        "Strictly increasing finite real boundaries (optionally followed by +Infinity) without NaN.".to_string(),
        "Exact unbounded nonnegative integer observation counts (no fixed-width counter wrap).".to_string(),
        "Cumulative single-snapshot export prior to any stateful temporal delta reset.".to_string(),
    ]
}

// ---------------------------------------------------------------------------
// Pure Mathematical Unit Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn dummy_site(path: &str) -> StudySite {
        StudySite { path: path.to_string(), line: 1, column: 1, label: String::new(), excerpt: String::new() }
    }

    fn effect_producer() -> HistogramProducerIr {
        HistogramProducerIr {
            path: "src/Metric.ts".to_string(),
            name: "makeHistogram".to_string(),
            source_digest: "0000".to_string(),
            buckets_prop: "buckets".to_string(),
            total_prop: "count".to_string(),
            allocation: BucketAllocationKind::BoundariesPlusOverflow,
            update: BucketUpdateKind::FirstBoundAtLeastSample,
            snapshot: SnapshotShapeKind::CumulativePairsWithTotal,
            sentinels: SentinelCapabilities {
                allows_finite_only: true,
                allows_explicit_infinity: true,
                finite_only_site: None,
                explicit_infinity_site: None,
            },
            allocation_site: dummy_site("src/Metric.ts"),
            update_site: None,
            snapshot_site: dummy_site("src/Metric.ts"),
            blockers: Vec::new(),
        }
    }

    fn make_numeric(name: &str, loop_ir: NumericLoopIr) -> HistogramExporterIr {
        HistogramExporterIr {
            path: format!("src/{name}.ts"),
            name: name.to_string(),
            source_digest: "0000".to_string(),
            kind: ExporterKind::Numeric(loop_ir),
            buckets_prop_hint: Some("buckets".to_string()),
            total_prop_hint: Some("count".to_string()),
            site: dummy_site(&format!("src/{name}.ts")),
            loop_site: dummy_site(&format!("src/{name}.ts")),
            tail_site: None,
            blockers: Vec::new(),
        }
    }

    fn make_text(name: &str, loop_ir: TextLoopIr) -> HistogramExporterIr {
        HistogramExporterIr {
            path: format!("src/{name}.ts"),
            name: name.to_string(),
            source_digest: "0000".to_string(),
            kind: ExporterKind::Text(loop_ir),
            buckets_prop_hint: Some("buckets".to_string()),
            total_prop_hint: Some("count".to_string()),
            site: dummy_site(&format!("src/{name}.ts")),
            loop_site: dummy_site(&format!("src/{name}.ts")),
            tail_site: None,
            blockers: Vec::new(),
        }
    }

    #[test]
    fn exact_effect_parent_and_fixed_counts_and_shortest_witnesses() {
        let prod = effect_producer();
        let variants = [SentinelVariant::FiniteOnly, SentinelVariant::ExplicitInfinity];

        // Parent OTLP & OTel numeric exporters (drop last index, no tail append)
        let parent_num = make_numeric(
            "exportOtlp",
            NumericLoopIr {
                bound_policy: NumericBoundPolicy::DropLastIndex,
                count_step: NumericCountStep::CumulativeDiff,
                tail_policy: NumericTailPolicy::None,
                skip_count_when_bound_skipped: false,
                loop_excludes_last_entry: false,
                exports_total: true,
            },
        );
        let aff_num = check_exporter_affine(&prod, &parent_num, &variants);
        let grid_num = check_exporter_concrete_grid(&prod, &parent_num, &variants);
        assert!(aff_num.finite_only_failed && !aff_num.explicit_infinity_failed);
        assert_eq!(grid_num.total_decisions, 2_540);
        assert_eq!(grid_num.failing_decisions, 1_270);
        assert_eq!(grid_num.finite_only_failures, 1_270);
        assert_eq!(grid_num.explicit_infinity_failures, 0);
        assert_eq!(grid_num.mass_loss_failures, 776);
        assert_eq!(grid_num.cut_loss_matching_total_failures, 494);

        let w1 = grid_num.shortest_witness.as_ref().unwrap();
        assert_eq!((w1.cut_count, w1.variant, w1.samples.as_slice()), (1, SentinelVariant::FiniteOnly, &[1][..]));
        assert!(w1.observed.contains("no finite boundary") && w1.observed.contains("[1]"), "{w1:?}");
        let w2 = grid_num.shortest_mass_loss_witness.as_ref().unwrap();
        assert_eq!((w2.cut_count, w2.variant, w2.samples.as_slice()), (1, SentinelVariant::FiniteOnly, &[2][..]));
        assert!(w2.observed.contains("no finite boundary") && w2.observed.contains("[0]") && w2.observed.contains("total 1"), "{w2:?}");

        // Parent Prometheus text exporter (prints all raw including Infinity, then appends +Inf)
        let parent_txt = make_text(
            "exportProm",
            TextLoopIr {
                bound_policy: TextBoundPolicy::PrintAllRaw,
                tail_policy: TextTailPolicy::AppendPlusInfTotal,
                emits_cumulative: true,
                exports_total: true,
            },
        );
        let aff_txt = check_exporter_affine(&prod, &parent_txt, &variants);
        let grid_txt = check_exporter_concrete_grid(&prod, &parent_txt, &variants);
        assert!(!aff_txt.finite_only_failed && aff_txt.explicit_infinity_failed);
        assert_eq!(grid_txt.total_decisions, 2_540);
        assert_eq!(grid_txt.failing_decisions, 1_270);
        assert_eq!(grid_txt.finite_only_failures, 0);
        assert_eq!(grid_txt.explicit_infinity_failures, 1_270);
        assert_eq!(grid_txt.duplicate_terminal_failures, 1_270);
        let w3 = grid_txt.shortest_witness.as_ref().unwrap();
        assert_eq!((w3.cut_count, w3.variant, w3.samples.as_slice()), (1, SentinelVariant::ExplicitInfinity, &[1][..]));
        assert!(w3.observed.contains("le=\"Infinity\"") && w3.observed.contains("le=\"+Inf\""), "{w3:?}");

        // Total across 2 numeric + 1 text = 3,810 / 7,620
        assert_eq!(grid_num.failing_decisions * 2 + grid_txt.failing_decisions, 3_810);
        assert_eq!(grid_num.total_decisions * 2 + grid_txt.total_decisions, 7_620);

        // Fixed numeric exporter
        let fixed_num = make_numeric(
            "exportOtlpFixed",
            NumericLoopIr {
                bound_policy: NumericBoundPolicy::SkipPosInfinity,
                count_step: NumericCountStep::CumulativeDiff,
                tail_policy: NumericTailPolicy::TotalMinusLastCumulative,
                skip_count_when_bound_skipped: true,
                loop_excludes_last_entry: false,
                exports_total: true,
            },
        );
        let aff_fn = check_exporter_affine(&prod, &fixed_num, &variants);
        let grid_fn = check_exporter_concrete_grid(&prod, &fixed_num, &variants);
        assert_eq!(aff_fn.failing_configs, 0);
        assert_eq!(grid_fn.failing_decisions, 0);
        assert_eq!(grid_fn.total_decisions, 2_540);

        // Fixed Prometheus text exporter
        let fixed_txt = make_text(
            "exportPromFixed",
            TextLoopIr {
                bound_policy: TextBoundPolicy::SkipPosInfinity,
                tail_policy: TextTailPolicy::AppendPlusInfTotal,
                emits_cumulative: true,
                exports_total: true,
            },
        );
        let aff_ft = check_exporter_affine(&prod, &fixed_txt, &variants);
        let grid_ft = check_exporter_concrete_grid(&prod, &fixed_txt, &variants);
        assert_eq!(aff_ft.failing_configs, 0);
        assert_eq!(grid_ft.failing_decisions, 0);
        assert_eq!(grid_ft.total_decisions, 2_540);
    }

    #[test]
    fn full_total_mutation_overstates_mass_2508_times_with_32_controls_passing() {
        let prod = effect_producer();
        let variants = [SentinelVariant::FiniteOnly, SentinelVariant::ExplicitInfinity];
        let broken_total = make_numeric(
            "exportBrokenTotal",
            NumericLoopIr {
                bound_policy: NumericBoundPolicy::SkipPosInfinity,
                count_step: NumericCountStep::CumulativeDiff,
                tail_policy: NumericTailPolicy::FullTotal,
                skip_count_when_bound_skipped: true,
                loop_excludes_last_entry: false,
                exports_total: true,
            },
        );
        let aff = check_exporter_affine(&prod, &broken_total, &variants);
        let grid = check_exporter_concrete_grid(&prod, &broken_total, &variants);
        assert!(aff.finite_only_failed && aff.explicit_infinity_failed);
        assert_eq!(grid.total_decisions, 2_540);
        assert_eq!(grid.failing_decisions, 2_508);
        assert_eq!(grid.mass_overstatement_failures, 2_508);
        assert_eq!(grid.all_overflow_controls_passed, 32);
    }
}
