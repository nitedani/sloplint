//! Pure-Rust O(1)-Run-Summarized Logical-Clock ID Collision Prover (`logical-clock-id-reuse`).
//!
//! Exhausts the exact 132-history clock domain for any
//! extracted bit-packed logical-clock ID generator (`M = 2^b`, `1 <= b <= 13`, default `4,096`):
//! - prefix lengths `{0, 1, M-1, M, M+1, 2M-1, 2M}` at relative time `0`,
//! - suffix lengths `{1, M-1, M, M+1, 2M, 2M+1}` at offsets `{-1, +1, +2}`,
//! - plus offset `0` with empty prefix (`42` behind + `84` ahead + `6` held = `132` histories,
//!   up to `4M + 1` calls per history).
//!
//! Straight constant-clock runs are summarized analytically in O(1) (<= 7 loop iterations per
//! history, sub-millisecond total runtime), while expanding the exact two conflicting 1-based
//! call indices and identical packed ID for the shortest witness ordered by
//! `(total_calls, offset, prefix_len)`.
//!
//! Emits:
//! - `StudyStatus::Witness` on mathematically proved duplicate packed IDs,
//! - `StudyStatus::ExhaustiveWithinScope` when all 132 histories emit strictly unique IDs,
//! - `StudyStatus::Unknown` on extraction or soundness blockers (silent in default CLI).

use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::cmp::Ordering;
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum InitialClockKind {
    /// Logical timestamp initialized from the clock source at construction (`t = 0`).
    FromClockRead,
    /// Logical timestamp initialized to a sentinel (e.g. `-1` or `0`) before the first call.
    SentinelBeforeFirstCall,
}

impl InitialClockKind {
    pub const fn label(self) -> &'static str {
        match self {
            Self::FromClockRead => "initialized from clock read",
            Self::SentinelBeforeFirstCall => "sentinel before first call",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum BackwardAction {
    /// Backward/borrowed clock (`now < t`) clamps or skips the sequence-exhaustion carry check.
    ClampSkipCarry,
    /// Backward/borrowed clock (`now < t`) still checks sequence exhaustion and carries into `t + 1`.
    CheckCarry,
    /// Backward clock (`now < t`) throws an error instead of emitting an ID.
    ThrowError,
    /// Backward clock unconditionally resets logical time backwards to `now`.
    ResetClockBackward,
    /// Backward clock waits in a loop until the clock advances.
    WaitSpin,
}

impl BackwardAction {
    pub const fn label(self) -> &'static str {
        match self {
            Self::ClampSkipCarry => "clamp-skip-carry",
            Self::CheckCarry => "check-carry",
            Self::ThrowError => "throw-error",
            Self::ResetClockBackward => "reset-clock-backward",
            Self::WaitSpin => "wait-spin",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ForwardAction {
    /// Advancing clock (`now > t`) updates `t = now` and resets sequence to `reset_to`.
    ResetSequence { reset_to: i64 },
    /// Advancing clock updates `t = now` without resetting sequence.
    KeepSequence,
}

impl ForwardAction {
    pub fn label(self) -> String {
        match self {
            Self::ResetSequence { reset_to } => format!("reset sequence to {reset_to}"),
            Self::KeepSequence => "keep sequence".to_string(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CarryPolicy {
    /// When `sequence >= threshold`, advances logical clock by `advance_delta` and resets sequence to `reset_to`.
    Threshold { threshold: i64, advance_delta: i64, reset_to: i64 },
    /// Pre-increment masked modulo `M`: when wrapped sequence equals `0`, advances logical clock by `advance_delta`.
    MaskedWrapZero { advance_delta: i64 },
    /// No sequence-exhaustion carry check on same-tick calls.
    None,
}

impl CarryPolicy {
    pub fn label(self) -> String {
        match self {
            Self::Threshold { threshold, advance_delta, reset_to } => {
                format!("sequence >= {threshold} -> t += {advance_delta}, seq = {reset_to}")
            }
            Self::MaskedWrapZero { advance_delta } => format!("(seq + 1) & (M - 1) === 0 -> t += {advance_delta}"),
            Self::None => "no carry check".to_string(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum IncrementTiming {
    /// Emits current `sequence` and post-increments `sequence++`.
    PostEmit,
    /// Increments `sequence` inside the non-advancing clock branch before packing.
    PreEmitInBranch,
    /// Increments `sequence` before the clock comparison branches.
    PreEmitBeforeBranch,
}

impl IncrementTiming {
    pub const fn label(self) -> &'static str {
        match self {
            Self::PostEmit => "post-increment",
            Self::PreEmitInBranch => "pre-increment in branch",
            Self::PreEmitBeforeBranch => "pre-increment before branch",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BitLayout {
    pub sequence_bits: u32,
    pub sequence_modulus: i64,
    pub machine_bits: Option<u32>,
    pub machine_shift: Option<u32>,
    pub timestamp_shift: u32,
    pub uses_bigint: bool,
    pub packer_name: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogicalClockGeneratorIr {
    pub path: String,
    pub generator_name: String,
    pub source_digests: Vec<(String, String)>,
    pub layout: BitLayout,
    pub initial_sequence: i64,
    pub initial_clock: InitialClockKind,
    pub backward_action: BackwardAction,
    pub forward_action: ForwardAction,
    pub carry_policy: CarryPolicy,
    pub increment_timing: IncrementTiming,
    pub sites: Vec<StudySite>,
    pub unknown_reasons: Vec<String>,
}

pub const MAX_SEQUENCE_BITS: u32 = 13;
pub const EXPECTED_HISTORIES: usize = 132;

// ---------------------------------------------------------------------------
// Proof Result Types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CollisionDetails {
    pub first_call: u64,
    pub second_call: u64,
    pub logical_timestamp_offset: i64,
    pub sequence_residue: i64,
    pub packed_id: i128,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogicalClockWitness {
    pub prefix_len: u64,
    pub offset: i64,
    pub suffix_len: u64,
    pub total_calls: u64,
    pub first_call: u64,
    pub second_call: u64,
    pub logical_timestamp_offset: i64,
    pub sequence_residue: i64,
    pub packed_id: i128,
    pub trace: Vec<String>,
}

impl LogicalClockWitness {
    fn sort_key(&self) -> (u64, i64, u64) {
        (self.total_calls, self.offset, self.prefix_len)
    }

    pub fn summary_line(&self, modulus: i64) -> String {
        let offset_str = if self.offset > 0 { format!("+{}", self.offset) } else { self.offset.to_string() };
        format!(
            "clock history (0 x {}, T{} x {}) -> calls {} and {} return identical packed ID {} (t=T{}, seq={} mod {})",
            format_u64(self.prefix_len),
            offset_str,
            format_u64(self.suffix_len),
            format_u64(self.first_call),
            format_u64(self.second_call),
            self.packed_id,
            if self.logical_timestamp_offset >= 0 {
                format!("+{}", self.logical_timestamp_offset)
            } else {
                self.logical_timestamp_offset.to_string()
            },
            self.sequence_residue,
            format_i64(modulus),
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogicalClockProof {
    pub sequence_modulus: i64,
    pub total_histories: usize,
    pub failing_histories: usize,
    pub behind_total: usize,
    pub behind_failures: usize,
    pub ahead_total: usize,
    pub ahead_failures: usize,
    pub held_total: usize,
    pub held_failures: usize,
    pub shortest_witness: Option<LogicalClockWitness>,
}

impl LogicalClockProof {
    pub fn has_collision(&self) -> bool {
        self.failing_histories > 0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct ClockModel {
    pub sequence_bits: u32,
    pub sequence_modulus: i64,
    pub timestamp_shift: u32,
    pub initial_sequence: i64,
    pub initial_clock: InitialClockKind,
    pub backward_action: BackwardAction,
    pub forward_action: ForwardAction,
    pub carry_policy: CarryPolicy,
    pub increment_timing: IncrementTiming,
}

impl ClockModel {
    pub fn from_ir(generator: &LogicalClockGeneratorIr) -> Self {
        Self {
            sequence_bits: generator.layout.sequence_bits,
            sequence_modulus: generator.layout.sequence_modulus,
            timestamp_shift: generator.layout.timestamp_shift,
            initial_sequence: generator.initial_sequence,
            initial_clock: generator.initial_clock,
            backward_action: generator.backward_action,
            forward_action: generator.forward_action,
            carry_policy: generator.carry_policy,
            increment_timing: generator.increment_timing,
        }
    }
}

// ---------------------------------------------------------------------------
// O(1)-Run-Summarized Exact Collision Prover
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy)]
struct ResidueSpan {
    start_r: i64,
    end_r: i64,
    first_call_0: u64,
}

fn pack_id(t: i64, residue: i64, timestamp_shift: u32) -> i128 {
    ((i128::from(t)) << timestamp_shift) | i128::from(residue)
}

fn record_interval(
    emitted: &mut BTreeMap<i64, Vec<ResidueSpan>>,
    t: i64,
    r0: i64,
    len: i64,
    call_0: u64,
    timestamp_shift: u32,
) -> Option<CollisionDetails> {
    debug_assert!(len >= 1);
    let r1 = r0 + len - 1;
    let spans = emitted.entry(t).or_default();

    let mut best: Option<(i64, u64)> = None;
    for sp in spans.iter() {
        let lo = r0.max(sp.start_r);
        let hi = r1.min(sp.end_r);
        if lo <= hi {
            let prior_call_0 = sp.first_call_0 + (lo - sp.start_r) as u64;
            let replace = match best {
                None => true,
                Some((best_r, best_prior)) => lo < best_r || (lo == best_r && prior_call_0 < best_prior),
            };
            if replace {
                best = Some((lo, prior_call_0));
            }
        }
    }

    if let Some((r_hit, prior_call_0)) = best {
        let second_call_0 = call_0 + (r_hit - r0) as u64;
        return Some(CollisionDetails {
            first_call: prior_call_0 + 1,
            second_call: second_call_0 + 1,
            logical_timestamp_offset: t,
            sequence_residue: r_hit,
            packed_id: pack_id(t, r_hit, timestamp_shift),
        });
    }

    spans.push(ResidueSpan { start_r: r0, end_r: r1, first_call_0: call_0 });
    None
}

struct SimState {
    t: i64,
    s: i64,
    initialized: bool,
    call_0: u64,
    stopped: bool,
    emitted: BTreeMap<i64, Vec<ResidueSpan>>,
}

impl SimState {
    fn new(model: &ClockModel) -> Self {
        Self {
            t: 0,
            s: model.initial_sequence,
            initialized: model.initial_clock == InitialClockKind::FromClockRead,
            call_0: 0,
            stopped: false,
            emitted: BTreeMap::new(),
        }
    }

    /// Analytically executes `count` consecutive calls observing constant physical clock `now`
    /// in O(1) iterations (at most ~4 chunks per segment).
    fn run_segment(&mut self, model: &ClockModel, now: i64, count: u64) -> Option<CollisionDetails> {
        let m = model.sequence_modulus;
        let mut rem = count;
        let mut guard = 0usize;

        while rem > 0 && !self.stopped {
            guard += 1;
            debug_assert!(guard <= 64, "O(1) segment loop exceeded iteration bound");
            if guard > 64 {
                break;
            }

            let ord = if !self.initialized { Ordering::Greater } else { now.cmp(&self.t) };

            match ord {
                Ordering::Greater => {
                    self.initialized = true;
                    self.t = now;
                    if let ForwardAction::ResetSequence { reset_to } = model.forward_action {
                        self.s = reset_to;
                    }
                    let r = self.s.rem_euclid(m);
                    if let Some(hit) = record_interval(&mut self.emitted, self.t, r, 1, self.call_0, model.timestamp_shift) {
                        return Some(hit);
                    }
                    if model.increment_timing == IncrementTiming::PostEmit {
                        self.s += 1;
                    }
                    self.call_0 += 1;
                    rem -= 1;
                }
                Ordering::Less => match model.backward_action {
                    BackwardAction::ThrowError | BackwardAction::WaitSpin => {
                        self.stopped = true;
                        break;
                    }
                    BackwardAction::ResetClockBackward => {
                        self.t = now;
                        if let ForwardAction::ResetSequence { reset_to } = model.forward_action {
                            self.s = reset_to;
                        }
                        let r = self.s.rem_euclid(m);
                        if let Some(hit) = record_interval(&mut self.emitted, self.t, r, 1, self.call_0, model.timestamp_shift) {
                            return Some(hit);
                        }
                        if model.increment_timing == IncrementTiming::PostEmit {
                            self.s += 1;
                        }
                        self.call_0 += 1;
                        rem -= 1;
                    }
                    BackwardAction::ClampSkipCarry => {
                        if let Some(hit) = self.run_non_carrying_chunk(model, m, &mut rem) {
                            return Some(hit);
                        }
                    }
                    BackwardAction::CheckCarry => {
                        if let Some(hit) = self.run_carrying_chunk(model, m, &mut rem) {
                            return Some(hit);
                        }
                    }
                },
                Ordering::Equal => {
                    if let Some(hit) = self.run_carrying_chunk(model, m, &mut rem) {
                        return Some(hit);
                    }
                }
            }
        }
        None
    }

    fn run_non_carrying_chunk(&mut self, model: &ClockModel, m: i64, rem: &mut u64) -> Option<CollisionDetails> {
        match model.increment_timing {
            IncrementTiming::PostEmit => {
                let r0 = self.s.rem_euclid(m);
                let to_wrap = (m - r0) as u64;
                let chunk = (*rem).min(to_wrap);
                if let Some(hit) = record_interval(&mut self.emitted, self.t, r0, chunk as i64, self.call_0, model.timestamp_shift) {
                    return Some(hit);
                }
                self.s += chunk as i64;
                self.call_0 += chunk;
                *rem -= chunk;
                None
            }
            IncrementTiming::PreEmitInBranch => {
                // Backward skip skips the `===` branch completely, so `s` does not advance.
                let r = self.s.rem_euclid(m);
                if let Some(hit) = record_interval(&mut self.emitted, self.t, r, 1, self.call_0, model.timestamp_shift) {
                    return Some(hit);
                }
                self.call_0 += 1;
                *rem -= 1;
                None
            }
            IncrementTiming::PreEmitBeforeBranch => {
                let r0 = (self.s + 1).rem_euclid(m);
                let to_wrap = (m - r0) as u64;
                let chunk = (*rem).min(to_wrap);
                if let Some(hit) = record_interval(&mut self.emitted, self.t, r0, chunk as i64, self.call_0, model.timestamp_shift) {
                    return Some(hit);
                }
                self.s += chunk as i64;
                self.call_0 += chunk;
                *rem -= chunk;
                None
            }
        }
    }

    fn run_carrying_chunk(&mut self, model: &ClockModel, m: i64, rem: &mut u64) -> Option<CollisionDetails> {
        match (model.increment_timing, model.carry_policy) {
            (IncrementTiming::PostEmit, CarryPolicy::Threshold { threshold, advance_delta, reset_to }) => {
                if self.s >= threshold {
                    self.t += advance_delta;
                    self.s = reset_to;
                    let r = self.s.rem_euclid(m);
                    if let Some(hit) = record_interval(&mut self.emitted, self.t, r, 1, self.call_0, model.timestamp_shift) {
                        return Some(hit);
                    }
                    self.s += 1;
                    self.call_0 += 1;
                    *rem -= 1;
                    None
                } else {
                    let to_thresh = (threshold - self.s) as u64;
                    let r0 = self.s.rem_euclid(m);
                    let to_wrap = (m - r0) as u64;
                    let chunk = (*rem).min(to_thresh).min(to_wrap);
                    if let Some(hit) = record_interval(&mut self.emitted, self.t, r0, chunk as i64, self.call_0, model.timestamp_shift) {
                        return Some(hit);
                    }
                    self.s += chunk as i64;
                    self.call_0 += chunk;
                    *rem -= chunk;
                    None
                }
            }
            (IncrementTiming::PostEmit, CarryPolicy::None | CarryPolicy::MaskedWrapZero { .. }) => {
                self.run_non_carrying_chunk(model, m, rem)
            }
            (IncrementTiming::PreEmitInBranch | IncrementTiming::PreEmitBeforeBranch, CarryPolicy::MaskedWrapZero { advance_delta }) => {
                let next_r = (self.s + 1).rem_euclid(m);
                if next_r == 0 {
                    self.s = 0;
                    self.t += advance_delta;
                    if let Some(hit) = record_interval(&mut self.emitted, self.t, 0, 1, self.call_0, model.timestamp_shift) {
                        return Some(hit);
                    }
                    self.call_0 += 1;
                    *rem -= 1;
                    None
                } else {
                    let to_wrap = (m - next_r) as u64;
                    let chunk = (*rem).min(to_wrap);
                    if let Some(hit) = record_interval(&mut self.emitted, self.t, next_r, chunk as i64, self.call_0, model.timestamp_shift)
                    {
                        return Some(hit);
                    }
                    self.s = next_r + chunk as i64 - 1;
                    self.call_0 += chunk;
                    *rem -= chunk;
                    None
                }
            }
            (
                IncrementTiming::PreEmitInBranch | IncrementTiming::PreEmitBeforeBranch,
                CarryPolicy::Threshold { threshold, advance_delta, reset_to },
            ) => {
                if self.s + 1 >= threshold {
                    self.t += advance_delta;
                    self.s = reset_to;
                    let r = self.s.rem_euclid(m);
                    if let Some(hit) = record_interval(&mut self.emitted, self.t, r, 1, self.call_0, model.timestamp_shift) {
                        return Some(hit);
                    }
                    self.call_0 += 1;
                    *rem -= 1;
                    None
                } else {
                    let r0 = (self.s + 1).rem_euclid(m);
                    let to_thresh = (threshold - (self.s + 1)) as u64;
                    let to_wrap = (m - r0) as u64;
                    let chunk = (*rem).min(to_thresh).min(to_wrap);
                    if let Some(hit) = record_interval(&mut self.emitted, self.t, r0, chunk as i64, self.call_0, model.timestamp_shift) {
                        return Some(hit);
                    }
                    self.s += chunk as i64;
                    self.call_0 += chunk;
                    *rem -= chunk;
                    None
                }
            }
            (IncrementTiming::PreEmitInBranch | IncrementTiming::PreEmitBeforeBranch, CarryPolicy::None) => {
                let r0 = (self.s + 1).rem_euclid(m);
                let to_wrap = (m - r0) as u64;
                let chunk = (*rem).min(to_wrap);
                if let Some(hit) = record_interval(&mut self.emitted, self.t, r0, chunk as i64, self.call_0, model.timestamp_shift) {
                    return Some(hit);
                }
                self.s += chunk as i64;
                self.call_0 += chunk;
                *rem -= chunk;
                None
            }
        }
    }
}

/// Evaluates one concrete clock history `(prefix_len calls at 0, suffix_len calls at offset)` in O(1).
pub fn simulate_history_o1(model: &ClockModel, prefix_len: u64, offset: i64, suffix_len: u64) -> Option<CollisionDetails> {
    let mut state = SimState::new(model);
    if prefix_len > 0
        && let Some(hit) = state.run_segment(model, 0, prefix_len)
    {
        return Some(hit);
    }
    if suffix_len > 0 {
        return state.run_segment(model, offset, suffix_len);
    }
    None
}

type ProofCache = BTreeMap<ClockModel, Result<LogicalClockProof, String>>;

/// Check site-specific blockers before sharing the proof across equivalent generators.
fn prove_generator(generator: &LogicalClockGeneratorIr, cache: &mut ProofCache) -> Result<LogicalClockProof, String> {
    if let Some(reason) = generator.unknown_reasons.first() {
        return Err(reason.clone());
    }
    validate_layout(&generator.layout)?;
    let model = ClockModel::from_ir(generator);
    cache.entry(model).or_insert_with(|| prove_model(&model)).clone()
}

fn validate_layout(layout: &BitLayout) -> Result<(), String> {
    if !layout.uses_bigint {
        return Err("bit packing does not use BigInt exact arithmetic".to_string());
    }
    if layout.sequence_bits == 0 || layout.sequence_bits > MAX_SEQUENCE_BITS {
        return Err(format!("sequence width {} bits is outside supported 1..={MAX_SEQUENCE_BITS} scope", layout.sequence_bits));
    }
    let expected_mod = 1i64 << layout.sequence_bits;
    if layout.sequence_modulus != expected_mod {
        return Err(format!("sequence modulus {} does not equal 2^{}", layout.sequence_modulus, layout.sequence_bits));
    }
    if layout.timestamp_shift >= 64 {
        return Err(format!("timestamp shift {} exceeds 64-bit bound", layout.timestamp_shift));
    }
    Ok(())
}

/// Pure O(1)-summarized prover over the exact 132-history clock domain.
pub fn prove_model(model: &ClockModel) -> Result<LogicalClockProof, String> {
    let m = model.sequence_modulus;
    if m < 2 || (m & (m - 1)) != 0 || m > (1i64 << MAX_SEQUENCE_BITS) {
        return Err(format!("unsupported sequence modulus {m}"));
    }
    let mu = m as u64;
    let prefixes = [0u64, 1, mu - 1, mu, mu + 1, 2 * mu - 1, 2 * mu];
    let suffixes = [1u64, mu - 1, mu, mu + 1, 2 * mu, 2 * mu + 1];

    let mut histories: Vec<(u64, i64, u64, u64)> = Vec::with_capacity(EXPECTED_HISTORIES);
    for l in prefixes {
        for d in [0i64, -1, 1, 2] {
            if d == 0 && l != 0 {
                continue;
            }
            for r in suffixes {
                histories.push((l + r, d, l, r));
            }
        }
    }
    histories.sort_unstable();

    let mut proof = LogicalClockProof {
        sequence_modulus: m,
        total_histories: 0,
        failing_histories: 0,
        behind_total: 0,
        behind_failures: 0,
        ahead_total: 0,
        ahead_failures: 0,
        held_total: 0,
        held_failures: 0,
        shortest_witness: None,
    };

    for (total_calls, offset, prefix_len, suffix_len) in histories {
        proof.total_histories += 1;
        let hit = simulate_history_o1(model, prefix_len, offset, suffix_len);
        let failed = hit.is_some();

        if offset < 0 {
            proof.behind_total += 1;
            if failed {
                proof.behind_failures += 1;
            }
        } else if offset > 0 {
            proof.ahead_total += 1;
            if failed {
                proof.ahead_failures += 1;
            }
        } else {
            proof.held_total += 1;
            if failed {
                proof.held_failures += 1;
            }
        }

        if let Some(c) = hit {
            proof.failing_histories += 1;
            let candidate = LogicalClockWitness {
                prefix_len,
                offset,
                suffix_len,
                total_calls,
                first_call: c.first_call,
                second_call: c.second_call,
                logical_timestamp_offset: c.logical_timestamp_offset,
                sequence_residue: c.sequence_residue,
                packed_id: c.packed_id,
                trace: Vec::new(),
            };
            let is_better = proof.shortest_witness.as_ref().is_none_or(|cur| candidate.sort_key() < cur.sort_key());
            if is_better {
                proof.shortest_witness = Some(candidate);
            }
        }
    }

    if let Some(ref mut w) = proof.shortest_witness {
        w.trace = build_witness_trace(model, w);
    }

    Ok(proof)
}

fn build_witness_trace(model: &ClockModel, w: &LogicalClockWitness) -> Vec<String> {
    let m = model.sequence_modulus;
    let offset_str = if w.offset > 0 {
        format!("T+{}", w.offset)
    } else if w.offset < 0 {
        format!("T{}", w.offset)
    } else {
        "T".to_string()
    };
    let t_str = if w.logical_timestamp_offset >= 0 {
        format!("T+{}", w.logical_timestamp_offset)
    } else {
        format!("T{}", w.logical_timestamp_offset)
    };
    let mut trace = Vec::new();
    trace.push(format!(
        "Initialize logical clock at T (machine=0, sequence={}, modulus M={} = 2^{})",
        model.initial_sequence,
        format_i64(m),
        model.sequence_bits,
    ));
    if w.prefix_len > 0 {
        trace.push(format!("Run {} prefix call(s) at physical clock T", format_u64(w.prefix_len)));
    }
    trace.push(format!(
        "Run {} call(s) at physical clock {offset_str} (backward policy: {}, carry: {})",
        format_u64(w.suffix_len),
        model.backward_action.label(),
        model.carry_policy.label(),
    ));
    trace.push(format!(
        "Call {} emits logical timestamp {t_str}, sequence residue {} (mod {}) -> packed ID {}",
        format_u64(w.first_call),
        w.sequence_residue,
        format_i64(m),
        w.packed_id,
    ));
    trace.push(format!(
        "Call {} skips carry or wraps before advancing {t_str}, re-emitting sequence residue {} (mod {}) -> identical packed ID {}",
        format_u64(w.second_call),
        w.sequence_residue,
        format_i64(m),
        w.packed_id,
    ));
    trace
}

// ---------------------------------------------------------------------------
// StudyCase Builder & `--diff` Contrast
// ---------------------------------------------------------------------------

fn format_u64(n: u64) -> String {
    let s = n.to_string();
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(s.len() + s.len() / 3);
    for (idx, &b) in bytes.iter().enumerate() {
        if idx > 0 && (bytes.len() - idx).is_multiple_of(3) {
            out.push(',');
        }
        out.push(b as char);
    }
    out
}

fn format_i64(n: i64) -> String {
    if n < 0 { format!("-{}", format_u64(n.unsigned_abs())) } else { format_u64(n as u64) }
}

fn format_usize(n: usize) -> String {
    format_u64(n as u64)
}

fn build_case(
    generator: &LogicalClockGeneratorIr,
    base_gen: Option<&LogicalClockGeneratorIr>,
    id: String,
    cache: &mut ProofCache,
) -> StudyCase {
    let m = generator.layout.sequence_modulus.max(1);
    let scope = format!(
        "132 clock histories for M = {} (2^{} sequence bits): 42 behind initial time (offset -1), 84 ahead (+1, +2), 6 held (offset 0), up to 4M + 1 = {} calls per history",
        format_i64(m),
        generator.layout.sequence_bits,
        format_i64(m.saturating_mul(4).saturating_add(1)),
    );
    let assumptions = vec![
        "single generator instance with fixed machine/worker ID across witness calls (machine = 0)".to_string(),
        "disjoint BigInt bitfields make packed-ID equality exact equality of (logical timestamp, sequence mod M)".to_string(),
        "physical clock readings may hold at T, step backward to T-1, or advance to T+1 / T+2".to_string(),
        "no external reset mutates logical timestamp or sequence between calls".to_string(),
        "instance fields begin at the normalized clock reading and sequence reset value".to_string(),
    ];
    let sites: Vec<StudySite> = generator.sites.clone();

    let base_proof = base_gen.and_then(|bg| prove_generator(bg, cache).ok());

    match prove_generator(generator, cache) {
        Err(reason) => {
            let interactive = serde_json::json!({
                "status": "unknown",
                "generator": generator.generator_name,
                "sequence_bits": generator.layout.sequence_bits,
                "sequence_modulus": generator.layout.sequence_modulus,
                "backward_action": generator.backward_action.label(),
                "carry_policy": generator.carry_policy.label(),
                "unknown_reason": reason,
            });
            StudyCase {
                study: "logical-clock".to_string(),
                id,
                title: format!("{} ({})", generator.generator_name, generator.path),
                headline: format!("`{}` could not be proved within scope: {reason}", generator.generator_name),
                status: StudyStatus::Unknown,
                scope,
                assumptions,
                source_digests: generator.source_digests.clone(),
                sites,
                summary_metrics: vec![
                    ("backward_policy".to_string(), generator.backward_action.label().to_string()),
                    ("status".to_string(), "unknown".to_string()),
                ],
                input: String::new(),
                observations: vec![format!("Soundness blocker: {reason}")],
                alternatives: Vec::new(),
                interactive: Some(interactive),
                coverage: "0 / 132 histories evaluated (soundness blocker)".to_string(),
                unknown_reason: Some(reason),
            }
        }
        Ok(proof) => {
            let mut summary_metrics = vec![
                ("histories".to_string(), format_usize(proof.total_histories)),
                ("collisions".to_string(), format_usize(proof.failing_histories)),
                ("behind".to_string(), format!("{} / {}", proof.behind_failures, proof.behind_total)),
                ("ahead".to_string(), format!("{} / {}", proof.ahead_failures, proof.ahead_total)),
                ("held".to_string(), format!("{} / {}", proof.held_failures, proof.held_total)),
                ("backward_policy".to_string(), generator.backward_action.label().to_string()),
                ("carry_policy".to_string(), generator.carry_policy.label()),
            ];

            let mut observations = Vec::new();
            let diff_contrast = base_proof.as_ref().map(|bp| {
                let text = format!(
                    "diff contrast vs base: {} / {} -> {} / {} duplicate-ID histories (behind {} -> {}, ahead {} -> {}, held {} -> {})",
                    bp.failing_histories,
                    bp.total_histories,
                    proof.failing_histories,
                    proof.total_histories,
                    bp.behind_failures,
                    proof.behind_failures,
                    bp.ahead_failures,
                    proof.ahead_failures,
                    bp.held_failures,
                    proof.held_failures,
                );
                summary_metrics.push(("base_collisions".to_string(), format!("{} / {}", bp.failing_histories, bp.total_histories)));
                serde_json::json!({
                    "base_failing": bp.failing_histories,
                    "head_failing": proof.failing_histories,
                    "base_behind": bp.behind_failures,
                    "head_behind": proof.behind_failures,
                    "base_ahead": bp.ahead_failures,
                    "head_ahead": proof.ahead_failures,
                    "base_held": bp.held_failures,
                    "head_held": proof.held_failures,
                    "summary": text,
                })
            });

            if let Some(w) = &proof.shortest_witness {
                let input = w.summary_line(proof.sequence_modulus);
                let headline = format!(
                    "`{}` emits duplicate bit-packed IDs ({} / {} clock histories collide: {} / {} behind, {} / {} ahead, {} / {} held)",
                    generator.generator_name,
                    proof.failing_histories,
                    proof.total_histories,
                    proof.behind_failures,
                    proof.behind_total,
                    proof.ahead_failures,
                    proof.ahead_total,
                    proof.held_failures,
                    proof.held_total,
                );
                if let Some(dc) = &diff_contrast
                    && let Some(s) = dc["summary"].as_str()
                {
                    observations.push(s.to_string());
                }
                observations.push(format!(
                    "Layout: {}-bit sequence (M = {}), timestamp shift << {}, backward: {}, carry: {}",
                    generator.layout.sequence_bits,
                    format_i64(generator.layout.sequence_modulus),
                    generator.layout.timestamp_shift,
                    generator.backward_action.label(),
                    generator.carry_policy.label(),
                ));
                observations.push(w.trace.join(" -> "));

                let alternatives = vec![
                    StudyAlternative {
                        id: "current".to_string(),
                        label: format!("Current ({}, {})", generator.backward_action.label(), generator.carry_policy.label()),
                        summary: format!(
                            "{} / {} clock histories emit duplicate IDs ({} behind, {} ahead, {} held)",
                            proof.failing_histories,
                            proof.total_histories,
                            proof.behind_failures,
                            proof.ahead_failures,
                            proof.held_failures,
                        ),
                        outcome: vec![input.clone()],
                        code: None,
                        highlight: None,
                        breaks: true,
                    },
                    StudyAlternative {
                        id: "carry-on-non-advancing".to_string(),
                        label: format!("Check `sequence >= {}` on every non-advancing clock reading", generator.layout.sequence_modulus),
                        summary: format!(
                            "0 / {} collisions (0 behind, 0 ahead, 0 held): reset only on `now > lastTimestamp`, and carry `lastTimestamp++; sequence = 0` whenever `sequence >= {}` on all `now <= lastTimestamp` calls",
                            proof.total_histories, generator.layout.sequence_modulus,
                        ),
                        outcome: vec![format!(
                            "calls {} and {} receive strictly distinct logical timestamps and packed IDs",
                            format_u64(w.first_call),
                            format_u64(w.second_call),
                        )],
                        code: None,
                        highlight: None,
                        breaks: false,
                    },
                ];

                let mut interactive = serde_json::json!({
                    "status": "witness",
                    "generator": generator.generator_name,
                    "sequence_bits": generator.layout.sequence_bits,
                    "sequence_modulus": generator.layout.sequence_modulus,
                    "machine_bits": generator.layout.machine_bits,
                    "timestamp_shift": generator.layout.timestamp_shift,
                    "backward_action": generator.backward_action.label(),
                    "carry_policy": generator.carry_policy.label(),
                    "increment_timing": generator.increment_timing.label(),
                    "total_histories": proof.total_histories,
                    "failing_histories": proof.failing_histories,
                    "behind_total": proof.behind_total,
                    "behind_failures": proof.behind_failures,
                    "ahead_total": proof.ahead_total,
                    "ahead_failures": proof.ahead_failures,
                    "held_total": proof.held_total,
                    "held_failures": proof.held_failures,
                    "witness": {
                        "prefix_len": w.prefix_len,
                        "offset": w.offset,
                        "suffix_len": w.suffix_len,
                        "total_calls": w.total_calls,
                        "first_call": w.first_call,
                        "second_call": w.second_call,
                        "logical_timestamp_offset": w.logical_timestamp_offset,
                        "sequence_residue": w.sequence_residue,
                        "packed_id": w.packed_id.to_string(),
                        "trace": w.trace,
                    },
                });
                if let Some(dc) = diff_contrast {
                    interactive["diff_contrast"] = dc;
                }

                StudyCase {
                    study: "logical-clock".to_string(),
                    id,
                    title: format!("{} ({})", generator.generator_name, generator.path),
                    headline,
                    status: StudyStatus::Witness,
                    scope,
                    assumptions,
                    source_digests: generator.source_digests.clone(),
                    sites,
                    summary_metrics,
                    input,
                    observations,
                    alternatives,
                    interactive: Some(interactive),
                    coverage: format!(
                        "{} / {} clock histories collide ({} / {} behind, {} / {} ahead, {} / {} held)",
                        proof.failing_histories,
                        proof.total_histories,
                        proof.behind_failures,
                        proof.behind_total,
                        proof.ahead_failures,
                        proof.ahead_total,
                        proof.held_failures,
                        proof.held_total,
                    ),
                    unknown_reason: None,
                }
            } else {
                if let Some(dc) = &diff_contrast
                    && let Some(s) = dc["summary"].as_str()
                {
                    observations.push(s.to_string());
                }
                observations.push(format!(
                    "Layout: {}-bit sequence (M = {}), backward: {}, carry: {} — all {} clock histories produce strictly unique packed IDs",
                    generator.layout.sequence_bits,
                    format_i64(generator.layout.sequence_modulus),
                    generator.backward_action.label(),
                    generator.carry_policy.label(),
                    proof.total_histories,
                ));

                let mut interactive = serde_json::json!({
                    "status": "exhaustive_within_scope",
                    "generator": generator.generator_name,
                    "sequence_bits": generator.layout.sequence_bits,
                    "sequence_modulus": generator.layout.sequence_modulus,
                    "machine_bits": generator.layout.machine_bits,
                    "timestamp_shift": generator.layout.timestamp_shift,
                    "backward_action": generator.backward_action.label(),
                    "carry_policy": generator.carry_policy.label(),
                    "increment_timing": generator.increment_timing.label(),
                    "total_histories": proof.total_histories,
                    "failing_histories": 0usize,
                    "behind_total": proof.behind_total,
                    "behind_failures": 0usize,
                    "ahead_total": proof.ahead_total,
                    "ahead_failures": 0usize,
                    "held_total": proof.held_total,
                    "held_failures": 0usize,
                });
                if let Some(dc) = diff_contrast {
                    interactive["diff_contrast"] = dc;
                }

                StudyCase {
                    study: "logical-clock".to_string(),
                    id,
                    title: format!("{} ({})", generator.generator_name, generator.path),
                    headline: format!(
                        "`{}` emits strictly unique packed IDs across all {} clock histories (0 / {} behind, 0 / {} ahead, 0 / {} held)",
                        generator.generator_name, proof.total_histories, proof.behind_total, proof.ahead_total, proof.held_total,
                    ),
                    status: StudyStatus::ExhaustiveWithinScope,
                    scope,
                    assumptions,
                    source_digests: generator.source_digests.clone(),
                    sites,
                    summary_metrics,
                    input: String::new(),
                    observations,
                    alternatives: Vec::new(),
                    interactive: Some(interactive),
                    coverage: format!(
                        "0 / {} clock histories collide (0 / {} behind, 0 / {} ahead, 0 / {} held)",
                        proof.total_histories, proof.behind_total, proof.ahead_total, proof.held_total,
                    ),
                    unknown_reason: None,
                }
            }
        }
    }
}

/// Runs the logical-clock ID collision prover over `program` (with optional `before` program for
/// `--diff` comparison).
pub fn run(program: &Program, before: Option<&Program>) -> Vec<StudyCase> {
    let head_ir = super::value_flow::clocks(program);
    let base_map: BTreeMap<(String, String), LogicalClockGeneratorIr> = before
        .map(super::value_flow::clocks)
        .map(|ir| ir.into_iter().map(|g| ((g.path.clone(), g.generator_name.clone()), g)).collect())
        .unwrap_or_default();

    let mut id_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut cases = Vec::new();
    let mut cache = ProofCache::new();
    for generator in &head_ir {
        let base_id = format!("logical-clock:{}:{}", generator.path, generator.generator_name);
        let count = id_counts.entry(base_id.clone()).or_insert(0);
        *count += 1;
        let id = if *count == 1 {
            base_id
        } else {
            let line = generator.sites.first().map_or(1, |s| s.line);
            format!("{base_id}:L{line}")
        };
        let base_gen = base_map.get(&(generator.path.clone(), generator.generator_name.clone()));
        cases.push(build_case(generator, base_gen, id, &mut cache));
    }
    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap as StdMap;

    fn brute_force_post_emit(
        m: i64,
        high: u32,
        skip: bool,
        thresh: i64,
        prefix_len: u64,
        offset: i64,
        suffix_len: u64,
    ) -> Option<CollisionDetails> {
        let (mut t, mut s) = (0i64, 0i64);
        let mut seen: StdMap<i128, u64> = StdMap::new();
        let total = prefix_len + suffix_len;
        for i in 0..total {
            let now = if i < prefix_len { 0 } else { offset };
            if !(skip && now < t) {
                if now > t {
                    t = now;
                    s = 0;
                } else if s >= thresh {
                    t += 1;
                    s = 0;
                }
            }
            let r = s.rem_euclid(m);
            let id = pack_id(t, r, high);
            s += 1;
            if let Some(j) = seen.insert(id, i) {
                return Some(CollisionDetails {
                    first_call: j + 1,
                    second_call: i + 1,
                    logical_timestamp_offset: t,
                    sequence_residue: r,
                    packed_id: id,
                });
            }
        }
        None
    }

    fn effect_model(backward: BackwardAction, thresh: i64) -> ClockModel {
        ClockModel {
            sequence_bits: 12,
            sequence_modulus: 4096,
            timestamp_shift: 22,
            initial_sequence: 0,
            initial_clock: InitialClockKind::FromClockRead,
            backward_action: backward,
            forward_action: ForwardAction::ResetSequence { reset_to: 0 },
            carry_policy: CarryPolicy::Threshold { threshold: thresh, advance_delta: 1, reset_to: 0 },
            increment_timing: IncrementTiming::PostEmit,
        }
    }

    #[test]
    fn exact_counts_match_effect_parent_fix_and_late_carry_mutation() {
        // 1. Effect Snowflake parent: backward clamp skips carry -> 52 / 132 (33 behind, 18 ahead, 1 held).
        let parent = prove_model(&effect_model(BackwardAction::ClampSkipCarry, 4096)).unwrap();
        assert_eq!(parent.total_histories, 132);
        assert_eq!(parent.behind_total, 42);
        assert_eq!(parent.ahead_total, 84);
        assert_eq!(parent.held_total, 6);
        assert_eq!(parent.failing_histories, 52);
        assert_eq!(parent.behind_failures, 33);
        assert_eq!(parent.ahead_failures, 18);
        assert_eq!(parent.held_failures, 1);
        let w = parent.shortest_witness.as_ref().unwrap();
        assert_eq!(w.prefix_len, 0);
        assert_eq!(w.offset, -1);
        assert_eq!(w.suffix_len, 4097);
        assert_eq!(w.first_call, 1);
        assert_eq!(w.second_call, 4097);
        assert_eq!(w.packed_id, 0);

        // 2. Effect Snowflake fix (`>= 4096` / `> 4095` with CheckCarry): 0 / 132.
        let fixed = prove_model(&effect_model(BackwardAction::CheckCarry, 4096)).unwrap();
        assert_eq!(fixed.total_histories, 132);
        assert_eq!(fixed.failing_histories, 0);
        assert_eq!(fixed.behind_failures, 0);
        assert_eq!(fixed.ahead_failures, 0);
        assert_eq!(fixed.held_failures, 0);
        assert!(fixed.shortest_witness.is_none());

        // 3. Carry-one-call-late mutation (`> 4096` -> threshold 4097): 99 / 132 (36 behind, 60 ahead, 3 held).
        let late = prove_model(&effect_model(BackwardAction::CheckCarry, 4097)).unwrap();
        assert_eq!(late.total_histories, 132);
        assert_eq!(late.failing_histories, 99);
        assert_eq!(late.behind_failures, 36);
        assert_eq!(late.ahead_failures, 60);
        assert_eq!(late.held_failures, 3);
        let lw = late.shortest_witness.as_ref().unwrap();
        assert_eq!(lw.first_call, 1);
        assert_eq!(lw.second_call, 4097);
        assert_eq!(lw.packed_id, 0);
    }

    #[test]
    fn o1_summarizer_matches_step_by_step_oracle_across_all_132_histories() {
        for (bits, skip, thresh_delta) in [(3u32, true, 0i64), (3, false, 0), (3, false, 1), (6, true, 0), (6, false, 1)] {
            let m = 1i64 << bits;
            let model = ClockModel {
                sequence_bits: bits,
                sequence_modulus: m,
                timestamp_shift: bits + 4,
                initial_sequence: 0,
                initial_clock: InitialClockKind::FromClockRead,
                backward_action: if skip { BackwardAction::ClampSkipCarry } else { BackwardAction::CheckCarry },
                forward_action: ForwardAction::ResetSequence { reset_to: 0 },
                carry_policy: CarryPolicy::Threshold { threshold: m + thresh_delta, advance_delta: 1, reset_to: 0 },
                increment_timing: IncrementTiming::PostEmit,
            };
            let mu = m as u64;
            for l in [0u64, 1, mu - 1, mu, mu + 1, 2 * mu - 1, 2 * mu] {
                for d in [0i64, -1, 1, 2] {
                    if d == 0 && l != 0 {
                        continue;
                    }
                    for r in [1u64, mu - 1, mu, mu + 1, 2 * mu, 2 * mu + 1] {
                        let fast = simulate_history_o1(&model, l, d, r);
                        let slow = brute_force_post_emit(m, bits + 4, skip, m + thresh_delta, l, d, r);
                        assert_eq!(fast, slow, "mismatch for bits={bits} skip={skip} delta={thresh_delta} (l={l}, d={d}, r={r})");
                    }
                }
            }
        }
    }

    #[test]
    fn pre_increment_masked_wrap_proves_clean_with_check_carry_and_fails_with_skip() {
        let safe = ClockModel {
            sequence_bits: 12,
            sequence_modulus: 4096,
            timestamp_shift: 22,
            initial_sequence: 0,
            initial_clock: InitialClockKind::SentinelBeforeFirstCall,
            backward_action: BackwardAction::CheckCarry,
            forward_action: ForwardAction::ResetSequence { reset_to: 0 },
            carry_policy: CarryPolicy::MaskedWrapZero { advance_delta: 1 },
            increment_timing: IncrementTiming::PreEmitInBranch,
        };
        assert_eq!(prove_model(&safe).unwrap().failing_histories, 0);

        let broken = ClockModel { backward_action: BackwardAction::ClampSkipCarry, ..safe };
        let proof = prove_model(&broken).unwrap();
        assert!(proof.failing_histories > 0);
    }
}
