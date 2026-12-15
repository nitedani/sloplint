//! Pure-Rust Exact Finite Timer-Schedule Prover (`spent-throttle-handle`).
//!
//! Operates 100% on the parser-free `SpentThrottleProgramIr` produced by
//! `src/front/study_spent_throttle.rs`. Exhausts the exact finite timer-schedule domain for any
//! extracted trailing-delivery one-shot timer throttle wrapper with positive window `W` (ms):
//! - `1..=4` update calls (`1 + 5 + 25 + 125 = 156` arrival schedules per delivery delay),
//! - inter-call gaps `{0, 1, W - 1, W, W + 1}` ms with first call normalized to `T + 0` and
//!   `last_dispatch` safely in the past (`-10 * W`),
//! - 3 delivery delays `{W, W + 1, W + 4}` ms (`156 × 3 = 468` schedules total),
//! - due callback wins ties at `t == deadline`, bounded by `<= 14` events with at most one live timer.
//!
//! Tracks `last_dispatch_time`, `saved_handle_present`, an independent live timer token
//! (`Option<deadline>`), and `pending_batch` dirty flag separately. When the one-shot callback fires
//! at exact deadline `T + W`, the live timer token is consumed immediately; if the callback re-enters
//! the wrapper before clearing its stored handle under strict `now - last > W`, `W > W` is false,
//! the spent handle blocks nullish reassignment, and buffered updates sit stranded with zero live
//! timers while work remains open (until a later update or explicit end-of-run flush).
//!
//! Reports:
//! - `StudyStatus::Witness` with the shortest stranded-update schedule ordered by
//!   `(calls, delivery_delay_ms, call_times_ms)`,
//! - `StudyStatus::ExhaustiveWithinScope` when all `468` schedules drain with zero stranded updates,
//! - `StudyStatus::Unknown` on soundness blockers or cap exhaustion (silent in default CLI).

use crate::front::study_spent_throttle::{
    self, CallbackClearOrdering, ElapsedComparison, HandleGuardShape, SpentThrottleIr, SpentThrottleSite,
};
use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::collections::BTreeMap;

pub const MAX_CALLS: usize = 4;
pub const NUM_GAPS: usize = 5;
pub const NUM_DELAYS: usize = 3;
pub const SCHEDULES_PER_DELAY: usize = 156;
pub const TOTAL_SCHEDULES: usize = 468;
pub const MAX_EVENTS: usize = 14;
pub const DELIVERY_SKEWS: [i64; NUM_DELAYS] = [0, 1, 4];
const MAX_CASES: usize = 64;

// ---------------------------------------------------------------------------
// Finite Schedule Domain & Witness Types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ThrottleModel {
    pub window_ms: i64,
    pub elapsed_cmp: ElapsedComparison,
    pub guard_shape: HandleGuardShape,
    pub clear_ordering: CallbackClearOrdering,
    pub dispatch_clears_timer: bool,
}

impl ThrottleModel {
    pub fn from_ir(ir: &SpentThrottleIr) -> Self {
        Self {
            window_ms: ir.window_ms,
            elapsed_cmp: ir.elapsed_cmp,
            guard_shape: ir.guard_shape,
            clear_ordering: ir.clear_ordering,
            dispatch_clears_timer: ir.dispatch_clears_timer,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpentThrottleWitness {
    pub calls: usize,
    pub call_times_ms: Vec<i64>,
    pub gaps_ms: Vec<i64>,
    pub delivery_delay_ms: i64,
    pub stranded_updates: usize,
    pub handle_present_after_drain: bool,
    pub live_timers_after_drain: usize,
    pub trace: Vec<String>,
}

impl SpentThrottleWitness {
    fn sort_key(&self) -> (usize, i64, &[i64]) {
        (self.calls, self.delivery_delay_ms, self.call_times_ms.as_slice())
    }

    pub fn summary_line(&self) -> String {
        let times: Vec<String> = self.call_times_ms.iter().map(|t| format!("T+{t}ms")).collect();
        let handle_state = if self.handle_present_after_drain { "spent handle still non-null" } else { "handle cleared after reentry" };
        format!(
            "{} updates at [{}] with exact {}ms timer delivery -> {} buffered update(s) stranded with 0 live timers ({handle_state})",
            self.calls,
            times.join(", "),
            self.delivery_delay_ms,
            self.stranded_updates,
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpentThrottleProof {
    pub window_ms: i64,
    pub total_schedules: usize,
    pub stranded_schedules: usize,
    pub per_delay_ms: [i64; NUM_DELAYS],
    pub per_delay_total: [usize; NUM_DELAYS],
    pub per_delay_failures: [usize; NUM_DELAYS],
    pub per_length_failures: [usize; MAX_CALLS],
    pub per_delay_per_length_failures: [[usize; MAX_CALLS]; NUM_DELAYS],
    pub shortest_witness: Option<SpentThrottleWitness>,
}

// ---------------------------------------------------------------------------
// Exact Bounded Timer-Schedule Prover
// ---------------------------------------------------------------------------

pub fn prove_wrapper(wrapper: &SpentThrottleIr) -> Result<SpentThrottleProof, String> {
    if let Some(reason) = wrapper.unknown_reasons.first() {
        return Err(reason.clone());
    }
    prove_model(ThrottleModel::from_ir(wrapper))
}

/// Evaluates all `468` finite schedules (`1..=4` calls over gaps `{0, 1, W-1, W, W+1}` ×
/// 3 delivery delays `{W, W+1, W+4}`) for `model`.
pub fn prove_model(model: ThrottleModel) -> Result<SpentThrottleProof, String> {
    let w = model.window_ms;
    if w <= 1 {
        return Err(format!("throttle window `{w}ms` must be > 1ms"));
    }

    let gaps = [0, 1, w - 1, w, w + 1];
    let per_delay_ms = [w + DELIVERY_SKEWS[0], w + DELIVERY_SKEWS[1], w + DELIVERY_SKEWS[2]];

    let mut proof = SpentThrottleProof {
        window_ms: w,
        total_schedules: 0,
        stranded_schedules: 0,
        per_delay_ms,
        per_delay_total: [0; NUM_DELAYS],
        per_delay_failures: [0; NUM_DELAYS],
        per_length_failures: [0; MAX_CALLS],
        per_delay_per_length_failures: [[0; MAX_CALLS]; NUM_DELAYS],
        shortest_witness: None,
    };

    let mut call_times = Vec::with_capacity(MAX_CALLS);
    let mut chosen_gaps = Vec::with_capacity(MAX_CALLS);

    for len in 1..=MAX_CALLS {
        let word_count = NUM_GAPS.pow((len - 1) as u32);
        for word_code in 0..word_count {
            chosen_gaps.clear();
            chosen_gaps.resize(len - 1, 0);
            let mut rem = word_code;
            for slot in chosen_gaps.iter_mut().rev() {
                *slot = gaps[rem % NUM_GAPS];
                rem /= NUM_GAPS;
            }

            call_times.clear();
            let mut acc = 0i64;
            call_times.push(acc);
            for &g in &chosen_gaps {
                acc += g;
                call_times.push(acc);
            }

            for (delay_idx, &skew) in DELIVERY_SKEWS.iter().enumerate() {
                proof.total_schedules += 1;
                proof.per_delay_total[delay_idx] += 1;

                let outcome = simulate_schedule(model, &call_times, skew)?;
                if outcome.stranded_updates > 0 {
                    proof.stranded_schedules += 1;
                    proof.per_delay_failures[delay_idx] += 1;
                    proof.per_length_failures[len - 1] += 1;
                    proof.per_delay_per_length_failures[delay_idx][len - 1] += 1;

                    let delivery_delay_ms = w + skew;
                    let candidate_key = (len, delivery_delay_ms, call_times.as_slice());
                    let is_better = proof.shortest_witness.as_ref().is_none_or(|cur| candidate_key < cur.sort_key());
                    if is_better {
                        proof.shortest_witness = Some(SpentThrottleWitness {
                            calls: len,
                            call_times_ms: call_times.clone(),
                            gaps_ms: chosen_gaps.clone(),
                            delivery_delay_ms,
                            stranded_updates: outcome.stranded_updates,
                            handle_present_after_drain: outcome.saved_handle_present,
                            live_timers_after_drain: 0,
                            trace: Vec::new(),
                        });
                    }
                }
            }
        }
    }

    if let Some(ref mut witness) = proof.shortest_witness {
        let skew = witness.delivery_delay_ms - w;
        witness.trace = replay_witness_trace(model, &witness.call_times_ms, skew);
    }

    Ok(proof)
}

#[derive(Debug, Clone, Copy)]
struct ScheduleOutcome {
    stranded_updates: usize,
    saved_handle_present: bool,
}

fn simulate_schedule(model: ThrottleModel, times: &[i64], skew: i64) -> Result<ScheduleOutcome, String> {
    let w = model.window_ms;
    let mut last_dispatch_time = -(w * 10);
    let mut saved_handle_present = false;
    let mut live_timer: Option<i64> = None;
    let mut pending_batch = 0usize;
    let mut next_call = 0usize;
    let mut events = 0usize;

    while next_call < times.len() || live_timer.is_some() {
        if events >= MAX_EVENTS {
            return Err(format!("timer schedule exceeded {MAX_EVENTS}-event verification cap"));
        }

        // Due callback wins ties at `t == deadline`.
        let is_timer = live_timer.is_some_and(|due| next_call == times.len() || due <= times[next_call]);
        let now = if is_timer {
            // Live one-shot timer token is consumed immediately at callback entry.
            let due = live_timer.take().unwrap();
            if model.clear_ordering == CallbackClearOrdering::ClearBeforeReentry {
                saved_handle_present = false;
            }
            due
        } else {
            let t = times[next_call];
            next_call += 1;
            pending_batch += 1;
            t
        };

        let elapsed = now - last_dispatch_time;
        let can_dispatch = match model.elapsed_cmp {
            ElapsedComparison::StrictGt => elapsed > w,
            ElapsedComparison::Gte => elapsed >= w,
        };

        if can_dispatch {
            last_dispatch_time = now;
            if model.dispatch_clears_timer {
                live_timer = None;
            }
            if model.clear_ordering != CallbackClearOrdering::NoClear {
                saved_handle_present = false;
            }
            pending_batch = 0;
        } else {
            match model.guard_shape {
                HandleGuardShape::NullishAssign => {
                    if !saved_handle_present {
                        saved_handle_present = true;
                        live_timer = Some(now + w + skew);
                    }
                }
                HandleGuardShape::UnconditionalRearm => {
                    saved_handle_present = true;
                    live_timer = Some(now + w + skew);
                }
            }
        }

        if is_timer && model.clear_ordering == CallbackClearOrdering::ClearAfterReentry {
            saved_handle_present = false;
        }

        events += 1;
    }

    Ok(ScheduleOutcome { stranded_updates: pending_batch, saved_handle_present })
}

fn replay_witness_trace(model: ThrottleModel, times: &[i64], skew: i64) -> Vec<String> {
    let w = model.window_ms;
    let mut last_dispatch_time = -(w * 10);
    let mut saved_handle_present = false;
    let mut live_timer: Option<i64> = None;
    let mut pending_batch = 0usize;
    let mut next_call = 0usize;
    let mut trace = vec![format!(
        "Start throttle (W={w}ms, delivery={}ms, check=`{}`, callback={})",
        w + skew,
        model.elapsed_cmp.label(),
        model.clear_ordering.label(),
    )];

    while next_call < times.len() || live_timer.is_some() {
        let is_timer = live_timer.is_some_and(|due| next_call == times.len() || due <= times[next_call]);
        let (kind, now) = if is_timer {
            let due = live_timer.take().unwrap();
            if model.clear_ordering == CallbackClearOrdering::ClearBeforeReentry {
                saved_handle_present = false;
            }
            ("Timer fires", due)
        } else {
            let t = times[next_call];
            next_call += 1;
            pending_batch += 1;
            ("Update arrives", t)
        };

        let elapsed = now - last_dispatch_time;
        let can_dispatch = match model.elapsed_cmp {
            ElapsedComparison::StrictGt => elapsed > w,
            ElapsedComparison::Gte => elapsed >= w,
        };

        let action = if can_dispatch {
            last_dispatch_time = now;
            if model.dispatch_clears_timer {
                live_timer = None;
            }
            if model.clear_ordering != CallbackClearOrdering::NoClear {
                saved_handle_present = false;
            }
            pending_batch = 0;
            "dispatches immediately (flushes dirty batch, clears handle)".to_string()
        } else {
            match model.guard_shape {
                HandleGuardShape::NullishAssign if !saved_handle_present => {
                    saved_handle_present = true;
                    let due = now + w + skew;
                    live_timer = Some(due);
                    format!("defers and arms one-shot timer for T+{due}ms")
                }
                HandleGuardShape::NullishAssign => {
                    format!(
                        "elapsed {elapsed}ms fails `{}` and spent handle is still non-null -> skips rearming replacement timer",
                        model.elapsed_cmp.label()
                    )
                }
                HandleGuardShape::UnconditionalRearm => {
                    saved_handle_present = true;
                    let due = now + w + skew;
                    live_timer = Some(due);
                    format!("unconditionally arms timer for T+{due}ms")
                }
            }
        };

        let post = if is_timer && model.clear_ordering == CallbackClearOrdering::ClearAfterReentry {
            saved_handle_present = false;
            "; post-reentry clears handle after skipped rearm"
        } else {
            ""
        };

        let live_desc = live_timer.map_or_else(|| "none".to_string(), |d| format!("T+{d}ms"));
        trace.push(format!(
            "{kind} at T+{now}ms -> {action}{post} [dirty={pending_batch}, handle={}, live_timer={live_desc}]",
            if saved_handle_present { "set" } else { "empty" },
        ));
    }

    if pending_batch > 0 {
        trace.push(format!("Drained with {pending_batch} buffered update(s) stranded and 0 live timers while work remains open"));
    }

    trace
}

// ---------------------------------------------------------------------------
// StudyCase Builder & `--diff` Contrast
// ---------------------------------------------------------------------------

fn to_study_site(site: &SpentThrottleSite) -> StudySite {
    StudySite { path: site.path.clone(), line: site.line, column: site.column, label: site.label.clone(), excerpt: site.excerpt.clone() }
}

fn build_case(wrapper: &SpentThrottleIr, base_wrapper: Option<&SpentThrottleIr>, id: String) -> StudyCase {
    let w = wrapper.window_ms;
    let scope = format!(
        "1..={MAX_CALLS} update calls over gaps {{0, 1, {}, {}, {}}} ms × 3 delivery delays {{{}, {}, {}}} ms = {TOTAL_SCHEDULES} schedules ({SCHEDULES_PER_DELAY} per delay, <= {MAX_EVENTS} events, 1 live timer)",
        w - 1,
        w,
        w + 1,
        w,
        w + 1,
        w + 4,
    );
    let assumptions = vec![
        format!(
            "monotone millisecond clock ({}) and standard one-shot timer semantics ({})",
            wrapper.clock_source.label(),
            wrapper.timer_source.label(),
        ),
        "exact deadline delivery at T + ms is a legal timer schedule; due callbacks win ties against same-millisecond updates".to_string(),
        "violation concerns the wrapper's promised trailing delivery while work remains open without further updates (an explicit end-of-run flush or later update may still flush later)".to_string(),
    ];
    let sites: Vec<StudySite> = wrapper.sites.iter().map(to_study_site).collect();

    let base_proof = base_wrapper.and_then(|bw| prove_wrapper(bw).ok());

    match prove_wrapper(wrapper) {
        Err(reason) => {
            let interactive = serde_json::json!({
                "status": "unknown",
                "window_ms": wrapper.window_ms,
                "elapsed_comparison": wrapper.elapsed_cmp.label(),
                "guard_shape": wrapper.guard_shape.label(),
                "clear_ordering": wrapper.clear_ordering.label(),
                "unknown_reason": reason,
            });
            StudyCase {
                study: "spent-throttle".to_string(),
                id,
                title: format!("{} ({})", wrapper.name, wrapper.path),
                headline: format!("`{}` could not be proved within scope: {reason}", wrapper.name),
                status: StudyStatus::Unknown,
                scope,
                assumptions,
                source_digests: wrapper.source_digests.clone(),
                sites,
                summary_metrics: vec![
                    ("clear_ordering".to_string(), wrapper.clear_ordering.label().to_string()),
                    ("status".to_string(), "unknown".to_string()),
                ],
                input: String::new(),
                observations: vec![format!("Soundness blocker: {reason}")],
                alternatives: Vec::new(),
                interactive: Some(interactive),
                coverage: format!("0 / {TOTAL_SCHEDULES} schedules evaluated (soundness blocker)"),
                unknown_reason: Some(reason),
            }
        }
        Ok(proof) => {
            let mut summary_metrics = vec![
                ("window_ms".to_string(), format!("{}ms", proof.window_ms)),
                ("schedules".to_string(), proof.total_schedules.to_string()),
                ("stranded_schedules".to_string(), proof.stranded_schedules.to_string()),
                (
                    format!("exact_{}ms_failures", proof.per_delay_ms[0]),
                    format!("{} / {}", proof.per_delay_failures[0], proof.per_delay_total[0]),
                ),
                (
                    format!("late_{}ms_failures", proof.per_delay_ms[1]),
                    format!("{} / {}", proof.per_delay_failures[1], proof.per_delay_total[1]),
                ),
                (
                    format!("late_{}ms_failures", proof.per_delay_ms[2]),
                    format!("{} / {}", proof.per_delay_failures[2], proof.per_delay_total[2]),
                ),
                ("clear_ordering".to_string(), wrapper.clear_ordering.label().to_string()),
            ];

            let mut observations = Vec::new();
            let diff_contrast = base_proof.as_ref().map(|bp| {
                let text = format!(
                    "diff contrast vs base: {} / {} -> {} / {} stranded schedules (exact {}ms {} -> {}, {}ms {} -> {}, {}ms {} -> {})",
                    bp.stranded_schedules,
                    bp.total_schedules,
                    proof.stranded_schedules,
                    proof.total_schedules,
                    proof.per_delay_ms[0],
                    bp.per_delay_failures[0],
                    proof.per_delay_failures[0],
                    proof.per_delay_ms[1],
                    bp.per_delay_failures[1],
                    proof.per_delay_failures[1],
                    proof.per_delay_ms[2],
                    bp.per_delay_failures[2],
                    proof.per_delay_failures[2],
                );
                summary_metrics
                    .push(("base_stranded_schedules".to_string(), format!("{} / {}", bp.stranded_schedules, bp.total_schedules)));
                serde_json::json!({
                    "base_stranded": bp.stranded_schedules,
                    "head_stranded": proof.stranded_schedules,
                    "base_per_delay_failures": bp.per_delay_failures,
                    "head_per_delay_failures": proof.per_delay_failures,
                    "summary": text,
                })
            });

            if let Some(w_wit) = &proof.shortest_witness {
                let input = w_wit.summary_line();
                let headline = format!(
                    "`{}` leaves buffered updates stranded with zero live timers while work remains open ({} / {} schedules; {}/{} at exact {}ms delivery, {}/{} at {}ms, {}/{} at {}ms)",
                    wrapper.name,
                    proof.stranded_schedules,
                    proof.total_schedules,
                    proof.per_delay_failures[0],
                    proof.per_delay_total[0],
                    proof.per_delay_ms[0],
                    proof.per_delay_failures[1],
                    proof.per_delay_total[1],
                    proof.per_delay_ms[1],
                    proof.per_delay_failures[2],
                    proof.per_delay_total[2],
                    proof.per_delay_ms[2],
                );
                if let Some(dc) = &diff_contrast
                    && let Some(s) = dc["summary"].as_str()
                {
                    observations.push(s.to_string());
                }
                observations.push(format!(
                    "Contract: {} (check `{}`, guard `{}`, callback `{}`)",
                    wrapper.trailing_obligation,
                    wrapper.elapsed_cmp.label(),
                    wrapper.guard_shape.label(),
                    wrapper.clear_ordering.label(),
                ));
                observations.push(format!(
                    "Failures by call count (1..={MAX_CALLS}) at exact {}ms delivery: {:?}",
                    proof.per_delay_ms[0], proof.per_delay_per_length_failures[0],
                ));
                observations.push(w_wit.trace.join(" -> "));

                let alternatives = vec![
                    StudyAlternative {
                        id: "current".to_string(),
                        label: format!("Current ({})", wrapper.clear_ordering.label()),
                        summary: format!(
                            "{} / {} schedules drop promised trailing delivery while work remains open ({} at {}ms)",
                            proof.stranded_schedules, proof.total_schedules, proof.per_delay_failures[0], proof.per_delay_ms[0],
                        ),
                        outcome: vec![input.clone()],
                        code: None,
                        highlight: None,
                        breaks: true,
                    },
                    StudyAlternative {
                        id: "clear-before-reentry".to_string(),
                        label: "Clear stored handle before re-entering wrapper in timer callback".to_string(),
                        summary: format!(
                            "0 / {} stranded schedules: clearing the spent handle before reentry lets nullish assignment arm a replacement timer if `now - last > ms` is still false",
                            proof.total_schedules,
                        ),
                        outcome: vec![format!(
                            "At T+{}ms, callback clears handle before re-entering -> arms replacement timer for T+{}ms -> delivers buffered update",
                            proof.window_ms,
                            proof.window_ms * 2,
                        )],
                        code: None,
                        highlight: None,
                        breaks: false,
                    },
                ];

                let mut interactive = serde_json::json!({
                    "status": "witness",
                    "window_ms": proof.window_ms,
                    "elapsed_comparison": wrapper.elapsed_cmp.label(),
                    "guard_shape": wrapper.guard_shape.label(),
                    "clear_ordering": wrapper.clear_ordering.label(),
                    "trailing_obligation": wrapper.trailing_obligation,
                    "total_schedules": proof.total_schedules,
                    "stranded_schedules": proof.stranded_schedules,
                    "per_delay_ms": proof.per_delay_ms,
                    "per_delay_total": proof.per_delay_total,
                    "per_delay_failures": proof.per_delay_failures,
                    "per_length_failures": proof.per_length_failures,
                    "per_delay_per_length_failures": proof.per_delay_per_length_failures,
                    "witness": {
                        "calls": w_wit.calls,
                        "call_times_ms": w_wit.call_times_ms,
                        "gaps_ms": w_wit.gaps_ms,
                        "delivery_delay_ms": w_wit.delivery_delay_ms,
                        "stranded_updates": w_wit.stranded_updates,
                        "handle_present_after_drain": w_wit.handle_present_after_drain,
                        "live_timers_after_drain": w_wit.live_timers_after_drain,
                        "trace": w_wit.trace,
                    },
                });
                if let Some(dc) = diff_contrast {
                    interactive["diff_contrast"] = dc;
                }

                StudyCase {
                    study: "spent-throttle".to_string(),
                    id,
                    title: format!("{} ({})", wrapper.name, wrapper.path),
                    headline,
                    status: StudyStatus::Witness,
                    scope,
                    assumptions,
                    source_digests: wrapper.source_digests.clone(),
                    sites,
                    summary_metrics,
                    input,
                    observations,
                    alternatives,
                    interactive: Some(interactive),
                    coverage: format!(
                        "{} / {} schedules strand buffered updates ({}/{} at {}ms, {}/{} at {}ms, {}/{} at {}ms)",
                        proof.stranded_schedules,
                        proof.total_schedules,
                        proof.per_delay_failures[0],
                        proof.per_delay_total[0],
                        proof.per_delay_ms[0],
                        proof.per_delay_failures[1],
                        proof.per_delay_total[1],
                        proof.per_delay_ms[1],
                        proof.per_delay_failures[2],
                        proof.per_delay_total[2],
                        proof.per_delay_ms[2],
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
                    "Trailing delivery holds across all {} schedules (check `{}`, callback `{}`)",
                    proof.total_schedules,
                    wrapper.elapsed_cmp.label(),
                    wrapper.clear_ordering.label(),
                ));

                let mut interactive = serde_json::json!({
                    "status": "exhaustive_within_scope",
                    "window_ms": proof.window_ms,
                    "elapsed_comparison": wrapper.elapsed_cmp.label(),
                    "guard_shape": wrapper.guard_shape.label(),
                    "clear_ordering": wrapper.clear_ordering.label(),
                    "trailing_obligation": wrapper.trailing_obligation,
                    "total_schedules": proof.total_schedules,
                    "stranded_schedules": 0usize,
                    "per_delay_ms": proof.per_delay_ms,
                    "per_delay_total": proof.per_delay_total,
                    "per_delay_failures": [0usize, 0, 0],
                    "per_length_failures": [0usize, 0, 0, 0],
                    "per_delay_per_length_failures": [[0usize, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
                });
                if let Some(dc) = diff_contrast {
                    interactive["diff_contrast"] = dc;
                }

                StudyCase {
                    study: "spent-throttle".to_string(),
                    id,
                    title: format!("{} ({})", wrapper.name, wrapper.path),
                    headline: format!(
                        "`{}` preserves promised trailing delivery across all {} timer schedules (0 stranded updates)",
                        wrapper.name, proof.total_schedules,
                    ),
                    status: StudyStatus::ExhaustiveWithinScope,
                    scope,
                    assumptions,
                    source_digests: wrapper.source_digests.clone(),
                    sites,
                    summary_metrics,
                    input: String::new(),
                    observations,
                    alternatives: Vec::new(),
                    interactive: Some(interactive),
                    coverage: format!("0 / {} schedules strand buffered updates", proof.total_schedules),
                    unknown_reason: None,
                }
            }
        }
    }
}

/// Runs the exact finite timer-schedule prover over `program` (with optional `before`
/// program for `--diff` comparison).
pub fn run(program: &Program, before: Option<&Program>) -> Vec<StudyCase> {
    let head_ir = study_spent_throttle::extract_program(program);
    let base_map: BTreeMap<(String, String), SpentThrottleIr> = before
        .map(study_spent_throttle::extract_program)
        .map(|ir| ir.wrappers.into_iter().map(|w| ((w.path.clone(), w.name.clone()), w)).collect())
        .unwrap_or_default();

    let mut id_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut cases = Vec::new();
    for wrapper in head_ir.wrappers.iter().take(MAX_CASES) {
        let base_id = format!("spent-throttle:{}:{}", wrapper.path, wrapper.name);
        let count = id_counts.entry(base_id.clone()).or_insert(0);
        *count += 1;
        let id = if *count == 1 {
            base_id
        } else {
            let line = wrapper.sites.first().map_or(1, |s| s.line);
            format!("{base_id}:L{line}")
        };
        let base_wrapper = base_map.get(&(wrapper.path.clone(), wrapper.name.clone()));
        cases.push(build_case(wrapper, base_wrapper, id));
    }
    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_counts_match_vitest_parent_fix_inclusive_and_post_reentry_clear() {
        // 1. Vitest parent: ClearOnlyOnDispatchBranch + StrictGt (`now - last > ms`).
        let parent = prove_model(ThrottleModel {
            window_ms: 100,
            elapsed_cmp: ElapsedComparison::StrictGt,
            guard_shape: HandleGuardShape::NullishAssign,
            clear_ordering: CallbackClearOrdering::ClearOnlyOnDispatchBranch,
            dispatch_clears_timer: true,
        })
        .unwrap();
        assert_eq!(parent.total_schedules, 468);
        assert_eq!(parent.per_delay_ms, [100, 101, 104]);
        assert_eq!(parent.per_delay_total, [156, 156, 156]);
        assert_eq!(parent.stranded_schedules, 52);
        assert_eq!(parent.per_delay_failures, [52, 0, 0]);
        assert_eq!(parent.per_length_failures, [0, 1, 8, 43]);
        assert_eq!(parent.per_delay_per_length_failures, [[0, 1, 8, 43], [0, 0, 0, 0], [0, 0, 0, 0]]);
        let pw = parent.shortest_witness.as_ref().unwrap();
        assert_eq!(pw.calls, 2);
        assert_eq!(pw.call_times_ms, vec![0, 0]);
        assert_eq!(pw.delivery_delay_ms, 100);
        assert_eq!(pw.stranded_updates, 1);
        assert!(pw.handle_present_after_drain);
        assert_eq!(pw.live_timers_after_drain, 0);

        // 2. Vitest fix: ClearBeforeReentry + StrictGt -> 0 / 468.
        let fixed = prove_model(ThrottleModel {
            window_ms: 100,
            elapsed_cmp: ElapsedComparison::StrictGt,
            guard_shape: HandleGuardShape::NullishAssign,
            clear_ordering: CallbackClearOrdering::ClearBeforeReentry,
            dispatch_clears_timer: true,
        })
        .unwrap();
        assert_eq!(fixed.total_schedules, 468);
        assert_eq!(fixed.stranded_schedules, 0);
        assert_eq!(fixed.per_delay_failures, [0, 0, 0]);
        assert!(fixed.shortest_witness.is_none());

        // 3. Inclusive control (`now - last >= ms`) on parent -> 0 / 468.
        let inclusive = prove_model(ThrottleModel {
            window_ms: 100,
            elapsed_cmp: ElapsedComparison::Gte,
            guard_shape: HandleGuardShape::NullishAssign,
            clear_ordering: CallbackClearOrdering::ClearOnlyOnDispatchBranch,
            dispatch_clears_timer: true,
        })
        .unwrap();
        assert_eq!(inclusive.total_schedules, 468);
        assert_eq!(inclusive.stranded_schedules, 0);
        assert!(inclusive.shortest_witness.is_none());

        // 4. Post-reentry clear mutation (`ClearAfterReentry`) + StrictGt -> 44 / 468.
        let late_clear = prove_model(ThrottleModel {
            window_ms: 100,
            elapsed_cmp: ElapsedComparison::StrictGt,
            guard_shape: HandleGuardShape::NullishAssign,
            clear_ordering: CallbackClearOrdering::ClearAfterReentry,
            dispatch_clears_timer: true,
        })
        .unwrap();
        assert_eq!(late_clear.total_schedules, 468);
        assert_eq!(late_clear.stranded_schedules, 44);
        assert_eq!(late_clear.per_delay_failures, [44, 0, 0]);
        let lw = late_clear.shortest_witness.as_ref().unwrap();
        assert_eq!(lw.calls, 2);
        assert_eq!(lw.call_times_ms, vec![0, 0]);
        assert_eq!(lw.delivery_delay_ms, 100);
        assert!(!lw.handle_present_after_drain);
        assert_eq!(lw.live_timers_after_drain, 0);

        // 5. Unconditional rearm -> 0 / 468.
        let unconditional = prove_model(ThrottleModel {
            window_ms: 100,
            elapsed_cmp: ElapsedComparison::StrictGt,
            guard_shape: HandleGuardShape::UnconditionalRearm,
            clear_ordering: CallbackClearOrdering::ClearOnlyOnDispatchBranch,
            dispatch_clears_timer: true,
        })
        .unwrap();
        assert_eq!(unconditional.stranded_schedules, 0);
    }
}
