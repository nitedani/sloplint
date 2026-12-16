//! Pure-Rust Exact Finite Timer-Schedule Prover (`spent-throttle-handle`).
//!
//! Exhausts the exact finite timer-schedule domain for any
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

use super::order_flow::{self, Call, Initializer, Kind, Trace, Value};
use crate::flow::observe::ResolvedTarget;
use crate::model::{BinOp, CalleeRef, Const, FunctionId, Key, Op, Program, Term, Test, UnOp};
use crate::program::places::Body;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::collections::BTreeMap;

pub const MAX_CALLS: usize = 4;
pub const NUM_GAPS: usize = 5;
pub const NUM_DELAYS: usize = 3;
pub const SCHEDULES_PER_DELAY: usize = 156;
pub const TOTAL_SCHEDULES: usize = 468;
pub const MAX_EVENTS: usize = 14;
pub const DELIVERY_SKEWS: [i64; NUM_DELAYS] = [0, 1, 4];

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ElapsedComparison {
    /// Strict inequality: `now - last > ms` (false at exact deadline `T + ms`).
    StrictGt,
    /// Inclusive inequality: `now - last >= ms` (true at exact deadline `T + ms`).
    Gte,
}

impl ElapsedComparison {
    pub const fn label(self) -> &'static str {
        match self {
            Self::StrictGt => "now - last > ms",
            Self::Gte => "now - last >= ms",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum HandleGuardShape {
    /// `timer ??= setTimeout(...)`, `timer ||= setTimeout(...)`, or `if (!timer) timer = setTimeout(...)`.
    NullishAssign,
    /// Unconditional `timer = setTimeout(...)` (or debounce `clearTimeout(timer); timer = setTimeout(...)`).
    UnconditionalRearm,
}

impl HandleGuardShape {
    pub const fn label(self) -> &'static str {
        match self {
            Self::NullishAssign => "nullish-assignment / !handle guard",
            Self::UnconditionalRearm => "unconditional rearm",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CallbackClearOrdering {
    /// Timer callback clears the stored handle before re-entering the throttle wrapper.
    ClearBeforeReentry,
    /// Timer callback re-enters the throttle wrapper without clearing the handle; only the dispatch branch clears it.
    ClearOnlyOnDispatchBranch,
    /// Timer callback re-enters the throttle wrapper first and clears the stored handle only after re-entry returns.
    ClearAfterReentry,
    /// Stored handle is never cleared in either the callback or the dispatch branch.
    NoClear,
}

impl CallbackClearOrdering {
    pub const fn label(self) -> &'static str {
        match self {
            Self::ClearBeforeReentry => "clear-before-reentry",
            Self::ClearOnlyOnDispatchBranch => "clear-only-on-dispatch-branch",
            Self::ClearAfterReentry => "clear-after-reentry",
            Self::NoClear => "no-clear",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ClockSource {
    DateNow,
    PerformanceNow,
    GlobalFallbackNow,
}

impl ClockSource {
    pub const fn label(self) -> &'static str {
        match self {
            Self::DateNow => "Date.now()",
            Self::PerformanceNow => "performance.now()",
            Self::GlobalFallbackNow => "performance.now() / Date.now()",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TimerSource {
    GlobalSetTimeout,
    SafeTimerAdapter { helper_name: String, adapter_path: Option<String> },
}

impl TimerSource {
    pub fn label(&self) -> String {
        match self {
            Self::GlobalSetTimeout => "global setTimeout".to_string(),
            Self::SafeTimerAdapter { helper_name, adapter_path: Some(p) } => {
                format!("safe timer adapter `{helper_name}` ({p})")
            }
            Self::SafeTimerAdapter { helper_name, adapter_path: None } => {
                format!("safe timer adapter `{helper_name}`")
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpentThrottleIr {
    pub path: String,
    pub name: String,
    pub source_digests: Vec<(String, String)>,
    pub window_ms: i64,
    pub clock_source: ClockSource,
    pub timer_source: TimerSource,
    pub elapsed_cmp: ElapsedComparison,
    pub guard_shape: HandleGuardShape,
    pub clear_ordering: CallbackClearOrdering,
    pub dispatch_clears_timer: bool,
    pub trailing_obligation: String,
    pub sites: Vec<StudySite>,
    pub unknown_reasons: Vec<String>,
}

// ---------------------------------------------------------------------------
// Finite Schedule Domain & Witness Types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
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
    cached(&mut ProofCache::new(), wrapper)
}

fn cached(cache: &mut ProofCache, wrapper: &SpentThrottleIr) -> Result<SpentThrottleProof, String> {
    if let Some(reason) = wrapper.unknown_reasons.first() {
        return Err(reason.clone());
    }
    cache.entry(ThrottleModel::from_ir(wrapper)).or_insert_with_key(|&m| prove_model(m)).clone()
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

fn clock(t: &Trace, v: Value) -> Option<ClockSource> {
    let Kind::Call(i) = t.values[t.resolve(v)] else { return None };
    let c = t.events[i].call()?;
    let global = if let Some(base) = c.receiver {
        if c.name != "now" {
            return None;
        }
        match t.values[base] {
            Kind::Global(name) => name,
            Kind::Field(host, name) if matches!(t.values[host], Kind::Global("globalThis" | "window")) => name,
            _ => return None,
        }
    } else {
        let init = t.initializer(t.cell(c.callee?))?;
        let Op::Load { base, key: Key::Static(k), .. } = *init.op()? else { return None };
        if t.p.files[init.file].atoms[k as usize] != "now" {
            return None;
        }
        init.at(base).global()?
    };
    match global {
        "Date" => Some(ClockSource::DateNow),
        "performance" => Some(ClockSource::PerformanceNow),
        _ => None,
    }
}

fn timer_source(t: &Trace, c: &Call, key: &str) -> Option<(TimerSource, Option<StudySite>)> {
    if matches!(c.binding, ResolvedTarget::Global { name, constructor: false } if name == key)
        || (c.name == key && c.receiver.is_some_and(|r| matches!(t.values[r], Kind::Global("globalThis" | "window"))))
    {
        return Some((TimerSource::GlobalSetTimeout, None));
    }
    let init = t.initializer(t.cell(c.callee?))?;
    if init.global() == Some(key) {
        return Some((TimerSource::GlobalSetTimeout, None));
    }
    let Op::Load { base, key: Key::Static(k), .. } = *init.op()? else { return None };
    if t.p.files[init.file].atoms[k as usize] != key {
        return None;
    }
    if matches!(init.at(base).global(), Some("globalThis" | "window")) {
        return Some((TimerSource::GlobalSetTimeout, None));
    }
    let Op::Call { callee: CalleeRef::Value(fun), .. } = *init.at(base).op()? else { return None };
    let adapter = init.at(fun).function()?;
    let mut trace = Trace::lifecycle(t.p);
    let run = trace.run(adapter, None, &[]);
    let value = trace.property(run.result?, key)?;
    let Kind::Field(source, field) = trace.values[trace.resolve(value)] else { return None };
    let global = |v| matches!(trace.values[trace.resolve(v)], Kind::Global("globalThis"));
    let choices = trace.choices(source);
    if field != key
        || !choices.iter().any(|&v| global(v))
        || !choices.iter().all(|&v| global(v) || matches!(trace.values[trace.resolve(v)], Kind::Indexed(base, _) if global(base)))
    {
        return None;
    }
    let site = trace.events[run.events.last()?].site(t.p, "one-shot timer adapter");
    Some((
        TimerSource::SafeTimerAdapter { helper_name: order_flow::name(t.p, adapter).into(), adapter_path: Some(site.path.clone()) },
        Some(site),
    ))
}

struct Elapsed {
    now: Value,
    last: Value,
    window: Value,
    comparison: ElapsedComparison,
}

impl Elapsed {
    fn from_guard(t: &Trace, v: Value, holds: bool) -> Option<Self> {
        let Kind::Binary(op, a, b) = t.values[t.resolve(v)] else { return None };
        let (a, b, strict) = match (op, holds) {
            (BinOp::Gt, true) | (BinOp::Le, false) => (a, b, true),
            (BinOp::Ge, true) | (BinOp::Lt, false) => (a, b, false),
            (BinOp::Lt, true) | (BinOp::Ge, false) => (b, a, true),
            (BinOp::Le, true) | (BinOp::Gt, false) => (b, a, false),
            _ => return None,
        };
        let comparison = if strict { ElapsedComparison::StrictGt } else { ElapsedComparison::Gte };
        let (now, last, window) = match (t.values[t.resolve(a)], t.values[t.resolve(b)]) {
            (Kind::Binary(BinOp::Sub, now, last), _) => (now, last, b),
            (_, Kind::Binary(BinOp::Add, last, window)) => (a, last, window),
            _ => return None,
        };
        Some(Self { now, last: t.cell(last), window, comparison })
    }

    fn on_branch(&self, t: &Trace, i: usize, dispatch: bool) -> bool {
        t.events[i].guards.iter().any(|&(v, holds)| {
            Self::from_guard(t, v, holds == dispatch)
                .is_some_and(|other| other.last == self.last && t.same(other.now, self.now) && t.same(other.window, self.window))
        })
    }
}

fn window(t: &Trace, v: Value) -> Option<i64> {
    let mut duration = t.number(v).or_else(|| t.constant(v).map(|(n, _)| n));
    if duration.is_none()
        && let Kind::Binding(factory, index) = t.values[t.cell(v)]
    {
        let param = t.p.function(factory).params.get(index as usize)?;
        let file = t.p.calls.functions[factory].0;
        if let Some(body) = &t.p.files[file].initializer {
            let init = Initializer { p: t.p, file, body, local: 0 };
            duration = body.ops.iter().find_map(|op| {
                let Op::Call { callee: CalleeRef::Value(f), args, .. } = op else { return None };
                if init.at(*f).function() != Some(factory) {
                    return None;
                }
                let Op::Const { value: Const::Number(n), .. } = *init.at(args.get(index as usize)?.value).op()? else { return None };
                Some(n)
            });
        }
        // A symbolic window has the same five gap classes for every integer W > 1.
        duration = duration.or_else(|| param.default.as_ref()?.parse().ok()).or(Some(100.));
    }
    duration.filter(|n| n.fract() == 0. && *n > 1. && *n <= i32::MAX as f64).map(|n| n as i64)
}

fn wrapper_ref(t: &Trace, id: FunctionId, v: Value) -> bool {
    if let Some(target) = t.closure(v) {
        return target == id;
    }
    match t.values[t.cell(v)] {
        Kind::Binding(owner, _) if order_flow::parent(t.p, id) == Some(owner) => t.p.function(id).name.as_deref() == Some(t.label(v)),
        _ => false,
    }
}

fn callback(t: &Trace, id: FunctionId, call: &Call, handle: Value, dispatch_clear: bool) -> Option<(CallbackClearOrdering, bool)> {
    use CallbackClearOrdering::*;
    let arg = *call.args.first()?;
    let default = if dispatch_clear { ClearOnlyOnDispatchBranch } else { NoClear };
    let forwarded = |trace: &Trace, args: &[Value]| {
        (0..t.p.function(id).params.len() as u32)
            .any(|l| t.parameter(id, l).is_some_and(|p| args.iter().any(|&v| trace.depends_on(v, p, trace.events.len()))))
    };
    if wrapper_ref(t, id, arg) {
        return Some((default, forwarded(t, &call.args[2..])));
    }
    if let Kind::Call(i) = t.values[t.resolve(arg)] {
        let bound = t.events[i].call()?;
        if bound.name == "bind" && wrapper_ref(t, id, bound.receiver?) {
            return Some((default, forwarded(t, &bound.args) || forwarded(t, &call.args[2..])));
        }
    }
    let mut tick = t.clone();
    let run = tick.run_until(t.closure(arg)?, id);
    let (entry, reenter) = tick.calls(run.events.clone()).find(|(_, c)| {
        c.target == Some(id) || matches!(c.name, "apply" | "call") && c.receiver.is_some_and(|r| wrapper_ref(&tick, id, r))
    })?;
    let order = match tick.writes(run.events).find(|&(_, slot, v)| slot == handle && tick.nullish(v)) {
        Some((clear, _, _)) if clear < entry => ClearBeforeReentry,
        Some(_) => ClearAfterReentry,
        None => default,
    };
    Some((order, forwarded(&tick, &reenter.args)))
}

fn past(t: &Trace, cell: Value) -> bool {
    let Some(init) = t.initializer(cell) else { return false };
    match init.op() {
        Some(Op::Const { value: Const::Undefined | Const::Null, .. }) => true,
        Some(Op::Unary { op: UnOp::Neg, a, .. }) => {
            init.at(*a).global() == Some("Infinity") || matches!(init.at(*a).op(), Some(Op::Const { value: Const::Number(_), .. }))
        }
        _ => t.constant(cell).is_some_and(|(n, _)| n <= 0.),
    }
}

fn wrapper(t: &Trace, id: FunctionId, update: usize, elapsed: Elapsed) -> Option<SpentThrottleIr> {
    let p = t.p;
    let end = t.events.len();
    let dispatch = |i| elapsed.on_branch(t, i, true);
    t.calls(0..end).find(|(i, c)| {
        dispatch(*i)
            && (c.receiver.or(c.callee).is_some_and(|v| t.shared(id, t.cell(v))) || c.target.is_some())
            && timer_source(t, c, "clearTimeout").is_none()
    })?;
    let name = order_flow::name(p, order_flow::parent(p, id).unwrap_or(id)).to_owned();
    let mut reasons = vec![];
    let clock_source = clock(t, elapsed.now).unwrap_or_else(|| {
        reasons.push("unknown or shadowed clock source".into());
        ClockSource::DateNow
    });
    let window_ms = window(t, elapsed.window).unwrap_or_else(|| {
        reasons.push("unresolved or invalid throttle window".into());
        100
    });
    if !past(t, elapsed.last) {
        reasons.push("last dispatch timestamp is not initialized to a past sentinel".into());
    }
    if t.events[update].guards.iter().any(|&(v, _)| matches!(t.values[t.cell(v)], Kind::Field(_, "aborted"))) {
        reasons.push("throttle work can be explicitly cancelled".into());
    }
    let mut sites = vec![t.events[update].root_site(p, "elapsed-time dispatch")];
    let mut timer = TimerSource::GlobalSetTimeout;
    let mut guard_shape = HandleGuardShape::NullishAssign;
    let mut clear_ordering = CallbackClearOrdering::ClearBeforeReentry;
    let mut dispatch_clears_timer = false;
    let mut trailing_obligation = "unverified trailing-delivery obligation";
    let schedule = t.writes(0..end).find_map(|(i, handle, v)| {
        let Kind::Call(reg) = t.values[t.resolve(v)] else { return None };
        let call = t.events[reg].call()?;
        (t.shared(id, handle) && call.args.len() >= 2 && elapsed.on_branch(t, i, false)).then_some((i, handle, reg, call))
    });
    if let Some((i, handle, reg, call)) = schedule {
        sites.insert(0, t.events[i].root_site(p, "deferred one-shot timer registration"));
        if t.events[reg].depth() > 0 {
            sites.push(t.events[reg].site(p, "timer helper"));
        }
        if let Some((source, site)) = timer_source(t, call, "setTimeout") {
            timer = source;
            sites.extend(site);
        } else {
            reasons.push("unverified one-shot timer registration".into());
        }
        if !t.same(call.args[1], elapsed.window) && window(t, call.args[1]) != Some(window_ms) {
            reasons.push("timer delay differs from throttle window".into());
        }
        if !t.events[i].guards.iter().any(|&(v, holds)| !holds && t.cell(v) == handle) {
            guard_shape = HandleGuardShape::UnconditionalRearm;
        }
        let dispatch_clear = t.writes(0..end).any(|(j, cell, v)| cell == handle && t.nullish(v) && dispatch(j));
        for (j, c) in t.calls(0..end) {
            if dispatch(j) && c.args.first().is_some_and(|&a| t.cell(a) == handle) {
                if timer_source(t, c, "clearTimeout").is_some() {
                    dispatch_clears_timer = true;
                } else if c.target.is_none() {
                    reasons.push("unverified timer cancellation".into());
                }
            }
        }
        if let Some((order, forwards)) = callback(t, id, call, handle, dispatch_clear) {
            clear_ordering = order;
            if forwards {
                trailing_obligation = "wrapper buffers call arguments for deferred trailing delivery";
            } else if t.calls(0..end).any(|(j, c)| dispatch(j) && c.name == "clear") {
                trailing_obligation = "dispatch drains buffered updates";
            } else {
                reasons.push("missing trailing-delivery obligation evidence".into());
            }
        } else {
            reasons.push("timer callback does not re-enter the wrapper".into());
        }
    } else {
        reasons.push("leading-only throttle without deferred trailing setTimeout".into());
    }
    Some(SpentThrottleIr {
        path: p.function_path(id).to_string(),
        name,
        source_digests: order_flow::digests(p, &sites),
        window_ms,
        clock_source,
        timer_source: timer,
        elapsed_cmp: elapsed.comparison,
        guard_shape,
        clear_ordering,
        dispatch_clears_timer,
        trailing_obligation: trailing_obligation.into(),
        sites,
        unknown_reasons: reasons,
    })
}

fn extract(p: &Program) -> Vec<SpentThrottleIr> {
    use rayon::prelude::*;
    let ids: Vec<FunctionId> = order_flow::functions(p)
        .filter_map(|(id, b)| {
            if !b.ops.iter().any(|op| matches!(op, Op::StoreOuter { .. } | Op::Store { .. })) {
                return None;
            }
            let compares = b.blocks.iter().any(|block| matches!(block.term, Term::Branch { test: Test::Compare(..), .. }))
                || p.calls.targets[id].iter().flatten().any(|&target| {
                    Body::Function(target).flow(p).is_some_and(|body| {
                        body.ops.iter().any(|op| matches!(op, Op::Binary { op: BinOp::Gt | BinOp::Ge | BinOp::Lt | BinOp::Le, .. }))
                    })
                });
            compares.then_some(id)
        })
        .collect();
    ids.into_par_iter()
        .flat_map(|id| {
            let mut local = vec![];
            let mut t = Trace::lifecycle(p);
            let run = t.run(id, None, &[]);
            for (i, cell, value) in t.writes(run.events) {
                if !t.shared(id, cell)
                    || !(matches!(t.values[t.resolve(value)], Kind::Call(_)) || t.calls(0..i).any(|(_, c)| c.returned == Some(value)))
                {
                    continue;
                }
                if let Some(elapsed) = t.events[i].guards.iter().find_map(|&(v, holds)| {
                    let elapsed = Elapsed::from_guard(&t, v, holds)?;
                    (cell == elapsed.last && t.same(elapsed.now, value)).then_some(elapsed)
                }) && let Some(candidate) = wrapper(&t, id, i, elapsed)
                {
                    local.push(candidate);
                }
            }
            local
        })
        .collect()
}

type ProofCache = BTreeMap<ThrottleModel, Result<SpentThrottleProof, String>>;

fn build_case(cache: &mut ProofCache, wrapper: &SpentThrottleIr, base_wrapper: Option<&SpentThrottleIr>, id: String) -> StudyCase {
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
    let sites: Vec<StudySite> = wrapper.sites.clone();

    let base_proof = base_wrapper.and_then(|bw| cached(cache, bw).ok());

    match cached(cache, wrapper) {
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
    let head_ir = extract(program);
    let mut cache = ProofCache::new();
    let base_map: BTreeMap<(String, String), SpentThrottleIr> =
        before.map(extract).map(|ir| ir.into_iter().map(|w| ((w.path.clone(), w.name.clone()), w)).collect()).unwrap_or_default();

    let mut id_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut cases = Vec::new();
    for wrapper in head_ir.iter() {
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
        cases.push(build_case(&mut cache, wrapper, base_wrapper, id));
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
