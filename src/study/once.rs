//! Pure Rust Explicit-Stack Reentrant One-Shot Callback Prover (`--study once`).
//!
//! For each one-shot watcher/listener wrapper joined to its reactive effect/scheduler loop,
//! explores the exact finite bounded history space using an explicit call stack:
//! - Initial reactive value `0`; first external write in `{1, 2}` (`2` choices)
//! - Outer callback executes `0..=4` synchronous writes over `{0, 1, 2}` (`1 + 3 + 9 + 27 + 81 = 121` scripts)
//! - Outer callback completes normally or throws (`x 2` -> `484` histories total), followed by a
//!   post-unwind external write guaranteed to differ from the latest store value
//! - Explicit stack tracks `claimed`, `active`, `oldValue`, `storeValue`, pending `finally` frames,
//!   and invocation count (`<= 2` nested entries, `<= 4` internal writes, `<= 2,048` distinct states).

use super::order_flow::{self, Kind, Run, Trace, Value};
use crate::model::{BinOp, FunctionId, Op, Program};
use crate::study::{StudyCase, StudySite, StudyStatus};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_NESTED_ENTRIES: usize = 2;
pub const MAX_INNER_WRITES: usize = 4;
pub const VALUE_DOMAIN: u8 = 3;
/// Exact history count: 2 first writes * (1 + 3 + 9 + 27 + 81) scripts * 2 completion modes = 484.
pub const TOTAL_HISTORIES: usize = 484;
pub const MAX_STATES: usize = 2_048;
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CleanupTiming {
    /// Disposal/stop runs unconditionally before invoking the saved user callback.
    PreCalloutStop,
    /// Disposal/stop runs inside `finally` after `try { saved_cb(...) }`.
    PostCalloutFinally,
    /// Disposal/stop runs after `saved_cb(...)` without `try`/`finally` protection.
    PostCalloutUnprotected,
}

impl CleanupTiming {
    pub fn label(self) -> &'static str {
        match self {
            Self::PreCalloutStop => "pre-callout stop before invoking callback",
            Self::PostCalloutFinally => "post-callout finally cleanup",
            Self::PostCalloutUnprotected => "post-callout unprotected cleanup (no finally)",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClaimCheckLocation {
    JobEntrance,
    WrapperEntrance,
    Both,
}

impl ClaimCheckLocation {
    pub fn label(self) -> &'static str {
        match self {
            Self::JobEntrance => "job entrance",
            Self::WrapperEntrance => "wrapper entrance",
            Self::Both => "job and wrapper entrance",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PreCalloutClaim {
    /// No pre-callout claim flag protects the wrapper.
    None,
    /// Claim flag is initialized, assigned the blocking boolean before callout, and checked on reentry.
    SetsBlockingAndChecked { flag_name: String, checked_at: ClaimCheckLocation },
    /// Claim flag is checked on reentry, but pre-callout assignment sets the non-blocking constant.
    SetsNonBlockingBroken { flag_name: String, assigned_expr: String },
    /// Claim flag is assigned before callout, but never tested at job or wrapper entrance.
    AssignedButUnchecked { flag_name: String },
    /// Claim assignment is not statically reducible to a boolean constant.
    Opaque { flag_name: String, reason: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SchedulerRoute {
    /// Direct synchronous attachment (`effect.scheduler = job` or `() => job()`).
    SyncDirect,
    /// Conditional scheduler with an enabled synchronous default/fallback branch.
    SyncDefaultBranch,
    /// Async/microtask/timer-only scheduling without any synchronous branch.
    AsyncOnly { mechanism: String },
    /// Unresolved external scheduler without a synchronous branch.
    Unresolved { reason: String },
    /// Dynamic scheduler or handler replacement after setup.
    DynamicReplacement { reason: String },
    /// No verifiable feedback edge from effect/scheduler back to the job.
    MissingFeedbackEdge,
}

impl SchedulerRoute {
    pub fn is_sync_enabled(&self) -> bool {
        matches!(self, Self::SyncDirect | Self::SyncDefaultBranch)
    }

    pub fn label(&self) -> String {
        match self {
            Self::SyncDirect => "synchronous direct scheduler".to_string(),
            Self::SyncDefaultBranch => "synchronous default scheduler branch".to_string(),
            Self::AsyncOnly { mechanism } => format!("async-only scheduler ({mechanism})"),
            Self::Unresolved { reason } => format!("unresolved scheduler ({reason})"),
            Self::DynamicReplacement { reason } => format!("dynamic replacement ({reason})"),
            Self::MissingFeedbackEdge => "missing synchronous feedback edge".to_string(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OnceCandidateIr {
    pub wrapper_path: String,
    pub effect_path: String,
    pub registration_name: String,
    pub wrapper_cb_name: String,
    pub saved_cb_name: String,
    pub effect_class_name: String,
    pub job_name: String,
    pub cleanup_timing: CleanupTiming,
    pub pre_callout_claim: PreCalloutClaim,
    pub scheduler_route: SchedulerRoute,
    pub has_change_comparison: bool,
    pub updates_old_value_before_callout: bool,
    pub effect_holds_scheduler_reentrancy_lock: bool,
    pub active_checked_on_reentry: bool,
    pub blocking_reasons: Vec<String>,
    pub sites: Vec<StudySite>,
    pub source_digests: Vec<(String, String)>,
}

impl OnceCandidateIr {
    pub fn protection_summary(&self) -> String {
        match (&self.cleanup_timing, &self.pre_callout_claim) {
            (CleanupTiming::PreCalloutStop, _) => "pre-callout stop before callback".to_string(),
            (CleanupTiming::PostCalloutFinally, PreCalloutClaim::SetsBlockingAndChecked { flag_name, checked_at }) => {
                format!("pre-callout claim `{flag_name}` (tested at {}) + finally cleanup", checked_at.label())
            }
            (CleanupTiming::PostCalloutFinally, PreCalloutClaim::SetsNonBlockingBroken { flag_name, assigned_expr }) => {
                format!("broken claim `{flag_name} = {assigned_expr}` + post-callout finally cleanup")
            }
            (CleanupTiming::PostCalloutFinally, PreCalloutClaim::AssignedButUnchecked { flag_name }) => {
                format!("unchecked claim `{flag_name}` + post-callout finally cleanup")
            }
            (CleanupTiming::PostCalloutFinally, PreCalloutClaim::Opaque { flag_name, .. }) => {
                format!("opaque claim `{flag_name}` + post-callout finally cleanup")
            }
            (CleanupTiming::PostCalloutFinally, PreCalloutClaim::None) => {
                "post-callout finally cleanup only (no pre-callout claim)".to_string()
            }
            (CleanupTiming::PostCalloutUnprotected, PreCalloutClaim::SetsBlockingAndChecked { flag_name, checked_at }) => {
                format!("pre-callout claim `{flag_name}` (tested at {}) + unprotected post-callout stop", checked_at.label())
            }
            (CleanupTiming::PostCalloutUnprotected, _) => "post-callout unprotected cleanup (no finally, no claim)".to_string(),
        }
    }
}

// ---------------------------------------------------------------------------
// Pure Rust Explicit-Stack Reentrancy Prover
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompletionMode {
    Normal,
    Throw,
}

impl CompletionMode {
    pub fn label(self) -> &'static str {
        match self {
            Self::Normal => "normal return",
            Self::Throw => "throw",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OnceWitness {
    pub first_write: u8,
    pub inner_writes: Vec<u8>,
    pub completion: CompletionMode,
    pub trace_values: Vec<u8>,
    pub invocations: usize,
    pub post_cleanup_fired: bool,
    pub leaked_active_on_throw: bool,
    pub steps: Vec<String>,
}

impl OnceWitness {
    pub fn value_arrow_chain(&self) -> String {
        self.trace_values.iter().map(u8::to_string).collect::<Vec<_>>().join(" -> ")
    }

    pub fn summary_line(&self) -> String {
        if self.invocations > 1 {
            let first_inner = self.inner_writes.iter().copied().find(|&w| w != self.first_write).unwrap_or(0);
            format!(
                "write {} -> enter callback #1 -> inner write {} -> reenter callback #2 (before finally cleanup; completion: {}; trace: {})",
                self.first_write,
                first_inner,
                self.completion.label(),
                self.value_arrow_chain(),
            )
        } else if self.post_cleanup_fired {
            format!(
                "write {} -> callback #1 ({}) -> cleanup skipped -> post-unwind write re-fires callback #2 (trace: {})",
                self.first_write,
                self.completion.label(),
                self.value_arrow_chain(),
            )
        } else {
            format!(
                "write {} -> callback #1 ({}) -> active flag leaked after unwind (trace: {})",
                self.first_write,
                self.completion.label(),
                self.value_arrow_chain(),
            )
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OnceProof {
    pub total_histories: usize,
    pub duplicate_total: usize,
    pub duplicate_normal: usize,
    pub duplicate_throwing: usize,
    pub controls_total: usize,
    pub controls_clean: usize,
    pub post_cleanup_fires: usize,
    pub cleanup_leaks_on_throw: usize,
    pub states_explored: usize,
    pub shortest_witness: Option<OnceWitness>,
    pub shortest_throwing_witness: Option<OnceWitness>,
}

impl OnceProof {
    pub fn has_bug(&self) -> bool {
        self.duplicate_total > 0 || self.post_cleanup_fires > 0 || self.cleanup_leaks_on_throw > 0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct OnceModel {
    cleanup_timing: CleanupTiming,
    pre_callout_claims: bool,
    has_change_comparison: bool,
    updates_old_value_before_callout: bool,
    scheduler_blocks_reentrancy: bool,
}

impl OnceModel {
    fn from_candidate(cand: &OnceCandidateIr) -> Result<Self, String> {
        if !cand.blocking_reasons.is_empty() {
            return Err(cand.blocking_reasons.join("; "));
        }
        if let PreCalloutClaim::Opaque { ref flag_name, ref reason } = cand.pre_callout_claim {
            return Err(format!("opaque pre-callout claim `{flag_name}`: {reason}"));
        }
        if !cand.scheduler_route.is_sync_enabled() {
            return Err(cand.scheduler_route.label());
        }
        let pre_callout_claims = matches!(cand.pre_callout_claim, PreCalloutClaim::SetsBlockingAndChecked { .. });
        Ok(Self {
            cleanup_timing: cand.cleanup_timing,
            pre_callout_claims,
            has_change_comparison: cand.has_change_comparison,
            updates_old_value_before_callout: cand.updates_old_value_before_callout,
            scheduler_blocks_reentrancy: cand.effect_holds_scheduler_reentrancy_lock,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct StackStateKey {
    store_value: u8,
    old_value: u8,
    active: bool,
    claimed: bool,
    depth: usize,
    pending_finally: usize,
    remaining_writes: usize,
}

#[derive(Debug, Clone, Copy)]
enum StackFrame {
    ExternalWrite(u8),
    OuterBoundary,
    ExitCall { post_old_value: Option<u8> },
    FinallyStop,
    NormalOnlyStop,
    Throw,
    Write(u8),
}

#[derive(Debug, Clone)]
struct HistoryOutcome {
    invocations: usize,
    post_cleanup_fired: bool,
    leaked_active_on_throw: bool,
    trace_values: Vec<u8>,
    steps: Vec<String>,
}

pub fn prove_candidate(cand: &OnceCandidateIr) -> Result<OnceProof, String> {
    prove(OnceModel::from_candidate(cand)?)
}

fn prove(model: OnceModel) -> Result<OnceProof, String> {
    let mut visited_states: BTreeSet<StackStateKey> = BTreeSet::new();

    let mut total_histories = 0usize;
    let mut duplicate_normal = 0usize;
    let mut duplicate_throwing = 0usize;
    let mut controls_total = 0usize;
    let mut controls_clean = 0usize;
    let mut post_cleanup_fires = 0usize;
    let mut cleanup_leaks_on_throw = 0usize;
    let mut shortest_witness: Option<OnceWitness> = None;
    let mut shortest_throwing_witness: Option<OnceWitness> = None;

    for len in 0..=MAX_INNER_WRITES {
        let num_scripts = usize::from(VALUE_DOMAIN).pow(len as u32);
        for first in 1..VALUE_DOMAIN {
            for code in 0..num_scripts {
                let script = decode_script(code, len);
                let is_control = script.iter().all(|&w| w == first);
                for completion in [CompletionMode::Normal, CompletionMode::Throw] {
                    let outcome = simulate_history(&model, first, &script, completion, &mut visited_states)?;
                    total_histories += 1;

                    let has_duplicate = outcome.invocations > 1;
                    let is_failure = has_duplicate || outcome.post_cleanup_fired || outcome.leaked_active_on_throw;

                    if is_control {
                        controls_total += 1;
                        if !is_failure {
                            controls_clean += 1;
                        }
                    }
                    if has_duplicate {
                        match completion {
                            CompletionMode::Normal => duplicate_normal += 1,
                            CompletionMode::Throw => duplicate_throwing += 1,
                        }
                    }
                    if outcome.post_cleanup_fired {
                        post_cleanup_fires += 1;
                    }
                    if outcome.leaked_active_on_throw {
                        cleanup_leaks_on_throw += 1;
                    }

                    if is_failure {
                        let make_witness = || OnceWitness {
                            first_write: first,
                            inner_writes: script.clone(),
                            completion,
                            trace_values: outcome.trace_values.clone(),
                            invocations: outcome.invocations,
                            post_cleanup_fired: outcome.post_cleanup_fired,
                            leaked_active_on_throw: outcome.leaked_active_on_throw,
                            steps: outcome.steps.clone(),
                        };
                        if shortest_witness.is_none() {
                            shortest_witness = Some(make_witness());
                        }
                        if completion == CompletionMode::Throw && shortest_throwing_witness.is_none() {
                            shortest_throwing_witness = Some(make_witness());
                        }
                    }
                }
            }
        }
    }

    Ok(OnceProof {
        total_histories,
        duplicate_total: duplicate_normal + duplicate_throwing,
        duplicate_normal,
        duplicate_throwing,
        controls_total,
        controls_clean,
        post_cleanup_fires,
        cleanup_leaks_on_throw,
        states_explored: visited_states.len(),
        shortest_witness,
        shortest_throwing_witness,
    })
}

fn decode_script(code: usize, len: usize) -> Vec<u8> {
    let base = usize::from(VALUE_DOMAIN);
    let mut script = Vec::with_capacity(len);
    for j in (0..len).rev() {
        let digit = (code / base.pow(j as u32)) % base;
        script.push(digit as u8);
    }
    script
}

fn simulate_history(
    model: &OnceModel,
    first: u8,
    script: &[u8],
    completion: CompletionMode,
    visited: &mut BTreeSet<StackStateKey>,
) -> Result<HistoryOutcome, String> {
    let mut store_value: u8 = 0;
    let mut old_value: u8 = 0;
    let mut active = true;
    let mut claimed = false;
    let mut invocations = 0usize;
    let mut depth = 0usize;
    let mut pending_finally = 0usize;
    let mut remaining_writes = script.len();
    let mut post_cleanup_fired = false;

    let mut trace_values = vec![0u8];
    let mut steps = vec!["init: store=0, oldValue=0, active=true, claimed=false".to_string()];

    let post_write = (script.last().copied().unwrap_or(first) + 1) % VALUE_DOMAIN;
    let mut stack = vec![StackFrame::ExternalWrite(post_write), StackFrame::OuterBoundary, StackFrame::Write(first)];

    while let Some(frame) = stack.pop() {
        let key = StackStateKey { store_value, old_value, active, claimed, depth, pending_finally, remaining_writes };
        visited.insert(key);
        if visited.len() > MAX_STATES {
            return Err(format!("explicit-stack exploration exceeded {MAX_STATES} state bound"));
        }

        match frame {
            StackFrame::Write(v) | StackFrame::ExternalWrite(v) => {
                let is_external = matches!(frame, StackFrame::ExternalWrite(_));
                let source_changed = store_value != v;
                store_value = v;
                if !is_external {
                    trace_values.push(v);
                    if invocations >= 1 && remaining_writes > 0 {
                        remaining_writes -= 1;
                    }
                }

                let comparison_changed = if model.has_change_comparison { v != old_value } else { true };
                let triggers = source_changed && comparison_changed;
                let blocked_by_scheduler_lock = model.scheduler_blocks_reentrancy && depth > 0;

                if triggers && active && !claimed && !blocked_by_scheduler_lock && depth < MAX_NESTED_ENTRIES {
                    if is_external {
                        post_cleanup_fired = true;
                        invocations += 1;
                        steps.push(format!("post-unwind external write {v}: fired callback #{invocations} (active still true)"));
                        continue;
                    }

                    if model.updates_old_value_before_callout {
                        old_value = v;
                    }
                    if model.pre_callout_claims {
                        claimed = true;
                    }
                    if model.cleanup_timing == CleanupTiming::PreCalloutStop {
                        active = false;
                    }

                    invocations += 1;
                    depth += 1;
                    let kind = if invocations == 1 { "enter" } else { "reenter" };
                    steps.push(format!(
                        "write {v} -> {kind} callback #{invocations} (oldValue={old_value}, active={active}, claimed={claimed}, pending_finally={pending_finally})"
                    ));

                    let post_old = (!model.updates_old_value_before_callout).then_some(v);
                    stack.push(StackFrame::ExitCall { post_old_value: post_old });
                    match model.cleanup_timing {
                        CleanupTiming::PostCalloutFinally => {
                            stack.push(StackFrame::FinallyStop);
                            pending_finally += 1;
                        }
                        CleanupTiming::PostCalloutUnprotected => {
                            stack.push(StackFrame::NormalOnlyStop);
                        }
                        CleanupTiming::PreCalloutStop => {}
                    }

                    if invocations == 1 {
                        if completion == CompletionMode::Throw {
                            stack.push(StackFrame::Throw);
                        }
                        for &item in script.iter().rev() {
                            stack.push(StackFrame::Write(item));
                        }
                    }
                } else if !is_external {
                    steps.push(format!("write {v}: no entry (changed={triggers}, active={active}, claimed={claimed}, depth={depth})"));
                }
            }
            StackFrame::Throw => {
                steps.push("outer callback throws -> unwinding stack".to_string());
                while let Some(top) = stack.pop() {
                    match top {
                        StackFrame::FinallyStop => {
                            active = false;
                            pending_finally = pending_finally.saturating_sub(1);
                            steps.push("finally cleanup ran during unwind: active=false".to_string());
                        }
                        StackFrame::NormalOnlyStop => {
                            steps.push("unprotected post-callout cleanup skipped on throw".to_string());
                        }
                        StackFrame::ExitCall { .. } => {
                            depth = depth.saturating_sub(1);
                        }
                        StackFrame::OuterBoundary => break,
                        _ => {}
                    }
                }
            }
            StackFrame::FinallyStop => {
                active = false;
                pending_finally = pending_finally.saturating_sub(1);
                steps.push(format!("finally cleanup ran: active=false (pending_finally={pending_finally})"));
            }
            StackFrame::NormalOnlyStop => {
                active = false;
                steps.push("post-callout cleanup ran: active=false".to_string());
            }
            StackFrame::ExitCall { post_old_value } => {
                if let Some(ov) = post_old_value {
                    old_value = ov;
                }
                depth = depth.saturating_sub(1);
            }
            StackFrame::OuterBoundary => {}
        }
    }

    let leaked_active_on_throw = completion == CompletionMode::Throw && active;
    Ok(HistoryOutcome { invocations, post_cleanup_fired, leaked_active_on_throw, trace_values, steps })
}

fn replay_witness(cand: &OnceCandidateIr, witness: &OnceWitness) -> Option<HistoryOutcome> {
    let model = OnceModel::from_candidate(cand).ok()?;
    let mut visited = BTreeSet::new();
    simulate_history(&model, witness.first_write, &witness.inner_writes, witness.completion, &mut visited).ok()
}

// ---------------------------------------------------------------------------
// Top-Level Study Entry Point & `--diff` Contrast
// ---------------------------------------------------------------------------

fn extract_program(p: &Program) -> Vec<OnceCandidateIr> {
    use rayon::prelude::*;
    let owners: Vec<FunctionId> = order_flow::functions(p)
        .filter_map(|(owner, body)| {
            (body.params != 0 && body.ops.iter().any(|op| matches!(op, Op::Closure { .. })) && body.locals.iter().any(|l| l.captured))
                .then_some(owner)
        })
        .collect();
    owners
        .into_par_iter()
        .flat_map(|owner| {
            let body = crate::program::places::Body::Function(owner).flow(p).expect("filtered flow");
            let mut local = Vec::new();
            let mut trace = Trace::new(p);
            let setup = trace.run(owner, None, &[]);
            if let Some(wrapper) = setup.result.and_then(|v| trace.closure(v))
                && let Some(candidate) = guarded_wrapper(trace.clone(), owner, wrapper, &setup)
            {
                local.push(candidate);
            }
            let mut seen = BTreeSet::new();
            for (i, cell, value) in trace.writes(setup.events.clone()) {
                let Kind::Binding(id, l) = trace.values[cell] else { continue };
                if id != owner || l >= body.this() || !seen.insert(cell) {
                    continue;
                }
                let Some(wrapper) = trace.closure(value) else { continue };
                if let Some(candidate) = watcher(trace.clone(), owner, wrapper, cell, i, &setup) {
                    local.push(candidate);
                }
            }
            for (i, call) in trace.calls(setup.events.clone()) {
                let remove = match call.name {
                    "addEventListener" => "removeEventListener",
                    "on" | "addListener" => "off",
                    _ => continue,
                };
                if call.name == "addEventListener"
                    && let Some(&options) = call.args.get(2)
                    && trace
                        .writes(0..i)
                        .rfind(|&(_, slot, _)| matches!(trace.values[slot], Kind::Field(base, "once") if base == trace.resolve(options)))
                        .is_some_and(|(_, _, value)| trace.bool_value(value) == Some(true))
                {
                    continue;
                }
                let Some(wrapper) = call.args.get(1).and_then(|v| trace.closure(*v)) else { continue };
                let mut probe = trace.clone();
                let run = probe.run(wrapper, None, &[]);
                let stop = probe.calls(run.events.clone()).find_map(|(j, c)| {
                    (c.receiver == call.receiver
                        && (c.name == remove || remove == "off" && c.name == "removeListener")
                        && c.args.get(1).and_then(|v| probe.closure(*v)) == Some(wrapper)
                        && c.args.first().zip(call.args.first()).is_some_and(|(&a, &b)| probe.same(a, b)))
                    .then_some(j)
                });
                if let Some(stop) = stop
                    && let Some(cut) = callback(&probe, owner, &run)
                    && let Some(candidate) = direct(&probe, &setup, owner, wrapper, cut, stop, i)
                {
                    local.push(candidate);
                }
            }
            local
        })
        .collect()
}

fn callback(trace: &Trace, owner: FunctionId, run: &Run) -> Option<usize> {
    trace.calls(run.events.clone()).find_map(|(i, c)| {
        let Kind::Binding(id, l) = trace.values[trace.resolve(c.callee?)] else { return None };
        (id == owner && (l as usize) < trace.p.function(owner).params.len() && !c.new).then_some(i)
    })
}

fn guarded_wrapper(mut trace: Trace, owner: FunctionId, wrapper: FunctionId, setup: &Run) -> Option<OnceCandidateIr> {
    let run = trace.run(wrapper, None, &[]);
    let cut = callback(&trace, owner, &run)?;
    for (stop, cell, value) in trace.writes(run.events) {
        let Some(open) = guard(&trace, cut, cell) else { continue };
        if trace.bool_value(value) != Some(!open) {
            continue;
        }
        let init =
            trace.writes(setup.events.clone()).find_map(|(i, c, v)| (c == cell && trace.bool_value(v) == Some(open)).then_some(i))?;
        return direct(&trace, setup, owner, wrapper, cut, stop, init);
    }
    None
}

fn guard(trace: &Trace, cut: usize, cell: Value) -> Option<bool> {
    trace.events[cut].guards.iter().find_map(|&(v, holds)| (trace.cell(v) == cell).then_some(holds))
}

fn timing(trace: &Trace, cut: usize, stop: usize) -> CleanupTiming {
    if stop < cut {
        CleanupTiming::PreCalloutStop
    } else if trace.events[cut].unwinds_through(trace.p, &trace.events[stop]) {
        CleanupTiming::PostCalloutFinally
    } else {
        CleanupTiming::PostCalloutUnprotected
    }
}

fn direct(
    trace: &Trace,
    setup: &Run,
    owner: FunctionId,
    wrapper: FunctionId,
    cut: usize,
    stop: usize,
    registration: usize,
) -> Option<OnceCandidateIr> {
    let p = trace.p;
    let callback = trace.events[cut].call()?.callee?;
    let mut sites = vec![
        trace.events[registration].site(p, "One-shot registration"),
        trace.events[cut].site(p, "User callback"),
        trace.events[stop].site(p, "Consume one-shot registration"),
    ];
    let mut reasons = Vec::new();
    if p.function(wrapper).is_async || trace.incomplete || trace.deferred(cut.min(stop)..cut.max(stop)) {
        reasons.push("unresolved synchronous invocation or cleanup".into());
    }
    if trace.events[stop].guards.iter().any(|&(v, h)| guard(trace, cut, trace.cell(v)) != Some(h)) {
        reasons.push("conditional one-shot cleanup".into());
    }
    Some(OnceCandidateIr {
        wrapper_path: p.function_path(owner).to_string(),
        effect_path: p.function_path(wrapper).to_string(),
        registration_name: order_flow::name(p, owner).into(),
        wrapper_cb_name: trace.label(callback).into(),
        saved_cb_name: trace.label(callback).into(),
        effect_class_name: "one-shot registration".into(),
        job_name: order_flow::name(p, wrapper).into(),
        cleanup_timing: timing(trace, cut, stop),
        pre_callout_claim: claim(trace, setup, setup.events.end, cut, None, &mut sites),
        scheduler_route: SchedulerRoute::SyncDirect,
        has_change_comparison: false,
        updates_old_value_before_callout: false,
        effect_holds_scheduler_reentrancy_lock: false,
        active_checked_on_reentry: true,
        blocking_reasons: reasons,
        source_digests: order_flow::digests(p, &sites),
        sites,
    })
}

fn watcher(
    mut trace: Trace,
    owner: FunctionId,
    wrapper: FunctionId,
    cell: Value,
    registration: usize,
    setup: &Run,
) -> Option<OnceCandidateIr> {
    let p = trace.p;
    let wrapped = trace.run(wrapper, None, &[]);
    let cut = callback(&trace, owner, &wrapped)?;
    let saved = trace.events[cut].call()?.callee?;
    if trace.resolve(saved) != cell {
        return None;
    }
    let mut reasons = Vec::new();
    let dynamic = trace.writes(registration + 1..setup.events.end).any(|(_, c, _)| c == cell);
    if dynamic {
        reasons.push("dynamic handler replacement outside one-shot wrapper".to_owned());
    }
    if trace.deferred(wrapped.events.clone()) || p.function(wrapper).is_async {
        reasons.push("async cleanup inside one-shot wrapper".to_owned());
    }
    let (schedule, effect, key, route) = trace.writes(setup.events.clone()).find_map(|(i, c, v)| {
        let Kind::Field(base, key) = trace.values[c] else { return None };
        if !matches!(trace.values[base], Kind::Call(_)) || !trace.choices(v).iter().any(|&a| trace.closure(a).is_some()) {
            return None;
        }
        Some((i, base, key, v))
    })?;
    let mut sites = vec![
        trace.events[registration].site(p, "Install one-shot wrapper"),
        trace.events[cut].site(p, "Invoke saved callback"),
        trace.events[schedule].site(p, "Scheduler attachment"),
    ];
    let mut scheduler_route = SchedulerRoute::MissingFeedbackEdge;
    let mut job = None;
    let mut job_guard = None;
    let mut old_write = false;
    let mut compared = false;
    let choices = trace.choices(route);
    for &branch in &choices {
        let Some(id) = trace.closure(branch) else { continue };
        let run = trace.run(id, None, &[]);
        if p.function(id).is_async || trace.deferred(run.events.clone()) {
            scheduler_route = SchedulerRoute::AsyncOnly { mechanism: order_flow::name(p, id).into() };
            continue;
        }
        let Some((invoke, c)) = trace.calls(run.events.clone()).find(|(_, c)| c.target == Some(wrapper)) else { continue };
        job = Some(trace.events[invoke].id());
        job_guard = Some(invoke);
        if let Some(&next) = c.args.first() {
            old_write = trace
                .writes(run.events.start..invoke)
                .any(|(_, storage, value)| matches!(trace.values[storage], Kind::Binding(f, _) if f == owner) && value == next);
            compared = trace.calls(run.events.start..invoke).any(|(_, c)| c.args.len() >= 2 && c.args[0] == next);
        }
        scheduler_route = if choices.len() > 1 { SchedulerRoute::SyncDefaultBranch } else { SchedulerRoute::SyncDirect };
        break;
    }
    let class = trace.classes.get(&effect).copied();
    let mut locked = false;
    let mut active = false;
    if let Some(class) = class {
        let mut trigger = None;
        for id in order_flow::methods(p, class) {
            if !p.function(id).calls.iter().any(|c| c.name == key) {
                continue;
            }
            let run = trace.run(id, Some(effect), &[]);
            if let Some((fire, _)) = trace.calls(run.events.clone()).find(|(_, c)| c.receiver == Some(effect) && c.name == key) {
                trigger = Some(fire);
                locked = trace
                    .writes(run.events.start..fire)
                    .any(|(_, slot, value)| guard(&trace, fire, slot).is_some_and(|b| trace.bool_value(value) == Some(!b)));
                if p.function(id).is_async || trace.deferred(run.events) {
                    reasons.push("async-only effect scheduler".into());
                }
                break;
            }
        }
        if let Some(fire) = trigger {
            sites.push(trace.events[fire].site(p, "Synchronous scheduler trigger"));
        } else {
            reasons.push("unresolved effect trigger".into());
        }
    } else {
        reasons.push("unresolved effect class".into());
    }
    let stop = trace.writes(wrapped.events.clone()).find_map(|(i, slot, value)| {
        if !matches!(trace.values[slot], Kind::Field(base, _) if base == effect) {
            return None;
        }
        let mask = match trace.values[value] {
            Kind::Binary(BinOp::BitAnd, base, neg) if trace.cell(base) == slot => {
                let Kind::BitNot(bit) = trace.values[neg] else { return None };
                Some(trace.cell(bit))
            }
            _ if trace.bool_value(value) == Some(false) => None,
            _ => return None,
        };
        active = job_guard.is_some_and(|j| {
            trace.events[j].guards.iter().any(|&(guard, holds)| {
                if !holds {
                    return false;
                }
                match trace.values[guard] {
                    Kind::Binary(BinOp::BitAnd, base, bit) => trace.cell(base) == slot && Some(trace.cell(bit)) == mask,
                    _ => trace.cell(guard) == slot && mask.is_none(),
                }
            })
        });
        Some(i)
    });
    let cleanup_timing = if let Some(stop) = stop {
        sites.push(trace.events[stop].site(p, "Deactivate effect"));
        timing(&trace, cut, stop)
    } else {
        reasons.push("unresolved effect cleanup".into());
        CleanupTiming::PostCalloutUnprotected
    };
    if !active && job_guard.is_some() {
        reasons.push("unresolved active guard on reentry".into());
    }
    let pre_callout_claim = claim(&trace, setup, wrapped.events.start, cut, job_guard, &mut sites);
    if trace.incomplete {
        reasons.push("unresolved recursive call".into());
    }
    Some(OnceCandidateIr {
        wrapper_path: p.function_path(owner).to_string(),
        effect_path: class.map_or_else(|| p.function_path(owner).to_string(), |(file, _)| p.files[file].path.to_string()),
        registration_name: order_flow::name(p, owner).into(),
        wrapper_cb_name: trace.label(cell).into(),
        saved_cb_name: trace.label(saved).into(),
        effect_class_name: class.map_or_else(|| "unresolved".into(), |(file, i)| p.files[file].types[i].name.clone()),
        job_name: job.map_or("scheduler", |id| order_flow::name(p, id)).into(),
        cleanup_timing,
        pre_callout_claim,
        scheduler_route,
        has_change_comparison: compared,
        updates_old_value_before_callout: old_write,
        effect_holds_scheduler_reentrancy_lock: locked,
        active_checked_on_reentry: active,
        blocking_reasons: reasons,
        source_digests: order_flow::digests(p, &sites),
        sites,
    })
}

fn claim(trace: &Trace, setup: &Run, start: usize, cut: usize, job: Option<usize>, sites: &mut Vec<StudySite>) -> PreCalloutClaim {
    let mut unchecked = PreCalloutClaim::None;
    for (i, cell, v) in trace.writes(start..cut).rev() {
        if !trace.writes(setup.events.clone()).any(|(_, c, initial)| c == cell && trace.bool_value(initial).is_some()) {
            continue;
        }
        let flag_name = trace.label(cell).to_string();
        let wrapper = guard(trace, cut, cell);
        let entrance = job.and_then(|j| guard(trace, j, cell));
        let checked_at = match (wrapper, entrance) {
            (Some(_), Some(_)) => ClaimCheckLocation::Both,
            (Some(_), None) => ClaimCheckLocation::WrapperEntrance,
            (None, Some(_)) => ClaimCheckLocation::JobEntrance,
            _ => {
                unchecked = PreCalloutClaim::AssignedButUnchecked { flag_name };
                continue;
            }
        };
        sites.push(trace.events[i].site(trace.p, "Pre-callout claim"));
        if trace.events[i].guards.iter().any(|&(v, h)| guard(trace, cut, trace.cell(v)) != Some(h)) {
            return PreCalloutClaim::Opaque { flag_name, reason: "conditional assignment".into() };
        }
        let Some(value) = trace.bool_value(v) else {
            return PreCalloutClaim::Opaque { flag_name, reason: "non-constant assignment".into() };
        };
        return if Some(value) == wrapper.or(entrance) {
            PreCalloutClaim::SetsNonBlockingBroken { flag_name, assigned_expr: value.to_string() }
        } else {
            PreCalloutClaim::SetsBlockingAndChecked { flag_name, checked_at }
        };
    }
    unchecked
}

type BaseCandEntry<'a> = (&'a OnceCandidateIr, Result<OnceProof, String>);

pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let mut cache = BTreeMap::new();
    let mut evaluate = |cand: &OnceCandidateIr| {
        let model = OnceModel::from_candidate(cand)?;
        cache.entry(model).or_insert_with(|| prove(model)).clone()
    };
    let head_ir = extract_program(head);
    let base_ir = base.map(extract_program);

    let mut base_by_full: BTreeMap<(String, String, String, String), BaseCandEntry<'_>> = BTreeMap::new();
    let mut base_by_reg: BTreeMap<(String, String), BaseCandEntry<'_>> = BTreeMap::new();
    let mut base_by_names: BTreeMap<(String, String), BaseCandEntry<'_>> = BTreeMap::new();
    let mut single_base: Option<BaseCandEntry<'_>> = None;

    if let Some(ref b_ir) = base_ir {
        for bc in b_ir {
            let res = evaluate(bc);
            base_by_full.insert(
                (bc.wrapper_path.clone(), bc.registration_name.clone(), bc.effect_path.clone(), bc.effect_class_name.clone()),
                (bc, res.clone()),
            );
            base_by_reg.entry((bc.wrapper_path.clone(), bc.registration_name.clone())).or_insert((bc, res.clone()));
            base_by_names.entry((bc.registration_name.clone(), bc.effect_class_name.clone())).or_insert((bc, res.clone()));
            if b_ir.len() == 1 {
                single_base = Some((bc, res));
            }
        }
    }

    let mut used_ids = BTreeSet::new();
    let mut cases = Vec::new();
    for cand in &head_ir {
        let fallback_single = if head_ir.len() == 1 { single_base.as_ref() } else { None };
        let base_match = base_by_full
            .get(&(cand.wrapper_path.clone(), cand.registration_name.clone(), cand.effect_path.clone(), cand.effect_class_name.clone()))
            .or_else(|| base_by_reg.get(&(cand.wrapper_path.clone(), cand.registration_name.clone())))
            .or_else(|| base_by_names.get(&(cand.registration_name.clone(), cand.effect_class_name.clone())))
            .or(fallback_single);
        cases.push(build_case(cand, evaluate(cand), base.is_some(), base_match, &mut used_ids));
    }

    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

fn build_case(
    cand: &OnceCandidateIr,
    result: Result<OnceProof, String>,
    has_base: bool,
    base_match: Option<&BaseCandEntry<'_>>,
    used_ids: &mut BTreeSet<String>,
) -> StudyCase {
    let base_id = format!("once:{}:{}:{}", cand.wrapper_path, cand.registration_name, cand.wrapper_cb_name);
    let mut id = base_id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{base_id}-{suffix}");
        suffix += 1;
    }

    let title = format!("Reentrant one-shot callback: `{}` -> `{}` (`{}`)", cand.registration_name, cand.job_name, cand.effect_class_name);
    let sites = cand.sites.clone();

    match result {
        Err(reason) => build_unknown_case(id, title, cand, reason, sites),
        Ok(proof) => build_proved_case(id, title, cand, &proof, has_base, base_match, sites),
    }
}

fn build_proved_case(
    id: String,
    title: String,
    cand: &OnceCandidateIr,
    proof: &OnceProof,
    has_base: bool,
    base_match: Option<&BaseCandEntry<'_>>,
    sites: Vec<StudySite>,
) -> StudyCase {
    let status = if proof.has_bug() { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };
    let (diff_note, replay_notes) = compute_diff_contrast(has_base, base_match, cand, proof);

    let headline = if proof.has_bug() {
        let w_desc = proof
            .shortest_witness
            .as_ref()
            .map_or_else(|| "reentrant duplicate invocation".to_string(), |w| format!("change {}", w.value_arrow_chain()));
        format!(
            "`{}` allows {}/{} duplicate one-shot invocations ({} normal + {} throwing; {}/{} controls clean, {} post-cleanup fires; shortest witness: {}).",
            cand.registration_name,
            proof.duplicate_total,
            proof.total_histories,
            proof.duplicate_normal,
            proof.duplicate_throwing,
            proof.controls_clean,
            proof.controls_total,
            proof.post_cleanup_fires,
            w_desc,
        )
    } else {
        format!(
            "`{}` enforces at-most-one callback invocation across all {}/{} histories (0 normal, 0 throwing duplicates; {}/{} controls clean, 0 post-cleanup fires).",
            cand.registration_name, proof.total_histories, proof.total_histories, proof.controls_clean, proof.controls_total,
        )
    };

    let mut summary_metrics = vec![
        ("Duplicate invocations".to_string(), format!("{}/{}", proof.duplicate_total, proof.total_histories)),
        ("Normal / throwing duplicates".to_string(), format!("{} / {}", proof.duplicate_normal, proof.duplicate_throwing)),
        ("Controls clean".to_string(), format!("{}/{}", proof.controls_clean, proof.controls_total)),
        ("Post-cleanup fires".to_string(), proof.post_cleanup_fires.to_string()),
        ("Protection".to_string(), cand.protection_summary()),
        ("Scheduler route".to_string(), cand.scheduler_route.label()),
        ("States explored".to_string(), format!("{}/{}", proof.states_explored, MAX_STATES)),
    ];
    if proof.cleanup_leaks_on_throw > 0 {
        summary_metrics.push(("Cleanup leaks on throw".to_string(), proof.cleanup_leaks_on_throw.to_string()));
    }
    if let Some(ref note) = diff_note {
        summary_metrics.push(("Diff contrast".to_string(), note.clone()));
    }

    let input = proof.shortest_witness.as_ref().map_or_else(
        || {
            format!(
                "all {TOTAL_HISTORIES} histories (first write in {{1, 2}}, 0..={MAX_INNER_WRITES} inner writes over {{0, 1, 2}}, normal & throwing completion + post-unwind write)"
            )
        },
        OnceWitness::summary_line,
    );

    let mut observations = Vec::new();
    if let Some(ref w) = proof.shortest_witness {
        observations.push(format!("Shortest witness: {}.", w.summary_line()));
        observations.push(format!("Explicit stack trace: {}.", w.steps.join(" | ")));
    }
    if let Some(ref tw) = proof.shortest_throwing_witness
        && proof.shortest_witness.as_ref().is_none_or(|w| w.completion != CompletionMode::Throw)
    {
        observations.push(format!("Shortest throwing witness: {}.", tw.summary_line()));
    }
    observations.push(format!(
        "History breakdown ({} total = 2 first writes x 121 inner scripts x 2 completions): {} duplicates ({} normal + {} throwing), {}/{} controls clean, {} post-cleanup fires, {} cleanup leaks on throw, {}/{MAX_STATES} states explored.",
        proof.total_histories,
        proof.duplicate_total,
        proof.duplicate_normal,
        proof.duplicate_throwing,
        proof.controls_clean,
        proof.controls_total,
        proof.post_cleanup_fires,
        proof.cleanup_leaks_on_throw,
        proof.states_explored,
    ));
    observations.push(format!(
        "Joined one-shot pipeline: `{}` wraps `{}` -> `{}` via `{}` ({}); protection: {}; old-value updated before callout: {}; active checked on reentry: {}.",
        cand.registration_name,
        cand.saved_cb_name,
        cand.job_name,
        cand.effect_class_name,
        cand.scheduler_route.label(),
        cand.protection_summary(),
        cand.updates_old_value_before_callout,
        cand.active_checked_on_reentry,
    ));
    if let Some(ref note) = diff_note {
        observations.push(format!("Diff contrast vs base: {note}."));
    }
    observations.extend(replay_notes);

    let assumptions = vec![
        "Single reactive scalar source initialized to 0 with value domain {0, 1, 2}; first external write is in {1, 2}."
            .to_string(),
        "Outer one-shot callback performs 0..=4 synchronous writes over {0, 1, 2} and then returns normally or throws; nested callbacks return immediately."
            .to_string(),
        "Synchronous delivery can recur during user code unless a guard or prior removal blocks the next entry."
            .to_string(),
    ];

    let coverage = format!(
        "exhaustive explicit-stack exploration across {} histories (<= {MAX_NESTED_ENTRIES} nested entries, <= {MAX_INNER_WRITES} inner writes, {}/{MAX_STATES} states)",
        proof.total_histories, proof.states_explored
    );

    StudyCase {
        study: "once".to_string(),
        id,
        title,
        headline,
        status,
        scope: format!(
            "<= {MAX_NESTED_ENTRIES} nested entries · <= {MAX_INNER_WRITES} inner writes over {{0, 1, 2}} · {TOTAL_HISTORIES} histories · <= {MAX_STATES} states"
        ),
        assumptions,
        source_digests: cand.source_digests.clone(),
        sites,
        summary_metrics,
        input,
        observations,
        alternatives: Vec::new(),
        interactive: None,
        coverage,
        unknown_reason: None,
    }
}

fn build_unknown_case(id: String, title: String, cand: &OnceCandidateIr, reason: String, sites: Vec<StudySite>) -> StudyCase {
    StudyCase {
        study: "once".to_string(),
        id,
        title,
        headline: format!("Reentrant one-shot callback proof for `{}` is unknown: {reason}.", cand.registration_name),
        status: StudyStatus::Unknown,
        scope: format!(
            "<= {MAX_NESTED_ENTRIES} nested entries · <= {MAX_INNER_WRITES} inner writes over {{0, 1, 2}} · {TOTAL_HISTORIES} histories · <= {MAX_STATES} states"
        ),
        assumptions: vec![
            "Soundness requires a resolved synchronous scheduler/feedback edge, statically evaluable claim/cleanup logic, no async cleanup, and no dynamic handler replacement."
                .to_string(),
        ],
        source_digests: cand.source_digests.clone(),
        sites,
        summary_metrics: vec![
            ("Status".to_string(), "unknown".to_string()),
            ("Protection".to_string(), cand.protection_summary()),
            ("Scheduler route".to_string(), cand.scheduler_route.label()),
        ],
        input: String::new(),
        observations: vec![format!("Reentrant one-shot callback proof blocked: {reason}.")],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "unknown (soundness precondition unsatisfied)".to_string(),
        unknown_reason: Some(reason),
    }
}

fn compute_diff_contrast(
    has_base: bool,
    base_match: Option<&BaseCandEntry<'_>>,
    head_cand: &OnceCandidateIr,
    head_proof: &OnceProof,
) -> (Option<String>, Vec<String>) {
    if !has_base {
        return (None, Vec::new());
    }
    let Some((base_cand, base_res)) = base_match else {
        return (
            Some(format!(
                "new in head ({}/{} duplicates: {} normal + {} throwing)",
                head_proof.duplicate_total, head_proof.total_histories, head_proof.duplicate_normal, head_proof.duplicate_throwing,
            )),
            Vec::new(),
        );
    };
    let Ok(base_proof) = base_res else {
        return (
            Some(format!(
                "base unknown -> head ({}/{} duplicates: {} normal + {} throwing)",
                head_proof.duplicate_total, head_proof.total_histories, head_proof.duplicate_normal, head_proof.duplicate_throwing,
            )),
            Vec::new(),
        );
    };

    let mut replays = Vec::new();
    match (base_proof.has_bug(), head_proof.has_bug()) {
        (true, false) => {
            let note = format!(
                "resolved: {}/{} -> 0/{} duplicate invocations ({} normal + {} throwing -> 0)",
                base_proof.duplicate_total,
                base_proof.total_histories,
                head_proof.total_histories,
                base_proof.duplicate_normal,
                base_proof.duplicate_throwing,
            );
            if let Some(ref bw) = base_proof.shortest_witness
                && let Some(head_outcome) = replay_witness(head_cand, bw)
            {
                replays.push(format!(
                    "Witness replay on trace {} ({}): base invoked {}x, head invoked {}x (post-cleanup fired: {}).",
                    bw.value_arrow_chain(),
                    bw.completion.label(),
                    bw.invocations,
                    head_outcome.invocations,
                    head_outcome.post_cleanup_fired,
                ));
            }
            (Some(note), replays)
        }
        (false, true) => {
            let note = format!(
                "regression: 0/{} -> {}/{} duplicate invocations ({} normal + {} throwing)",
                base_proof.total_histories,
                head_proof.duplicate_total,
                head_proof.total_histories,
                head_proof.duplicate_normal,
                head_proof.duplicate_throwing,
            );
            if let Some(ref hw) = head_proof.shortest_witness
                && let Some(base_outcome) = replay_witness(base_cand, hw)
            {
                replays.push(format!(
                    "Witness replay on trace {} ({}): base invoked {}x, head invoked {}x (post-cleanup fired: {}).",
                    hw.value_arrow_chain(),
                    hw.completion.label(),
                    base_outcome.invocations,
                    hw.invocations,
                    hw.post_cleanup_fired,
                ));
            }
            (Some(note), replays)
        }
        (true, true) => (
            Some(format!(
                "still broken: {}/{} -> {}/{} duplicate invocations",
                base_proof.duplicate_total, base_proof.total_histories, head_proof.duplicate_total, head_proof.total_histories,
            )),
            replays,
        ),
        (false, false) => (Some(format!("clean in both base and head (0/{} duplicates)", head_proof.total_histories)), replays),
    }
}

// ---------------------------------------------------------------------------
// Unit Tests (Pure Rust Explicit-Stack Prover Oracles)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn base_candidate(cleanup_timing: CleanupTiming, pre_callout_claim: PreCalloutClaim) -> OnceCandidateIr {
        OnceCandidateIr {
            wrapper_path: "src/watch.ts".to_string(),
            effect_path: "src/effect.ts".to_string(),
            registration_name: "watch".to_string(),
            wrapper_cb_name: "cb".to_string(),
            saved_cb_name: "_cb".to_string(),
            effect_class_name: "ReactiveEffect".to_string(),
            job_name: "job".to_string(),
            cleanup_timing,
            pre_callout_claim,
            scheduler_route: SchedulerRoute::SyncDefaultBranch,
            has_change_comparison: true,
            updates_old_value_before_callout: true,
            effect_holds_scheduler_reentrancy_lock: false,
            active_checked_on_reentry: true,
            blocking_reasons: Vec::new(),
            sites: Vec::new(),
            source_digests: Vec::new(),
        }
    }

    #[test]
    fn post_callout_finally_only_proves_exact_464_of_484_duplicates() {
        let cand = base_candidate(CleanupTiming::PostCalloutFinally, PreCalloutClaim::None);
        let proof = prove_candidate(&cand).expect("must prove");
        assert_eq!(proof.total_histories, 484);
        assert_eq!(proof.duplicate_total, 464);
        assert_eq!(proof.duplicate_normal, 232);
        assert_eq!(proof.duplicate_throwing, 232);
        assert_eq!(proof.controls_total, 20);
        assert_eq!(proof.controls_clean, 20);
        assert_eq!(proof.post_cleanup_fires, 0);
        assert_eq!(proof.cleanup_leaks_on_throw, 0);
        assert!(proof.states_explored <= MAX_STATES);

        let w = proof.shortest_witness.as_ref().expect("shortest witness");
        assert_eq!(w.first_write, 1);
        assert_eq!(w.inner_writes, vec![0]);
        assert_eq!(w.trace_values, vec![0, 1, 0]);
        assert_eq!(w.invocations, 2);
        assert_eq!(w.completion, CompletionMode::Normal);
    }

    #[test]
    fn pre_callout_claim_and_pre_callout_stop_prove_zero_duplicates() {
        let claim_cand = base_candidate(
            CleanupTiming::PostCalloutFinally,
            PreCalloutClaim::SetsBlockingAndChecked {
                flag_name: "onceCallbackInvoked".to_string(),
                checked_at: ClaimCheckLocation::JobEntrance,
            },
        );
        let claim_proof = prove_candidate(&claim_cand).expect("must prove");
        assert_eq!(claim_proof.total_histories, 484);
        assert_eq!(claim_proof.duplicate_total, 0);
        assert_eq!(claim_proof.duplicate_normal, 0);
        assert_eq!(claim_proof.duplicate_throwing, 0);
        assert_eq!(claim_proof.controls_clean, 20);
        assert_eq!(claim_proof.post_cleanup_fires, 0);
        assert!(!claim_proof.has_bug());

        let stop_cand = base_candidate(CleanupTiming::PreCalloutStop, PreCalloutClaim::None);
        let stop_proof = prove_candidate(&stop_cand).expect("must prove");
        assert_eq!(stop_proof.duplicate_total, 0);
        assert_eq!(stop_proof.controls_clean, 20);
        assert!(!stop_proof.has_bug());
    }

    #[test]
    fn broken_claim_mutation_restores_exact_464_of_484() {
        let broken = base_candidate(
            CleanupTiming::PostCalloutFinally,
            PreCalloutClaim::SetsNonBlockingBroken { flag_name: "onceCallbackInvoked".to_string(), assigned_expr: "false".to_string() },
        );
        let proof = prove_candidate(&broken).expect("must prove");
        assert_eq!(proof.duplicate_total, 464);
        assert_eq!(proof.duplicate_normal, 232);
        assert_eq!(proof.duplicate_throwing, 232);
    }

    #[test]
    fn unprotected_post_callout_stop_leaks_on_throw_and_fires_post_unwind() {
        let unprotected = base_candidate(CleanupTiming::PostCalloutUnprotected, PreCalloutClaim::None);
        let proof = prove_candidate(&unprotected).expect("must prove");
        assert_eq!(proof.duplicate_normal, 232);
        // 232 reentrant throwing histories + 10 throwing controls whose skipped stop() fires on post-unwind write.
        assert_eq!(proof.duplicate_throwing, 242);
        assert_eq!(proof.post_cleanup_fires, 10);
        assert_eq!(proof.cleanup_leaks_on_throw, 10);
        assert_eq!(proof.controls_clean, 10);
    }

    #[test]
    fn async_only_scheduler_returns_unknown() {
        let mut cand = base_candidate(CleanupTiming::PostCalloutFinally, PreCalloutClaim::None);
        cand.scheduler_route = SchedulerRoute::AsyncOnly { mechanism: "queueMicrotask".to_string() };
        assert!(prove_candidate(&cand).is_err());
    }
}
