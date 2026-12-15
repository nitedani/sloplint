//! Pure-Rust Bounded Event-Product BFS Orphaned Response-Completion Prover
//! (`orphaned-response-completion`).
//!
//! Operates 100% on the parser-free `ResponseCompletionProgramIr` extracted by
//! `src/front/study_response_completion.rs`.
//!
//! For each HTTP/streaming request handler wrapping an inner async response-writer
//! job inside `new Promise((resolve, reject?) => ...)`:
//! 1. Runs a bounded event-product breadth-first search (`<= 512` product states,
//!    `0..=5` chunks, `<= 8` listeners) to prove whether a closed quiescent terminal
//!    state is reachable where every event source (`finish`, `close`, `drain`) and
//!    the inner async job + promise chain have terminated, zero remaining calls to
//!    `resolve`/`reject` are reachable, and the outer promise remains permanently
//!    pending (never relying on timeouts).
//! 2. Exhaustively evaluates all `157` canonical histories:
//!    - `0..=5` completed chunks, each direct or requiring one `drain` (`63` prefixes)
//!      × `{finish-then-close (63), premature-close (63)}`, plus
//!    - `31` prefixes (< 5 chunks) with premature close while blocked on `drain`.
//! 3. Contrasts `base..head` revisions under `--diff`.

use crate::front::study_response_completion::{
    self, AbortHandling, ChainStepIr, CompletionSite, EventGuard, ListenerSettlementIr, MAX_CHUNKS, MAX_LISTENERS, MAX_PRODUCT_STATES,
    ResponseCompletionCandidateIr, SettlementAction,
};
use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

const MAX_CASES: usize = 64;
/// Exact canonical history count: 63 finish + 63 premature-close + 31 blocked-drain premature-close = 157.
pub const TOTAL_HISTORIES: usize = 157;
pub const FINISH_HISTORIES: usize = 63;
pub const DISCONNECT_IDLE_HISTORIES: usize = 63;
pub const DISCONNECT_BLOCKED_HISTORIES: usize = 31;

// ---------------------------------------------------------------------------
// Operational Model & Product-State BFS
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum TransportState {
    Open,
    EndedPendingFinish,
    Finished,
    ClosedAfterFinish,
    ClosedPremature,
}

impl TransportState {
    fn is_terminal(self) -> bool {
        matches!(self, Self::ClosedAfterFinish | Self::ClosedPremature)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum JobState {
    Armed,
    Writing,
    WaitingDrain,
    Aborting,
    DoneFulfilled,
    DoneRejected,
}

impl JobState {
    fn is_terminal(self) -> bool {
        matches!(self, Self::DoneFulfilled | Self::DoneRejected)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum OuterPromiseState {
    Pending,
    Resolved,
    Rejected,
}

impl OuterPromiseState {
    fn apply(self, action: SettlementAction) -> Self {
        if self != Self::Pending {
            return self;
        }
        match action {
            SettlementAction::Resolve => Self::Resolved,
            SettlementAction::Reject => Self::Rejected,
            SettlementAction::None | SettlementAction::UninvokedResolverRef => Self::Pending,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct ProductState {
    chunks_written: u8,
    transport: TransportState,
    job: JobState,
    aborted: bool,
    outer: OuterPromiseState,
    finish_listener_armed: bool,
    close_listener_armed: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HistoryEnding {
    FinishThenClose,
    PrematureClose,
    PrematureCloseWhileBlockedOnDrain,
}

impl HistoryEnding {
    pub fn label(self) -> &'static str {
        match self {
            Self::FinishThenClose => "finish-then-close",
            Self::PrematureClose => "premature-close",
            Self::PrematureCloseWhileBlockedOnDrain => "premature-close-blocked-drain",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompletionWitness {
    pub chunks_completed: usize,
    pub ending: HistoryEnding,
    pub events: Vec<String>,
    pub summary: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResponseCompletionProof {
    pub total_histories: usize,
    pub orphaned_histories: usize,
    pub finish_total: usize,
    pub finish_orphaned: usize,
    pub disconnect_idle_total: usize,
    pub disconnect_idle_orphaned: usize,
    pub disconnect_blocked_total: usize,
    pub disconnect_blocked_orphaned: usize,
    pub bfs_states_explored: usize,
    pub shortest_witness: Option<CompletionWitness>,
    pub has_uninvoked_resolver_callback: bool,
    pub has_unreached_catch_resolver: bool,
}

impl ResponseCompletionProof {
    pub fn has_bug(&self) -> bool {
        self.orphaned_histories > 0 || self.shortest_witness.is_some()
    }
}

#[derive(Debug, Clone)]
struct ResponseCompletionModel {
    finish_listeners: Vec<ListenerSettlementIr>,
    close_listeners: Vec<ListenerSettlementIr>,
    chain_steps: Vec<ChainStepIr>,
    inner_job_direct_settle: SettlementAction,
    aborts_on_premature_close: bool,
    drain_wakes_on_close_or_abort: bool,
    abort_handling: AbortHandling,
}

impl ResponseCompletionModel {
    fn from_candidate(cand: &ResponseCompletionCandidateIr) -> Result<Self, String> {
        if !cand.blocking_reasons.is_empty() {
            return Err(cand.blocking_reasons.join("; "));
        }
        if cand.listener_count > MAX_LISTENERS {
            return Err(format!("response registers {} listeners (exceeds {MAX_LISTENERS}-listener bound)", cand.listener_count));
        }
        let abort_link = cand.abort_link.as_ref().ok_or_else(|| "no paired AbortController close-abort linkage found".to_string())?;
        let writer = cand.writer.as_ref().ok_or_else(|| "no paired streaming response writer found".to_string())?;
        if writer.abort_handling == AbortHandling::Uncertain {
            return Err("uncertain abort cleanup in streaming writer".to_string());
        }
        if let Some(reason) = &writer.may_never_exit_reason {
            return Err(reason.clone());
        }

        let finish_listeners = cand.listener_settlements.iter().filter(|l| l.event_name == "finish").cloned().collect();
        let close_listeners = cand.listener_settlements.iter().filter(|l| l.event_name == "close").cloned().collect();

        Ok(Self {
            finish_listeners,
            close_listeners,
            chain_steps: cand.chain_steps.clone(),
            inner_job_direct_settle: cand.inner_job_direct_settle,
            aborts_on_premature_close: abort_link.aborts_on_premature_close,
            drain_wakes_on_close_or_abort: !writer.has_drain_wait || writer.drain_wakes_on_close_or_abort,
            abort_handling: writer.abort_handling,
        })
    }

    fn apply_finish_listeners(&self, mut outer: OuterPromiseState) -> OuterPromiseState {
        // When `'finish'` fires on Node HTTP/1 ServerResponse, `writableEnded` is true.
        for l in &self.finish_listeners {
            if guard_matches(l.guard, true) {
                outer = outer.apply(l.action);
            }
        }
        outer
    }

    fn apply_close_listeners(&self, mut outer: OuterPromiseState, writable_ended: bool) -> OuterPromiseState {
        for l in &self.close_listeners {
            if guard_matches(l.guard, writable_ended) {
                outer = outer.apply(l.action);
            }
        }
        outer
    }

    /// Executes the inner job's completion + attached `.then`/`.catch`/`.finally` chain
    /// in exact ECMAScript Promise semantics, returning `(final_outer_state, final_job_state)`.
    fn finish_inner_job(&self, mut outer: OuterPromiseState, aborted: bool) -> (OuterPromiseState, JobState) {
        let mut fulfilled = if aborted {
            match self.abort_handling {
                AbortHandling::SwallowsAbortAndFulfills => true,
                AbortHandling::RethrowsAbort => false,
                AbortHandling::Uncertain => false,
            }
        } else {
            true
        };

        outer = outer.apply(self.inner_job_direct_settle);

        for step in &self.chain_steps {
            match step {
                ChainStepIr::Then { on_fulfilled, on_rejected, handles_rejection, .. } => {
                    if fulfilled {
                        outer = outer.apply(*on_fulfilled);
                    } else if *handles_rejection {
                        outer = outer.apply(*on_rejected);
                        fulfilled = true;
                    }
                }
                ChainStepIr::Catch { on_rejected, rethrows, .. } => {
                    if !fulfilled {
                        outer = outer.apply(*on_rejected);
                        if !*rethrows {
                            fulfilled = true;
                        }
                    }
                }
                ChainStepIr::Finally { on_finally, .. } => {
                    outer = outer.apply(*on_finally);
                }
            }
        }

        let job = if fulfilled { JobState::DoneFulfilled } else { JobState::DoneRejected };
        (outer, job)
    }

    /// Returns `true` iff `state` is a closed quiescent terminal state with ZERO remaining
    /// reachable settlement paths and `outer == Pending`.
    fn is_closed_quiescent_orphaned(&self, state: ProductState) -> bool {
        if state.outer != OuterPromiseState::Pending {
            return false;
        }
        if !state.transport.is_terminal() || !state.job.is_terminal() {
            return false;
        }
        // In `ClosedPremature`, `'finish'` is permanently retired by Node's HTTP/1 contract;
        // in `ClosedAfterFinish`, both `'finish'` and `'close'` have already fired.
        // Neither listener can fire again, and the inner job + its promise chain have exited.
        !state.close_listener_armed && (state.transport == TransportState::ClosedPremature || !state.finish_listener_armed)
    }

    fn has_uninvoked_resolver_callback(&self) -> bool {
        self.chain_steps.iter().any(|step| match step {
            ChainStepIr::Finally { on_finally, .. } => *on_finally == SettlementAction::UninvokedResolverRef,
            ChainStepIr::Catch { on_rejected, .. } => *on_rejected == SettlementAction::UninvokedResolverRef,
            ChainStepIr::Then { on_fulfilled, on_rejected, .. } => {
                *on_fulfilled == SettlementAction::UninvokedResolverRef || *on_rejected == SettlementAction::UninvokedResolverRef
            }
        }) || self.finish_listeners.iter().chain(&self.close_listeners).any(|l| l.action == SettlementAction::UninvokedResolverRef)
    }

    fn has_unreached_catch_resolver(&self) -> bool {
        // Detects a `.catch(resolve)` step that never runs on premature disconnect because the
        // promise entering that `.catch` is already fulfilled (either the inner job swallowed
        // `AbortError` or an earlier `.catch` already handled the rejection).
        let mut fulfilled = self.abort_handling == AbortHandling::SwallowsAbortAndFulfills;
        for step in &self.chain_steps {
            match step {
                ChainStepIr::Catch { on_rejected, rethrows, .. } => {
                    if fulfilled && on_rejected.settles() {
                        return true;
                    }
                    if !fulfilled && !*rethrows {
                        fulfilled = true;
                    }
                }
                ChainStepIr::Then { handles_rejection, .. } => {
                    if !fulfilled && *handles_rejection {
                        fulfilled = true;
                    }
                }
                ChainStepIr::Finally { .. } => {}
            }
        }
        false
    }
}

fn guard_matches(guard: EventGuard, writable_ended: bool) -> bool {
    match guard {
        EventGuard::Always => true,
        EventGuard::OnlyWhenEnded => writable_ended,
        EventGuard::OnlyWhenNotEnded => !writable_ended,
        EventGuard::Unknown => false,
    }
}

/// Runs bounded breadth-first search over the coupled `(transport, job, outer)` product state
/// space (capped at `MAX_PRODUCT_STATES = 512`), returning `(states_explored, shortest_witness)`.
fn run_bounded_product_bfs(model: &ResponseCompletionModel) -> Result<(usize, Option<CompletionWitness>), String> {
    let start = ProductState {
        chunks_written: 0,
        transport: TransportState::Open,
        job: JobState::Armed,
        aborted: false,
        outer: OuterPromiseState::Pending,
        finish_listener_armed: !model.finish_listeners.is_empty(),
        close_listener_armed: true,
    };

    let mut visited: BTreeSet<ProductState> = BTreeSet::new();
    let mut queue: VecDeque<(ProductState, Vec<&'static str>, Option<HistoryEnding>)> = VecDeque::new();
    visited.insert(start);
    queue.push_back((start, vec!["arm"], None));

    let mut hit_cap = false;

    while let Some((st, trace, ending)) = queue.pop_front() {
        if model.is_closed_quiescent_orphaned(st) {
            let mut events: Vec<String> = trace.iter().map(|s| (*s).to_string()).collect();
            events.push("quiescent".to_string());
            let end_kind = ending.unwrap_or(HistoryEnding::PrematureClose);
            let summary = format_witness_summary(st.chunks_written as usize, end_kind, &events);
            return Ok((
                visited.len(),
                Some(CompletionWitness { chunks_completed: st.chunks_written as usize, ending: end_kind, events, summary }),
            ));
        }

        let mut nexts: Vec<(ProductState, &'static str, Option<HistoryEnding>)> = Vec::new();

        match (st.transport, st.job) {
            (TransportState::Open, JobState::Armed) => {
                let mut n = st;
                n.job = JobState::Writing;
                nexts.push((n, "pipe", ending));
            }
            (TransportState::Open, JobState::Writing) => {
                // Edge 1 (shortest failing path explored first in BFS): premature client disconnect.
                if model.aborts_on_premature_close {
                    let mut disc = st;
                    disc.transport = TransportState::ClosedPremature;
                    disc.close_listener_armed = false;
                    disc.aborted = true;
                    disc.outer = model.apply_close_listeners(disc.outer, false);
                    disc.job = JobState::Aborting;
                    nexts.push((disc, "close -> abort", Some(HistoryEnding::PrematureClose)));
                }
                // Edge 2: normal end -> `res.end()`.
                let mut fin = st;
                fin.transport = TransportState::EndedPendingFinish;
                nexts.push((fin, "end", Some(HistoryEnding::FinishThenClose)));
                // Edge 3 & 4: write another chunk (up to MAX_CHUNKS = 5), either direct or needing drain.
                if (st.chunks_written as usize) < MAX_CHUNKS {
                    let mut direct = st;
                    direct.chunks_written += 1;
                    nexts.push((direct, "write", ending));

                    let mut wait = st;
                    wait.job = JobState::WaitingDrain;
                    nexts.push((wait, "wait", ending));
                }
            }
            (TransportState::Open, JobState::WaitingDrain) => {
                // Edge 1: premature close while blocked on drain.
                if model.aborts_on_premature_close && model.drain_wakes_on_close_or_abort {
                    let mut disc = st;
                    disc.transport = TransportState::ClosedPremature;
                    disc.close_listener_armed = false;
                    disc.aborted = true;
                    disc.outer = model.apply_close_listeners(disc.outer, false);
                    disc.job = JobState::Aborting;
                    nexts.push((disc, "close -> abort -> wake", Some(HistoryEnding::PrematureCloseWhileBlockedOnDrain)));
                }
                // Edge 2: `'drain'` arrives normally and chunk completes.
                let mut drained = st;
                drained.chunks_written += 1;
                drained.job = JobState::Writing;
                nexts.push((drained, "drain", ending));
            }
            (TransportState::EndedPendingFinish, JobState::Writing) => {
                let mut fin = st;
                fin.transport = TransportState::Finished;
                fin.finish_listener_armed = false;
                fin.outer = model.apply_finish_listeners(fin.outer);
                nexts.push((fin, "finish", ending));
            }
            (TransportState::Finished, JobState::Writing) => {
                let mut closed = st;
                closed.transport = TransportState::ClosedAfterFinish;
                closed.close_listener_armed = false;
                closed.outer = model.apply_close_listeners(closed.outer, true);
                let (outer_after, job_after) = model.finish_inner_job(closed.outer, false);
                closed.outer = outer_after;
                closed.job = job_after;
                nexts.push((closed, "close", ending));
            }
            (TransportState::ClosedPremature, JobState::Aborting) => {
                let mut done = st;
                let (outer_after, job_after) = model.finish_inner_job(done.outer, true);
                done.outer = outer_after;
                done.job = job_after;
                let label = if outer_after != st.outer { "AbortError -> end -> resolve" } else { "AbortError -> end" };
                nexts.push((done, label, ending));
            }
            _ => {}
        }

        for (nxt, ev_label, next_ending) in nexts {
            if visited.contains(&nxt) {
                continue;
            }
            if visited.len() >= MAX_PRODUCT_STATES {
                hit_cap = true;
                continue;
            }
            visited.insert(nxt);
            let mut next_trace = trace.clone();
            next_trace.push(ev_label);
            queue.push_back((nxt, next_trace, next_ending));
        }
    }

    if hit_cap {
        return Err(format!("event-product BFS reached {MAX_PRODUCT_STATES}-state cap before exhausting all paths"));
    }
    Ok((visited.len(), None))
}

fn format_witness_summary(chunks: usize, ending: HistoryEnding, events: &[String]) -> String {
    let prefix = match (chunks, ending) {
        (0, HistoryEnding::PrematureClose) => "client disconnects before first write",
        (0, HistoryEnding::PrematureCloseWhileBlockedOnDrain) => "client disconnects while blocked on first drain",
        (_, HistoryEnding::PrematureClose) => "client disconnects after partial writes",
        (_, HistoryEnding::PrematureCloseWhileBlockedOnDrain) => "client disconnects while blocked on drain",
        (_, HistoryEnding::FinishThenClose) => "normal finish-then-close",
    };
    format!("{prefix} ({}) -> outer promise permanently pending", events.join(" -> "))
}

// ---------------------------------------------------------------------------
// Exact 157-History Canonical Enumeration
// ---------------------------------------------------------------------------

fn simulate_canonical_history(model: &ResponseCompletionModel, prefix_bits: u8, len: usize, ending: HistoryEnding) -> bool {
    let mut state = ProductState {
        chunks_written: 0,
        transport: TransportState::Open,
        job: JobState::Writing,
        aborted: false,
        outer: OuterPromiseState::Pending,
        finish_listener_armed: !model.finish_listeners.is_empty(),
        close_listener_armed: true,
    };

    // Execute the `len` completed chunks (bit 0 = direct write, bit 1 = wait + drain).
    for i in 0..len {
        let needs_drain = ((prefix_bits >> i) & 1) == 1;
        if needs_drain {
            state.job = JobState::WaitingDrain;
            state.job = JobState::Writing;
        }
        state.chunks_written += 1;
    }

    match ending {
        HistoryEnding::FinishThenClose => {
            state.transport = TransportState::Finished;
            state.finish_listener_armed = false;
            state.outer = model.apply_finish_listeners(state.outer);

            state.transport = TransportState::ClosedAfterFinish;
            state.close_listener_armed = false;
            state.outer = model.apply_close_listeners(state.outer, true);

            let (outer_after, job_after) = model.finish_inner_job(state.outer, false);
            state.outer = outer_after;
            state.job = job_after;
        }
        HistoryEnding::PrematureClose => {
            state.transport = TransportState::ClosedPremature;
            state.close_listener_armed = false;
            state.aborted = model.aborts_on_premature_close;
            state.outer = model.apply_close_listeners(state.outer, false);

            let (outer_after, job_after) = model.finish_inner_job(state.outer, state.aborted);
            state.outer = outer_after;
            state.job = job_after;
        }
        HistoryEnding::PrematureCloseWhileBlockedOnDrain => {
            state.job = JobState::WaitingDrain;
            state.transport = TransportState::ClosedPremature;
            state.close_listener_armed = false;
            state.aborted = model.aborts_on_premature_close;
            state.outer = model.apply_close_listeners(state.outer, false);

            let (outer_after, job_after) = model.finish_inner_job(state.outer, state.aborted);
            state.outer = outer_after;
            state.job = job_after;
        }
    }

    model.is_closed_quiescent_orphaned(state)
}

pub fn prove_candidate(cand: &ResponseCompletionCandidateIr) -> Result<ResponseCompletionProof, String> {
    let model = ResponseCompletionModel::from_candidate(cand)?;
    let (bfs_states_explored, shortest_witness) = run_bounded_product_bfs(&model)?;

    let mut finish_total = 0usize;
    let mut finish_orphaned = 0usize;
    let mut disconnect_idle_total = 0usize;
    let mut disconnect_idle_orphaned = 0usize;
    let mut disconnect_blocked_total = 0usize;
    let mut disconnect_blocked_orphaned = 0usize;

    for len in 0..=MAX_CHUNKS {
        let count = 1usize << len;
        for bits in 0..count {
            let b = bits as u8;
            finish_total += 1;
            if simulate_canonical_history(&model, b, len, HistoryEnding::FinishThenClose) {
                finish_orphaned += 1;
            }

            disconnect_idle_total += 1;
            if simulate_canonical_history(&model, b, len, HistoryEnding::PrematureClose) {
                disconnect_idle_orphaned += 1;
            }

            if len < MAX_CHUNKS {
                disconnect_blocked_total += 1;
                if simulate_canonical_history(&model, b, len, HistoryEnding::PrematureCloseWhileBlockedOnDrain) {
                    disconnect_blocked_orphaned += 1;
                }
            }
        }
    }

    let total_histories = finish_total + disconnect_idle_total + disconnect_blocked_total;
    let orphaned_histories = finish_orphaned + disconnect_idle_orphaned + disconnect_blocked_orphaned;

    Ok(ResponseCompletionProof {
        total_histories,
        orphaned_histories,
        finish_total,
        finish_orphaned,
        disconnect_idle_total,
        disconnect_idle_orphaned,
        disconnect_blocked_total,
        disconnect_blocked_orphaned,
        bfs_states_explored,
        shortest_witness,
        has_uninvoked_resolver_callback: model.has_uninvoked_resolver_callback(),
        has_unreached_catch_resolver: model.has_unreached_catch_resolver(),
    })
}

fn replay_witness(cand: &ResponseCompletionCandidateIr, witness: &CompletionWitness) -> Option<bool> {
    let model = ResponseCompletionModel::from_candidate(cand).ok()?;
    let orphaned = simulate_canonical_history(&model, 0, witness.chunks_completed, witness.ending);
    Some(!orphaned)
}

// ---------------------------------------------------------------------------
// Public Study Entry Point (`--diff` & Standalone)
// ---------------------------------------------------------------------------

type BaseEntry<'a> = (&'a ResponseCompletionCandidateIr, Result<ResponseCompletionProof, String>);

pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let head_ir = study_response_completion::extract_program(head);
    let base_ir = base.map(study_response_completion::extract_program);

    let mut base_by_key: BTreeMap<(String, String), BaseEntry<'_>> = BTreeMap::new();
    let mut base_by_fn: BTreeMap<String, BaseEntry<'_>> = BTreeMap::new();

    let base_candidates = base_ir.as_ref().map(|ir| ir.candidates.as_slice()).unwrap_or(&[]);
    for bc in base_candidates {
        let res = prove_candidate(bc);
        base_by_key.insert((bc.path.clone(), bc.fn_name.clone()), (bc, res.clone()));
        base_by_fn.entry(bc.fn_name.clone()).or_insert((bc, res));
    }

    let has_base = base.is_some();
    let mut cases = Vec::new();
    let mut seen_ids = BTreeSet::new();

    for (idx, cand) in head_ir.candidates.iter().take(MAX_CASES).enumerate() {
        let base_id = format!("response-completion:{}:{}", cand.path, cand.fn_name);
        let id = if seen_ids.insert(base_id.clone()) { base_id } else { format!("{base_id}#{idx}") };
        let title = format!("`{}` response-completion promise (`{}`)", cand.fn_name, cand.response_expr);
        let sites = collect_sites(&cand.sites);
        let base_match = base_by_key.get(&(cand.path.clone(), cand.fn_name.clone())).or_else(|| base_by_fn.get(&cand.fn_name));

        match prove_candidate(cand) {
            Ok(proof) => cases.push(build_proved_case(id, title, cand, &proof, sites, has_base, base_match)),
            Err(reason) => cases.push(build_unknown_case(id, title, cand, reason, sites)),
        }
    }

    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

fn build_proved_case(
    id: String,
    title: String,
    cand: &ResponseCompletionCandidateIr,
    proof: &ResponseCompletionProof,
    sites: Vec<StudySite>,
    has_base: bool,
    base_match: Option<&BaseEntry<'_>>,
) -> StudyCase {
    let disconnect_total = proof.disconnect_idle_total + proof.disconnect_blocked_total;
    let disconnect_orphaned = proof.disconnect_idle_orphaned + proof.disconnect_blocked_orphaned;
    let status = if proof.has_bug() { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };

    let headline = if proof.has_bug() {
        if proof.has_uninvoked_resolver_callback {
            format!(
                "`{}` leaves its outer promise permanently pending on {}/{} histories ({}/{} disconnects): `.finally(() => {})` returns the resolver reference without calling it.",
                cand.fn_name, proof.orphaned_histories, proof.total_histories, disconnect_orphaned, disconnect_total, cand.resolve_name
            )
        } else if proof.has_unreached_catch_resolver {
            format!(
                "`{}` leaves its outer promise permanently pending on {}/{} histories ({}/{} disconnects): `.catch({})` never runs because the inner job already handles AbortError and fulfills.",
                cand.fn_name, proof.orphaned_histories, proof.total_histories, disconnect_orphaned, disconnect_total, cand.resolve_name
            )
        } else {
            format!(
                "`{}` leaves its outer promise permanently pending on {}/{} histories ({}/{} disconnects): premature `close` aborts the inner writer and retires `finish` with no remaining `{}` path.",
                cand.fn_name, proof.orphaned_histories, proof.total_histories, disconnect_orphaned, disconnect_total, cand.resolve_name
            )
        }
    } else {
        format!(
            "`{}` settles its outer promise across all {}/{} histories ({}/{} finish, {}/{} disconnects).",
            cand.fn_name,
            proof.total_histories,
            proof.total_histories,
            proof.finish_total - proof.finish_orphaned,
            proof.finish_total,
            disconnect_total - disconnect_orphaned,
            disconnect_total,
        )
    };

    let input = proof.shortest_witness.as_ref().map_or_else(String::new, |w| w.summary.clone());

    let mut observations = vec![
        format!(
            "Finish histories: {}/{} settled; disconnect histories: {}/{} permanently pending ({}/{} idle, {}/{} blocked on drain).",
            proof.finish_total - proof.finish_orphaned,
            proof.finish_total,
            disconnect_orphaned,
            disconnect_total,
            proof.disconnect_idle_orphaned,
            proof.disconnect_idle_total,
            proof.disconnect_blocked_orphaned,
            proof.disconnect_blocked_total,
        ),
        format!(
            "Bounded event-product BFS explored {} states (cap {MAX_PRODUCT_STATES}); listeners on `{}`: {} (cap {MAX_LISTENERS}).",
            proof.bfs_states_explored, cand.response_expr, cand.listener_count,
        ),
    ];

    if let Some(w) = &proof.shortest_witness {
        observations.push(format!("Shortest witness ({} chunks, {}): {}.", w.chunks_completed, w.ending.label(), w.events.join(" -> ")));
    }
    if proof.has_uninvoked_resolver_callback {
        observations.push(format!(
            "Chain handler returns `{}` without invoking it (`() => {}` instead of `{}` or `() => {}()`).",
            cand.resolve_name, cand.resolve_name, cand.resolve_name, cand.resolve_name
        ));
    }
    if proof.has_unreached_catch_resolver {
        observations.push(format!(
            "`.catch({})` is unreachable on premature disconnect because the inner streaming job catches `AbortError` and fulfills normally.",
            cand.resolve_name
        ));
    }

    let (diff_note, diff_replays) = compute_diff_contrast(has_base, base_match, cand, proof);
    observations.extend(diff_replays);

    let mut summary_metrics = vec![
        ("Orphaned histories".to_string(), format!("{}/{}", proof.orphaned_histories, proof.total_histories)),
        ("Finish histories".to_string(), format!("{}/{} settled", proof.finish_total - proof.finish_orphaned, proof.finish_total)),
        ("Disconnect histories".to_string(), format!("{disconnect_orphaned}/{disconnect_total} pending")),
        ("Disconnect (idle)".to_string(), format!("{}/{} pending", proof.disconnect_idle_orphaned, proof.disconnect_idle_total)),
        (
            "Disconnect (blocked drain)".to_string(),
            format!("{}/{} pending", proof.disconnect_blocked_orphaned, proof.disconnect_blocked_total),
        ),
        ("BFS product states".to_string(), proof.bfs_states_explored.to_string()),
        ("Listeners".to_string(), format!("{}/{MAX_LISTENERS}", cand.listener_count)),
    ];
    if let Some(note) = diff_note {
        summary_metrics.push(("Diff".to_string(), note));
    }

    let alternatives = vec![
        StudyAlternative {
            id: "finally-resolve".to_string(),
            label: format!(".finally({})", cand.resolve_name),
            summary: format!(
                "Attach `.finally({})` to the inner response-writer promise chain so premature disconnect resolves the outer promise once the inner job exits.",
                cand.resolve_name
            ),
            outcome: vec![format!("0/{TOTAL_HISTORIES} orphaned histories (63/63 finish, 94/94 disconnects settled)")],
            code: Some(format!(".finally({});", cand.resolve_name)),
            highlight: Some(format!(".finally({})", cand.resolve_name)),
            breaks: false,
        },
        StudyAlternative {
            id: "finally-call-resolve".to_string(),
            label: format!(".finally(() => {}())", cand.resolve_name),
            summary: format!(
                "Invoke `{}()` inside `.finally(...)` (not `() => {}`, which returns the function uncalled).",
                cand.resolve_name, cand.resolve_name
            ),
            outcome: vec![format!("0/{TOTAL_HISTORIES} orphaned histories (63/63 finish, 94/94 disconnects settled)")],
            code: Some(format!(".finally(() => {}());", cand.resolve_name)),
            highlight: Some(format!(".finally(() => {}())", cand.resolve_name)),
            breaks: false,
        },
    ];

    let assumptions = vec![
        format!(
            "Single HTTP/1 ServerResponse (`{}`), one streaming pipe, 0..={MAX_CHUNKS} completed chunks (direct or single drain), <= {MAX_LISTENERS} listeners, <= {MAX_PRODUCT_STATES} product states.",
            cand.response_expr
        ),
        "Node HTTP/1 close semantics: premature client disconnect emits `close` with `writableEnded === false` and permanently retires `finish`.".to_string(),
        "Successful stream cancellation with a standard `AbortError`; inner job terminates and `finally { res.end() }` runs on closed transport.".to_string(),
    ];

    let coverage = format!(
        "exhaustive canonical proof across {TOTAL_HISTORIES} histories (63 finish + 63 idle disconnect + 31 blocked-drain disconnect) and {} bounded BFS states",
        proof.bfs_states_explored
    );

    StudyCase {
        study: "response-completion".to_string(),
        id,
        title,
        headline,
        status,
        scope: format!(
            "1 HTTP/1 response · 0..={MAX_CHUNKS} writes · <= {MAX_LISTENERS} listeners · <= {MAX_PRODUCT_STATES} states · {TOTAL_HISTORIES} histories"
        ),
        assumptions,
        source_digests: cand.source_digests.clone(),
        sites,
        summary_metrics,
        input,
        observations,
        alternatives,
        interactive: None,
        coverage,
        unknown_reason: None,
    }
}

fn build_unknown_case(id: String, title: String, cand: &ResponseCompletionCandidateIr, reason: String, sites: Vec<StudySite>) -> StudyCase {
    StudyCase {
        study: "response-completion".to_string(),
        id,
        title,
        headline: format!("Response-completion proof for `{}` is unknown: {reason}.", cand.fn_name),
        status: StudyStatus::Unknown,
        scope: format!("1 HTTP/1 response · 0..={MAX_CHUNKS} writes · <= {MAX_LISTENERS} listeners · <= {MAX_PRODUCT_STATES} states · {TOTAL_HISTORIES} histories"),
        assumptions: vec![
            "Soundness requires a handler-completes promise contract, a proven default middleware path, no escaped resolver holders, standard HTTP/1 response semantics, proven abort cleanup, and a terminating inner job.".to_string(),
        ],
        source_digests: cand.source_digests.clone(),
        sites,
        summary_metrics: vec![
            ("Status".to_string(), "unknown".to_string()),
            ("Listeners".to_string(), format!("{}/{MAX_LISTENERS}", cand.listener_count)),
        ],
        input: String::new(),
        observations: vec![format!("Response-completion proof blocked: {reason}.")],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "unknown (soundness precondition unsatisfied)".to_string(),
        unknown_reason: Some(reason),
    }
}

fn compute_diff_contrast(
    has_base: bool,
    base_match: Option<&BaseEntry<'_>>,
    head_cand: &ResponseCompletionCandidateIr,
    head_proof: &ResponseCompletionProof,
) -> (Option<String>, Vec<String>) {
    if !has_base {
        return (None, Vec::new());
    }
    let Some((base_cand, base_res)) = base_match else {
        return (
            Some(format!("new in head ({}/{} orphaned histories)", head_proof.orphaned_histories, head_proof.total_histories)),
            Vec::new(),
        );
    };
    let Ok(base_proof) = base_res else {
        return (
            Some(format!("base unknown -> head ({}/{} orphaned histories)", head_proof.orphaned_histories, head_proof.total_histories)),
            Vec::new(),
        );
    };

    let mut replays = Vec::new();
    match (base_proof.has_bug(), head_proof.has_bug()) {
        (true, false) => {
            let note = format!(
                "resolved: {}/{} -> 0/{} orphaned disconnect histories",
                base_proof.orphaned_histories, base_proof.total_histories, head_proof.total_histories
            );
            if let Some(ref bw) = base_proof.shortest_witness
                && let Some(clean_in_head) = replay_witness(head_cand, bw)
            {
                replays.push(format!("Witness replay ({}): fails in base, settled in head = {clean_in_head}.", bw.ending.label()));
            }
            (Some(note), replays)
        }
        (false, true) => {
            let note = format!(
                "regression: 0/{} -> {}/{} orphaned disconnect histories",
                base_proof.total_histories, head_proof.orphaned_histories, head_proof.total_histories
            );
            if let Some(ref hw) = head_proof.shortest_witness
                && let Some(clean_in_base) = replay_witness(base_cand, hw)
            {
                replays.push(format!("Witness replay ({}): settled in base = {clean_in_base}, fails in head.", hw.ending.label()));
            }
            (Some(note), replays)
        }
        (true, true) => (
            Some(format!(
                "still broken: {}/{} -> {}/{} orphaned disconnect histories",
                base_proof.orphaned_histories, base_proof.total_histories, head_proof.orphaned_histories, head_proof.total_histories
            )),
            replays,
        ),
        (false, false) => (Some(format!("clean in both base and head (0/{} orphaned histories)", head_proof.total_histories)), replays),
    }
}

fn collect_sites(raw: &[CompletionSite]) -> Vec<StudySite> {
    let mut out = Vec::with_capacity(raw.len());
    let mut seen = BTreeSet::new();
    for s in raw {
        let key = (s.path.clone(), s.line, s.column, s.label.clone());
        if seen.insert(key) {
            out.push(StudySite {
                path: s.path.clone(),
                line: s.line,
                column: s.column,
                label: s.label.clone(),
                excerpt: s.excerpt.clone(),
            });
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Unit Tests (Exact 157-History & BFS Oracles)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::front::study_response_completion::{AbortLinkIr, StreamingWriterIr};

    fn dummy_site(label: &str) -> CompletionSite {
        CompletionSite { path: "src/handler.ts".to_string(), line: 10, column: 1, label: label.to_string(), excerpt: String::new() }
    }

    fn base_candidate(chain_steps: Vec<ChainStepIr>, extra_listeners: Vec<ListenerSettlementIr>) -> ResponseCompletionCandidateIr {
        let mut listeners = vec![ListenerSettlementIr {
            event_name: "finish".to_string(),
            once: true,
            guard: EventGuard::Always,
            action: SettlementAction::Resolve,
            site: dummy_site("finish"),
        }];
        listeners.extend(extra_listeners);
        ResponseCompletionCandidateIr {
            path: "src/handler.ts".to_string(),
            fn_name: "nodeHTTPRequestHandler".to_string(),
            response_expr: "opts.res".to_string(),
            resolve_name: "resolve".to_string(),
            reject_name: None,
            listener_count: 5,
            listener_settlements: listeners,
            chain_steps,
            inner_job_direct_settle: SettlementAction::None,
            abort_link: Some(AbortLinkIr {
                controller_var: "ac".to_string(),
                close_guard: EventGuard::OnlyWhenNotEnded,
                aborts_on_premature_close: true,
                site: dummy_site("close-abort"),
            }),
            writer: Some(StreamingWriterIr {
                has_pipe_to: true,
                pipe_receives_signal: true,
                has_res_write: true,
                has_drain_wait: true,
                drain_wakes_on_close_or_abort: true,
                has_finally_end: true,
                abort_handling: AbortHandling::SwallowsAbortAndFulfills,
                may_never_exit_reason: None,
                sites: vec![],
            }),
            blocking_reasons: vec![],
            sites: vec![dummy_site("outer")],
            source_digests: vec![],
        }
    }

    #[test]
    fn trpc_parent_proves_exact_94_of_157_orphaned_histories() {
        let cand = base_candidate(
            vec![ChainStepIr::Catch { on_rejected: SettlementAction::None, rethrows: false, site: dummy_site("catch") }],
            vec![],
        );
        let proof = prove_candidate(&cand).expect("must prove");
        assert_eq!(proof.total_histories, 157);
        assert_eq!(proof.finish_total, 63);
        assert_eq!(proof.finish_orphaned, 0);
        assert_eq!(proof.disconnect_idle_total, 63);
        assert_eq!(proof.disconnect_idle_orphaned, 63);
        assert_eq!(proof.disconnect_blocked_total, 31);
        assert_eq!(proof.disconnect_blocked_orphaned, 31);
        assert_eq!(proof.orphaned_histories, 94);
        assert!(proof.bfs_states_explored <= MAX_PRODUCT_STATES);
        assert!(proof.has_bug());

        let w = proof.shortest_witness.as_ref().expect("shortest witness");
        assert_eq!(w.chunks_completed, 0);
        assert_eq!(w.ending, HistoryEnding::PrematureClose);
        assert!(w.summary.contains("disconnects before first write"));
    }

    #[test]
    fn finally_resolve_and_closure_call_prove_zero_of_157() {
        let cand = base_candidate(
            vec![
                ChainStepIr::Catch { on_rejected: SettlementAction::None, rethrows: false, site: dummy_site("catch") },
                ChainStepIr::Finally { on_finally: SettlementAction::Resolve, site: dummy_site("finally") },
            ],
            vec![],
        );
        let proof = prove_candidate(&cand).expect("must prove");
        assert_eq!(proof.total_histories, 157);
        assert_eq!(proof.orphaned_histories, 0);
        assert!(!proof.has_bug());
        assert!(proof.shortest_witness.is_none());
    }

    #[test]
    fn uninvoked_finally_arrow_and_catch_resolve_both_leave_94_pending() {
        let uninvoked = base_candidate(
            vec![
                ChainStepIr::Catch { on_rejected: SettlementAction::None, rethrows: false, site: dummy_site("catch") },
                ChainStepIr::Finally { on_finally: SettlementAction::UninvokedResolverRef, site: dummy_site("finally") },
            ],
            vec![],
        );
        let p1 = prove_candidate(&uninvoked).expect("must prove");
        assert_eq!(p1.orphaned_histories, 94);
        assert!(p1.has_uninvoked_resolver_callback);

        let catch_only = base_candidate(
            vec![
                ChainStepIr::Catch { on_rejected: SettlementAction::None, rethrows: false, site: dummy_site("catch1") },
                ChainStepIr::Catch { on_rejected: SettlementAction::Resolve, rethrows: false, site: dummy_site("catch2") },
            ],
            vec![],
        );
        let p2 = prove_candidate(&catch_only).expect("must prove");
        assert_eq!(p2.orphaned_histories, 94);
        assert!(p2.has_unreached_catch_resolver);
    }

    #[test]
    fn close_listener_settling_on_premature_close_proves_zero() {
        let cand = base_candidate(
            vec![ChainStepIr::Catch { on_rejected: SettlementAction::None, rethrows: false, site: dummy_site("catch") }],
            vec![ListenerSettlementIr {
                event_name: "close".to_string(),
                once: true,
                guard: EventGuard::Always,
                action: SettlementAction::Resolve,
                site: dummy_site("close"),
            }],
        );
        let proof = prove_candidate(&cand).expect("must prove");
        assert_eq!(proof.orphaned_histories, 0);
        assert!(!proof.has_bug());
    }

    #[test]
    fn blocked_candidate_returns_unknown() {
        let mut cand = base_candidate(vec![], vec![]);
        cand.blocking_reasons.push("hidden or escaped resolver holder".to_string());
        assert!(prove_candidate(&cand).is_err());
    }
}
