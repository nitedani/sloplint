//! Pure Rust Async Queue-Take vs Publication-Barrier Prover (`--study publication`).
//!
//! Models shared pending-work queue draining before `await` and post-await registry
//! publication using a bounded run-to-suspension schedule explorer (`<= 4` keys,
//! `<= 3` readers, `<= 2` batches, `<= 4,096` states) plus exhaustive 12-order
//! concurrent readiness permutations (2 leaders × 3! external completions) with
//! 12 serial and 12 empty-queue controls.

use super::order_flow::{self, Action, Kind, Trace, Value};
use crate::model::{FunctionId, Op, Program};
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum BatchWaitKind {
    /// `await Promise.all(...)` / `await Promise.allSettled(...)` followed by registry writes.
    AllSettledBeforePublish,
    /// `for (const item of batch) { await ...; publish(item) }` sequential per-item prepare+publish.
    PerItemSequential,
}

impl BatchWaitKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::AllSettledBeforePublish => "Promise.all batch wait before registry publish",
            Self::PerItemSequential => "per-item sequential await and registry publish",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CallerGateKind {
    /// `if (obj.queue.length)` / `if (obj.queue.length > 0)` / `if (obj.queue.size > 0)` / queue-only helper.
    QueueLengthOnly,
    /// `if (obj.queue.length || obj.barrierField)` or helper checking both queue and barrier.
    QueueOrBarrier { barrier_field: String },
    /// Unconditional `await obj.drain()` before primary lookup.
    UnconditionalAwait,
}

impl CallerGateKind {
    pub fn label(&self) -> String {
        match self {
            Self::QueueLengthOnly => "queue length only (skips drain when queue is already drained)".to_string(),
            Self::QueueOrBarrier { barrier_field } => format!("queue length OR in-flight barrier ({barrier_field})"),
            Self::UnconditionalAwait => "unconditional await on drain method".to_string(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FallbackRouteKind {
    /// Missed primary lookup leads to an async transport/fetch step followed by a second registry lookup.
    AsyncTransportWithSecondLookup { transport_site: StudySite, fallback_lookup_site: StudySite, wrapper_site: Option<StudySite> },
    /// Missed primary lookup leads directly to an original-resource fallback without a second registry lookup.
    DirectFallbackWithoutSecondLookup { fallback_site: StudySite },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PublicationProtocolIr {
    pub key: String,
    pub coordinator_name: String,
    pub coordinator_path: String,
    pub queue_field: String,
    pub drain_method: String,
    pub registry_name: String,
    pub batch_wait: BatchWaitKind,
    pub callee_barrier_field: Option<String>,
    pub caller_checks_matching_barrier: bool,
    pub callee_publishes_barrier: bool,
    pub callee_joins_inflight: bool,
    pub callee_chains_batches: bool,
    pub caller_name: String,
    pub caller_gate: CallerGateKind,
    pub primary_lookup_method: String,
    pub later_unconditional_wait: bool,
    pub fallback_route: FallbackRouteKind,
    pub drain_site: StudySite,
    pub publish_site: StudySite,
    pub barrier_site: Option<StudySite>,
    pub caller_gate_site: StudySite,
    pub primary_lookup_site: StudySite,
    pub source_digests: Vec<(String, String)>,
    pub unknown_reason: Option<String>,
}
const MAX_KEYS: usize = 4;
const MAX_READERS: usize = 3;
const MAX_BATCHES: usize = 2;
const MAX_STATES: usize = 4_096;
const TOTAL_ORDERS: usize = 12;

const WITNESS_HEADLINE: &str = "The second import can read the original module while its mock is still being registered.";

const READINESS_PERMS: [[usize; 3]; 6] = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];

// ---------------------------------------------------------------------------
// Core Protocol Model & Job Lifecycle
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum JobState {
    Queued,
    Taken,
    Prepared,
    Published,
    Failed,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum ReaderPhase {
    Start,
    AwaitingDrain(u8),
    AwaitingBarrier(u8),
    AwaitingFallbackTransport,
    DoneHitPrimary,
    DoneRecoveredFallback,
    DoneMissedFinal,
    DoneEmptyClean,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct ProtocolModel {
    batch_wait: BatchWaitKind,
    has_second_lookup: bool,
    caller_checks_matching_barrier: bool,
    caller_unconditional_wait: bool,
    callee_publishes_barrier: bool,
    callee_joins_inflight: bool,
    callee_chains_batches: bool,
    later_unconditional_wait: bool,
}

impl ProtocolModel {
    fn from_ir(proto: &PublicationProtocolIr) -> Self {
        let caller_unconditional_wait = matches!(proto.caller_gate, CallerGateKind::UnconditionalAwait);
        let has_second_lookup = matches!(proto.fallback_route, FallbackRouteKind::AsyncTransportWithSecondLookup { .. });
        Self {
            batch_wait: proto.batch_wait,
            has_second_lookup,
            caller_checks_matching_barrier: proto.caller_checks_matching_barrier,
            caller_unconditional_wait,
            callee_publishes_barrier: proto.callee_publishes_barrier,
            callee_joins_inflight: proto.callee_joins_inflight,
            callee_chains_batches: proto.callee_chains_batches,
            later_unconditional_wait: proto.later_unconditional_wait,
        }
    }

    /// Returns whether a follower arriving after `queue` is already empty blocks on the in-flight batch.
    fn follower_waits_on_inflight(&self, queue_non_empty: bool, inflight_active: bool) -> bool {
        if self.later_unconditional_wait && inflight_active && self.callee_publishes_barrier {
            return true;
        }
        let caller_enters = self.caller_unconditional_wait || queue_non_empty || (self.caller_checks_matching_barrier && inflight_active);
        if !caller_enters {
            return false;
        }
        queue_non_empty || (self.callee_joins_inflight && inflight_active)
    }
}

// ---------------------------------------------------------------------------
// Pass 1: Exhaustive 12-Order Readiness Matrix + Serial & Empty Controls
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct OrderOutcome {
    leader: usize,
    order: [usize; 3],
    primary_missed: bool,
    recovered_at_fallback: bool,
    final_missed: bool,
    steps: Vec<String>,
}

fn simulate_order(model: &ProtocolModel, leader: usize, order: [usize; 3], has_jobs: bool, serial: bool) -> OrderOutcome {
    let follower = 1 - leader;
    let mut jobs = if has_jobs { [JobState::Queued, JobState::Queued] } else { [JobState::Published, JobState::Published] };
    let mut queue: Vec<usize> = if has_jobs { vec![0, 1] } else { Vec::new() };
    let mut registry = [false; 2];
    let mut steps = Vec::new();

    // Leader runs to suspension.
    let batch = std::mem::take(&mut queue);
    let mut inflight_active = false;
    if !batch.is_empty() {
        for &k in &batch {
            jobs[k] = JobState::Taken;
        }
        inflight_active = model.callee_publishes_barrier;
        steps.push(format!(
            "R{leader} drains queue [k0, k1] -> queue=[] (k0, k1: Queued -> Taken; barrier={})",
            if inflight_active { "in-flight" } else { "none" }
        ));
    }

    // If serial control, leader finishes completely before follower starts.
    if serial && !batch.is_empty() {
        for &k in &batch {
            jobs[k] = JobState::Published;
            registry[k] = true;
        }
        inflight_active = false;
        steps.push("serial control: R0 completes and publishes [k0, k1] before R1 starts".to_string());
    }

    // Follower runs to suspension.
    let follower_waits = if serial || !has_jobs { false } else { model.follower_waits_on_inflight(!queue.is_empty(), inflight_active) };

    let mut follower_phase = if !has_jobs {
        ReaderPhase::DoneEmptyClean
    } else if serial {
        if registry[follower] { ReaderPhase::DoneHitPrimary } else { ReaderPhase::DoneMissedFinal }
    } else if follower_waits {
        steps.push(format!("R{follower} checks shared barrier and awaits in-flight batch"));
        ReaderPhase::AwaitingBarrier(0)
    } else {
        // Follower does not wait: primary lookup runs immediately while batch is in flight.
        if registry[follower] {
            ReaderPhase::DoneHitPrimary
        } else {
            steps.push(format!("R{follower} sees queue.length=0 (skips wait) -> primary lookup(k{follower}) MISS"));
            if model.has_second_lookup {
                steps.push(format!("R{follower} enters async fallback transport"));
                ReaderPhase::AwaitingFallbackTransport
            } else {
                steps.push(format!("R{follower} falls back directly without second lookup -> FINAL MISS"));
                ReaderPhase::DoneMissedFinal
            }
        }
    };

    let primary_missed = matches!(follower_phase, ReaderPhase::AwaitingFallbackTransport | ReaderPhase::DoneMissedFinal);
    let mut next_seq_idx = 0usize;

    // Replay external readiness events with run-to-suspension promise-job draining.
    for &ev in &order {
        if ev == 2 {
            if follower_phase == ReaderPhase::AwaitingFallbackTransport {
                if registry[follower] {
                    steps.push(format!("fallback transport finishes -> fallback lookup(k{follower}) RECOVERED"));
                    follower_phase = ReaderPhase::DoneRecoveredFallback;
                } else {
                    steps.push(format!("fallback transport finishes -> fallback lookup(k{follower}) MISS (returns original)"));
                    follower_phase = ReaderPhase::DoneMissedFinal;
                }
            }
            continue;
        }

        if !has_jobs || serial {
            continue;
        }

        // External resolution event for key `ev`.
        if jobs[ev] == JobState::Taken {
            jobs[ev] = JobState::Prepared;
            steps.push(format!("resolve(k{ev}) completes"));
        }

        match model.batch_wait {
            BatchWaitKind::AllSettledBeforePublish => {
                if !batch.is_empty() && batch.iter().all(|&k| jobs[k] == JobState::Prepared) {
                    for &k in &batch {
                        jobs[k] = JobState::Published;
                        registry[k] = true;
                    }
                    let late = follower_phase == ReaderPhase::DoneMissedFinal;
                    steps.push(if late {
                        "Promise.all finishes -> late publish([k0, k1]) after R's final lookup missed".to_string()
                    } else {
                        "Promise.all finishes -> publish([k0, k1]) to registry".to_string()
                    });
                    if follower_phase == ReaderPhase::AwaitingBarrier(0) {
                        follower_phase = if registry[follower] { ReaderPhase::DoneHitPrimary } else { ReaderPhase::DoneMissedFinal };
                        steps.push(format!("R{follower} resumes from barrier -> primary lookup(k{follower}) HIT"));
                    }
                }
            }
            BatchWaitKind::PerItemSequential => {
                while next_seq_idx < batch.len() && jobs[batch[next_seq_idx]] == JobState::Prepared {
                    let k = batch[next_seq_idx];
                    jobs[k] = JobState::Published;
                    registry[k] = true;
                    next_seq_idx += 1;
                    steps.push(format!("sequential publish(k{k}) to registry"));
                }
                if next_seq_idx == batch.len() && follower_phase == ReaderPhase::AwaitingBarrier(0) {
                    follower_phase = if registry[follower] { ReaderPhase::DoneHitPrimary } else { ReaderPhase::DoneMissedFinal };
                    steps.push(format!("R{follower} resumes from barrier -> primary lookup(k{follower}) HIT"));
                }
            }
        }
    }

    let recovered_at_fallback = follower_phase == ReaderPhase::DoneRecoveredFallback;
    let final_missed = follower_phase == ReaderPhase::DoneMissedFinal;

    OrderOutcome { leader, order, primary_missed, recovered_at_fallback, final_missed, steps }
}

// ---------------------------------------------------------------------------
// Pass 2: Bounded Deduplicated Run-to-Suspension BFS Explorer
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct BatchState {
    keys: Vec<u8>,
    next_seq_idx: usize,
    chained_pred: Option<u8>,
    completed: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct BfsState {
    n_keys: u8,
    n_readers: u8,
    jobs: [JobState; MAX_KEYS],
    queue: Vec<u8>,
    batches: Vec<BatchState>,
    in_flight: Option<u8>,
    registry_mask: u8,
    readers: [ReaderPhase; MAX_READERS],
    reader_keys: [u8; MAX_READERS],
    waiters: Vec<(u8, u8)>, // FIFO continuation order: (reader_idx, awaited_batch_id)
}

#[derive(Debug, Clone)]
struct BfsResult {
    explored_states: usize,
    bound_exhausted: bool,
    witness_steps: Option<Vec<String>>,
    two_batch_overwrite_witness: Option<Vec<String>>,
}

impl BfsState {
    fn has_final_miss(&self) -> bool {
        (0..self.n_readers as usize).any(|r| self.readers[r] == ReaderPhase::DoneMissedFinal)
    }

    /// Drains ready promise continuations in deterministic FIFO order (run-to-suspension).
    fn drain_continuations(&mut self, model: &ProtocolModel) {
        loop {
            let mut progressed = false;
            for bid in 0..self.batches.len() {
                if self.batches[bid].completed {
                    continue;
                }
                if let Some(pred) = self.batches[bid].chained_pred
                    && !self.batches[pred as usize].completed
                {
                    continue;
                }

                let batch_done = match model.batch_wait {
                    BatchWaitKind::AllSettledBeforePublish => {
                        let all_prep = self.batches[bid].keys.iter().all(|&k| self.jobs[k as usize] == JobState::Prepared);
                        if all_prep {
                            for &k in &self.batches[bid].keys {
                                self.jobs[k as usize] = JobState::Published;
                                self.registry_mask |= 1u8 << k;
                            }
                            true
                        } else {
                            false
                        }
                    }
                    BatchWaitKind::PerItemSequential => {
                        while self.batches[bid].next_seq_idx < self.batches[bid].keys.len() {
                            let k = self.batches[bid].keys[self.batches[bid].next_seq_idx] as usize;
                            if self.jobs[k] == JobState::Prepared {
                                self.jobs[k] = JobState::Published;
                                self.registry_mask |= 1u8 << k;
                                self.batches[bid].next_seq_idx += 1;
                                progressed = true;
                            } else {
                                break;
                            }
                        }
                        self.batches[bid].next_seq_idx == self.batches[bid].keys.len()
                    }
                };

                if batch_done {
                    self.batches[bid].completed = true;
                    if self.in_flight == Some(bid as u8) {
                        self.in_flight = None;
                    }
                    progressed = true;

                    // Resume leader of this batch.
                    for r in 0..self.n_readers as usize {
                        if self.readers[r] == ReaderPhase::AwaitingDrain(bid as u8) {
                            let rk = self.reader_keys[r];
                            self.readers[r] = if (self.registry_mask & (1u8 << rk)) != 0 {
                                ReaderPhase::DoneHitPrimary
                            } else if model.has_second_lookup {
                                ReaderPhase::AwaitingFallbackTransport
                            } else {
                                ReaderPhase::DoneMissedFinal
                            };
                        }
                    }

                    // Resume barrier waiters in FIFO continuation order.
                    let mut remaining = Vec::new();
                    for (r_idx, waited_bid) in std::mem::take(&mut self.waiters) {
                        if waited_bid == bid as u8 {
                            let r = r_idx as usize;
                            if self.readers[r] == ReaderPhase::AwaitingBarrier(waited_bid) {
                                let rk = self.reader_keys[r];
                                self.readers[r] = if (self.registry_mask & (1u8 << rk)) != 0 {
                                    ReaderPhase::DoneHitPrimary
                                } else if model.has_second_lookup {
                                    ReaderPhase::AwaitingFallbackTransport
                                } else {
                                    ReaderPhase::DoneMissedFinal
                                };
                            }
                        } else {
                            remaining.push((r_idx, waited_bid));
                        }
                    }
                    self.waiters = remaining;
                }
            }
            if !progressed {
                break;
            }
        }
    }

    fn reader_start_step(&self, r: usize, model: &ProtocolModel) -> Option<(BfsState, String)> {
        if self.readers[r] != ReaderPhase::Start {
            return None;
        }
        let mut next = self.clone();
        let rk = next.reader_keys[r];

        if !next.queue.is_empty() && next.batches.len() < MAX_BATCHES {
            // Reader drains the FIFO queue into a new batch.
            let taken = std::mem::take(&mut next.queue);
            let bid = next.batches.len() as u8;
            for &k in &taken {
                next.jobs[k as usize] = JobState::Taken;
            }
            let pred = if model.callee_chains_batches { next.in_flight } else { None };
            next.batches.push(BatchState { keys: taken.clone(), next_seq_idx: 0, chained_pred: pred, completed: false });
            if model.callee_publishes_barrier {
                next.in_flight = Some(bid);
            }
            next.readers[r] = ReaderPhase::AwaitingDrain(bid);
            let desc = format!("R{r}(k{rk}) drains queue {taken:?} into batch#{bid}");
            return Some((next, desc));
        }

        let inflight_bid = next.in_flight;
        let waits = model.follower_waits_on_inflight(false, inflight_bid.is_some());
        if waits && let Some(bid) = inflight_bid {
            next.readers[r] = ReaderPhase::AwaitingBarrier(bid);
            next.waiters.push((r as u8, bid));
            let desc = format!("R{r}(k{rk}) awaits in-flight barrier batch#{bid}");
            return Some((next, desc));
        }

        // Immediate primary lookup.
        if (next.registry_mask & (1u8 << rk)) != 0 {
            next.readers[r] = ReaderPhase::DoneHitPrimary;
            let desc = format!("R{r}(k{rk}) hits primary lookup");
            return Some((next, desc));
        }
        if model.has_second_lookup {
            next.readers[r] = ReaderPhase::AwaitingFallbackTransport;
            let desc = format!("R{r}(k{rk}) misses primary lookup -> enters fallback transport");
            Some((next, desc))
        } else {
            next.readers[r] = ReaderPhase::DoneMissedFinal;
            let desc = format!("R{r}(k{rk}) misses primary lookup -> direct fallback miss");
            Some((next, desc))
        }
    }
}

fn explore_bfs_single_batch(model: &ProtocolModel) -> (usize, bool, Option<Vec<String>>) {
    let mut visited: BTreeMap<BfsState, Option<(BfsState, String)>> = BTreeMap::new();
    let mut queue = VecDeque::new();

    for leader in 0..2u8 {
        let init = BfsState {
            n_keys: 2,
            n_readers: 2,
            jobs: [JobState::Queued, JobState::Queued, JobState::Published, JobState::Published],
            queue: vec![0, 1],
            batches: Vec::new(),
            in_flight: None,
            registry_mask: 0,
            readers: [ReaderPhase::Start, ReaderPhase::Start, ReaderPhase::DoneEmptyClean],
            reader_keys: [0, 1, 0],
            waiters: Vec::new(),
        };
        if let Some((after_leader, step0)) = init.reader_start_step(leader as usize, model)
            && visited.insert(after_leader.clone(), Some((init.clone(), step0))).is_none()
        {
            visited.entry(init).or_insert(None);
            queue.push_back(after_leader);
        }
    }

    run_bfs_loop(model, &mut visited, &mut queue)
}

fn explore_bfs_two_batch(model: &ProtocolModel) -> (usize, bool, Option<Vec<String>>) {
    // 2 batches, 2 keys {k0, k1}, 3 readers {R0(k0), R1(k1), R2(k0)}:
    // R0 drains batch 0 [k0]; k1 arrives in queue; R1 drains batch 1 [k1]; R2 arrives wanting k0!
    let mut visited: BTreeMap<BfsState, Option<(BfsState, String)>> = BTreeMap::new();
    let mut queue = VecDeque::new();

    let init = BfsState {
        n_keys: 2,
        n_readers: 3,
        jobs: [JobState::Queued, JobState::Queued, JobState::Published, JobState::Published],
        queue: vec![0],
        batches: Vec::new(),
        in_flight: None,
        registry_mask: 0,
        readers: [ReaderPhase::Start, ReaderPhase::Start, ReaderPhase::Start],
        reader_keys: [0, 1, 0],
        waiters: Vec::new(),
    };
    if let Some((mut after_r0, step0)) = init.reader_start_step(0, model) {
        // Enqueue k1 while batch 0 is in flight.
        after_r0.queue.push(1);
        if let Some((after_r1, step1)) = after_r0.reader_start_step(1, model) {
            visited.insert(init.clone(), None);
            visited.insert(after_r0.clone(), Some((init, step0)));
            visited.insert(after_r1.clone(), Some((after_r0, format!("enqueue(k1); {step1}"))));
            queue.push_back(after_r1);
        }
    }

    run_bfs_loop(model, &mut visited, &mut queue)
}

fn run_bfs_loop(
    model: &ProtocolModel,
    visited: &mut BTreeMap<BfsState, Option<(BfsState, String)>>,
    queue: &mut VecDeque<BfsState>,
) -> (usize, bool, Option<Vec<String>>) {
    let mut witness: Option<Vec<String>> = None;
    let mut bound_exhausted = false;

    while let Some(state) = queue.pop_front() {
        if state.has_final_miss() {
            if witness.is_none() {
                witness = Some(reconstruct_chain(visited, &state));
            }
            continue;
        }
        if visited.len() >= MAX_STATES {
            bound_exhausted = true;
            break;
        }

        let mut next_edges: Vec<(BfsState, String)> = Vec::new();

        // 1. Any reader still at `Start` may arrive.
        for r in 0..state.n_readers as usize {
            if let Some(edge) = state.reader_start_step(r, model) {
                next_edges.push(edge);
            }
        }

        // 2. Branch on independent external key resolutions.
        for k in 0..state.n_keys as usize {
            if state.jobs[k] == JobState::Taken {
                let mut next = state.clone();
                next.jobs[k] = JobState::Prepared;
                next.drain_continuations(model);
                next_edges.push((next, format!("resolve(k{k}) completes")));
            }
        }

        // 3. Branch on independent fallback transport completions.
        for r in 0..state.n_readers as usize {
            if state.readers[r] == ReaderPhase::AwaitingFallbackTransport {
                let mut next = state.clone();
                let rk = next.reader_keys[r];
                if (next.registry_mask & (1u8 << rk)) != 0 {
                    next.readers[r] = ReaderPhase::DoneRecoveredFallback;
                    next_edges.push((next, format!("fallback transport(R{r}) -> fallback lookup(k{rk}) RECOVERED")));
                } else {
                    next.readers[r] = ReaderPhase::DoneMissedFinal;
                    next_edges.push((next, format!("fallback transport(R{r}) -> fallback lookup(k{rk}) MISS")));
                }
            }
        }

        for (next_state, label) in next_edges {
            if visited.contains_key(&next_state) {
                continue;
            }
            if visited.len() >= MAX_STATES {
                bound_exhausted = true;
                break;
            }
            visited.insert(next_state.clone(), Some((state.clone(), label)));
            queue.push_back(next_state);
        }
    }

    (visited.len(), bound_exhausted, witness)
}

fn reconstruct_chain(visited: &BTreeMap<BfsState, Option<(BfsState, String)>>, goal: &BfsState) -> Vec<String> {
    let mut rev = Vec::new();
    let mut cur = goal;
    while let Some(Some((prev, step))) = visited.get(cur) {
        rev.push(step.clone());
        cur = prev;
    }
    rev.reverse();
    rev
}

fn run_bfs_exploration(model: &ProtocolModel) -> BfsResult {
    let (s1, ex1, w1) = explore_bfs_single_batch(model);
    let (s2, ex2, w2) = explore_bfs_two_batch(model);
    BfsResult {
        explored_states: s1 + s2,
        bound_exhausted: (ex1 && w1.is_none()) || (ex2 && w2.is_none()),
        witness_steps: w1,
        two_batch_overwrite_witness: w2,
    }
}

// ---------------------------------------------------------------------------
// Complete Proof Engine
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct PublicationProof {
    primary_misses: usize,
    fallback_recoveries: usize,
    final_misses: usize,
    serial_clean: usize,
    empty_clean: usize,
    bfs_states: usize,
    bfs_bound_exhausted: bool,
    witness_order: Option<OrderOutcome>,
    recovery_order: Option<OrderOutcome>,
    bfs_witness_steps: Option<Vec<String>>,
    two_batch_witness_steps: Option<Vec<String>>,
}

impl PublicationProof {
    fn has_bug(&self) -> bool {
        self.final_misses > 0 || self.two_batch_witness_steps.is_some()
    }
}

fn prove_model(model: &ProtocolModel) -> PublicationProof {
    let mut primary_misses = 0usize;
    let mut fallback_recoveries = 0usize;
    let mut final_misses = 0usize;
    let mut serial_clean = 0usize;
    let mut empty_clean = 0usize;
    let mut preferred_witness: Option<OrderOutcome> = None;
    let mut fallback_witness: Option<OrderOutcome> = None;
    let mut recovery_order: Option<OrderOutcome> = None;

    for leader in 0..2 {
        for &order in &READINESS_PERMS {
            let outcome = simulate_order(model, leader, order, true, false);
            if outcome.primary_missed {
                primary_misses += 1;
            }
            if outcome.recovered_at_fallback {
                fallback_recoveries += 1;
                if recovery_order.is_none() {
                    recovery_order = Some(outcome.clone());
                }
            }
            if outcome.final_missed {
                final_misses += 1;
                // Prefer the canonical fast-key-first interleaving: follower key resolves,
                // follower finishes fallback lookup and misses, leader key resolves late.
                let follower = 1 - leader;
                if leader == 0 && order == [follower, 2, leader] {
                    preferred_witness = Some(outcome.clone());
                } else if fallback_witness.is_none() {
                    fallback_witness = Some(outcome.clone());
                }
            }

            let serial = simulate_order(model, leader, order, true, true);
            if !serial.final_missed {
                serial_clean += 1;
            }
            let empty = simulate_order(model, leader, order, false, false);
            if !empty.final_missed {
                empty_clean += 1;
            }
        }
    }

    let bfs = run_bfs_exploration(model);

    PublicationProof {
        primary_misses,
        fallback_recoveries,
        final_misses,
        serial_clean,
        empty_clean,
        bfs_states: bfs.explored_states,
        bfs_bound_exhausted: bfs.bound_exhausted,
        witness_order: preferred_witness.or(fallback_witness),
        recovery_order,
        bfs_witness_steps: bfs.witness_steps,
        two_batch_witness_steps: if final_misses == 0 { bfs.two_batch_overwrite_witness } else { None },
    }
}

fn extract_program(p: &Program) -> Vec<PublicationProtocolIr> {
    use rayon::prelude::*;
    let ids: Vec<FunctionId> = order_flow::functions(p)
        .filter_map(|(id, body)| {
            (body.ops.iter().any(|op| matches!(op, Op::Await { .. })) && p.function(id).calls.len() >= 2).then_some(id)
        })
        .collect();
    ids.into_par_iter()
        .flat_map(|id| {
            let mut local = vec![];
            let mut t = Trace::expanded(p);
            let run = t.run(id, None, &[]);
            for (joined, promise) in t.awaits(run.events.clone()) {
                let Kind::Call(gate) = t.values[t.resolve(promise)] else { continue };
                let c = t.events[gate].call().unwrap();
                if t.events[joined].depth() != 0 || c.target.is_none() || c.end > joined {
                    continue;
                }
                if let Some(proto) = protocol(&t, id, gate, joined) {
                    local.push(proto);
                }
            }
            local
        })
        .collect()
}

fn transfer(t: &Trace, at: usize) -> Option<Value> {
    match &t.events[at].action {
        Action::Call(c)
            if c.target.is_none()
                && (c.name == "clear" || c.name == "splice" && c.args.first().is_some_and(|&a| matches!(t.values[a], Kind::Zero))) =>
        {
            c.receiver
        }
        Action::Write { cell, value } => match (t.values[*cell], t.values[*value]) {
            (Kind::Field(base, "length"), Kind::Zero) => Some(base),
            (_, Kind::Array(Some(0))) => Some(*cell),
            _ => None,
        },
        _ => None,
    }
}

fn protocol(t: &Trace, id: FunctionId, gate: usize, joined: usize) -> Option<PublicationProtocolIr> {
    let p = t.p;
    let drain = t.events[gate].call()?;
    let coordinator = drain.target?;
    let (take, queue) = (gate + 1..drain.end).find_map(|i| Some((i, transfer(t, i)?)))?;
    let (wait, work) = t.awaits(take + 1..drain.end).find(|&(i, v)| t.depends_on(v, queue, i))?;
    let stores: Vec<_> = t
        .calls(wait + 1..drain.end)
        .filter_map(|(i, c)| (c.target.is_none() && matches!(c.name, "set" | "add") && !c.args.is_empty()).then_some((i, c.receiver?)))
        .collect();
    let lookup = |c: &order_flow::Call| {
        c.target.is_none() && matches!(c.name, "get" | "has") && stores.iter().any(|&(_, store)| c.receiver == Some(store))
    };
    let end = t.events.len();
    let (primary, read) = t.calls(joined + 1..end).find(|(_, c)| lookup(c))?;
    let &(publish, store) = stores.iter().find(|&&(_, store)| read.receiver == Some(store))?;
    let miss = (primary + 1..end).find(|&i| matches!(t.events[i].action,Action::Branch{value,..} if t.same(value,read.result)))?;
    let (fallback, _) = t.calls(miss + 1..end).find(|(i, c)| {
        !lookup(c)
            && c.receiver != Some(read.result)
            && c.callee != Some(read.result)
            && !t.events[*i].guards.iter().any(|&(v, holds)| holds && t.same(v, read.result))
    })?;
    let later = t.calls(fallback + 1..end).find(|(_, c)| lookup(c));
    let fallback_route = if let Some((second, _)) = later
        && let Some((transport, _)) = t.awaits(fallback + 1..second).next()
    {
        FallbackRouteKind::AsyncTransportWithSecondLookup {
            transport_site: t.events[transport].site(p, "Await fallback transport"),
            fallback_lookup_site: t.events[second].site(p, "Retry published lookup"),
            wrapper_site: Some(t.events[fallback].site(p, "Fallback after miss")),
        }
    } else {
        FallbackRouteKind::DirectFallbackWithoutSecondLookup { fallback_site: t.events[fallback].site(p, "Fallback after miss") }
    };
    let barrier = t.writes(take + 1..drain.end).find(|&(_, cell, v)| {
        if !matches!(t.values[cell], Kind::Field(..)) && !matches!(t.values[queue], Kind::Unknown) {
            return false;
        }
        let mut value = t.resolve(v);
        while let Kind::Call(i) = t.values[value] {
            let call = t.events[i].call().unwrap();
            if i < publish && call.end > publish {
                return true;
            }
            if call.name != "finally" {
                break;
            }
            let Some(recv) = call.receiver else { break };
            value = recv;
        }
        false
    });
    let gates: Vec<_> = (0..gate)
        .filter_map(|i| {
            let event = &t.events[i];
            let Action::Branch { value, then, otherwise } = event.action else { return None };
            (event.id() == id && [then, otherwise].contains(&t.events[gate].block())).then_some(value)
        })
        .collect();
    let checks_queue =
        gates.iter().any(|&v| t.depends_on(v, queue, gate)) || t.events[gate].guards.iter().any(|&(v, _)| t.depends_on(v, queue, gate));
    let other = gates.iter().find(|&&v| !t.depends_on(v, queue, gate));
    let caller_gate = if !checks_queue {
        if !gates.is_empty() || !t.events[gate].guards.is_empty() {
            return None;
        }
        CallerGateKind::UnconditionalAwait
    } else if let Some(&v) = other {
        CallerGateKind::QueueOrBarrier { barrier_field: t.label(v).into() }
    } else {
        CallerGateKind::QueueLengthOnly
    };
    let joins = barrier.is_some_and(|(write, cell, _)| {
        t.awaits(gate + 1..drain.end)
            .any(|(i, v)| t.cell(v) == cell && (i < take || i > write && t.events[i].guards.len() <= t.events[gate].guards.len()))
            || drain.returned.is_some_and(|v| t.cell(v) == cell)
    });
    let chains = barrier.is_some_and(|(_, cell, _)| t.awaits(gate + 1..publish).any(|(_, v)| t.cell(v) == cell));
    let later_unconditional_wait =
        barrier.is_some_and(|(_, cell, _)| t.awaits(joined + 1..primary).any(|(i, v)| t.cell(v) == cell && t.events[i].guards.is_empty()));
    let wait_event = &t.events[wait];
    let body = crate::program::places::Body::Function(wait_event.id()).flow(p)?;
    let recovers = body.blocks[wait_event.block() as usize].unwind.is_some_and(|handler| {
        body.handlers.iter().any(|&(block, _)| block == handler)
            && !matches!(body.blocks[handler as usize].term, crate::model::Term::Throw(_))
    });
    let batch_wait = match t.values[t.resolve(work)] {
        Kind::Call(i) if t.events[i].call().is_some_and(|c| matches!(c.name, "all" | "allSettled")) => {
            BatchWaitKind::AllSettledBeforePublish
        }
        _ => BatchWaitKind::PerItemSequential,
    };
    let mut proto = PublicationProtocolIr {
        key: format!("{}:{}:{}", p.function_path(id), p.function(id).anchor, p.function(coordinator).anchor),
        coordinator_name: p.function(coordinator).class.clone().unwrap_or_else(|| order_flow::name(p, coordinator).into()),
        coordinator_path: p.function_path(coordinator).to_string(),
        queue_field: t.label(queue).into(),
        drain_method: order_flow::name(p, coordinator).into(),
        registry_name: t.label(store).into(),
        batch_wait,
        callee_barrier_field: barrier.map(|(_, cell, _)| t.label(cell).into()),
        caller_checks_matching_barrier: barrier.is_some_and(|(_, cell, _)| gates.iter().any(|&v| t.cell(v) == cell)),
        callee_publishes_barrier: barrier.is_some(),
        callee_joins_inflight: joins,
        callee_chains_batches: chains,
        caller_name: order_flow::name(p, id).into(),
        caller_gate,
        primary_lookup_method: read.name.into(),
        later_unconditional_wait,
        fallback_route,
        drain_site: t.events[take].site(p, "Take pending work"),
        publish_site: t.events[publish].site(p, "Publish after await"),
        barrier_site: barrier.map(|(i, _, _)| t.events[i].site(p, "Publish in-flight barrier")),
        caller_gate_site: t.events[gate].site(p, "Await registration"),
        primary_lookup_site: t.events[primary].site(p, "Primary lookup"),
        source_digests: vec![],
        unknown_reason: recovers.then(|| "unknown rejection recovery before publication".into()),
    };
    proto.source_digests = order_flow::digests(p, &collect_sites(&proto));
    Some(proto)
}

// ---------------------------------------------------------------------------
// Public Entry Point & StudyCase Builder
// ---------------------------------------------------------------------------

/// Runs the `--study publication` prover against `head` (and optional `base` for `--diff`).
pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let mut proofs = BTreeMap::new();
    let head_ir = extract_program(head);
    if head_ir.is_empty() {
        return Vec::new();
    }

    let base_ir = base.map(extract_program);
    let mut base_by_key: BTreeMap<String, (&PublicationProtocolIr, Option<PublicationProof>)> = BTreeMap::new();
    let mut base_by_drain: BTreeMap<(String, String), (&PublicationProtocolIr, Option<PublicationProof>)> = BTreeMap::new();
    if let Some(bir) = &base_ir {
        for bp in bir {
            let bp_proof = if bp.unknown_reason.is_none() { Some(cached_proof(&mut proofs, ProtocolModel::from_ir(bp))) } else { None };
            base_by_key.insert(bp.key.clone(), (bp, bp_proof.clone()));
            base_by_drain.insert((bp.coordinator_path.clone(), bp.drain_method.clone()), (bp, bp_proof));
        }
    }

    let mut used_ids = BTreeSet::new();
    let mut cases = Vec::new();
    for proto in head_ir.iter() {
        let proof = if proto.unknown_reason.is_none() { Some(cached_proof(&mut proofs, ProtocolModel::from_ir(proto))) } else { None };
        let base_match =
            base_by_key.get(&proto.key).or_else(|| base_by_drain.get(&(proto.coordinator_path.clone(), proto.drain_method.clone())));
        cases.push(build_case(&mut proofs, proto, proof.as_ref(), base.is_some(), base_match, &mut used_ids));
    }
    cases
}

fn build_case(
    proofs: &mut BTreeMap<ProtocolModel, PublicationProof>,
    proto: &PublicationProtocolIr,
    proof: Option<&PublicationProof>,
    has_base: bool,
    base_match: Option<&(&PublicationProtocolIr, Option<PublicationProof>)>,
    used_ids: &mut BTreeSet<String>,
) -> StudyCase {
    let base_id = format!("publication:{}:{:05}:{:04}", proto.coordinator_path, proto.drain_site.line, proto.drain_site.column);
    let mut id = base_id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{base_id}-{suffix}");
        suffix += 1;
    }

    let sites = collect_sites(proto);
    let title = format!("Async publication barrier in {}.{} -> {}", proto.coordinator_name, proto.drain_method, proto.caller_name);
    let scope = format!(
        "<= {MAX_KEYS} keys, <= {MAX_READERS} readers, <= {MAX_BATCHES} batches, <= {MAX_STATES} states; 2 leaders × 3! = {TOTAL_ORDERS} readiness orders + {TOTAL_ORDERS} serial + {TOTAL_ORDERS} empty-queue controls"
    );
    let assumptions = vec![
        "Shared registry instance across concurrent readers".to_string(),
        "Distinct queued keys with FIFO drain order".to_string(),
        "Successful async preparations without unhandled rejections".to_string(),
        "Run-to-suspension promise-job draining between independent external readiness events".to_string(),
    ];

    if let Some(reason) = &proto.unknown_reason {
        return build_unknown_case(id, title, scope, assumptions, proto, sites, reason.clone());
    }
    let Some(proof) = proof else {
        return build_unknown_case(id, title, scope, assumptions, proto, sites, "protocol could not be statically resolved".to_string());
    };
    if proof.bfs_bound_exhausted && !proof.has_bug() {
        return build_unknown_case(
            id,
            title,
            scope,
            assumptions,
            proto,
            sites,
            format!("state bound of {MAX_STATES} states exhausted before establishing absence of a witness"),
        );
    }

    let status = if proof.has_bug() { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };
    let headline = if proof.has_bug() {
        WITNESS_HEADLINE.to_string()
    } else {
        format!(
            "The shared publication barrier blocks concurrent imports until registration finishes (0/{TOTAL_ORDERS} final-lookup misses)."
        )
    };

    let diff_note = compute_diff_note(has_base, base_match, proof);

    let mut summary_metrics = vec![
        ("Final lookup misses".to_string(), format!("{}/{TOTAL_ORDERS}", proof.final_misses)),
        ("Primary lookup misses".to_string(), format!("{}/{TOTAL_ORDERS}", proof.primary_misses)),
        ("Fallback recoveries".to_string(), format!("{}/{TOTAL_ORDERS}", proof.fallback_recoveries)),
        ("Serial controls".to_string(), format!("{}/{TOTAL_ORDERS} clean", proof.serial_clean)),
        ("Empty-queue controls".to_string(), format!("{}/{TOTAL_ORDERS} clean", proof.empty_clean)),
        ("States explored".to_string(), format!("{} (bound {MAX_STATES})", proof.bfs_states)),
    ];
    if let Some(note) = &diff_note {
        summary_metrics.push(("Diff contrast".to_string(), note.clone()));
    }

    let input = format_witness_input(proto, proof);
    let observations = build_observations(proto, proof, diff_note.as_deref());
    let alternatives = build_alternatives(proofs, proto);
    let coverage = format!(
        "Exhaustive over {TOTAL_ORDERS} concurrent readiness orders, {TOTAL_ORDERS} serial controls, {TOTAL_ORDERS} empty-queue controls, and {} deduplicated BFS states",
        proof.bfs_states
    );

    StudyCase {
        study: "publication".to_string(),
        id,
        title,
        headline,
        status,
        scope,
        assumptions,
        source_digests: proto.source_digests.clone(),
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

fn build_unknown_case(
    id: String,
    title: String,
    scope: String,
    assumptions: Vec<String>,
    proto: &PublicationProtocolIr,
    sites: Vec<StudySite>,
    reason: String,
) -> StudyCase {
    StudyCase {
        study: "publication".to_string(),
        id,
        title,
        headline: "Publication barrier could not be verified within scope.".to_string(),
        status: StudyStatus::Unknown,
        scope,
        assumptions,
        source_digests: proto.source_digests.clone(),
        sites,
        summary_metrics: vec![("Status".to_string(), "unknown".to_string())],
        input: format!("{}.{} / queue `{}`", proto.coordinator_name, proto.drain_method, proto.queue_field),
        observations: vec![format!("Unresolved premise: {reason}")],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "Stopped before proving publication safety because a premise was unresolved or the state bound was reached.".to_string(),
        unknown_reason: Some(reason),
    }
}

fn collect_sites(proto: &PublicationProtocolIr) -> Vec<StudySite> {
    let mut sites = vec![proto.drain_site.clone(), proto.publish_site.clone()];
    if let Some(bs) = &proto.barrier_site {
        sites.push(bs.clone());
    }
    sites.push(proto.caller_gate_site.clone());
    sites.push(proto.primary_lookup_site.clone());
    match &proto.fallback_route {
        FallbackRouteKind::AsyncTransportWithSecondLookup { transport_site, fallback_lookup_site, wrapper_site, .. } => {
            sites.push(transport_site.clone());
            sites.push(fallback_lookup_site.clone());
            if let Some(ws) = wrapper_site {
                sites.push(ws.clone());
            }
        }
        FallbackRouteKind::DirectFallbackWithoutSecondLookup { fallback_site } => {
            sites.push(fallback_site.clone());
        }
    }
    sites
}

fn format_event_name(ev: usize, follower: usize) -> String {
    if ev == 2 { format!("transport(R{follower})") } else { format!("resolve(k{ev})") }
}

fn format_witness_input(proto: &PublicationProtocolIr, proof: &PublicationProof) -> String {
    if let Some(w) = &proof.witness_order {
        let follower = 1 - w.leader;
        let ord: Vec<String> = w.order.iter().map(|&e| format_event_name(e, follower)).collect();
        format!(
            "leader=R{}(k{}), follower=R{}(k{}), order=[{}] | queue `{}` drained before await -> primary `{}` miss -> fallback miss -> late publish",
            w.leader,
            w.leader,
            follower,
            follower,
            ord.join(" -> "),
            proto.queue_field,
            proto.primary_lookup_method,
        )
    } else if let Some(steps) = &proof.two_batch_witness_steps {
        format!("2-batch barrier overwrite: {}", steps.join(" -> "))
    } else {
        format!("2 leaders × 6 readiness orders ({TOTAL_ORDERS}) + {TOTAL_ORDERS} serial + {TOTAL_ORDERS} empty-queue controls")
    }
}

fn build_observations(proto: &PublicationProtocolIr, proof: &PublicationProof, diff_note: Option<&str>) -> Vec<String> {
    let mut obs = Vec::new();

    // 1. Protocol & partial-fix diagnosis.
    let callee_desc = match (&proto.callee_barrier_field, proto.callee_publishes_barrier, proto.callee_joins_inflight) {
        (Some(bf), true, true) => {
            if proto.callee_chains_batches {
                format!("callee publishes, chains, and awaits in-flight barrier `{bf}` even when `{}` is empty", proto.queue_field)
            } else {
                format!("callee publishes and awaits `{bf}` without chaining prior batches")
            }
        }
        (Some(bf), true, false) => {
            format!("callee assigns `{bf}` but returns early on empty `{}` without awaiting it", proto.queue_field)
        }
        _ => format!("callee drains `{}` before `{}` with no in-flight publication barrier", proto.queue_field, proto.batch_wait.label()),
    };
    obs.push(format!(
        "Queue transfer & barrier: `{}.{}` drains `{}` and writes `{}` after await ({callee_desc}); caller `{}` gates on {}.",
        proto.coordinator_name,
        proto.drain_method,
        proto.queue_field,
        proto.registry_name,
        proto.caller_name,
        proto.caller_gate.label(),
    ));

    // Explicitly flag partial fixes!
    let model = ProtocolModel::from_ir(proto);
    if proof.final_misses > 0 {
        if matches!(proto.caller_gate, CallerGateKind::QueueOrBarrier { .. }) && !model.callee_joins_inflight {
            obs.push(format!(
                "Partial fix (caller-only): `{}` checks for an in-flight barrier, but `{}.{}` does not publish/await a matching barrier; still misses {}/{TOTAL_ORDERS} readiness orders.",
                proto.caller_name, proto.coordinator_name, proto.drain_method, proof.final_misses
            ));
        } else if matches!(proto.caller_gate, CallerGateKind::QueueLengthOnly) && model.callee_joins_inflight {
            obs.push(format!(
                "Partial fix (callee-only): `{}.{}` publishes and awaits its in-flight barrier, but `{}` only gates on `{}.length` and skips calling `{}` when the queue is drained; still misses {}/{TOTAL_ORDERS} readiness orders.",
                proto.coordinator_name,
                proto.drain_method,
                proto.caller_name,
                proto.queue_field,
                proto.drain_method,
                proof.final_misses
            ));
        }
    }

    // 2. Shortest failing interleaving.
    if let Some(w) = &proof.witness_order {
        obs.push(format!("Shortest failing interleaving: {}", w.steps.join(" -> ")));
    } else if let Some(steps) = &proof.two_batch_witness_steps {
        obs.push(format!("Two-batch barrier overwrite interleaving: {}", steps.join(" -> ")));
    } else if let Some(steps) = &proof.bfs_witness_steps {
        obs.push(format!("BFS witness: {}", steps.join(" -> ")));
    }

    // 3. Fallback recovery order (when present).
    if let Some(rec) = &proof.recovery_order {
        let follower = 1 - rec.leader;
        let ord: Vec<String> = rec.order.iter().map(|&e| format_event_name(e, follower)).collect();
        obs.push(format!(
            "Fallback recovery ({}/{TOTAL_ORDERS} orders): when fallback transport finishes last ({}), the second lookup finds the newly published entry.",
            proof.fallback_recoveries,
            ord.join(" -> ")
        ));
    }

    // 4. Controls & BFS summary.
    obs.push(format!(
        "Controls & state space: serial {}/{TOTAL_ORDERS} clean, empty-queue {}/{TOTAL_ORDERS} clean; {} deduplicated BFS states explored (bound {MAX_STATES}).",
        proof.serial_clean, proof.empty_clean, proof.bfs_states
    ));

    if let Some(note) = diff_note {
        obs.push(format!("Diff contrast: {note}."));
    }

    obs
}

fn cached_proof(proofs: &mut BTreeMap<ProtocolModel, PublicationProof>, model: ProtocolModel) -> PublicationProof {
    proofs.entry(model.clone()).or_insert_with(|| prove_model(&model)).clone()
}

fn build_alternatives(proofs: &mut BTreeMap<ProtocolModel, PublicationProof>, proto: &PublicationProtocolIr) -> Vec<StudyAlternative> {
    let base = ProtocolModel::from_ir(proto);

    let unbarriered = cached_proof(
        proofs,
        ProtocolModel {
            caller_checks_matching_barrier: false,
            caller_unconditional_wait: false,
            callee_publishes_barrier: false,
            callee_joins_inflight: false,
            callee_chains_batches: false,
            later_unconditional_wait: false,
            ..base.clone()
        },
    );
    let caller_only = cached_proof(
        proofs,
        ProtocolModel {
            caller_checks_matching_barrier: true,
            caller_unconditional_wait: false,
            callee_publishes_barrier: false,
            callee_joins_inflight: false,
            callee_chains_batches: false,
            later_unconditional_wait: false,
            ..base.clone()
        },
    );
    let callee_only = cached_proof(
        proofs,
        ProtocolModel {
            caller_checks_matching_barrier: false,
            caller_unconditional_wait: false,
            callee_publishes_barrier: true,
            callee_joins_inflight: true,
            callee_chains_batches: true,
            later_unconditional_wait: false,
            ..base.clone()
        },
    );
    let complete_pair = cached_proof(
        proofs,
        ProtocolModel {
            caller_checks_matching_barrier: true,
            caller_unconditional_wait: false,
            callee_publishes_barrier: true,
            callee_joins_inflight: true,
            callee_chains_batches: true,
            later_unconditional_wait: false,
            ..base
        },
    );

    vec![
        StudyAlternative {
            id: "unbarriered".to_string(),
            label: "Queue-length gate only".to_string(),
            summary: format!(
                "{}/{TOTAL_ORDERS} final misses, {}/{TOTAL_ORDERS} fallback recoveries",
                unbarriered.final_misses, unbarriered.fallback_recoveries
            ),
            outcome: vec![
                format!("Primary lookup misses: {}/{TOTAL_ORDERS}", unbarriered.primary_misses),
                format!("Final lookup misses: {}/{TOTAL_ORDERS}", unbarriered.final_misses),
            ],
            code: None,
            highlight: None,
            breaks: unbarriered.has_bug(),
        },
        StudyAlternative {
            id: "caller-only".to_string(),
            label: "Caller-only partial fix".to_string(),
            summary: format!("Still {}/{TOTAL_ORDERS} final misses without callee barrier join", caller_only.final_misses),
            outcome: vec![
                format!("Primary lookup misses: {}/{TOTAL_ORDERS}", caller_only.primary_misses),
                format!("Final lookup misses: {}/{TOTAL_ORDERS}", caller_only.final_misses),
            ],
            code: None,
            highlight: None,
            breaks: caller_only.has_bug(),
        },
        StudyAlternative {
            id: "callee-only".to_string(),
            label: "Callee-only partial fix".to_string(),
            summary: format!(
                "Still {}/{TOTAL_ORDERS} final misses because caller skips drain when queue is empty",
                callee_only.final_misses
            ),
            outcome: vec![
                format!("Primary lookup misses: {}/{TOTAL_ORDERS}", callee_only.primary_misses),
                format!("Final lookup misses: {}/{TOTAL_ORDERS}", callee_only.final_misses),
            ],
            code: None,
            highlight: None,
            breaks: callee_only.has_bug(),
        },
        StudyAlternative {
            id: "shared-barrier".to_string(),
            label: "Shared in-flight publication barrier (both sides)".to_string(),
            summary: format!("{}/{TOTAL_ORDERS} final misses across all readiness orders and 2-batch BFS", complete_pair.final_misses),
            outcome: vec![
                format!("Primary lookup misses: {}/{TOTAL_ORDERS}", complete_pair.primary_misses),
                format!("Final lookup misses: {}/{TOTAL_ORDERS}", complete_pair.final_misses),
            ],
            code: Some(format!(
                "// Caller: if (obj.{q}.length || obj.{b}) {{ await obj.{d}() }}\n// Callee: publish obj.{b} before await, clear in .finally(), and await obj.{b}",
                q = proto.queue_field,
                b = proto.callee_barrier_field.as_deref().unwrap_or("inFlight"),
                d = proto.drain_method
            )),
            highlight: None,
            breaks: complete_pair.has_bug(),
        },
    ]
}

fn compute_diff_note(
    has_base: bool,
    base_match: Option<&(&PublicationProtocolIr, Option<PublicationProof>)>,
    head_proof: &PublicationProof,
) -> Option<String> {
    if !has_base {
        return None;
    }
    let Some((_, Some(bp))) = base_match else {
        return Some(format!("new in head ({}/{TOTAL_ORDERS} final misses)", head_proof.final_misses));
    };
    let base_bad = bp.has_bug();
    let head_bad = head_proof.has_bug();
    if base_bad && !head_bad {
        Some(format!(
            "resolved: final misses dropped from {}/{TOTAL_ORDERS} to {}/{TOTAL_ORDERS}",
            bp.final_misses, head_proof.final_misses
        ))
    } else if !base_bad && head_bad {
        Some(format!(
            "regression: final misses increased from {}/{TOTAL_ORDERS} to {}/{TOTAL_ORDERS}",
            bp.final_misses, head_proof.final_misses
        ))
    } else if head_proof.final_misses != bp.final_misses {
        Some(format!("changed: final misses moved from {}/{TOTAL_ORDERS} to {}/{TOTAL_ORDERS}", bp.final_misses, head_proof.final_misses))
    } else {
        Some(format!("unchanged: {}/{TOTAL_ORDERS} final misses in base and head", head_proof.final_misses))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn vitest_shape(caller_barrier: bool, callee_barrier: bool, chains: bool) -> ProtocolModel {
        ProtocolModel {
            batch_wait: BatchWaitKind::AllSettledBeforePublish,
            has_second_lookup: true,
            caller_checks_matching_barrier: caller_barrier,
            caller_unconditional_wait: false,
            callee_publishes_barrier: callee_barrier,
            callee_joins_inflight: callee_barrier,
            callee_chains_batches: chains,
            later_unconditional_wait: false,
        }
    }

    #[test]
    fn proves_exact_vitest_matrix_and_partial_fixes() {
        let parent = prove_model(&vitest_shape(false, false, false));
        assert_eq!(parent.primary_misses, 12);
        assert_eq!(parent.fallback_recoveries, 4);
        assert_eq!(parent.final_misses, 8);
        assert_eq!(parent.serial_clean, 12);
        assert_eq!(parent.empty_clean, 12);
        assert!(parent.has_bug());

        let caller_only = prove_model(&vitest_shape(true, false, false));
        assert_eq!(caller_only.final_misses, 8);
        assert_eq!(caller_only.fallback_recoveries, 4);
        assert!(caller_only.has_bug());

        let callee_only = prove_model(&vitest_shape(false, true, true));
        assert_eq!(callee_only.final_misses, 8);
        assert_eq!(callee_only.fallback_recoveries, 4);
        assert!(callee_only.has_bug());

        let complete = prove_model(&vitest_shape(true, true, true));
        assert_eq!(complete.primary_misses, 0);
        assert_eq!(complete.fallback_recoveries, 0);
        assert_eq!(complete.final_misses, 0);
        assert_eq!(complete.serial_clean, 12);
        assert_eq!(complete.empty_clean, 12);
        assert!(!complete.has_bug());
    }

    #[test]
    fn bfs_catches_unchained_two_batch_barrier_overwrite() {
        let unchained = prove_model(&vitest_shape(true, true, false));
        assert_eq!(unchained.final_misses, 0);
        assert!(unchained.two_batch_witness_steps.is_some());
        assert!(unchained.has_bug());
    }
}
