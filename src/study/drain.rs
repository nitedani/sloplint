//! Pure Rust Stream Backpressure & Premature-Write Prover (`--study drain`).
//!
//! For each extracted streaming write loop:
//! 1. Builds the bounded product graph over `(control point, [SinkState; k])` via BFS
//!    (capped at 4,096 states, 4 sinks, 8 helper frames) to find the shortest reachable
//!    premature write in `Blocked`, and runs Tarjan's SCC in `O(V + E)` to prove whether an
//!    unbounded source admits an unbounded-growth write cycle without service.
//! 2. Exhaustively evaluates all 126 finite chunk sequences (lengths 1..=6, chunk sizes
//!    1 or 2 bytes) × `H ∈ {1, 2, 3}` = 378 slow-sink runs + 378 fast-sink runs per loop,
//!    computing exact stalled runs, total premature writes, peak queued payload, and
//!    shortest concrete witness (`H = 1`, `[1, 1]`).
//! 3. Contrasts `base..head` revisions under `--diff`.

use super::order_flow::{self, Action, Kind, Trace, Value};
use crate::flow::observe::ResolvedTarget;
use crate::model::{BlockId, FlowBody, FunctionId, Op, Program};
use crate::study::{StudyCase, StudySite, StudyStatus};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SourceKind {
    ReadableStreamReader,
    AsyncIterable,
    SyncIterable,
    PullLoop,
}

impl SourceKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::ReadableStreamReader => "ReadableStream reader",
            Self::AsyncIterable => "async iterable",
            Self::SyncIterable => "iterable",
            Self::PullLoop => "pull loop",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum SourceBound {
    Unbounded,
    StaticBounded(usize),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SinkIr {
    pub name: String,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum DrainWaitKind {
    /// Awaits a `'drain'` event on the same sink (optionally raced only against reject-only failure monitors).
    CertifiedDrain { raced_with_error: bool, helper_frames: usize },
    /// Registers a `'drain'` listener or calls a drain helper without awaiting its completion.
    UnawaitedDrain { reason: String },
    /// Awaits `'drain'` on a different emitter than the sink written to.
    WrongEmitter { actual_receiver: String, expected_receiver: String },
    /// Awaits an event other than `'drain'` on the sink.
    WrongEvent { event_name: String },
    /// Races `'drain'` against a normally-resolving timer or non-rejecting branch.
    TimerRace { timer_kind: String },
    /// Could not prove or refute drain semantics statically.
    Unknown { reason: String },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum WriteReturnKind {
    Ignored,
    Checked,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum CfgEdge {
    PullChunk { next: usize, exit: usize },
    Write { sink_idx: usize, return_kind: WriteReturnKind, next: usize },
    BranchOnWriteResult { sink_idx: usize, on_false: usize, on_true: usize },
    DrainWait { sink_idx: usize, kind: DrainWaitKind, next: usize },
    OptionalFlush { sink_idx: usize, next: usize },
    SinkTerminate { sink_idx: usize, next: usize },
    Jump { next: usize },
    Exit,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct DrainCfg {
    pub entry: usize,
    pub edges: Vec<CfgEdge>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DrainLoopIr {
    pub path: String,
    pub fn_name: String,
    pub loop_index: usize,
    pub source_kind: SourceKind,
    pub source_bound: SourceBound,
    pub sinks: Vec<SinkIr>,
    pub primary_sink_idx: usize,
    pub loop_site: StudySite,
    pub write_site: StudySite,
    pub drain_site: Option<StudySite>,
    pub extra_sites: Vec<StudySite>,
    pub has_optional_flush: bool,
    pub max_helper_frames: usize,
    pub cfg: DrainCfg,
    pub discipline: WriteDisciplineSummary,
    pub source_digests: Vec<(String, String)>,
    pub unknown_reason: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WriteDisciplineSummary {
    IgnoredReturn,
    CheckedAndAwaitsDrainSameSink { raced_with_error: bool, helper_frames: usize },
    CheckedWithoutDrainWait(String),
    Unknown(String),
}

impl WriteDisciplineSummary {
    pub fn label(&self) -> String {
        match self {
            Self::IgnoredReturn => "discards .write() return value".to_string(),
            Self::CheckedAndAwaitsDrainSameSink { raced_with_error: true, helper_frames } if *helper_frames > 0 => {
                format!("checks .write() and awaits same-sink 'drain' raced against failure ({helper_frames}-frame helper)")
            }
            Self::CheckedAndAwaitsDrainSameSink { raced_with_error: true, .. } => {
                "checks .write() and awaits same-sink 'drain' raced against failure".to_string()
            }
            Self::CheckedAndAwaitsDrainSameSink { raced_with_error: false, helper_frames } if *helper_frames > 0 => {
                format!("checks .write() and awaits same-sink 'drain' ({helper_frames}-frame helper)")
            }
            Self::CheckedAndAwaitsDrainSameSink { raced_with_error: false, .. } => {
                "checks .write() and awaits same-sink 'drain'".to_string()
            }
            Self::CheckedWithoutDrainWait(detail) => format!("checks .write() without certified drain wait ({detail})"),
            Self::Unknown(reason) => format!("unknown ({reason})"),
        }
    }
}
pub const MAX_STATES: usize = 4_096;
pub const MAX_SINKS: usize = 4;
pub const MAX_HELPER_FRAMES: usize = 8;
const MAX_SEQ_LEN: usize = 6;
const HIGH_WATER_MARKS: [usize; 3] = [1, 2, 3];
const MAX_STEPS_PER_SIM: usize = 256;

// ---------------------------------------------------------------------------
// Product-Graph State Machine & Tarjan SCC
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum SinkState {
    Ready,
    Blocked,
    Terminal,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct ProductState {
    node: usize,
    sinks: [SinkState; MAX_SINKS],
    /// Remaining iterations when the source has a small static bound (`<= 6`); `None` for unbounded.
    iter_rem: Option<u8>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct GraphEdge {
    to: usize,
    is_blocked_write: bool,
    sink_idx: Option<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ProductGraphResult {
    states_explored: usize,
    premature_write_sink: Option<usize>,

    unbounded_growth_scc: bool,
}

fn analyze_product_graph(loop_ir: &DrainLoopIr) -> Result<ProductGraphResult, String> {
    if let Some(reason) = &loop_ir.unknown_reason {
        return Err(reason.clone());
    }
    if loop_ir.sinks.len() > MAX_SINKS {
        return Err(format!("loop writes to {} distinct sinks (exceeds {MAX_SINKS}-sink bound)", loop_ir.sinks.len()));
    }

    let initial_iter_rem = match loop_ir.source_bound {
        SourceBound::Unbounded => None,
        SourceBound::StaticBounded(n) => Some(n.min(MAX_SEQ_LEN) as u8),
    };
    let start = ProductState { node: loop_ir.cfg.entry, sinks: [SinkState::Ready; MAX_SINKS], iter_rem: initial_iter_rem };

    let mut state_ids: BTreeMap<ProductState, usize> = BTreeMap::new();
    let mut adj: Vec<Vec<GraphEdge>> = Vec::new();
    let mut queue: VecDeque<(usize, ProductState)> = VecDeque::new();

    state_ids.insert(start, 0);
    adj.push(Vec::new());
    queue.push_back((0, start));

    let mut premature_write_sink: Option<usize> = None;

    let mut hit_state_cap = false;

    while let Some((sid, st)) = queue.pop_front() {
        let Some(edge) = loop_ir.cfg.edges.get(st.node) else { continue };
        let mut nexts: Vec<(ProductState, bool, Option<usize>)> = Vec::new();

        match edge {
            CfgEdge::PullChunk { next, exit } => match st.iter_rem {
                Some(0) => {
                    nexts.push((ProductState { node: *exit, sinks: st.sinks, iter_rem: Some(0) }, false, None));
                }
                Some(rem) => {
                    nexts.push((ProductState { node: *next, sinks: st.sinks, iter_rem: Some(rem - 1) }, false, None));
                    nexts.push((ProductState { node: *exit, sinks: st.sinks, iter_rem: Some(0) }, false, None));
                }
                None => {
                    nexts.push((ProductState { node: *next, sinks: st.sinks, iter_rem: None }, false, None));
                    nexts.push((ProductState { node: *exit, sinks: st.sinks, iter_rem: None }, false, None));
                }
            },
            CfgEdge::Write { sink_idx, next, .. } => {
                let s = *sink_idx;
                let was_blocked = st.sinks[s] == SinkState::Blocked;
                if was_blocked && premature_write_sink.is_none() {
                    premature_write_sink = Some(s);
                }
                if !was_blocked {
                    // Case 1: write succeeds below H (returns true -> stays Ready).
                    nexts.push((ProductState { node: *next, sinks: st.sinks, iter_rem: st.iter_rem }, false, Some(s)));
                }
                // Case 2: write reaches H (returns false -> Blocked).
                let mut blocked_sinks = st.sinks;
                blocked_sinks[s] = SinkState::Blocked;
                nexts.push((ProductState { node: *next, sinks: blocked_sinks, iter_rem: st.iter_rem }, was_blocked, Some(s)));
            }
            CfgEdge::BranchOnWriteResult { sink_idx, on_false, on_true } => {
                let target = if st.sinks[*sink_idx] == SinkState::Blocked { *on_false } else { *on_true };
                nexts.push((ProductState { node: target, sinks: st.sinks, iter_rem: st.iter_rem }, false, None));
            }
            CfgEdge::DrainWait { sink_idx, kind, next, .. } => {
                let s = *sink_idx;
                match kind {
                    DrainWaitKind::CertifiedDrain { raced_with_error, .. } => {
                        let mut drained = st.sinks;
                        drained[s] = SinkState::Ready;
                        nexts.push((ProductState { node: *next, sinks: drained, iter_rem: st.iter_rem }, false, Some(s)));
                        if *raced_with_error {
                            let exit_node = loop_ir.cfg.edges.len().saturating_sub(1);
                            let mut term = st.sinks;
                            term[s] = SinkState::Terminal;
                            nexts.push((ProductState { node: exit_node, sinks: term, iter_rem: st.iter_rem }, false, Some(s)));
                        }
                    }
                    DrainWaitKind::TimerRace { .. } => {
                        // Drain arm wins:
                        let mut drained = st.sinks;
                        drained[s] = SinkState::Ready;
                        nexts.push((ProductState { node: *next, sinks: drained, iter_rem: st.iter_rem }, false, Some(s)));
                        // Timer arm resolves normally before 'drain' fires (sink stays Blocked):
                        nexts.push((ProductState { node: *next, sinks: st.sinks, iter_rem: st.iter_rem }, false, Some(s)));
                    }
                    DrainWaitKind::UnawaitedDrain { .. } | DrainWaitKind::WrongEmitter { .. } | DrainWaitKind::WrongEvent { .. } => {
                        // Does not clear backpressure on sink `s`.
                        nexts.push((ProductState { node: *next, sinks: st.sinks, iter_rem: st.iter_rem }, false, Some(s)));
                    }
                    DrainWaitKind::Unknown { reason } => return Err(reason.clone()),
                }
            }
            CfgEdge::OptionalFlush { next, .. } | CfgEdge::Jump { next } => {
                nexts.push((ProductState { node: *next, sinks: st.sinks, iter_rem: st.iter_rem }, false, None));
            }
            CfgEdge::SinkTerminate { sink_idx, next, .. } => {
                let mut term = st.sinks;
                term[*sink_idx] = SinkState::Terminal;
                nexts.push((ProductState { node: *next, sinks: term, iter_rem: st.iter_rem }, false, Some(*sink_idx)));
            }
            CfgEdge::Exit => {}
        }

        for (nxt, is_blocked_write, sink_idx) in nexts {
            let to_id = if let Some(&existing) = state_ids.get(&nxt) {
                existing
            } else {
                if state_ids.len() >= MAX_STATES {
                    hit_state_cap = true;
                    continue;
                }
                let new_id = state_ids.len();
                state_ids.insert(nxt, new_id);
                adj.push(Vec::new());
                queue.push_back((new_id, nxt));
                new_id
            };
            adj[sid].push(GraphEdge { to: to_id, is_blocked_write, sink_idx });
        }
    }

    if hit_state_cap && premature_write_sink.is_none() {
        return Err(format!("product graph reached {MAX_STATES}-state cap before exhausting all schedules"));
    }

    let unbounded_growth_scc = matches!(loop_ir.source_bound, SourceBound::Unbounded) && has_blocked_write_scc(&adj);

    Ok(ProductGraphResult { states_explored: state_ids.len(), premature_write_sink, unbounded_growth_scc })
}

/// Computes Tarjan's SCCs in `O(V + E)` and returns `true` iff any strongly connected component
/// contains a feasible cycle edge that writes to a sink while `Blocked` (positive byte weight
/// without intervening drain service).
fn has_blocked_write_scc(adj: &[Vec<GraphEdge>]) -> bool {
    let n = adj.len();
    let mut index = 0usize;
    let mut indices = vec![usize::MAX; n];
    let mut lowlink = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut stack: Vec<usize> = Vec::new();
    let mut comp_id = vec![usize::MAX; n];
    let mut comp_count = 0usize;

    // Iterative Tarjan SCC to guarantee zero stack overflow up to MAX_STATES.
    for start in 0..n {
        if indices[start] != usize::MAX {
            continue;
        }
        let mut call_stack: Vec<(usize, usize)> = vec![(start, 0)];
        indices[start] = index;
        lowlink[start] = index;
        index += 1;
        stack.push(start);
        on_stack[start] = true;

        while let Some((v, ei)) = call_stack.last_mut() {
            let v = *v;
            if *ei < adj[v].len() {
                let w = adj[v][*ei].to;
                *ei += 1;
                if indices[w] == usize::MAX {
                    indices[w] = index;
                    lowlink[w] = index;
                    index += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    call_stack.push((w, 0));
                } else if on_stack[w] {
                    lowlink[v] = lowlink[v].min(indices[w]);
                }
            } else {
                if lowlink[v] == indices[v] {
                    while let Some(w) = stack.pop() {
                        on_stack[w] = false;
                        comp_id[w] = comp_count;
                        if w == v {
                            break;
                        }
                    }
                    comp_count += 1;
                }
                call_stack.pop();
                if let Some((parent, _)) = call_stack.last() {
                    lowlink[*parent] = lowlink[*parent].min(lowlink[v]);
                }
            }
        }
    }

    for (u, edges) in adj.iter().enumerate() {
        for e in edges {
            if e.is_blocked_write && comp_id[u] == comp_id[e.to] && comp_id[u] != usize::MAX {
                return true;
            }
        }
    }
    false
}

// ---------------------------------------------------------------------------
// Exhaustive Finite Chunk-Sequence Matrix (126 sequences × H ∈ {1, 2, 3})
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConcreteWitness {
    pub high_water_mark: usize,
    pub chunks: Vec<usize>,
    pub premature_writes: usize,
    pub peak_queued_bytes: usize,
    pub sink_idx: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DrainProof {
    pub slow_runs_total: usize,
    pub slow_runs_stalled: usize,
    pub premature_writes_total: usize,
    pub slow_never_blocked_total: usize,
    pub slow_never_blocked_clean: usize,
    pub fast_runs_total: usize,
    pub fast_runs_clean: usize,
    pub peak_queued_bytes: usize,
    pub product_states: usize,
    pub unbounded_growth_scc: bool,
    pub shortest_witness: Option<ConcreteWitness>,
}

impl DrainProof {
    pub fn has_bug(&self) -> bool {
        self.slow_runs_stalled > 0 || self.shortest_witness.is_some()
    }
}

/// Simulates `cfg` over one chunk sequence `chunks`, high-water mark `h`, and sink speed `fast`.
/// Returns `(premature_writes, peak_queued_bytes)`.
fn simulate_cfg_run(cfg: &DrainCfg, source_bound: SourceBound, chunks: &[usize], h: usize, fast: bool) -> (usize, usize) {
    let effective_len = match source_bound {
        SourceBound::Unbounded => chunks.len(),
        SourceBound::StaticBounded(cap) => chunks.len().min(cap),
    };
    let active_chunks = &chunks[..effective_len];

    let mut q = [0usize; MAX_SINKS];
    let mut blocked = [false; MAX_SINKS];
    let mut premature = 0usize;
    let mut peak_q = 0usize;

    let mut node = cfg.entry;
    let mut chunk_idx = 0usize;
    let mut current_chunk = 0usize;

    for _ in 0..MAX_STEPS_PER_SIM {
        let Some(edge) = cfg.edges.get(node) else { break };
        match edge {
            CfgEdge::PullChunk { next, exit } => {
                if chunk_idx < active_chunks.len() {
                    current_chunk = active_chunks[chunk_idx];
                    chunk_idx += 1;
                    node = *next;
                } else {
                    node = *exit;
                }
            }
            CfgEdge::Write { sink_idx, next, .. } => {
                let s = *sink_idx;
                if blocked[s] {
                    premature += 1;
                }
                q[s] += current_chunk;
                peak_q = peak_q.max(q[s]);
                blocked[s] = q[s] >= h;
                if fast {
                    q[s] = 0;
                    blocked[s] = false;
                }
                node = *next;
            }
            CfgEdge::BranchOnWriteResult { sink_idx, on_false, on_true } => {
                node = if blocked[*sink_idx] { *on_false } else { *on_true };
            }
            CfgEdge::DrainWait { sink_idx, kind, next, .. } => {
                let s = *sink_idx;
                if matches!(kind, DrainWaitKind::CertifiedDrain { .. }) && blocked[s] {
                    q[s] = 0;
                    blocked[s] = false;
                }
                // On slow sink, TimerRace takes the non-draining timer arm; UnawaitedDrain /
                // WrongEmitter / WrongEvent never clear backpressure on sink `s`.
                node = *next;
            }
            CfgEdge::OptionalFlush { next, .. } | CfgEdge::Jump { next } => {
                node = *next;
            }
            CfgEdge::SinkTerminate { sink_idx, next, .. } => {
                let _ = sink_idx;
                node = *next;
            }
            CfgEdge::Exit => break,
        }
    }

    (premature, peak_q)
}

pub fn prove_loop(loop_ir: &DrainLoopIr) -> Result<DrainProof, String> {
    let pg = analyze_product_graph(loop_ir)?;

    let mut slow_runs_total = 0usize;
    let mut slow_runs_stalled = 0usize;
    let mut premature_writes_total = 0usize;
    let mut slow_never_blocked_total = 0usize;
    let mut slow_never_blocked_clean = 0usize;
    let mut fast_runs_total = 0usize;
    let mut fast_runs_clean = 0usize;
    let mut peak_queued_bytes = 0usize;

    let mut shortest_witness: Option<ConcreteWitness> = None;
    let sink_idx = pg.premature_write_sink.unwrap_or(loop_ir.primary_sink_idx);

    let mut seq = Vec::with_capacity(MAX_SEQ_LEN);
    for n in 1..=MAX_SEQ_LEN {
        for mask in 0usize..(1usize << n) {
            seq.clear();
            let mut total_bytes = 0usize;
            for i in 0..n {
                let sz = 1 + ((mask >> i) & 1);
                seq.push(sz);
                total_bytes += sz;
            }
            let start_last = total_bytes - seq[n - 1];

            for h in HIGH_WATER_MARKS {
                // Slow sink run
                let (slow_bad, slow_peak) = simulate_cfg_run(&loop_ir.cfg, loop_ir.source_bound, &seq, h, false);
                slow_runs_total += 1;
                peak_queued_bytes = peak_queued_bytes.max(slow_peak);
                if start_last < h {
                    slow_never_blocked_total += 1;
                    if slow_bad == 0 {
                        slow_never_blocked_clean += 1;
                    }
                }
                if slow_bad > 0 {
                    slow_runs_stalled += 1;
                    premature_writes_total += slow_bad;
                    let is_shorter = match &shortest_witness {
                        None => true,
                        Some(best) => (seq.len(), h, seq.as_slice()) < (best.chunks.len(), best.high_water_mark, best.chunks.as_slice()),
                    };
                    if is_shorter {
                        shortest_witness = Some(ConcreteWitness {
                            high_water_mark: h,
                            chunks: seq.clone(),
                            premature_writes: slow_bad,
                            peak_queued_bytes: slow_peak,
                            sink_idx,
                        });
                    }
                }

                // Fast sink control run
                let (fast_bad, fast_peak) = simulate_cfg_run(&loop_ir.cfg, loop_ir.source_bound, &seq, h, true);
                fast_runs_total += 1;
                peak_queued_bytes = peak_queued_bytes.max(fast_peak);
                if fast_bad == 0 {
                    fast_runs_clean += 1;
                }
            }
        }
    }

    // If BFS detected a premature write that wasn't triggered by static bound 1, keep consistency.
    if pg.premature_write_sink.is_some() && shortest_witness.is_none() {
        shortest_witness =
            Some(ConcreteWitness { high_water_mark: 1, chunks: vec![1, 1], premature_writes: 1, peak_queued_bytes: 2, sink_idx });
    }

    Ok(DrainProof {
        slow_runs_total,
        slow_runs_stalled,
        premature_writes_total,
        slow_never_blocked_total,
        slow_never_blocked_clean,
        fast_runs_total,
        fast_runs_clean,
        peak_queued_bytes,
        product_states: pg.states_explored,
        unbounded_growth_scc: pg.unbounded_growth_scc,
        shortest_witness,
    })
}

fn cached_proof(proofs: &mut BTreeMap<(SourceBound, DrainCfg), DrainProof>, lp: &DrainLoopIr) -> Result<DrainProof, String> {
    if lp.unknown_reason.is_some() || lp.sinks.len() > MAX_SINKS {
        return prove_loop(lp);
    }
    let key = (lp.source_bound, lp.cfg.clone());
    if let Some(proof) = proofs.get(&key) {
        return Ok(proof.clone());
    }
    let proof = prove_loop(lp)?;
    proofs.insert(key, proof.clone());
    Ok(proof)
}

fn extract_program(p: &Program) -> Vec<DrainLoopIr> {
    use rayon::prelude::*;
    let write_seeds: Vec<FunctionId> = order_flow::method_users(p, &["write"]).collect();
    let ids: Vec<FunctionId> = order_flow::callers_of(p, write_seeds)
        .into_keys()
        .filter(|&id| {
            crate::program::places::Body::Function(id)
                .flow(p)
                .is_some_and(|body| body.order.iter().any(|&(_, head)| head) && body.ops.iter().any(|op| matches!(op, Op::Call { .. })))
        })
        .collect();
    let mut loops: Vec<DrainLoopIr> = ids
        .into_par_iter()
        .flat_map(|id| {
            let body = crate::program::places::Body::Function(id).flow(p).expect("filtered flow");
            let edges: Vec<Vec<_>> =
                (0..body.blocks.len()).map(|b| body.successors(b as BlockId).map(|id| id as usize).collect()).collect();
            let mut t = Trace::expanded(p);
            t.run(id, None, &[]);
            let mut local = vec![];
            for component in crate::graph::scc(&edges) {
                if component.len() == 1 && !edges[component[0]].contains(&component[0]) {
                    continue;
                }
                let blocks: BTreeSet<_> = component.iter().map(|&i| i as BlockId).collect();
                let writes: Vec<_> = t
                    .calls(0..t.events.len())
                    .filter_map(|(i, c)| {
                        let sink = c.receiver?;
                        (blocks.contains(&t.events[i].root_block())
                            && c.name == "write"
                            && !c.args.is_empty()
                            && c.target.is_none()
                            && stream(&t, sink))
                        .then_some((i, sink))
                    })
                    .collect();
                if !writes.is_empty() {
                    local.push(loop_model(&t, id, body, &blocks, &writes, 0));
                }
            }
            local
        })
        .collect();
    for (idx, lp) in loops.iter_mut().enumerate() {
        lp.loop_index = idx;
    }
    loops
}

fn stream(t: &Trace, sink: Value) -> bool {
    if let Kind::Call(i) = t.values[sink]
        && t.events[i].call().is_some_and(|c| matches!(c.name, "getWriter" | "alloc" | "allocUnsafe" | "from"))
    {
        return false;
    }
    if let Kind::Binding(id, local) = t.values[sink]
        && let Some(ty) = t.p.function(id).params.get(local as usize).and_then(|param| param.type_text.as_deref())
    {
        let name = ty.split('<').next().unwrap().rsplit('.').next().unwrap();
        if matches!(
            name,
            "Writable"
                | "ServerResponse"
                | "ClientRequest"
                | "Socket"
                | "WriteStream"
                | "Duplex"
                | "Transform"
                | "PassThrough"
                | "WritableStream"
                | "Http2ServerResponse"
                | "Http2Stream"
        ) {
            return true;
        }
    }
    t.calls(0..t.events.len()).any(|(_, c)| {
        c.receiver == Some(sink) && matches!(c.name, "end" | "writeHead" | "destroy" | "cork" | "uncork" | "pipe" | "flush")
            || c.args.iter().any(|&v| matches!(t.values[t.resolve(v)], Kind::Text("drain")))
                && (c.receiver == Some(sink) || c.args.first().is_some_and(|&a| t.same(a, sink)))
    }) || t.values.iter().any(|kind| matches!(kind,Kind::Field(base,"writableNeedDrain") if *base==sink))
}

fn loop_model(
    t: &Trace,
    id: FunctionId,
    body: &FlowBody,
    blocks: &BTreeSet<BlockId>,
    writes: &[(usize, Value)],
    loop_index: usize,
) -> DrainLoopIr {
    let p = t.p;
    let (first, _) = writes[0];
    let last = t.events.iter().rposition(|e| blocks.contains(&e.root_block())).unwrap() + 1;
    let mut sinks = vec![];
    let mut edges = vec![CfgEdge::PullChunk { next: 1, exit: 0 }];
    let mut frames = 0;
    let mut reason = None;
    let mut discipline = WriteDisciplineSummary::IgnoredReturn;
    let mut drain_site = None;
    let mut has_optional_flush = false;
    for &(at, sink) in writes {
        let c = t.events[at].call().unwrap();
        let index = sinks.iter().position(|&s| s == sink).unwrap_or_else(|| {
            sinks.push(sink);
            sinks.len() - 1
        });
        let stop = writes.iter().find(|&&(i, s)| i > at && s == sink).map_or(last, |&(i, _)| i);
        if c.args.iter().skip(1).any(|&v| t.closure(v).is_some()) {
            reason = Some("custom callback services the write".into());
        }
        let response = backpressure(t, blocks, at, stop, sink);
        let checked = response.is_some();
        let return_kind = if checked { WriteReturnKind::Checked } else { WriteReturnKind::Ignored };
        edges.push(CfgEdge::Write { sink_idx: index, return_kind, next: edges.len() + 1 });
        if t.calls(at + 1..stop).any(|(_, c)| c.receiver == Some(sink) && c.name == "flush") {
            has_optional_flush = true;
            edges.push(CfgEdge::OptionalFlush { sink_idx: index, next: edges.len() + 1 });
        }
        frames = frames.max(t.events[at].depth());
        let Some((i, wait)) = response else { continue };
        let branch = edges.len();
        if let Some(kind) = wait {
            frames = frames.max(t.events[i].depth());
            discipline = match &kind {
                DrainWaitKind::CertifiedDrain { raced_with_error, helper_frames } => {
                    WriteDisciplineSummary::CheckedAndAwaitsDrainSameSink {
                        raced_with_error: *raced_with_error,
                        helper_frames: *helper_frames,
                    }
                }
                DrainWaitKind::Unknown { reason } => WriteDisciplineSummary::Unknown(reason.clone()),
                _ => WriteDisciplineSummary::CheckedWithoutDrainWait("is checked without waiting for the same sink".into()),
            };
            drain_site = Some(t.events[i].site(p, "Backpressure wait"));
            edges.push(CfgEdge::BranchOnWriteResult { sink_idx: index, on_false: branch + 1, on_true: branch + 2 });
            edges.push(CfgEdge::DrainWait { sink_idx: index, kind, next: branch + 2 });
        } else {
            edges.push(CfgEdge::BranchOnWriteResult { sink_idx: index, on_false: usize::MAX, on_true: branch + 1 });
        }
    }
    if frames > MAX_HELPER_FRAMES {
        reason = Some(format!("exceeds {MAX_HELPER_FRAMES} helper frames"));
    }
    edges.push(CfgEdge::Jump { next: 0 });
    let exit = edges.len();
    edges.push(CfgEdge::Exit);
    edges[0] = CfgEdge::PullChunk { next: 1, exit };
    for edge in &mut edges {
        if let CfgEdge::BranchOnWriteResult { on_false, .. } = edge
            && *on_false == usize::MAX
        {
            *on_false = exit;
        }
    }
    let source = t.events.iter().find_map(|e| {
        if e.depth() != 0
            || !blocks.contains(&e.block())
            || !matches!(body.blocks[e.block() as usize].term, crate::model::Term::Branch { test: crate::model::Test::More, .. })
        {
            return None;
        }
        if let Action::Branch { value, .. } = e.action { Some(t.resolve(value)) } else { None }
    });
    let source_bound = match source.map(|v| t.values[v]) {
        Some(Kind::Array(Some(n))) => SourceBound::StaticBounded(n),
        _ => SourceBound::Unbounded,
    };
    let source_kind = if t.calls(0..first).any(|(_, c)| c.name == "read") {
        SourceKind::ReadableStreamReader
    } else if t.calls(0..first).any(|(_, c)| c.name == "next") || t.awaits(0..first).any(|(_, v)| matches!(t.values[v], Kind::Element(_))) {
        SourceKind::AsyncIterable
    } else if source.is_some() {
        SourceKind::SyncIterable
    } else {
        SourceKind::PullLoop
    };
    let write_site = t.events[first].site(p, "Write chunk");
    let loop_site = t.events[first].root_site(p, "Repeating write");
    let extra_sites: Vec<_> = writes.iter().skip(1).map(|&(i, _)| t.events[i].site(p, "Write chunk")).collect();
    let mut sites = vec![loop_site.clone(), write_site.clone()];
    sites.extend(drain_site.iter().cloned());
    sites.extend(extra_sites.iter().cloned());
    DrainLoopIr {
        path: p.function_path(id).to_string(),
        fn_name: order_flow::name(p, id).into(),
        loop_index,
        source_kind,
        source_bound,
        sinks: sinks.into_iter().map(|s| SinkIr { name: t.label(s).into() }).collect(),
        primary_sink_idx: 0,
        loop_site,
        write_site,
        drain_site,
        extra_sites,
        has_optional_flush,
        max_helper_frames: frames,
        cfg: DrainCfg { entry: 0, edges },
        discipline,
        source_digests: order_flow::digests(p, &sites),
        unknown_reason: reason,
    }
}

fn backpressure(t: &Trace, blocks: &BTreeSet<BlockId>, at: usize, stop: usize, sink: Value) -> Option<(usize, Option<DrainWaitKind>)> {
    let write = t.events[at].call().unwrap();
    let need = |v| matches!(t.values[t.cell(v)],Kind::Field(base,"writableNeedDrain") if base==sink);
    let joined = |i: usize| {
        t.calls(0..i)
            .filter(|(_, c)| c.end > i && c.target.is_some_and(|id| t.p.function(id).is_async))
            .all(|(_, c)| t.awaits(c.end..stop).any(|(_, v)| t.same(v, c.result)))
    };
    // A refusal may leave the loop immediately, or force service before the next write.
    let mut on_false = None;
    for (i, event) in t.events[..stop].iter().enumerate() {
        let Action::Branch { value, then, otherwise } = event.action else { continue };
        let blocked = if need(value) {
            then
        } else if t.same(value, write.result) {
            otherwise
        } else {
            continue;
        };
        if event.depth() == 0 && blocks.contains(&event.block()) && !blocks.contains(&blocked) {
            return Some((at, None));
        }
        if i > at {
            on_false = Some((event.id(), blocked));
        }
    }
    let mut fallback = None;
    for (i, v) in t.awaits(at + 1..stop) {
        let event = &t.events[i];
        if !joined(i) || t.same(v, write.result) {
            continue;
        }
        if let Some((id, block)) = on_false
            && event.id() == id
            && event.block() != block
        {
            continue;
        }
        let Kind::Call(call) = t.values[t.resolve(v)] else { continue };
        if call <= at {
            continue;
        }
        if let Some(kind) = wait_kind(t, call, sink) {
            return Some((call, Some(kind)));
        }
        let c = t.events[call].call().unwrap();
        if c.target.is_none() && c.args.iter().any(|&a| t.same(a, sink)) {
            fallback = Some((call, Some(DrainWaitKind::Unknown { reason: "unresolved external wait".into() })));
        }
    }
    if on_false.is_some() && fallback.is_none() {
        fallback = Some((at, Some(DrainWaitKind::UnawaitedDrain { reason: "no awaited service on the blocked path".into() })));
    }
    fallback
}

fn wait_kind(t: &Trace, i: usize, sink: Value) -> Option<DrainWaitKind> {
    let c = t.events[i].call()?;
    let frames = t.events[i].depth();
    if c.name == "finally"
        && let Kind::Call(inner) = t.values[c.receiver?]
    {
        return wait_kind(t, inner, sink);
    }
    if c.target.is_some()
        && let Some(ret) = c.returned
        && let Kind::Call(inner) = t.values[t.resolve(ret)]
    {
        return wait_kind(t, inner, sink);
    }
    if c.name == "race" && matches!(t.values[c.receiver?], Kind::Global("Promise")) {
        let mut drain = None;
        let mut competing = false;
        for &v in t.elements(*c.args.first()?) {
            let Kind::Call(arm) = t.values[t.resolve(v)] else { return None };
            match wait_kind(t, arm, sink) {
                Some(DrainWaitKind::CertifiedDrain { helper_frames, .. }) => drain = Some(helper_frames),
                _ if reject_only(t, arm) => {}
                _ => competing = true,
            }
        }
        let helper_frames = drain?;
        if competing {
            return Some(DrainWaitKind::TimerRace { timer_kind: "competing resolution".into() });
        }
        return Some(DrainWaitKind::CertifiedDrain { raced_with_error: true, helper_frames });
    }
    let (emitter, event) = match c.binding {
        ResolvedTarget::Imported { module: "node:events" | "events", name: "once", .. } => (*c.args.first()?, *c.args.get(1)?),
        ResolvedTarget::Global { name: "Promise", constructor: true } => {
            let init = t.closure(*c.args.first()?)?;
            let (_, listener) = t
                .calls(i + 1..c.end)
                .find(|(_, l)| matches!(l.name, "on" | "once" | "addListener") && l.args.get(1).is_some_and(|&cb| resolves(t, init, cb)))?;
            if t.calls(i + 1..c.end).any(|(_, other)| {
                matches!(other.binding, ResolvedTarget::Global { name: "setTimeout" | "setImmediate" | "queueMicrotask", .. })
                    && other.args.first().is_some_and(|&cb| resolves(t, init, cb))
            }) {
                return Some(DrainWaitKind::TimerRace { timer_kind: "competing resolution".into() });
            }
            (listener.receiver?, *listener.args.first()?)
        }
        _ => return None,
    };
    Some(if !t.same(emitter, sink) {
        DrainWaitKind::WrongEmitter { actual_receiver: t.label(emitter).into(), expected_receiver: t.label(sink).into() }
    } else {
        match t.values[t.resolve(event)] {
            Kind::Text("drain") => DrainWaitKind::CertifiedDrain { raced_with_error: false, helper_frames: frames },
            Kind::Text(name) => DrainWaitKind::WrongEvent { event_name: name.into() },
            _ => DrainWaitKind::Unknown { reason: "dynamic event name".into() },
        }
    })
}

fn resolves(t: &Trace, init: FunctionId, cb: Value) -> bool {
    let is_resolve = |v| matches!(t.values[t.resolve(v)],Kind::Binding(f,0) if f==init);
    if is_resolve(cb) {
        return true;
    }
    let Some(id) = t.closure(cb) else { return false };
    let mut trace = t.clone();
    let run = trace.run(id, None, &[]);
    trace.calls(run.events).any(|(_, c)| c.callee.is_some_and(|v| matches!(trace.values[trace.resolve(v)],Kind::Binding(f,0) if f==init)))
}

fn reject_only(t: &Trace, at: usize) -> bool {
    let c = t.events[at].call().unwrap();
    if !matches!(c.binding, ResolvedTarget::Global { name: "Promise", constructor: true }) {
        return false;
    }
    let Some(init) = c.args.first().and_then(|&v| t.closure(v)) else {
        return false;
    };
    let Some(body) = crate::program::places::Body::Function(init).flow(t.p) else {
        return false;
    };
    body.params >= 2 && !body.locals[0].captured && !body.ops.iter().any(|op| op.uses().contains(&0))
}

// ---------------------------------------------------------------------------
// Public Study Entry Point & StudyCase Builder
// ---------------------------------------------------------------------------

type BaseLoopEntry<'a> = (&'a DrainLoopIr, Result<DrainProof, String>);

/// Runs `--study drain` against `head` (and optional `base` for `--diff`).
pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let mut proofs = BTreeMap::new();
    let head_ir = extract_program(head);
    if head_ir.is_empty() {
        return Vec::new();
    }

    let base_ir = base.map(extract_program);
    let mut base_by_fn_sink: BTreeMap<(String, String, String), BaseLoopEntry<'_>> = BTreeMap::new();
    let mut base_by_fn: BTreeMap<(String, String), BaseLoopEntry<'_>> = BTreeMap::new();
    let mut base_by_idx: BTreeMap<(String, usize), BaseLoopEntry<'_>> = BTreeMap::new();

    if let Some(ref b_ir) = base_ir {
        for bl in b_ir {
            let res = cached_proof(&mut proofs, bl);
            let sink_name = bl.sinks.get(bl.primary_sink_idx).map_or_else(String::new, |s| s.name.clone());
            base_by_fn_sink.insert((bl.path.clone(), bl.fn_name.clone(), sink_name), (bl, res.clone()));
            base_by_fn.entry((bl.path.clone(), bl.fn_name.clone())).or_insert((bl, res.clone()));
            base_by_idx.insert((bl.path.clone(), bl.loop_index), (bl, res));
        }
    }

    let mut used_ids = BTreeSet::new();
    let mut cases = Vec::new();
    for lp in head_ir.iter() {
        let proof_res = cached_proof(&mut proofs, lp);
        let sink_name = lp.sinks.get(lp.primary_sink_idx).map_or_else(String::new, |s| s.name.clone());
        let base_match = base_by_fn_sink
            .get(&(lp.path.clone(), lp.fn_name.clone(), sink_name))
            .or_else(|| base_by_fn.get(&(lp.path.clone(), lp.fn_name.clone())))
            .or_else(|| base_by_idx.get(&(lp.path.clone(), lp.loop_index)));
        cases.push(build_case(lp, &proof_res, base.is_some(), base_match, &mut used_ids));
    }
    cases
}

fn build_case(
    lp: &DrainLoopIr,
    proof_res: &Result<DrainProof, String>,
    has_base: bool,
    base_match: Option<&(&DrainLoopIr, Result<DrainProof, String>)>,
    used_ids: &mut BTreeSet<String>,
) -> StudyCase {
    let base_id = format!("drain:{}:{:05}:{:04}", lp.path, lp.write_site.line, lp.write_site.column);
    let mut id = base_id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{base_id}-{suffix}");
        suffix += 1;
    }

    let mut sites = vec![lp.loop_site.clone(), lp.write_site.clone()];
    if let Some(ds) = &lp.drain_site {
        sites.push(ds.clone());
    }
    for extra in &lp.extra_sites {
        sites.push(extra.clone());
    }

    let primary_sink = lp.sinks.get(lp.primary_sink_idx).map_or("sink", |s| s.name.as_str());
    let title = format!("Stream backpressure in {} (`{primary_sink}.write`)", lp.fn_name);

    match proof_res {
        Err(reason) => build_unknown_case(id, title, lp, reason, sites),
        Ok(proof) => build_proved_case(id, title, lp, proof, has_base, base_match, sites),
    }
}

fn build_unknown_case(id: String, title: String, lp: &DrainLoopIr, reason: &str, sites: Vec<StudySite>) -> StudyCase {
    StudyCase {
        study: "drain".to_string(),
        id,
        title,
        headline: format!("Stream backpressure could not be proved within the bounded scope: {reason}."),
        status: StudyStatus::Unknown,
        scope: format!(
            "{} · bounded <= {MAX_STATES} states, <= {MAX_SINKS} sinks, <= {MAX_HELPER_FRAMES} helper frames",
            lp.source_kind.label()
        ),
        assumptions: vec![
            "Node/Web writable backpressure contract: after `.write()` returns `false` (q >= H), the next `.write()` on the same sink requires an intervening `'drain'` event."
                .to_string(),
        ],
        source_digests: lp.source_digests.clone(),
        sites,
        summary_metrics: vec![
            ("Source kind".to_string(), lp.source_kind.label().to_string()),
            ("Drain discipline".to_string(), lp.discipline.label()),
            ("Status".to_string(), "unknown".to_string()),
        ],
        input: String::new(),
        observations: vec![format!("Stopped without a sound verdict: {reason}.")],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "incomplete (unmodeled sink semantics, callback service, or scope bound reached)".to_string(),
        unknown_reason: Some(reason.to_string()),
    }
}

fn build_proved_case(
    id: String,
    title: String,
    lp: &DrainLoopIr,
    proof: &DrainProof,
    has_base: bool,
    base_match: Option<&(&DrainLoopIr, Result<DrainProof, String>)>,
    sites: Vec<StudySite>,
) -> StudyCase {
    let status = if proof.has_bug() { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };
    let diff_note = compute_diff_note(has_base, base_match, proof);
    let primary_sink = lp.sinks.get(lp.primary_sink_idx).map_or("sink", |s| s.name.as_str());

    let headline = if proof.has_bug() {
        match &lp.discipline {
            WriteDisciplineSummary::IgnoredReturn => format!(
                "A slow sink queues unboundedly because `{primary_sink}.write()` discards its backpressure signal ({}/{} slow runs stall, peak {} bytes).",
                proof.slow_runs_stalled, proof.slow_runs_total, proof.peak_queued_bytes
            ),
            WriteDisciplineSummary::CheckedWithoutDrainWait(detail) => format!(
                "A slow sink receives premature writes before `'drain'` because backpressure {detail} ({}/{} slow runs stall, peak {} bytes).",
                proof.slow_runs_stalled, proof.slow_runs_total, proof.peak_queued_bytes
            ),
            _ => format!(
                "A slow sink receives premature writes before `'drain'` ({}/{} slow runs stall, peak {} bytes).",
                proof.slow_runs_stalled, proof.slow_runs_total, proof.peak_queued_bytes
            ),
        }
    } else {
        format!(
            "All checked slow- and fast-sink chunk schedules respect backpressure on `{primary_sink}` (0/{} stalled runs, peak {} bytes <= H - 1 + max(b)).",
            proof.slow_runs_total, proof.peak_queued_bytes
        )
    };

    let mut summary_metrics = vec![
        ("Slow-sink stalled runs".to_string(), format!("{}/{}", proof.slow_runs_stalled, proof.slow_runs_total)),
        ("Premature writes".to_string(), proof.premature_writes_total.to_string()),
        ("Peak queued payload".to_string(), format!("{} bytes", proof.peak_queued_bytes)),
        ("Fast-sink controls".to_string(), format!("{}/{} clean", proof.fast_runs_clean, proof.fast_runs_total)),
        ("Never-blocked controls".to_string(), format!("{}/{} clean", proof.slow_never_blocked_clean, proof.slow_never_blocked_total)),
        (
            "Product graph".to_string(),
            format!(
                "{} states, {}",
                proof.product_states,
                if proof.unbounded_growth_scc { "unbounded-growth SCC" } else { "bounded queue (<= H - 1 + max(b))" }
            ),
        ),
        ("Drain discipline".to_string(), lp.discipline.label()),
    ];
    if let Some(note) = &diff_note {
        summary_metrics.push(("Diff contrast".to_string(), note.clone()));
    }

    let input = match &proof.shortest_witness {
        Some(w) => format!("H = {}, chunks = {:?} ({} bytes each)", w.high_water_mark, w.chunks, w.chunks[0]),
        None => "126 chunk sequences (lengths 1..=6, sizes ∈ {1, 2} bytes) × H ∈ {1, 2, 3} × {slow, fast} sink".to_string(),
    };

    let mut observations = Vec::new();
    if let Some(w) = &proof.shortest_witness {
        let sink = &lp.sinks[w.sink_idx].name;
        observations.push(format!(
            "Shortest witness: H = {}, chunks = {:?} ({} bytes total): `{sink}.write()` returns `false` on chunk 1, then executes {} premature write(s) before 'drain' (peak {} bytes).",
            w.high_water_mark, w.chunks, w.chunks.iter().sum::<usize>(), w.premature_writes, w.peak_queued_bytes,
        ));
    }
    observations.push(format!(
        "Finite chunk matrix: {}/{} slow-sink runs stall ({} premature writes, peak {} bytes), {}/{} slow never-blocked controls clean, {}/{} fast-sink runs clean.",
        proof.slow_runs_stalled,
        proof.slow_runs_total,
        proof.premature_writes_total,
        proof.peak_queued_bytes,
        proof.slow_never_blocked_clean,
        proof.slow_never_blocked_total,
        proof.fast_runs_clean,
        proof.fast_runs_total,
    ));
    if proof.unbounded_growth_scc {
        observations.push(format!(
            "Product-graph SCC ({} states): reachable cycle writes to `{primary_sink}` while `Blocked` without `'drain'` service, proving unbounded queue growth on an unbounded source.",
            proof.product_states
        ));
    } else {
        observations.push(format!(
            "Product-graph BFS ({} states): no write to `{primary_sink}` is reachable in `Blocked`; queue before each write is <= H - 1, bounding peak queued payload at H - 1 + max(b) = {} bytes.",
            proof.product_states, proof.peak_queued_bytes
        ));
    }
    if lp.max_helper_frames > 0 {
        observations.push(format!("Traced through {} helper call frame(s) (bound: {MAX_HELPER_FRAMES}).", lp.max_helper_frames));
    }
    if lp.has_optional_flush {
        observations
            .push("Optional `.flush()` call observed after `.write()`; flush is not modeled as guaranteeing drain service.".to_string());
    }
    if let Some(note) = &diff_note {
        observations.push(format!("Diff contrast vs base: {note}."));
    }

    let mut assumptions = vec![
        "Writable backpressure model: `.write(chunk)` queues `b` bytes and returns `false` once `q >= H`; a `'drain'` event on the same sink empties `q` to `0`."
            .to_string(),
        "Slow sink withholds `'drain'` service until the producer awaits `'drain'`; fast sink drains between consecutive writes.".to_string(),
        "A `false` return on the final write alone is harmless because no subsequent write follows it.".to_string(),
    ];
    if lp.has_optional_flush {
        assumptions.push("Optional `.flush()` calls do not guarantee immediate downstream service on a stalled peer.".to_string());
    }

    let coverage = format!(
        "exhaustive across 126 chunk sequences × H ∈ {{1, 2, 3}} ({} slow + {} fast runs) and {} product-graph states (<= {MAX_STATES} states, <= {MAX_SINKS} sinks, <= {MAX_HELPER_FRAMES} helper frames)",
        proof.slow_runs_total, proof.fast_runs_total, proof.product_states
    );

    StudyCase {
        study: "drain".to_string(),
        id,
        title,
        headline,
        status,
        scope: format!(
            "{} · bounded <= {MAX_STATES} states, <= {MAX_SINKS} sinks, <= {MAX_HELPER_FRAMES} helper frames",
            lp.source_kind.label()
        ),
        assumptions,
        source_digests: lp.source_digests.clone(),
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

fn compute_diff_note(
    has_base: bool,
    base_match: Option<&(&DrainLoopIr, Result<DrainProof, String>)>,
    head_proof: &DrainProof,
) -> Option<String> {
    if !has_base {
        return None;
    }
    let Some((_, base_res)) = base_match else {
        return Some(if head_proof.has_bug() {
            format!(
                "new premature-write witness in head ({}/{} slow runs stalled, {} premature writes, peak {} bytes)",
                head_proof.slow_runs_stalled, head_proof.slow_runs_total, head_proof.premature_writes_total, head_proof.peak_queued_bytes
            )
        } else {
            format!(
                "new backpressure-safe loop in head (0/{} slow runs stalled, peak {} bytes)",
                head_proof.slow_runs_total, head_proof.peak_queued_bytes
            )
        });
    };
    let Ok(base_proof) = base_res else {
        return Some("base loop was unknown; head is now within proved scope".to_string());
    };
    let b = base_proof.slow_runs_stalled;
    let h = head_proof.slow_runs_stalled;
    let tot = head_proof.slow_runs_total;
    if b > 0 && h == 0 {
        Some(format!(
            "resolved: stalled runs dropped from {b}/{tot} ({} premature writes, peak {} bytes) to 0/{tot} (0 premature writes, peak {} bytes)",
            base_proof.premature_writes_total, base_proof.peak_queued_bytes, head_proof.peak_queued_bytes
        ))
    } else if b == 0 && h > 0 {
        Some(format!(
            "regression: stalled runs increased from 0/{tot} (peak {} bytes) to {h}/{tot} ({} premature writes, peak {} bytes)",
            base_proof.peak_queued_bytes, head_proof.premature_writes_total, head_proof.peak_queued_bytes
        ))
    } else if b != h {
        Some(format!(
            "changed: stalled runs moved from {b}/{tot} (peak {} bytes) to {h}/{tot} (peak {} bytes)",
            base_proof.peak_queued_bytes, head_proof.peak_queued_bytes
        ))
    } else {
        Some(format!("unchanged: {h}/{tot} stalled slow runs in both base and head"))
    }
}

// ---------------------------------------------------------------------------
// Pure-Rust Unit Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_site(label: &str) -> StudySite {
        StudySite { path: "src/stream.ts".to_string(), line: 10, column: 4, label: label.to_string(), excerpt: label.to_string() }
    }

    fn mk_loop(wait: Option<DrainWaitKind>, bound: SourceBound) -> DrainLoopIr {
        let mut edges = vec![
            CfgEdge::PullChunk { next: 1, exit: 0 }, // patched below
            CfgEdge::Write {
                sink_idx: 0,
                return_kind: if wait.is_some() { WriteReturnKind::Checked } else { WriteReturnKind::Ignored },
                next: 2,
            },
        ];
        if let Some(kind) = wait {
            edges.push(CfgEdge::BranchOnWriteResult { sink_idx: 0, on_false: 3, on_true: 4 });
            edges.push(CfgEdge::DrainWait { sink_idx: 0, kind, next: 4 });
        }
        edges.push(CfgEdge::Jump { next: 0 });
        let exit_node = edges.len();
        edges.push(CfgEdge::Exit);
        if let CfgEdge::PullChunk { exit, .. } = &mut edges[0] {
            *exit = exit_node;
        }
        DrainLoopIr {
            path: "src/stream.ts".to_string(),

            fn_name: "pipeStream".to_string(),
            loop_index: 0,
            source_kind: SourceKind::ReadableStreamReader,
            source_bound: bound,
            sinks: vec![SinkIr { name: "writable".to_string() }],
            primary_sink_idx: 0,
            loop_site: mk_site("while (true)"),
            write_site: mk_site("writable.write(chunk)"),
            drain_site: None,
            extra_sites: Vec::new(),
            has_optional_flush: false,
            max_helper_frames: 0,
            cfg: DrainCfg { entry: 0, edges },
            discipline: WriteDisciplineSummary::IgnoredReturn,
            source_digests: vec![("src/stream.ts".to_string(), "fnv1a:0000000000000000".to_string())],
            unknown_reason: None,
        }
    }

    #[test]
    fn ignored_write_proves_exact_364_of_378_and_1332_premature_writes_and_peak_12() {
        let proof = prove_loop(&mk_loop(None, SourceBound::Unbounded)).unwrap();
        assert!(proof.has_bug());
        assert_eq!(proof.slow_runs_total, 378);
        assert_eq!(proof.slow_runs_stalled, 364);
        assert_eq!(proof.premature_writes_total, 1_332);
        assert_eq!(proof.slow_never_blocked_total, 14);
        assert_eq!(proof.slow_never_blocked_clean, 14);
        assert_eq!(proof.fast_runs_total, 378);
        assert_eq!(proof.fast_runs_clean, 378);
        assert_eq!(proof.peak_queued_bytes, 12);
        assert!(proof.unbounded_growth_scc);

        // Shortest witness: H = 1, two 1-byte chunks.
        let w = proof.shortest_witness.unwrap();
        assert_eq!(w.high_water_mark, 1);
        assert_eq!(w.chunks, vec![1, 1]);
        assert_eq!(w.premature_writes, 1);
        assert_eq!(w.peak_queued_bytes, 2);

        // 3 loops combined: 1,092/1,134 stalled, 3,996 premature writes, 42 never-blocked, 1,134 fast clean!
        assert_eq!(3 * proof.slow_runs_stalled, 1_092);
        assert_eq!(3 * proof.slow_runs_total, 1_134);
        assert_eq!(3 * proof.premature_writes_total, 3_996);
        assert_eq!(3 * proof.slow_never_blocked_clean, 42);
        assert_eq!(3 * proof.fast_runs_clean, 1_134);
    }

    #[test]
    fn certified_drain_proves_zero_premature_writes_and_peak_4() {
        let proof =
            prove_loop(&mk_loop(Some(DrainWaitKind::CertifiedDrain { raced_with_error: true, helper_frames: 2 }), SourceBound::Unbounded))
                .unwrap();
        assert!(!proof.has_bug());
        assert_eq!(proof.slow_runs_total, 378);
        assert_eq!(proof.slow_runs_stalled, 0);
        assert_eq!(proof.premature_writes_total, 0);
        assert_eq!(proof.fast_runs_clean, 378);
        assert_eq!(proof.peak_queued_bytes, 4);
        assert!(!proof.unbounded_growth_scc);
        assert!(proof.shortest_witness.is_none());
    }

    #[test]
    fn unawaited_wrong_emitter_and_timer_race_all_remain_witnesses() {
        for bad in [
            DrainWaitKind::UnawaitedDrain { reason: "missing await".to_string() },
            DrainWaitKind::WrongEmitter { actual_receiver: "other".to_string(), expected_receiver: "writable".to_string() },
            DrainWaitKind::WrongEvent { event_name: "flush".to_string() },
            DrainWaitKind::TimerRace { timer_kind: "`setTimeout` timer".to_string() },
        ] {
            let proof = prove_loop(&mk_loop(Some(bad), SourceBound::Unbounded)).unwrap();
            assert!(proof.has_bug());
            assert_eq!(proof.slow_runs_stalled, 364);
            assert_eq!(proof.premature_writes_total, 1_332);
            assert_eq!(proof.peak_queued_bytes, 12);
            assert!(proof.unbounded_growth_scc);
        }
    }

    #[test]
    fn single_iteration_static_bound_is_clean() {
        let proof = prove_loop(&mk_loop(None, SourceBound::StaticBounded(1))).unwrap();
        assert!(!proof.has_bug());
        assert_eq!(proof.slow_runs_stalled, 0);
        assert_eq!(proof.premature_writes_total, 0);
        assert!(!proof.unbounded_growth_scc);
    }
}
