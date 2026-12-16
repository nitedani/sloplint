//! Pure Rust Schedule-Interleaving Superseded Stream Write Prover (`superseded-stream-write`).
//!
//! For each async submission pipeline with a latest-wins ownership contract, enumerates all
//! `14,012` ordered-start interleavings of `1..=3` concurrent requests (each performing `start`,
//! `1..=2` distinct accepted writes, and `close`; bounded `<= 12` events, `<= 20,000` schedules).
//!
//! Tracks live owner slot, latest submission identity, expected visible state (updated only by
//! the latest submission), and observed visible state (updated whenever the extracted write guard
//! permits), computing exact failure counts (first failure with live owner vs after owner cleared,
//! plus wrong final states) and the shortest distinguishing prefix.

use super::order_flow::{self, Action, Kind, Paths, Trace, Value};
use crate::flow::observe::ResolvedTarget;
use crate::model::{BinOp, FunctionId, Op, Program, Term, Test};
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ops::Range;

pub const MAX_REQUESTS: usize = 3;
pub const MAX_WRITES_PER_REQUEST: u8 = 2;
pub const MAX_EVENTS: usize = 12;
pub const MAX_SCHEDULES: u64 = 20_000;
/// Exact ordered-start schedule count across n = 1..=3 and writes in {1, 2}^n: 2 + 80 + 13,930 = 14,012.
pub const TOTAL_SCHEDULES: u64 = 14_012;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WriteGuard {
    /// Strict identity check (`slot === id`, `id === slot`, `Object.is(slot, id)`, or equivalent).
    StrictIdentity,
    /// No ownership guard protects this write.
    Unguarded,
    /// Only checks that the owner slot is non-null/truthy (`slot !== null`, `if (slot)`).
    NonNullOnly,
    /// Permits writes when the owner slot is cleared/null OR matches identity (`!slot || slot === id`).
    NullOrIdentity,
    /// Custom exact 3-state truth table `[idle, own, other]` that does not match the 4 canonical guards.
    CustomMask { allow_idle: bool, allow_own: bool, allow_other: bool },
    /// An ownership guard existed before an intervening `await` with no fresh post-await guard.
    SuspendedGuard,
    /// Guard references the owner slot in a way that cannot be reduced statically.
    OpaqueGuard { snippet: String },
}

impl WriteGuard {
    pub fn label(&self) -> String {
        match self {
            Self::StrictIdentity => "strict identity (`owner === id`)".to_string(),
            Self::Unguarded => "unguarded (no ownership check)".to_string(),
            Self::NonNullOnly => "non-null only (`owner !== null`)".to_string(),
            Self::NullOrIdentity => "null-or-identity (`owner == null || owner === id`)".to_string(),
            Self::CustomMask { allow_idle, allow_own, allow_other } => {
                format!("custom guard (idle={allow_idle}, own={allow_own}, other={allow_other})")
            }
            Self::SuspendedGuard => "suspended guard (unresolved await between guard and write)".to_string(),
            Self::OpaqueGuard { snippet } => format!("opaque ownership guard (`{snippet}`)"),
        }
    }

    /// Exact `[idle, own, other]` write permission mask when statically known.
    pub fn mask(&self) -> Option<[bool; 3]> {
        match self {
            Self::StrictIdentity => Some([false, true, false]),
            Self::Unguarded => Some([true, true, true]),
            Self::NonNullOnly => Some([false, true, true]),
            Self::NullOrIdentity => Some([true, true, false]),
            Self::CustomMask { allow_idle, allow_own, allow_other } => Some([*allow_idle, *allow_own, *allow_other]),
            Self::SuspendedGuard | Self::OpaqueGuard { .. } => None,
        }
    }

    /// Severity rank for choosing the primary write when a sink has multiple writes.
    pub fn severity_rank(&self) -> u8 {
        match self {
            Self::Unguarded => 5,
            Self::NonNullOnly => 4,
            Self::CustomMask { .. } => 3,
            Self::NullOrIdentity => 2,
            Self::SuspendedGuard | Self::OpaqueGuard { .. } => 1,
            Self::StrictIdentity => 0,
        }
    }
}

/// How the submission allocates its per-request identity token.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum AllocationKind {
    NewObject,
    FreshSymbol,
    ObjectLiteral,
    CounterIncrement,
    UuidCall,
}

impl AllocationKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::NewObject => "fresh `new` instance",
            Self::FreshSymbol => "fresh `Symbol()`",
            Self::ObjectLiteral => "fresh object token",
            Self::CounterIncrement => "incremented request counter",
            Self::UuidCall => "fresh UUID token",
        }
    }
}

/// One state/cache write extracted from a streaming sink.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SinkWriteIr {
    pub target_label: String,
    pub sink_kind: String,
    pub guard: WriteGuard,
    pub site: StudySite,
    pub guard_site: Option<StudySite>,
}

/// One extracted async submission / streaming ownership candidate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LatestCandidateIr {
    pub path: String,
    pub container_name: String,
    pub submit_name: String,
    pub owner_slot: String,
    pub identity_var: String,
    pub allocation_kind: AllocationKind,
    pub target_label: String,
    pub clears_target_on_start: bool,
    pub clears_owner_on_close_guarded: bool,
    pub clears_owner_on_close_unguarded: bool,
    pub has_sibling_identity_guard: bool,
    pub writes: Vec<SinkWriteIr>,
    pub blocking_reasons: Vec<String>,
    pub sites: Vec<StudySite>,
    pub source_digests: Vec<(String, String)>,
}

// ---------------------------------------------------------------------------
// Schedule Events, Witness & Proof Types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ScheduleEvent {
    Start(u8),
    Write(u8, u8),
    Close(u8),
}

impl ScheduleEvent {
    fn req_char(req: u8) -> char {
        (b'A' + req) as char
    }

    pub fn token_pair(self) -> [u8; 2] {
        match self {
            Self::Start(i) => [b'S', b'A' + i],
            Self::Write(i, _) => [b'W', b'A' + i],
            Self::Close(i) => [b'C', b'A' + i],
        }
    }

    pub fn step_label(self) -> String {
        match self {
            Self::Start(i) => format!("Start {}", Self::req_char(i)),
            Self::Write(i, k) => format!("write {}{k}", Self::req_char(i)),
            Self::Close(i) => format!("close {}", Self::req_char(i)),
        }
    }

    pub fn human_label(self, is_final_publish: bool) -> String {
        match self {
            Self::Start(i) => format!("Start {}", Self::req_char(i)),
            Self::Write(i, _) => {
                if is_final_publish {
                    format!("{} publishes", Self::req_char(i))
                } else {
                    format!("{} writes", Self::req_char(i))
                }
            }
            Self::Close(i) => format!("{} closes", Self::req_char(i)),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FailureKind {
    None,
    LiveOwner,
    AfterClear,
}

impl FailureKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::None => "clean",
            Self::LiveOwner => "live owner active",
            Self::AfterClear => "after owner cleared",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LatestWitness {
    pub events: Vec<ScheduleEvent>,
    pub kind: FailureKind,
    pub observed: Option<(u8, u8)>,
    pub expected: Option<(u8, u8)>,
    pub live_owner: Option<u8>,
    pub latest_submission: Option<u8>,
}

impl LatestWitness {
    pub fn summary_line(&self) -> String {
        let last_idx = self.events.len().saturating_sub(1);
        self.events.iter().enumerate().map(|(idx, ev)| ev.human_label(idx == last_idx)).collect::<Vec<_>>().join(", ")
    }

    pub fn step_chain(&self) -> String {
        self.events.iter().map(|ev| ev.step_label()).collect::<Vec<_>>().join(" -> ")
    }

    pub fn compact_code(&self) -> String {
        let mut s = String::with_capacity(self.events.len() * 2);
        for ev in &self.events {
            let [a, b] = ev.token_pair();
            s.push(a as char);
            s.push(b as char);
        }
        s
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LatestProof {
    pub total_schedules: u64,
    pub failed_schedules: u64,
    pub failed_live_owner: u64,
    pub failed_after_clear: u64,
    pub wrong_final_states: u64,
    pub states_explored: usize,
    pub guard: WriteGuard,
    pub shortest_witness: Option<LatestWitness>,
}

impl LatestProof {
    pub fn has_bug(&self) -> bool {
        self.failed_schedules > 0 || self.wrong_final_states > 0
    }
}

// ---------------------------------------------------------------------------
// Pure Rust Memoized Schedule Prover
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct LatestModel {
    /// Permission mask `[allow_when_idle, allow_when_own, allow_when_other]`.
    mask: [bool; 3],
    clears_on_start: bool,
    clears_owner_on_close_guarded: bool,
    clears_owner_on_close_unguarded: bool,
}

impl LatestModel {
    fn from_candidate(cand: &LatestCandidateIr) -> Result<(Self, WriteGuard), String> {
        if !cand.blocking_reasons.is_empty() {
            return Err(cand.blocking_reasons.join("; "));
        }
        let primary = cand.writes.first().ok_or_else(|| "no streaming state writes found".to_string())?;
        // If any write has a suspended or opaque guard and no write has a provably failing concrete guard,
        // soundness requires returning Unknown.
        if let Some(mask) = primary.guard.mask() {
            if mask == [false, true, false]
                && let Some(blocker) = cand.writes.iter().find(|w| w.guard.mask().is_none())
            {
                return Err(blocker.guard.label());
            }
            Ok((
                Self {
                    mask,
                    clears_on_start: cand.clears_target_on_start,
                    clears_owner_on_close_guarded: cand.clears_owner_on_close_guarded,
                    clears_owner_on_close_unguarded: cand.clears_owner_on_close_unguarded,
                },
                primary.guard.clone(),
            ))
        } else {
            Err(primary.guard.label())
        }
    }

    fn allows_write(&self, owner: Option<u8>, req: u8) -> bool {
        match owner {
            None => self.mask[0],
            Some(cur) if cur == req => self.mask[1],
            Some(_) => self.mask[2],
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct SimState {
    step: [u8; MAX_REQUESTS],
    owner: Option<u8>,
    latest: Option<u8>,
    shown: Option<(u8, u8)>,
    expected: Option<(u8, u8)>,
    first_failure: FailureKind,
}

impl Default for SimState {
    fn default() -> Self {
        Self { step: [0; MAX_REQUESTS], owner: None, latest: None, shown: None, expected: None, first_failure: FailureKind::None }
    }
}

#[derive(Debug, Clone, Copy, Default)]
struct MemoCounts {
    total: u64,
    failed_live: u64,
    failed_after_clear: u64,
    wrong_final: u64,
}

impl MemoCounts {
    fn add_assign(&mut self, other: Self) {
        self.total += other.total;
        self.failed_live += other.failed_live;
        self.failed_after_clear += other.failed_after_clear;
        self.wrong_final += other.wrong_final;
    }
}

fn transition(state: SimState, req: usize, writes: [u8; MAX_REQUESTS], model: &LatestModel) -> (SimState, ScheduleEvent) {
    let i = req as u8;
    let step = state.step[req];
    let mut next = state;
    next.step[req] += 1;

    let ev = if step == 0 {
        next.owner = Some(i);
        next.latest = Some(i);
        if model.clears_on_start {
            next.shown = None;
            next.expected = None;
        }
        ScheduleEvent::Start(i)
    } else if step <= writes[req] {
        if next.latest == Some(i) {
            next.expected = Some((i, step));
        }
        if model.allows_write(next.owner, i) {
            next.shown = Some((i, step));
        }
        ScheduleEvent::Write(i, step)
    } else {
        if model.clears_owner_on_close_unguarded || (model.clears_owner_on_close_guarded && next.owner == Some(i)) {
            next.owner = None;
        }
        ScheduleEvent::Close(i)
    };

    if next.shown != next.expected && next.first_failure == FailureKind::None {
        next.first_failure = if next.owner.is_some() { FailureKind::LiveOwner } else { FailureKind::AfterClear };
    }

    (next, ev)
}

fn count_schedules(
    state: SimState,
    n: usize,
    writes: [u8; MAX_REQUESTS],
    model: &LatestModel,
    memo: &mut BTreeMap<SimState, MemoCounts>,
) -> MemoCounts {
    if let Some(&cached) = memo.get(&state) {
        return cached;
    }

    let mut done = true;
    let mut acc = MemoCounts::default();

    for req in 0..n {
        let step = state.step[req];
        if step > writes[req] + 1 || (step == 0 && req > 0 && state.step[req - 1] == 0) {
            continue;
        }
        done = false;
        let (next, _) = transition(state, req, writes, model);
        acc.add_assign(count_schedules(next, n, writes, model, memo));
    }

    if done {
        acc.total = 1;
        match state.first_failure {
            FailureKind::LiveOwner => acc.failed_live = 1,
            FailureKind::AfterClear => acc.failed_after_clear = 1,
            FailureKind::None => {}
        }
        if state.shown != state.expected {
            acc.wrong_final = 1;
        }
    }

    memo.insert(state, acc);
    acc
}

/// Finds the shortest failing prefix (by event count, then lexical trace order) across all `(n, writes)`.
fn find_shortest_witness(model: &LatestModel) -> Option<LatestWitness> {
    let mut best: Option<LatestWitness> = None;

    for n in 1..=MAX_REQUESTS {
        for mask in 0..(1usize << n) {
            let writes = std::array::from_fn(|i| if i < n { 1 + ((mask >> i) & 1) as u8 } else { 0 });
            if let Some(cand) = bfs_shortest_for_vector(n, writes, model, best.as_ref().map(|w| w.events.len())) {
                let is_better = match &best {
                    None => true,
                    Some(prev) => (cand.events.len(), cand.compact_code()) < (prev.events.len(), prev.compact_code()),
                };
                if is_better {
                    best = Some(cand);
                }
            }
        }
    }

    best
}

fn bfs_shortest_for_vector(n: usize, writes: [u8; MAX_REQUESTS], model: &LatestModel, depth_cap: Option<usize>) -> Option<LatestWitness> {
    let mut queue: VecDeque<(SimState, Vec<ScheduleEvent>)> = VecDeque::new();
    let mut visited: BTreeSet<SimState> = BTreeSet::new();
    let start = SimState::default();
    visited.insert(start);
    queue.push_back((start, Vec::new()));

    let mut best_at_depth: Option<LatestWitness> = None;
    let mut min_depth = depth_cap.unwrap_or(MAX_EVENTS);

    while let Some((state, trace)) = queue.pop_front() {
        if trace.len() >= min_depth {
            continue;
        }
        // Expand in deterministic order; lexical tie-breaking compares the full prefix trace.
        for req in 0..n {
            let step = state.step[req];
            if step > writes[req] + 1 || (step == 0 && req > 0 && state.step[req - 1] == 0) {
                continue;
            }
            let (next, ev) = transition(state, req, writes, model);
            let mut next_trace = trace.clone();
            next_trace.push(ev);

            if next.first_failure != FailureKind::None {
                let witness = LatestWitness {
                    events: next_trace,
                    kind: next.first_failure,
                    observed: next.shown,
                    expected: next.expected,
                    live_owner: next.owner,
                    latest_submission: next.latest,
                };
                if witness.events.len() <= min_depth {
                    let replace = match &best_at_depth {
                        None => true,
                        Some(prev) => (witness.events.len(), witness.compact_code()) < (prev.events.len(), prev.compact_code()),
                    };
                    if replace {
                        min_depth = witness.events.len();
                        best_at_depth = Some(witness);
                    }
                }
                continue;
            }

            if next_trace.len() < min_depth && visited.insert(next) {
                queue.push_back((next, next_trace));
            }
        }
    }

    best_at_depth
}

pub fn prove_candidate(cand: &LatestCandidateIr) -> Result<LatestProof, String> {
    let (model, guard) = LatestModel::from_candidate(cand)?;
    prove_model(model, guard)
}

fn prove_model(model: LatestModel, guard: WriteGuard) -> Result<LatestProof, String> {
    let mut total = MemoCounts::default();
    let mut states_explored = 0usize;

    for n in 1..=MAX_REQUESTS {
        for mask in 0..(1usize << n) {
            let writes = std::array::from_fn(|i| if i < n { 1 + ((mask >> i) & 1) as u8 } else { 0 });
            let mut memo = BTreeMap::new();
            let sub = count_schedules(SimState::default(), n, writes, &model, &mut memo);
            states_explored += memo.len();
            total.add_assign(sub);
            if total.total > MAX_SCHEDULES {
                return Err(format!("schedule bound exceeded ({} > {MAX_SCHEDULES})", total.total));
            }
        }
    }

    let failed_schedules = total.failed_live + total.failed_after_clear;
    let shortest_witness = if failed_schedules > 0 || total.wrong_final > 0 { find_shortest_witness(&model) } else { None };

    Ok(LatestProof {
        total_schedules: total.total,
        failed_schedules,
        failed_live_owner: total.failed_live,
        failed_after_clear: total.failed_after_clear,
        wrong_final_states: total.wrong_final,
        states_explored,
        guard,
        shortest_witness,
    })
}

/// Evaluates the exact same witness event sequence against another candidate (used for base vs head contrast).
fn replay_witness(cand: &LatestCandidateIr, witness: &LatestWitness) -> Option<bool> {
    let (model, _) = LatestModel::from_candidate(cand).ok()?;
    let mut state = SimState::default();
    let mut writes = [MAX_WRITES_PER_REQUEST; MAX_REQUESTS];
    for ev in &witness.events {
        if let ScheduleEvent::Close(i) = *ev {
            let idx = i as usize;
            let count = witness.events.iter().filter(|e| matches!(e, ScheduleEvent::Write(r, _) if *r == i)).count() as u8;
            writes[idx] = count.max(1);
        }
    }
    for ev in &witness.events {
        let req = match *ev {
            ScheduleEvent::Start(i) | ScheduleEvent::Write(i, _) | ScheduleEvent::Close(i) => i as usize,
        };
        let (next, _) = transition(state, req, writes, &model);
        state = next;
    }
    Some(state.first_failure == FailureKind::None && state.shown == state.expected)
}

// ---------------------------------------------------------------------------
// Study Entry Point & Case Construction
// ---------------------------------------------------------------------------

fn allocation(t: &Trace, v: Value) -> Option<AllocationKind> {
    match t.values[t.resolve(v)] {
        Kind::Call(i) => {
            let c = t.events[i].call()?;
            if c.new {
                Some(AllocationKind::NewObject)
            } else if matches!(c.binding, ResolvedTarget::Global { name: "Symbol", .. }) {
                Some(AllocationKind::FreshSymbol)
            } else if c.name == "randomUUID" && c.receiver.is_some_and(|r| matches!(t.values[r], Kind::Global("crypto"))) {
                Some(AllocationKind::UuidCall)
            } else {
                None
            }
        }
        Kind::Object => Some(AllocationKind::ObjectLiteral),
        Kind::Binary(BinOp::Add, _, step) if t.number(step) == Some(1.) => Some(AllocationKind::CounterIncrement),
        _ => None,
    }
}

fn display(t: &Trace, cell: Value) -> String {
    if let Kind::Field(base, field) = t.values[cell] {
        format!("{}.{field}", display(t, base))
    } else {
        t.module_binding(cell).map_or_else(|| t.label(cell).into(), |(_, key)| key.into())
    }
}

#[derive(Default)]
struct Submission {
    writes: Vec<SinkWriteIr>,
    reasons: Vec<String>,
    guarded_clear: bool,
    unguarded_clear: bool,
    sibling: Option<StudySite>,
    resets: BTreeSet<Value>,
    cleared: bool,
    aborted_previous: bool,
    helpers: Vec<StudySite>,
}

impl Submission {
    fn cleanup(&mut self, t: &Trace, owner: Owner, events: Range<usize>) {
        for i in events {
            let guarded = owner.guarded(t, i, [false, true, false]);
            if let Action::Write { cell, value } = t.events[i].action
                && cell == owner.slot
                && (t.nullish(value) || t.number(value) == Some(0.))
            {
                self.guarded_clear |= guarded;
                self.unguarded_clear |= !guarded;
            }
            if guarded && matches!(t.events[i].action, Action::Write { .. } | Action::Call(_)) {
                self.sibling = Some(t.events[i].site(t.p, "ownership-guarded cleanup"));
            }
        }
    }

    fn sink(&mut self, t: &Trace, paths: &Paths, submit: FunctionId, owner: Owner, events: Range<usize>, kind: &str) {
        let start = events.start;
        for i in events {
            let e = &t.events[i];
            let (cell, value) = match &e.action {
                Action::Write { cell, value } if *cell != owner.slot && t.shared(submit, *cell) => (*cell, *value),
                Action::Call(c)
                    if c.target == Some(submit) || c.callee.and_then(|v| t.initializer(t.cell(v))?.function()) == Some(submit) =>
                {
                    self.reasons.push("unmodeled callback resubmission".into());
                    continue;
                }
                Action::Call(c) if c.target.is_none() && !c.args.is_empty() => {
                    let Some(cell) = c.receiver.or(c.callee).map(|v| t.cell(v)).filter(|&v| t.shared(submit, v)) else { continue };
                    if c.receiver.is_none() && !matches!(t.values[cell], Kind::Binding(..)) {
                        continue;
                    }
                    if c.receiver.is_some() && matches!(c.name, "push" | "unshift" | "append" | "add" | "splice") {
                        self.reasons.push("merging or append operation".into());
                        continue;
                    }
                    // Resolved helpers contribute their own stores. For opaque methods, only
                    // model keyed replacement, not arbitrary calls on a shared receiver.
                    if c.receiver.is_some() && !(c.name == "set" && c.args.len() == 2) {
                        continue;
                    }
                    if c.args.len() > 1 {
                        let key = c.args[0];
                        if t.depends_on(key, owner.token, i)
                            || (0..t.p.function(submit).params.len() as u32)
                                .any(|l| t.parameter(submit, l).is_some_and(|v| t.depends_on(key, v, i)))
                        {
                            self.reasons.push("independent per-request write key".into());
                            continue;
                        }
                    }
                    (cell, *c.args.last().unwrap())
                }
                _ => continue,
            };
            if t.nullish(value) || t.bool_value(value).is_some() {
                continue;
            }
            if t.closure(value).is_some() || t.depends_on(value, cell, i) {
                self.reasons.push("merging or append reducer".into());
                continue;
            }
            if matches!(t.values[cell], Kind::Indexed(_, _)) {
                self.reasons.push("independent or unresolved computed write key".into());
                continue;
            }
            if self.aborted_previous
                && e.guards
                    .iter()
                    .any(|&(v, _)| matches!(t.values[t.cell(v)], Kind::Field(base, "aborted") if t.depends_on(base, owner.token, i)))
            {
                self.reasons.push("cancellation-gated write after aborting the previous owner".into());
            }
            let guard = owner.guard(t, paths, start, i);
            if e.depth() > 0 {
                self.helpers.push(e.site(t.p, "shared write in helper"));
            }
            let target_label = display(t, cell);
            self.cleared |= self.resets.contains(&cell);
            let site = e.root_site(t.p, format!("{kind} writes {target_label}"));
            self.writes.push(SinkWriteIr { target_label, sink_kind: kind.into(), guard, site, guard_site: None });
        }
    }
}

fn candidate(t: &Trace, id: FunctionId, store: usize, owner: Owner, allocation_kind: AllocationKind) -> Option<LatestCandidateIr> {
    let p = t.p;
    if owner.guarded(t, store, [true, false, false]) {
        return None;
    }
    let aborted_previous = t.calls(0..store).any(|(_, c)| c.name == "abort" && c.receiver == Some(owner.slot));
    let mut submission = Submission { aborted_previous, ..Submission::default() };
    let end = t.events.len();
    let handoff = t.awaits(0..end).map(|(i, _)| i).next().unwrap_or(end);
    for (_, cell, v) in t.writes(0..handoff) {
        if t.nullish(v) || matches!(t.values[t.resolve(v)], Kind::Text("")) {
            submission.resets.insert(cell);
        }
    }
    for (_, c) in t.calls(0..handoff) {
        if let Some(v) = c.callee
            && c.args.first().is_some_and(|&a| {
                t.nullish(a)
                    || t.bool_value(a) == Some(false)
                    || matches!(t.values[t.resolve(a)], Kind::Text("") | Kind::Zero)
                    || t.writes(0..handoff)
                        .any(|(_, cell, value)| matches!(t.values[cell], Kind::Field(base, _) if base == t.resolve(a)) && t.nullish(value))
            })
        {
            submission.resets.insert(t.cell(v));
        }
    }
    submission.cleanup(t, owner, store + 1..end);
    for (_, c) in t.calls(store + 1..end) {
        let Some(&arg) = c.args.first() else { continue };
        let (callback, kind) = if matches!(c.binding, ResolvedTarget::Global { name: "WritableStream", constructor: true }) {
            if let Some(close) = t.property(arg, "close").and_then(|v| t.closure(v)) {
                let mut tail = t.clone();
                let run = tail.run_until(close, id);
                submission.cleanup(&tail, owner, run.events);
            }
            (t.property(arg, "write"), "WritableStream.write")
        } else if c.receiver.is_some() && c.name == "then" {
            (Some(arg), "Promise.then callback")
        } else if matches!(c.name, "on" | "addEventListener")
            && matches!(t.values[t.resolve(arg)], Kind::Text("data" | "chunk" | "message"))
        {
            (c.args.get(1).copied(), "stream event callback")
        } else {
            continue;
        };
        if let Some(cb) = callback.and_then(|v| t.closure(v)) {
            let mut sink = t.clone();
            let run = sink.run_until(cb, id);
            let paths = Paths::for_run(&sink, cb, run.events.clone());
            submission.sink(&sink, &paths, id, owner, run.events, kind);
        }
    }
    if handoff < end && submission.writes.is_empty() && submission.reasons.is_empty() {
        let stream = (store + 1..end).find(|&i| {
            matches!(t.events[i].action, Action::Branch { .. })
                && matches!(t.events[i].flow(p).blocks[t.events[i].block() as usize].term, Term::Branch { test: Test::More, .. })
        });
        let kind = if stream.is_some() { "stream loop" } else { "post-await" };
        submission.sink(t, &Paths::new(t, id), id, owner, stream.unwrap_or(handoff)..end, kind);
    }
    if submission.writes.is_empty() && submission.reasons.is_empty() {
        return None;
    }
    if submission.sibling.is_none() && !(submission.cleared && submission.unguarded_clear) {
        return None;
    }
    submission.writes.sort_by_key(|w| std::cmp::Reverse(w.guard.severity_rank()));
    let mut sites = vec![];
    if let Some(w) = submission.writes.first() {
        sites.push(w.site.clone());
    }
    let slot = display(t, owner.slot);
    sites.push(t.events[store].site(p, format!("shared owner {slot} updated")));
    sites.extend(submission.sibling.clone());
    sites.extend(submission.helpers);
    let identity_var = t
        .writes(0..store)
        .find_map(|(_, cell, v)| {
            (t.same(v, owner.token) && matches!(t.values[cell], Kind::Binding(f, _) if f == id)).then(|| display(t, cell))
        })
        .unwrap_or_else(|| t.events[store].stored_name(p).unwrap_or_else(|| t.label(owner.token)).into());
    Some(LatestCandidateIr {
        path: p.function_path(id).to_string(),
        container_name: order_flow::parent(p, id)
            .map(|f| order_flow::name(p, f).into())
            .or_else(|| p.function(id).class.clone())
            .unwrap_or_else(|| "module".into()),
        submit_name: order_flow::name(p, id).into(),
        owner_slot: slot,
        identity_var,
        allocation_kind,
        target_label: submission.writes.first().map_or_else(|| "shared state".into(), |w| w.target_label.clone()),
        clears_target_on_start: submission.cleared,
        clears_owner_on_close_guarded: submission.guarded_clear,
        clears_owner_on_close_unguarded: submission.unguarded_clear,
        has_sibling_identity_guard: submission.sibling.is_some(),
        blocking_reasons: submission.reasons,
        writes: submission.writes,
        source_digests: order_flow::digests(p, &sites),
        sites,
    })
}

fn extract(p: &Program) -> Vec<LatestCandidateIr> {
    use rayon::prelude::*;
    let ids: Vec<FunctionId> = order_flow::functions(p)
        .filter_map(|(id, body)| {
            (body.ops.iter().any(|op| matches!(op, Op::Store { .. } | Op::StoreOuter { .. }))
                && body.ops.iter().any(|op| matches!(op, Op::Await { .. } | Op::Iterate { .. } | Op::Closure { .. })))
            .then_some(id)
        })
        .collect();
    ids.into_par_iter()
        .flat_map(|id| {
            let mut local = vec![];
            let mut t = Trace::lifecycle(p);
            let run = t.run(id, None, &[]);
            for (i, slot, token) in t.writes(run.events) {
                if t.shared(id, slot)
                    && (t.events[i].depth() == 0 || t.awaits(0..i).next().is_none())
                    && let Some(kind) = allocation(&t, token)
                    && let Some(candidate) = candidate(&t, id, i, Owner { slot, token }, kind)
                {
                    local.push(candidate);
                }
            }
            local
        })
        .collect()
}

#[derive(Clone, Copy)]
struct Owner {
    slot: Value,
    token: Value,
}

impl Owner {
    fn predicate(self, t: &Trace, v: Value) -> Option<[bool; 3]> {
        if t.cell(v) == self.slot {
            return Some([false, true, true]);
        }
        let (a, b, invert) = match t.values[t.resolve(v)] {
            Kind::Not(x) => return Some(self.predicate(t, x)?.map(|b| !b)),
            Kind::Binary(BinOp::Eq | BinOp::StrictEq, a, b) => (a, b, false),
            Kind::Binary(BinOp::NotEq | BinOp::StrictNotEq, a, b) => (a, b, true),
            Kind::Call(i) => {
                let call = t.events[i].call()?;
                if call.name != "is" || !matches!(t.values[call.receiver?], Kind::Global("Object")) {
                    return None;
                }
                (*call.args.first()?, *call.args.get(1)?, false)
            }
            _ => return None,
        };
        let other = if t.cell(a) == self.slot {
            b
        } else if t.cell(b) == self.slot {
            a
        } else {
            return None;
        };
        if t.cell(other) == self.slot {
            return None;
        }
        if t.same(other, self.token) {
            Some([invert, !invert, invert])
        } else if t.nullish(other) || t.number(other) == Some(0.) {
            Some([!invert, invert, invert])
        } else {
            None
        }
    }

    fn guarded(self, t: &Trace, index: usize, mask: [bool; 3]) -> bool {
        t.events[index].guards.iter().any(|&(v, holds)| self.predicate(t, v).is_some_and(|m| m.map(|b| b == holds) == mask))
    }

    // Follow both arms of short-circuit conditions, including early exits in extracted helpers.
    fn guard(self, t: &Trace, paths: &Paths, start: usize, write: usize) -> WriteGuard {
        let mut todo = vec![(paths.at(start), [true; 3], false, false)];
        let mut seen = BTreeSet::new();
        let mut allowed = [false; 3];
        while let Some((at, mask, checked, mut suspended)) = todo.pop() {
            if !seen.insert((at, mask, checked, suspended)) {
                continue;
            }
            if let Some(i) = paths.event(at) {
                if i == write {
                    if suspended {
                        return WriteGuard::SuspendedGuard;
                    }
                    for (allow, reached) in allowed.iter_mut().zip(mask) {
                        *allow |= reached;
                    }
                    continue;
                }
                let e = &t.events[i];
                match e.action {
                    Action::Branch { value, .. } => {
                        if let Some(mut test) = self.predicate(t, value) {
                            if matches!(
                                e.flow(t.p).blocks[e.block() as usize].term,
                                Term::Branch { test: Test::Nullish | Test::Null | Test::Undefined, .. }
                            ) {
                                test = test.map(|v| !v);
                            }
                            for holds in [true, false] {
                                let next = std::array::from_fn(|j| mask[j] && test[j] == holds);
                                if next != [false; 3] {
                                    todo.extend(paths.next(at, Some(holds)).into_iter().map(|pos| (pos, next, true, false)));
                                }
                            }
                            continue;
                        }
                        if t.depends_on(value, self.slot, i) {
                            return WriteGuard::OpaqueGuard { snippet: e.site(t.p, "ownership check").excerpt };
                        }
                    }
                    Action::Await(_) if checked => suspended = true,
                    _ => {}
                }
            }
            todo.extend(paths.next(at, None).into_iter().map(|pos| (pos, mask, checked, suspended)));
        }
        match allowed {
            [false, true, false] => WriteGuard::StrictIdentity,
            [true, true, true] => WriteGuard::Unguarded,
            [false, true, true] => WriteGuard::NonNullOnly,
            [true, true, false] => WriteGuard::NullOrIdentity,
            [allow_idle, allow_own, allow_other] => WriteGuard::CustomMask { allow_idle, allow_own, allow_other },
        }
    }
}

type BaseEntry<'a> = (&'a LatestCandidateIr, Result<LatestProof, String>);

pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let head_ir = extract(head);
    let mut cache = BTreeMap::new();
    let mut cached = |cand: &LatestCandidateIr| {
        let (model, guard) = LatestModel::from_candidate(cand)?;
        cache.entry(model).or_insert_with(|| prove_model(model, guard)).clone()
    };
    let base_ir = base.map(extract);

    let mut base_by_full: BTreeMap<(String, String, String, String), BaseEntry<'_>> = BTreeMap::new();
    let mut base_by_submit: BTreeMap<(String, String), BaseEntry<'_>> = BTreeMap::new();
    let mut single_base: Option<BaseEntry<'_>> = None;

    if let Some(ref b_ir) = base_ir {
        for bc in b_ir {
            let res = cached(bc);
            base_by_full
                .insert((bc.path.clone(), bc.container_name.clone(), bc.submit_name.clone(), bc.owner_slot.clone()), (bc, res.clone()));
            base_by_submit.entry((bc.path.clone(), bc.submit_name.clone())).or_insert((bc, res.clone()));
            if b_ir.len() == 1 {
                single_base = Some((bc, res));
            }
        }
    }

    let mut used_ids = BTreeSet::new();
    let mut cases = Vec::new();
    for cand in head_ir.iter() {
        let fallback = if head_ir.len() == 1 { single_base.as_ref() } else { None };
        let base_match = base_by_full
            .get(&(cand.path.clone(), cand.container_name.clone(), cand.submit_name.clone(), cand.owner_slot.clone()))
            .or_else(|| base_by_submit.get(&(cand.path.clone(), cand.submit_name.clone())))
            .or(fallback);
        cases.push(build_case(cand, cached(cand), base.is_some(), base_match, &mut used_ids));
    }

    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

fn build_case(
    cand: &LatestCandidateIr,
    proof: Result<LatestProof, String>,
    has_base: bool,
    base_match: Option<&BaseEntry<'_>>,
    used_ids: &mut BTreeSet<String>,
) -> StudyCase {
    let base_id = format!("latest:{}:{}:{}", cand.path, cand.container_name, cand.submit_name);
    let mut id = base_id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{base_id}-{suffix}");
        suffix += 1;
    }

    let title = format!("Superseded stream write ownership: `{}` -> `{}` (`{}`)", cand.submit_name, cand.target_label, cand.owner_slot);
    let sites = collect_sites(&cand.sites);

    match proof {
        Err(reason) => build_unknown_case(id, title, cand, reason, sites),
        Ok(proof) => build_proved_case(id, title, cand, &proof, has_base, base_match, sites),
    }
}

fn build_proved_case(
    id: String,
    title: String,
    cand: &LatestCandidateIr,
    proof: &LatestProof,
    has_base: bool,
    base_match: Option<&BaseEntry<'_>>,
    sites: Vec<StudySite>,
) -> StudyCase {
    let status = if proof.has_bug() { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };
    let (diff_note, replay_notes) = compute_diff_contrast(has_base, base_match, cand, proof);

    let headline = if proof.has_bug() {
        let witness_text =
            proof.shortest_witness.as_ref().map_or_else(|| "Start A, Start B, A publishes".to_string(), LatestWitness::summary_line);
        format!(
            "`{}` allows {}/{} stale streaming writes to `{}` ({} with live owner + {} after clear, {} wrong final states; guard: {}; shortest witness: {}).",
            cand.submit_name,
            proof.failed_schedules,
            proof.total_schedules,
            cand.target_label,
            proof.failed_live_owner,
            proof.failed_after_clear,
            proof.wrong_final_states,
            proof.guard.label(),
            witness_text,
        )
    } else {
        format!(
            "`{}` blocks superseded streaming writes to `{}` across all {}/{} interleavings (0 stale writes, 0 wrong final states; guard: {}).",
            cand.submit_name,
            cand.target_label,
            proof.total_schedules,
            proof.total_schedules,
            proof.guard.label(),
        )
    };

    let mut summary_metrics = vec![
        ("Stale streaming writes".to_string(), format!("{}/{}", proof.failed_schedules, proof.total_schedules)),
        ("Live-owner / post-clear fails".to_string(), format!("{} / {}", proof.failed_live_owner, proof.failed_after_clear)),
        ("Wrong final states".to_string(), proof.wrong_final_states.to_string()),
        ("Write guard".to_string(), proof.guard.label()),
        ("Owner slot".to_string(), format!("{} === {}", cand.owner_slot, cand.identity_var)),
        ("States explored".to_string(), proof.states_explored.to_string()),
    ];
    if let Some(ref note) = diff_note {
        summary_metrics.push(("Diff contrast".to_string(), note.clone()));
    }

    let input = proof.shortest_witness.as_ref().map_or_else(
        || {
            format!(
                "all {} ordered-start interleavings of 1..={MAX_REQUESTS} requests (1..={MAX_WRITES_PER_REQUEST} writes each)",
                proof.total_schedules
            )
        },
        LatestWitness::summary_line,
    );

    let mut observations = Vec::new();
    if let Some(ref w) = proof.shortest_witness {
        observations.push(format!(
            "Shortest witness ({} events, {}): {} [{}].",
            w.events.len(),
            w.kind.label(),
            w.summary_line(),
            w.step_chain(),
        ));
    }
    observations.push(format!(
        "Schedule breakdown ({} total ordered-start interleavings of 1..={MAX_REQUESTS} requests): {} failed ({} with live owner + {} after owner cleared), {} wrong final states.",
        proof.total_schedules,
        proof.failed_schedules,
        proof.failed_live_owner,
        proof.failed_after_clear,
        proof.wrong_final_states,
    ));
    observations.push(format!(
        "Extracted pipeline: `{}` allocates `{}` ({}), stores in `{}`, writes `{}` with guard {} (clears on start: {}, guarded close clear: {}).",
        cand.submit_name,
        cand.identity_var,
        cand.allocation_kind.label(),
        cand.owner_slot,
        cand.target_label,
        proof.guard.label(),
        cand.clears_target_on_start,
        cand.clears_owner_on_close_guarded,
    ));
    if let Some(ref note) = diff_note {
        observations.push(format!("Diff contrast vs base: {note}."));
    }
    observations.extend(replay_notes);

    let alternatives = if proof.has_bug() {
        vec![StudyAlternative {
            id: "strict-identity-guard".to_string(),
            label: format!("guard write with `if ({} === {})`", cand.owner_slot, cand.identity_var),
            summary: format!(
                "0/{} stale writes and 0 wrong final states across all 1..={MAX_REQUESTS} concurrent submissions",
                proof.total_schedules
            ),
            outcome: vec![format!("0/{} failed schedules", proof.total_schedules)],
            code: Some(format!("if ({} === {}) {{\n  // perform write to {}\n}}", cand.owner_slot, cand.identity_var, cand.target_label)),
            highlight: None,
            breaks: false,
        }]
    } else {
        Vec::new()
    };

    let assumptions = vec![
        format!(
            "Single mounted owner slot `{}` with 1..={MAX_REQUESTS} concurrent submissions (ordered starts by symmetry), each emitting 1..={MAX_WRITES_PER_REQUEST} distinct accepted values then closing (<= {MAX_EVENTS} events, <= {MAX_SCHEDULES} schedules).",
            cand.owner_slot
        ),
        "Latest-wins overwrite contract: only the latest submission may update the visible shared state; closing an owner never restores an earlier superseded request's authority.".to_string(),
        "Normal stream completion without external cancellation, callback resubmission, or other unmodeled writers to the shared target.".to_string(),
    ];

    let coverage = format!(
        "exhaustive ordered-start interleaving proof across {} schedules (1..={MAX_REQUESTS} requests, <= {MAX_EVENTS} events, {} memoized states)",
        proof.total_schedules, proof.states_explored
    );

    StudyCase {
        study: "latest".to_string(),
        id,
        title,
        headline,
        status,
        scope: format!(
            "1..={MAX_REQUESTS} requests · 1..={MAX_WRITES_PER_REQUEST} writes · <= {MAX_EVENTS} events · {TOTAL_SCHEDULES} schedules"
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

fn build_unknown_case(id: String, title: String, cand: &LatestCandidateIr, reason: String, sites: Vec<StudySite>) -> StudyCase {
    StudyCase {
        study: "latest".to_string(),
        id,
        title,
        headline: format!("Superseded stream write proof for `{}` is unknown: {reason}.", cand.submit_name),
        status: StudyStatus::Unknown,
        scope: format!("1..={MAX_REQUESTS} requests · 1..={MAX_WRITES_PER_REQUEST} writes · <= {MAX_EVENTS} events · {TOTAL_SCHEDULES} schedules"),
        assumptions: vec![
            "Soundness requires a latest-wins overwrite target (not a merging/append reducer), a shared key across submissions, no unresolved suspension between ownership guard and write, and no callback resubmission.".to_string(),
        ],
        source_digests: cand.source_digests.clone(),
        sites,
        summary_metrics: vec![
            ("Status".to_string(), "unknown".to_string()),
            ("Owner slot".to_string(), format!("{} === {}", cand.owner_slot, cand.identity_var)),
        ],
        input: String::new(),
        observations: vec![format!("Superseded stream write proof blocked: {reason}.")],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "unknown (soundness precondition unsatisfied)".to_string(),
        unknown_reason: Some(reason),
    }
}

fn compute_diff_contrast(
    has_base: bool,
    base_match: Option<&BaseEntry<'_>>,
    head_cand: &LatestCandidateIr,
    head_proof: &LatestProof,
) -> (Option<String>, Vec<String>) {
    if !has_base {
        return (None, Vec::new());
    }
    let Some((base_cand, base_res)) = base_match else {
        return (Some(format!("new in head ({}/{} stale writes)", head_proof.failed_schedules, head_proof.total_schedules)), Vec::new());
    };
    let Ok(base_proof) = base_res else {
        return (
            Some(format!("base unknown -> head ({}/{} stale writes)", head_proof.failed_schedules, head_proof.total_schedules)),
            Vec::new(),
        );
    };

    let mut replays = Vec::new();
    match (base_proof.has_bug(), head_proof.has_bug()) {
        (true, false) => {
            let note = format!(
                "resolved: {}/{} -> 0/{} stale streaming writes ({} wrong final -> 0)",
                base_proof.failed_schedules, base_proof.total_schedules, head_proof.total_schedules, base_proof.wrong_final_states,
            );
            if let Some(ref bw) = base_proof.shortest_witness
                && let Some(clean_in_head) = replay_witness(head_cand, bw)
            {
                replays.push(format!("Witness replay on `{}`: fails in base, clean in head = {clean_in_head}.", bw.summary_line()));
            }
            (Some(note), replays)
        }
        (false, true) => {
            let note = format!(
                "regression: 0/{} -> {}/{} stale streaming writes ({} wrong final)",
                base_proof.total_schedules, head_proof.failed_schedules, head_proof.total_schedules, head_proof.wrong_final_states,
            );
            if let Some(ref hw) = head_proof.shortest_witness
                && let Some(clean_in_base) = replay_witness(base_cand, hw)
            {
                replays.push(format!("Witness replay on `{}`: clean in base = {clean_in_base}, fails in head.", hw.summary_line()));
            }
            (Some(note), replays)
        }
        (true, true) => (
            Some(format!(
                "still broken: {}/{} -> {}/{} stale streaming writes",
                base_proof.failed_schedules, base_proof.total_schedules, head_proof.failed_schedules, head_proof.total_schedules,
            )),
            replays,
        ),
        (false, false) => (Some(format!("clean in both base and head (0/{} stale writes)", head_proof.total_schedules)), replays),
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
// Unit Tests (Exact Combinatorial Oracles)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn synthetic_candidate(guard: WriteGuard) -> LatestCandidateIr {
        LatestCandidateIr {
            path: "src/use-object.ts".to_string(),
            container_name: "useObject".to_string(),
            submit_name: "submit".to_string(),
            owner_slot: "abortControllerRef.current".to_string(),
            identity_var: "abortController".to_string(),
            allocation_kind: AllocationKind::NewObject,
            target_label: "mutate(...)".to_string(),
            clears_target_on_start: true,
            clears_owner_on_close_guarded: true,
            clears_owner_on_close_unguarded: false,
            has_sibling_identity_guard: true,
            writes: vec![SinkWriteIr {
                target_label: "mutate(...)".to_string(),
                sink_kind: "WritableStream.write".to_string(),
                guard,
                site: StudySite {
                    path: "src/use-object.ts".to_string(),
                    line: 10,
                    column: 1,
                    label: "streaming write".to_string(),
                    excerpt: "mutate({ object: currentObject });".to_string(),
                },
                guard_site: None,
            }],
            blocking_reasons: Vec::new(),
            sites: Vec::new(),
            source_digests: Vec::new(),
        }
    }

    #[test]
    fn unguarded_write_proves_exact_13702_of_14012_failures() {
        let proof = prove_candidate(&synthetic_candidate(WriteGuard::Unguarded)).expect("must prove");
        assert_eq!(proof.total_schedules, 14_012);
        assert_eq!(proof.failed_schedules, 13_702);
        assert_eq!(proof.failed_live_owner, 13_262);
        assert_eq!(proof.failed_after_clear, 440);
        assert_eq!(proof.wrong_final_states, 7_055);
        assert!(proof.has_bug());

        let w = proof.shortest_witness.as_ref().expect("shortest witness");
        assert_eq!(w.events, vec![ScheduleEvent::Start(0), ScheduleEvent::Start(1), ScheduleEvent::Write(0, 1)]);
        assert_eq!(w.summary_line(), "Start A, Start B, A publishes");
        assert_eq!(w.kind, FailureKind::LiveOwner);
    }

    #[test]
    fn strict_identity_guard_proves_zero_of_14012_failures() {
        let proof = prove_candidate(&synthetic_candidate(WriteGuard::StrictIdentity)).expect("must prove");
        assert_eq!(proof.total_schedules, 14_012);
        assert_eq!(proof.failed_schedules, 0);
        assert_eq!(proof.failed_live_owner, 0);
        assert_eq!(proof.failed_after_clear, 0);
        assert_eq!(proof.wrong_final_states, 0);
        assert!(!proof.has_bug());
        assert!(proof.shortest_witness.is_none());
    }

    #[test]
    fn non_null_guard_proves_exact_13290_of_14012_failures() {
        let proof = prove_candidate(&synthetic_candidate(WriteGuard::NonNullOnly)).expect("must prove");
        assert_eq!(proof.total_schedules, 14_012);
        assert_eq!(proof.failed_schedules, 13_290);
        assert_eq!(proof.failed_live_owner, 13_290);
        assert_eq!(proof.failed_after_clear, 0);
        assert_eq!(proof.wrong_final_states, 5_150);
        assert!(proof.has_bug());

        let w = proof.shortest_witness.as_ref().expect("shortest witness");
        assert_eq!(w.summary_line(), "Start A, Start B, A publishes");
    }

    #[test]
    fn null_or_identity_guard_proves_exact_3104_of_14012_failures() {
        let proof = prove_candidate(&synthetic_candidate(WriteGuard::NullOrIdentity)).expect("must prove");
        assert_eq!(proof.total_schedules, 14_012);
        assert_eq!(proof.failed_schedules, 3_104);
        assert_eq!(proof.failed_live_owner, 0);
        assert_eq!(proof.failed_after_clear, 3_104);
        assert_eq!(proof.wrong_final_states, 2_977);
        assert!(proof.has_bug());

        let w = proof.shortest_witness.as_ref().expect("shortest witness");
        assert_eq!(
            w.events,
            vec![
                ScheduleEvent::Start(0),
                ScheduleEvent::Start(1),
                ScheduleEvent::Write(1, 1),
                ScheduleEvent::Close(1),
                ScheduleEvent::Write(0, 1),
            ]
        );
        assert_eq!(w.step_chain(), "Start A -> Start B -> write B1 -> close B -> write A1");
        assert_eq!(w.kind, FailureKind::AfterClear);
    }

    #[test]
    fn suspended_or_blocked_candidate_returns_unknown() {
        assert!(prove_candidate(&synthetic_candidate(WriteGuard::SuspendedGuard)).is_err());
        let mut blocked = synthetic_candidate(WriteGuard::Unguarded);
        blocked.blocking_reasons.push("merging or append reducer".to_string());
        assert!(prove_candidate(&blocked).is_err());
    }
}
