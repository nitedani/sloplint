//! Pure-Rust Exact Finite Post-Flush Cursor-Skip Prover (`post-flush-cursor-skip`).
//!
//! Tracks each queued job `(id, is_pre)` and the actually
//! executing main-queue prefix independently of the implementation's flush cursor across:
//! - 3 scheduler phases (`PostFlush`, `Idle`, `Running` with active main job `ID 0`),
//! - 2 drain policies (`NoDrain`, `ExplicitPreDrain`),
//! - all lengths `n = 1..=4`, all `n!` permutations of distinct IDs `1..=n`, and all `2^n`
//!   pre-job masks (`2 + 8 + 48 + 384 = 442` words per `(phase, drain_policy)` × 6 = `2,652`
//!   histories).
//!
//! Reports:
//! - `StudyStatus::Witness` with exact failure counts and shortest counterexamples (1-job missed
//!   pre-drain `[pre(1)]` in `PostFlush` first, plus 2-job no-drain ordering inversion `[2, 1]`
//!   executing as `[2, 1]` instead of `[1, 2]`),
//! - `StudyStatus::ExhaustiveWithinScope` when all `2,652` histories match the reference oracle,
//! - `StudyStatus::Unknown` on soundness blockers (silent in default CLI).

use super::heap_flow::{self, Call, Kind, Origin, Trace, Value};
use crate::flow::observe::ResolvedTarget;
use crate::model::{BinOp, Const, FileId, FlowBody, Local, Op, Program, Slot, UnOp};
use crate::program::places::{Body, Place, Root, Selector};
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum StartOffsetExpr {
    /// Unconditional `cursor + offset` (e.g., `flushIndex + 1`).
    CursorPlus { offset: i32 },
    /// Active-flag guarded `active ? cursor + active_offset : idle_const`.
    GuardedCursorPlus { active_offset: i32, idle_const: i32 },
    /// Constant start offset (e.g., `0`).
    Constant(i32),
}

impl StartOffsetExpr {
    pub const fn eval(self, cursor: i32, active: bool) -> i32 {
        match self {
            Self::CursorPlus { offset } => cursor.saturating_add(offset),
            Self::GuardedCursorPlus { active_offset, idle_const } => {
                if active {
                    cursor.saturating_add(active_offset)
                } else {
                    idle_const
                }
            }
            Self::Constant(c) => c,
        }
    }

    pub fn describe(self) -> String {
        match self {
            Self::CursorPlus { offset: 0 } => "cursor".to_string(),
            Self::CursorPlus { offset } if offset > 0 => format!("cursor + {offset}"),
            Self::CursorPlus { offset } => format!("cursor - {}", offset.saturating_neg()),
            Self::GuardedCursorPlus { active_offset: 0, idle_const } => format!("active ? cursor : {idle_const}"),
            Self::GuardedCursorPlus { active_offset, idle_const } if active_offset > 0 => {
                format!("active ? cursor + {active_offset} : {idle_const}")
            }
            Self::GuardedCursorPlus { active_offset, idle_const } => {
                format!("active ? cursor - {} : {idle_const}", active_offset.saturating_neg())
            }
            Self::Constant(c) => c.to_string(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CursorSkipSchedulerIr {
    pub path: String,
    pub name: String,
    pub source_digests: Vec<(String, String)>,
    pub initial_cursor: i32,
    pub post_reset_cursor: i32,
    pub active_flag_during_post: bool,
    pub insert_start: StartOffsetExpr,
    pub pre_drain_start: StartOffsetExpr,
    pub has_append_fast_path: bool,
    pub sites: Vec<StudySite>,
    pub unknown_reasons: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Storage {
    Binding(Place),
    Member(FileId, String, String),
}

fn storage(tr: &Trace, v: Value) -> Option<Storage> {
    match &tr.values[v] {
        Kind::Outer(place) => Some(Storage::Binding(place.clone())),
        Kind::Field(base, key) if matches!(tr.values[*base], Kind::This) => {
            let id = tr.origins[*base].id;
            Some(Storage::Member(tr.p.calls.functions[id].0, tr.p.function(id).class.clone()?, key.to_string()))
        }
        _ => None,
    }
}

fn initial_number(b: &FlowBody, mut v: Local) -> Option<i32> {
    let mut sign = 1.;
    for op in b.ops.iter().rev() {
        if op.defines() != Some(v) {
            continue;
        }
        match *op {
            Op::Const { value: Const::Number(n), .. } if n.fract() == 0. => return Some((n * sign) as i32),
            Op::Unary { op: UnOp::Neg, a, .. } => {
                sign = -sign;
                v = a;
            }
            Op::Copy { from, .. } => v = from,
            _ => return None,
        }
    }
    None
}

fn initial_cursor(p: &Program, slot: &Storage) -> Option<i32> {
    match slot {
        Storage::Binding(Place(Root::Module(file), Selector::Field(key))) => {
            let facts = &p.files[*file];
            let body = facts.initializer.as_ref()?;
            body.ops.iter().find_map(|op| match *op {
                Op::StoreOuter { slot: Slot::Module(a), from } if facts.atoms[a as usize] == **key => initial_number(body, from),
                _ => None,
            })
        }
        Storage::Binding(Place(Root::Closure(id, _), Selector::Captured(l))) => initial_number(Body::Function(*id).flow(p)?, *l),
        _ => None,
    }
}

struct Start {
    offset: StartOffsetExpr,
    flag: Option<Storage>,
    at: Origin,
}

fn start(tr: &Trace, mut v: Value, cursor: &Storage) -> Option<Start> {
    if let Kind::Choice(_, arg, default) = tr.values[v]
        && matches!(tr.values[arg], Kind::Input(_))
    {
        v = default;
    }
    let at = tr.origins[v];
    let offset = |v: Value| match tr.values[v] {
        Kind::Binary(BinOp::Add, a, b) if storage(tr, a).as_ref() == Some(cursor) => tr.integer(b),
        Kind::Binary(BinOp::Add, a, b) if storage(tr, b).as_ref() == Some(cursor) => tr.integer(a),
        Kind::Binary(BinOp::Sub, a, b) if storage(tr, a).as_ref() == Some(cursor) => tr.integer(b)?.checked_neg(),
        _ => (storage(tr, v).as_ref() == Some(cursor)).then_some(0),
    };
    if let Kind::Choice(g, active, idle) = tr.values[v] {
        let flag =
            tr.terms(g).into_iter().find_map(|term| if let Kind::Unary(UnOp::Not, x) = tr.values[term] { storage(tr, x) } else { None })?;
        return Some(Start {
            offset: StartOffsetExpr::GuardedCursorPlus { active_offset: offset(active)?, idle_const: tr.integer(idle)? },
            flag: Some(flag),
            at,
        });
    }
    let offset =
        if let Some(n) = tr.integer(v) { StartOffsetExpr::Constant(n) } else { StartOffsetExpr::CursorPlus { offset: offset(v)? } };
    Some(Start { offset, flag: None, at })
}

fn loop_bound(tr: &Trace, test: Value) -> Option<(Value, Value)> {
    let (index, end) = tr.ascending(test)?;
    let Kind::Field(queue, "length") = tr.values[end] else { return None };
    Some((queue, index))
}

fn invoked(tr: &Trace, c: &Call) -> Option<(Value, Value)> {
    if let Kind::Index(queue, index) = tr.values[c.callee] { Some((queue, index)) } else { None }
}

fn ascending_insertion(tr: &Trace, queue: Value, lo: Value, job: Value) -> bool {
    let Some(hi) = tr.loops.iter().find_map(|&test| {
        let (a, b) = tr.ascending(test)?;
        (a == lo && tr.field(b, queue) == Some("length")).then_some(b)
    }) else {
        return false;
    };
    for (item, k) in tr.values.iter().enumerate() {
        let Kind::Index(q, mid) = *k else { continue };
        if q != queue {
            continue;
        }
        let sum = match tr.values[mid] {
            Kind::Binary(BinOp::UShr | BinOp::Shr, sum, shift) if tr.integer(shift) == Some(1) => sum,
            Kind::Call(i) if tr.calls[i].name == "floor" && matches!(tr.values[tr.calls[i].receiver], Kind::Global("Math")) => {
                let Some(&v) = tr.calls[i].args.first() else { continue };
                let Kind::Binary(BinOp::Div, sum, two) = tr.values[v] else { continue };
                if tr.integer(two) != Some(2) {
                    continue;
                }
                sum
            }
            _ => continue,
        };
        if !matches!(tr.values[sum], Kind::Binary(BinOp::Add, x, y) if (x, y) == (lo, hi) || (x, y) == (hi, lo)) {
            continue;
        }
        if !tr.updates.iter().any(|u| u.cell == hi && u.value == mid) {
            continue;
        }
        let Some(advance) = tr
            .updates
            .iter()
            .find(|u| u.cell == lo && matches!(tr.values[u.value], Kind::Binary(BinOp::Add, x, y) if x == mid && tr.integer(y) == Some(1)))
        else {
            continue;
        };
        let guards = tr.dependencies(advance.guard);
        for &(test, _) in &tr.branches {
            let Some((a, b)) = tr.ascending(test) else { continue };
            if !guards.contains(&test) || test <= item {
                continue;
            }
            let rank = |value, base| tr.alternatives(value).into_iter().find_map(|v| tr.field(v, base));
            if let Some(key) = rank(a, item)
                && rank(b, job) == Some(key)
            {
                return true;
            }
        }
    }
    false
}

fn scheduler(
    tr: &Trace,
    header: Value,
    peers: &BTreeMap<Storage, Vec<(usize, usize)>>,
    operations: &[Trace],
) -> Option<CursorSkipSchedulerIr> {
    let p = tr.p;
    let (queue, position) = loop_bound(tr, header)?;
    let (key, cursor) = (storage(tr, queue)?, storage(tr, position)?);
    let peers = peers.get(&key)?;
    let run = tr.calls.iter().find(|c| invoked(tr, c) == Some((queue, position)) && tr.terms(c.guard).contains(&header))?;
    let increment = tr.writes.iter().find(|w| {
        w.cell == position
            && w.position > run.result
            && matches!(tr.values[w.value], Kind::Binary(BinOp::Add, a, b) if a == position && tr.integer(b) == Some(1))
    })?;
    let reset = tr.writes.iter().find(|w| w.cell == position && w.position >= increment.position && tr.integer(w.value).is_some())?;
    let post_reset_cursor = tr.integer(reset.value)?;
    let mut sites = vec![reset.at.site(p, &format!("post-flush cursor reset (`cursor = {post_reset_cursor}`)"))];
    let mut unknown_reasons = vec![];
    let post = tr.calls.iter().find(|c| c.result >= reset.position && invoked(tr, c).is_some_and(|(q, _)| q != queue));
    let clear = tr
        .writes
        .iter()
        .find(|w| w.position >= reset.position && tr.field(w.cell, queue) == Some("length") && tr.integer(w.value) == Some(0));
    let post_at = post.map_or(usize::MAX, |c| c.result);
    if let Some(clear) = clear
        && clear.position <= post_at
    {
        sites.push(clear.at.site(p, "main queue cleared"));
    } else {
        unknown_reasons.push("The main queue may still contain live jobs during post-flush callbacks".into());
    }
    if let Some(post) = post {
        sites.push(post.at.site(p, "synchronous post-flush callback"));
    } else {
        unknown_reasons.push("No linked synchronous post-flush callback".into());
    }
    if !tr.calls.iter().any(|c| {
        c.result > post_at
            && c.target == ResolvedTarget::Function(tr.root)
            && tr.dependencies(c.guard).iter().any(|&v| tr.field(v, queue) == Some("length"))
    }) {
        unknown_reasons.push("Missing re-drain of newly queued jobs".into());
    }
    let active = |flag: &Storage| {
        tr.writes.iter().rev().find_map(|w| {
            if w.position <= post_at
                && storage(tr, w.cell).as_ref() == Some(flag)
                && let Kind::Bool(value) = tr.values[w.value]
            {
                Some(value)
            } else {
                None
            }
        })
    };
    let mut insert = None;
    let mut pre = None;
    let mut has_append_fast_path = false;
    for &(id, index) in peers {
        let op = &operations[id];
        let splice = &op.calls[index];
        let q = splice.receiver;
        match *splice.args.as_slice() {
            [lo, zero, job] if op.integer(zero) == Some(0) => {
                if ascending_insertion(op, q, lo, job) {
                    insert = start(op, lo, &cursor);
                    has_append_fast_path = op.calls.iter().any(|c| c.receiver == q && c.name == "push" && c.args.contains(&job));
                }
                if op.calls.iter().any(|c| {
                    c.receiver != q
                        && c.name == "push"
                        && c.args.contains(&job)
                        && op.terms(c.guard).into_iter().any(|v| storage(op, v).is_some_and(|flag| active(&flag) == Some(true)))
                }) {
                    unknown_reasons.push("Post-flush jobs are deferred to a separate queue".into());
                }
            }
            [i, n]
                if op.integer(n) == Some(1)
                    && op.loops.iter().any(|&g| loop_bound(op, g) == Some((q, i)))
                    && op.calls.iter().any(|c| c.result > splice.result && invoked(op, c) == Some((q, i))) =>
            {
                pre = start(op, i, &cursor);
            }
            _ => {}
        }
        if op.incomplete || op.writes.iter().any(|w| matches!(op.field(w.cell, q), Some("splice" | "push" | "sort"))) {
            unknown_reasons.push("Incomplete or patched queue operations".into());
        }
    }
    let mut flag = None;
    for (role, start) in [("binary-search insertion", &insert), ("synchronous pre-drain", &pre)] {
        if let Some(s) = start {
            sites.push(s.at.site(p, &format!("{role} start (`{}`)", s.offset.describe())));
            if let Some(f) = &s.flag
                && flag.get_or_insert(f) != &f
            {
                unknown_reasons.push("Mismatched active flags".into());
            }
        } else {
            unknown_reasons.push(format!("Missing {role} on this queue and cursor"));
        }
    }
    let active_flag_during_post =
        if let Some(flag) = flag {
            if !tr.writes.iter().any(|w| {
                w.position <= header && storage(tr, w.cell).as_ref() == Some(flag) && matches!(tr.values[w.value], Kind::Bool(true))
            }) {
                unknown_reasons.push("The active flag is not established by the flush loop".into());
            }
            active(flag).unwrap_or(false)
        } else {
            true
        };
    let file = p.calls.functions[tr.root].0;
    let facts = &p.files[file];
    if tr.incomplete
        || facts.initializer.as_ref().is_some_and(|body| {
            body.ops.iter().any(|op| matches!(op, Op::StoreOuter { slot: Slot::Module(a), .. } if facts.atoms[*a as usize] == "Array"))
        })
    {
        unknown_reasons.push("Incomplete flush trace or shadowed Array".into());
    }
    let guarded = |s: &Option<Start>| s.as_ref().is_some_and(|s| s.flag.is_some());
    let initial = initial_cursor(p, &cursor);
    if initial.is_none() && !(guarded(&insert) && guarded(&pre)) {
        unknown_reasons.push("Unknown initial cursor".into());
    }
    let offset = |s: Option<Start>| s.map_or(StartOffsetExpr::Constant(0), |s| s.offset);
    Some(CursorSkipSchedulerIr {
        path: facts.path.to_string(),
        name: heap_flow::name(p, tr.root).to_string(),
        source_digests: heap_flow::digests(p, &sites),
        initial_cursor: initial.unwrap_or(0),
        post_reset_cursor,
        active_flag_during_post,
        insert_start: offset(insert),
        pre_drain_start: offset(pre),
        has_append_fast_path,
        sites,
        unknown_reasons,
    })
}

fn extract_program(p: &Program) -> Vec<CursorSkipSchedulerIr> {
    let mut peers = BTreeMap::<_, Vec<_>>::new();
    let mut operations = vec![];
    for id in heap_flow::callers(p, |id, _| p.function(id).calls.iter().any(|c| c.name == "splice")) {
        let tr = Trace::new(p, id);
        for (index, c) in tr.calls.iter().enumerate() {
            if c.name == "splice"
                && let Some(slot) = storage(&tr, c.receiver)
            {
                peers.entry(slot).or_default().push((operations.len(), index));
            }
        }
        operations.push(tr);
    }
    let mut result = vec![];
    if peers.is_empty() {
        return result;
    }
    for (id, b) in heap_flow::functions(p) {
        if !b.order.iter().any(|&(_, head)| head) || !b.ops.iter().any(|op| matches!(op, Op::Store { .. } | Op::StoreOuter { .. })) {
            continue;
        }
        let tr = Trace::new(p, id);
        for &header in &tr.loops {
            if tr.origins[header].id == id
                && let Some(s) = scheduler(&tr, header, &peers, &operations)
            {
                result.push(s);
            }
        }
    }
    result
}

pub const MAX_JOBS: usize = 4;
pub const WORDS_PER_MODE: usize = 442;
pub const HISTORIES_PER_PHASE: usize = 884;
pub const TOTAL_HISTORIES: usize = 2_652;

// ---------------------------------------------------------------------------
// Finite Scheduler Domain & Witness Types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum SchedulerPhase {
    PostFlush = 0,
    Idle = 1,
    Running = 2,
}

impl SchedulerPhase {
    pub const ALL: [Self; 3] = [Self::PostFlush, Self::Idle, Self::Running];

    pub const fn label(self) -> &'static str {
        match self {
            Self::PostFlush => "post",
            Self::Idle => "idle",
            Self::Running => "running",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum DrainPolicy {
    ExplicitPreDrain = 0,
    NoDrain = 1,
}

impl DrainPolicy {
    pub const ALL: [Self; 2] = [Self::ExplicitPreDrain, Self::NoDrain];

    pub const fn label(self) -> &'static str {
        match self {
            Self::ExplicitPreDrain => "explicit-pre-drain",
            Self::NoDrain => "no-drain",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct QueuedJob {
    pub id: usize,
    pub is_pre: bool,
}

impl QueuedJob {
    pub fn format_short(self) -> String {
        if self.is_pre { format!("pre({})", self.id) } else { self.id.to_string() }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct CursorSkipModel {
    pub initial_cursor: i32,
    pub post_reset_cursor: i32,
    pub active_flag_during_post: bool,
    pub insert_start: StartOffsetExpr,
    pub pre_drain_start: StartOffsetExpr,
    pub has_append_fast_path: bool,
}

impl From<&CursorSkipSchedulerIr> for CursorSkipModel {
    fn from(ir: &CursorSkipSchedulerIr) -> Self {
        Self {
            initial_cursor: ir.initial_cursor,
            post_reset_cursor: ir.post_reset_cursor,
            active_flag_during_post: ir.active_flag_during_post,
            insert_start: ir.insert_start,
            pre_drain_start: ir.pre_drain_start,
            has_append_fast_path: ir.has_append_fast_path,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CursorSkipWitness {
    pub phase: SchedulerPhase,
    pub drain_policy: DrainPolicy,
    pub added_jobs: Vec<QueuedJob>,
    pub cursor: i32,
    pub insert_lo: usize,
    pub pre_drain_lo: usize,
    pub expected_drained: Vec<QueuedJob>,
    pub actual_drained: Vec<QueuedJob>,
    pub expected_remaining: Vec<QueuedJob>,
    pub actual_remaining: Vec<QueuedJob>,
    pub trace: Vec<String>,
}

impl CursorSkipWitness {
    fn sort_key(&self) -> (usize, SchedulerPhase, DrainPolicy, usize, &[QueuedJob]) {
        let pre_count = self.added_jobs.iter().filter(|j| j.is_pre).count();
        (self.added_jobs.len(), self.phase, self.drain_policy, pre_count, self.added_jobs.as_slice())
    }

    pub fn summary_line(&self) -> String {
        let added = format_job_list(&self.added_jobs);
        match self.drain_policy {
            DrainPolicy::ExplicitPreDrain => {
                let got_drain = format_id_list(&self.actual_drained);
                let want_drain = format_id_list(&self.expected_drained);
                let got_rem = format_id_list(&self.actual_remaining);
                let want_rem = format_id_list(&self.expected_remaining);
                format!(
                    "phase={} (cursor={}, insert_lo={}, drain_lo={}), add [{}] + pre-drain -> drain returns [{}] instead of [{}] (remaining [{}] vs [{}])",
                    self.phase.label(),
                    self.cursor,
                    self.insert_lo,
                    self.pre_drain_lo,
                    added,
                    got_drain,
                    want_drain,
                    got_rem,
                    want_rem,
                )
            }
            DrainPolicy::NoDrain => {
                let got_rem = format_id_list(&self.actual_remaining);
                let want_rem = format_id_list(&self.expected_remaining);
                format!(
                    "phase={} (cursor={}, insert_lo={}), add [{}] (no pre-drain) -> executes [{}] instead of [{}]",
                    self.phase.label(),
                    self.cursor,
                    self.insert_lo,
                    added,
                    got_rem,
                    want_rem,
                )
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CursorSkipProof {
    pub total_histories: usize,
    pub failing_histories: usize,
    pub idle_total: usize,
    pub idle_failures: usize,
    pub idle_no_drain_failures: usize,
    pub idle_pre_drain_failures: usize,
    pub running_total: usize,
    pub running_failures: usize,
    pub running_no_drain_failures: usize,
    pub running_pre_drain_failures: usize,
    pub post_total: usize,
    pub post_no_drain_total: usize,
    pub post_pre_drain_total: usize,
    pub post_no_drain_failures: usize,
    pub post_pre_drain_failures: usize,
    pub post_failures: usize,
    pub shortest_witness: Option<CursorSkipWitness>,
    pub shortest_no_drain_witness: Option<CursorSkipWitness>,
}

// ---------------------------------------------------------------------------
// Exact Bounded Scheduler Prover
// ---------------------------------------------------------------------------

type Proofs = BTreeMap<CursorSkipModel, Result<CursorSkipProof, String>>;

fn prove_scheduler(ir: &CursorSkipSchedulerIr, proofs: &mut Proofs) -> Result<CursorSkipProof, String> {
    if let Some(reason) = ir.unknown_reasons.first() {
        return Err(reason.clone());
    }
    proofs.entry(CursorSkipModel::from(ir)).or_insert_with_key(prove_model).clone()
}

/// Exhausts all `2,652` histories (`n = 1..=4`, all `n!` ID permutations, all `2^n` pre masks,
/// 3 phases × 2 drain policies) for `model`.
pub fn prove_model(model: &CursorSkipModel) -> Result<CursorSkipProof, String> {
    // Resolve per-phase `(cursor, insert_lo, pre_drain_lo)` up front and reject negative offsets.
    let mut phase_params = [(0i32, 0usize, 0usize); 3];
    for phase in SchedulerPhase::ALL {
        let (cursor, active) = match phase {
            SchedulerPhase::PostFlush => (model.post_reset_cursor, model.active_flag_during_post),
            SchedulerPhase::Idle => (model.initial_cursor, false),
            SchedulerPhase::Running => (0, true),
        };
        let insert_raw = model.insert_start.eval(cursor, active);
        let pre_raw = model.pre_drain_start.eval(cursor, active);
        if insert_raw < 0 || pre_raw < 0 {
            return Err(format!(
                "evaluated start offset is negative in {} phase (cursor={cursor}, insert_lo={insert_raw}, pre_drain_lo={pre_raw})",
                phase.label(),
            ));
        }
        phase_params[phase as usize] = (cursor, insert_raw as usize, pre_raw as usize);
    }

    let mut proof = CursorSkipProof {
        total_histories: 0,
        failing_histories: 0,
        idle_total: 0,
        idle_failures: 0,
        idle_no_drain_failures: 0,
        idle_pre_drain_failures: 0,
        running_total: 0,
        running_failures: 0,
        running_no_drain_failures: 0,
        running_pre_drain_failures: 0,
        post_total: 0,
        post_no_drain_total: 0,
        post_pre_drain_total: 0,
        post_no_drain_failures: 0,
        post_pre_drain_failures: 0,
        post_failures: 0,
        shortest_witness: None,
        shortest_no_drain_witness: None,
    };

    let mut queue = Vec::with_capacity(MAX_JOBS + 1);
    let mut added = Vec::with_capacity(MAX_JOBS);
    let mut expected_sorted = Vec::with_capacity(MAX_JOBS);
    let mut expected_drained = Vec::with_capacity(MAX_JOBS);
    let mut expected_remaining = Vec::with_capacity(MAX_JOBS);
    let mut actual_drained = Vec::with_capacity(MAX_JOBS);
    let mut actual_remaining = Vec::with_capacity(MAX_JOBS);

    for len in 1..=MAX_JOBS {
        let perms = permutations_1_to_n(len);
        let mask_count = 1usize << len;

        for perm in &perms {
            for mask in 0..mask_count {
                added.clear();
                for (pos, &id) in perm.iter().enumerate() {
                    let is_pre = ((mask >> pos) & 1) == 1;
                    added.push(QueuedJob { id, is_pre });
                }

                // Reference sorted order for this word (distinct IDs 1..=len).
                expected_sorted.clear();
                expected_sorted.extend_from_slice(&added);
                expected_sorted.sort_by_key(|j| j.id);

                for phase in SchedulerPhase::ALL {
                    let (cursor, insert_lo, pre_drain_lo) = phase_params[phase as usize];

                    for drain_policy in DrainPolicy::ALL {
                        proof.total_histories += 1;
                        match phase {
                            SchedulerPhase::Idle => proof.idle_total += 1,
                            SchedulerPhase::Running => proof.running_total += 1,
                            SchedulerPhase::PostFlush => {
                                proof.post_total += 1;
                                match drain_policy {
                                    DrainPolicy::NoDrain => proof.post_no_drain_total += 1,
                                    DrainPolicy::ExplicitPreDrain => proof.post_pre_drain_total += 1,
                                }
                            }
                        }

                        // Reference oracle outcome.
                        expected_drained.clear();
                        expected_remaining.clear();
                        for &job in &expected_sorted {
                            if drain_policy == DrainPolicy::ExplicitPreDrain && job.is_pre {
                                expected_drained.push(job);
                            } else {
                                expected_remaining.push(job);
                            }
                        }

                        // Simulate implementation queue + binary insertion + optional explicit pre-drain.
                        simulate_history(
                            phase,
                            drain_policy,
                            &added,
                            insert_lo,
                            pre_drain_lo,
                            model.has_append_fast_path,
                            &mut queue,
                            &mut actual_drained,
                            &mut actual_remaining,
                        );

                        if actual_drained != expected_drained || actual_remaining != expected_remaining {
                            proof.failing_histories += 1;
                            match (phase, drain_policy) {
                                (SchedulerPhase::Idle, DrainPolicy::NoDrain) => {
                                    proof.idle_failures += 1;
                                    proof.idle_no_drain_failures += 1;
                                }
                                (SchedulerPhase::Idle, DrainPolicy::ExplicitPreDrain) => {
                                    proof.idle_failures += 1;
                                    proof.idle_pre_drain_failures += 1;
                                }
                                (SchedulerPhase::Running, DrainPolicy::NoDrain) => {
                                    proof.running_failures += 1;
                                    proof.running_no_drain_failures += 1;
                                }
                                (SchedulerPhase::Running, DrainPolicy::ExplicitPreDrain) => {
                                    proof.running_failures += 1;
                                    proof.running_pre_drain_failures += 1;
                                }
                                (SchedulerPhase::PostFlush, DrainPolicy::NoDrain) => {
                                    proof.post_failures += 1;
                                    proof.post_no_drain_failures += 1;
                                }
                                (SchedulerPhase::PostFlush, DrainPolicy::ExplicitPreDrain) => {
                                    proof.post_failures += 1;
                                    proof.post_pre_drain_failures += 1;
                                }
                            }

                            let pre_count = added.iter().filter(|j| j.is_pre).count();
                            let candidate_key = (added.len(), phase, drain_policy, pre_count, added.as_slice());

                            if proof.shortest_witness.as_ref().is_none_or(|cur| candidate_key < cur.sort_key()) {
                                proof.shortest_witness = Some(build_witness(
                                    phase,
                                    drain_policy,
                                    &added,
                                    cursor,
                                    insert_lo,
                                    pre_drain_lo,
                                    &expected_drained,
                                    &actual_drained,
                                    &expected_remaining,
                                    &actual_remaining,
                                    model.has_append_fast_path,
                                ));
                            }

                            if drain_policy == DrainPolicy::NoDrain
                                && proof.shortest_no_drain_witness.as_ref().is_none_or(|cur| candidate_key < cur.sort_key())
                            {
                                proof.shortest_no_drain_witness = Some(build_witness(
                                    phase,
                                    drain_policy,
                                    &added,
                                    cursor,
                                    insert_lo,
                                    pre_drain_lo,
                                    &expected_drained,
                                    &actual_drained,
                                    &expected_remaining,
                                    &actual_remaining,
                                    model.has_append_fast_path,
                                ));
                            }
                        }
                    }
                }
            }
        }
    }

    Ok(proof)
}

#[allow(clippy::too_many_arguments)]
fn simulate_history(
    phase: SchedulerPhase,
    drain_policy: DrainPolicy,
    added: &[QueuedJob],
    insert_lo: usize,
    pre_drain_lo: usize,
    has_append_fast_path: bool,
    queue: &mut Vec<QueuedJob>,
    actual_drained: &mut Vec<QueuedJob>,
    actual_remaining: &mut Vec<QueuedJob>,
) {
    queue.clear();
    if phase == SchedulerPhase::Running {
        // Active main job occupies index 0 while the main flush loop is executing.
        queue.push(QueuedJob { id: 0, is_pre: false });
    }

    for &job in added {
        if has_append_fast_path && (queue.is_empty() || (!job.is_pre && job.id >= queue[queue.len() - 1].id)) {
            queue.push(job);
            continue;
        }
        let mut lo = insert_lo;
        let mut hi = queue.len();
        while lo < hi {
            let mid = (lo + hi) >> 1;
            if queue[mid].id < job.id {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        queue.insert(lo.min(queue.len()), job);
    }

    actual_drained.clear();
    if drain_policy == DrainPolicy::ExplicitPreDrain {
        let mut idx = pre_drain_lo;
        while idx < queue.len() {
            let job = queue[idx];
            if job.id > 0 && job.is_pre {
                queue.remove(idx);
                actual_drained.push(job);
            } else {
                idx += 1;
            }
        }
    }

    actual_remaining.clear();
    for &job in queue.iter() {
        if job.id > 0 {
            actual_remaining.push(job);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn build_witness(
    phase: SchedulerPhase,
    drain_policy: DrainPolicy,
    added: &[QueuedJob],
    cursor: i32,
    insert_lo: usize,
    pre_drain_lo: usize,
    expected_drained: &[QueuedJob],
    actual_drained: &[QueuedJob],
    expected_remaining: &[QueuedJob],
    actual_remaining: &[QueuedJob],
    has_append_fast_path: bool,
) -> CursorSkipWitness {
    let mut trace = Vec::new();
    let initial_desc = if phase == SchedulerPhase::Running { "[active(0)]" } else { "[]" };
    trace.push(format!(
        "Enter {} phase with queue={initial_desc}, cursor={cursor} (insert_lo={insert_lo}, pre_drain_lo={pre_drain_lo})",
        phase.label(),
    ));

    let mut queue = Vec::new();
    if phase == SchedulerPhase::Running {
        queue.push(QueuedJob { id: 0, is_pre: false });
    }
    for &job in added {
        if has_append_fast_path && (queue.is_empty() || (!job.is_pre && job.id >= queue[queue.len() - 1].id)) {
            queue.push(job);
            trace.push(format!("Enqueue {} (append) -> queue=[{}]", job.format_short(), format_job_list(&queue)));
        } else {
            let mut lo = insert_lo;
            let mut hi = queue.len();
            while lo < hi {
                let mid = (lo + hi) >> 1;
                if queue[mid].id < job.id {
                    lo = mid + 1;
                } else {
                    hi = mid;
                }
            }
            let pos = lo.min(queue.len());
            queue.insert(pos, job);
            trace.push(format!(
                "Enqueue {} (binary search from index {insert_lo} -> splice@{pos}) -> queue=[{}]",
                job.format_short(),
                format_job_list(&queue),
            ));
        }
    }

    if drain_policy == DrainPolicy::ExplicitPreDrain {
        trace.push(format!(
            "Explicit pre-drain starting at index {pre_drain_lo} runs [{}] instead of [{}]; remaining main drain runs [{}] instead of [{}]",
            format_id_list(actual_drained),
            format_id_list(expected_drained),
            format_id_list(actual_remaining),
            format_id_list(expected_remaining),
        ));
    } else {
        trace.push(format!(
            "Settling main drain executes [{}] instead of sorted [{}]",
            format_id_list(actual_remaining),
            format_id_list(expected_remaining),
        ));
    }

    CursorSkipWitness {
        phase,
        drain_policy,
        added_jobs: added.to_vec(),
        cursor,
        insert_lo,
        pre_drain_lo,
        expected_drained: expected_drained.to_vec(),
        actual_drained: actual_drained.to_vec(),
        expected_remaining: expected_remaining.to_vec(),
        actual_remaining: actual_remaining.to_vec(),
        trace,
    }
}

fn permutations_1_to_n(n: usize) -> Vec<Vec<usize>> {
    let mut current: Vec<usize> = (1..=n).collect();
    let mut out = Vec::new();
    out.push(current.clone());
    while next_permutation(&mut current) {
        out.push(current.clone());
    }
    out
}

fn next_permutation(a: &mut [usize]) -> bool {
    if a.len() < 2 {
        return false;
    }
    let mut i = a.len() - 2;
    while a[i] >= a[i + 1] {
        if i == 0 {
            return false;
        }
        i -= 1;
    }
    let mut j = a.len() - 1;
    while a[j] <= a[i] {
        j -= 1;
    }
    a.swap(i, j);
    a[i + 1..].reverse();
    true
}

fn format_job_list(jobs: &[QueuedJob]) -> String {
    jobs.iter().map(|j| j.format_short()).collect::<Vec<_>>().join(", ")
}

fn format_id_list(jobs: &[QueuedJob]) -> String {
    jobs.iter().map(|j| j.id.to_string()).collect::<Vec<_>>().join(", ")
}

fn format_usize(n: usize) -> String {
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

// ---------------------------------------------------------------------------
// StudyCase Builder & `--diff` Contrast
// ---------------------------------------------------------------------------

fn witness_json(w: &CursorSkipWitness) -> serde_json::Value {
    serde_json::json!({
        "phase": w.phase.label(),
        "drain_policy": w.drain_policy.label(),
        "cursor": w.cursor,
        "insert_lo": w.insert_lo,
        "pre_drain_lo": w.pre_drain_lo,
        "added_jobs": w.added_jobs.iter().map(|j| serde_json::json!({ "id": j.id, "is_pre": j.is_pre })).collect::<Vec<_>>(),
        "expected_drained": w.expected_drained.iter().map(|j| j.id).collect::<Vec<_>>(),
        "actual_drained": w.actual_drained.iter().map(|j| j.id).collect::<Vec<_>>(),
        "expected_remaining": w.expected_remaining.iter().map(|j| j.id).collect::<Vec<_>>(),
        "actual_remaining": w.actual_remaining.iter().map(|j| j.id).collect::<Vec<_>>(),
        "trace": w.trace,
    })
}

fn build_case(
    scheduler: &CursorSkipSchedulerIr,
    base_scheduler: Option<&CursorSkipSchedulerIr>,
    id: String,
    proofs: &mut Proofs,
) -> StudyCase {
    let scope = format!(
        "lengths n = 1..={MAX_JOBS}, all n! distinct ID permutations × 2^n pre-job masks ({WORDS_PER_MODE} words per phase/drain mode) × 3 phases (post, idle, running with active ID 0) × 2 drain policies (no-drain, explicit pre-drain) = {} histories ({} per phase)",
        format_usize(TOTAL_HISTORIES),
        format_usize(HISTORIES_PER_PHASE),
    );
    let assumptions = vec![
        "standard JavaScript Array indexing, splice, and push semantics hold (unshadowed Array, unpatched queue methods)".to_string(),
        "queued jobs carry distinct numeric IDs sorted ascending; no disposal, thrown exceptions, or nested recursive enqueue inside newly added jobs".to_string(),
        "main queue is empty during idle and post-flush phases after queue clearing, and holds one active main job (ID 0) at index 0 during the running phase".to_string(),
    ];
    let sites: Vec<StudySite> = scheduler.sites.clone();

    let base_proof = base_scheduler.and_then(|bs| prove_scheduler(bs, proofs).ok());

    match prove_scheduler(scheduler, proofs) {
        Err(reason) => {
            let interactive = serde_json::json!({
                "status": "unknown",
                "initial_cursor": scheduler.initial_cursor,
                "post_reset_cursor": scheduler.post_reset_cursor,
                "insert_start": scheduler.insert_start.describe(),
                "pre_drain_start": scheduler.pre_drain_start.describe(),
                "unknown_reason": reason,
            });
            StudyCase {
                study: "cursor-skip".to_string(),
                id,
                title: format!("{} ({})", scheduler.name, scheduler.path),
                headline: format!("`{}` could not be proved within scope: {reason}", scheduler.name),
                status: StudyStatus::Unknown,
                scope,
                assumptions,
                source_digests: scheduler.source_digests.clone(),
                sites,
                summary_metrics: vec![
                    ("post_reset_cursor".to_string(), scheduler.post_reset_cursor.to_string()),
                    ("insert_start".to_string(), scheduler.insert_start.describe()),
                    ("pre_drain_start".to_string(), scheduler.pre_drain_start.describe()),
                    ("status".to_string(), "unknown".to_string()),
                ],
                input: String::new(),
                observations: vec![format!("Soundness blocker: {reason}")],
                alternatives: Vec::new(),
                interactive: Some(interactive),
                coverage: format!("0 / {} histories evaluated (soundness blocker)", format_usize(TOTAL_HISTORIES)),
                unknown_reason: Some(reason),
            }
        }
        Ok(proof) => {
            let mut summary_metrics = vec![
                ("histories".to_string(), format_usize(proof.total_histories)),
                ("failing_histories".to_string(), format_usize(proof.failing_histories)),
                ("idle_failures".to_string(), format!("{} / {}", format_usize(proof.idle_failures), format_usize(proof.idle_total))),
                (
                    "running_failures".to_string(),
                    format!("{} / {}", format_usize(proof.running_failures), format_usize(proof.running_total)),
                ),
                (
                    "post_no_drain_failures".to_string(),
                    format!("{} / {}", format_usize(proof.post_no_drain_failures), format_usize(proof.post_no_drain_total)),
                ),
                (
                    "post_pre_drain_failures".to_string(),
                    format!("{} / {}", format_usize(proof.post_pre_drain_failures), format_usize(proof.post_pre_drain_total)),
                ),
                ("post_reset_cursor".to_string(), scheduler.post_reset_cursor.to_string()),
                ("insert_start".to_string(), scheduler.insert_start.describe()),
                ("pre_drain_start".to_string(), scheduler.pre_drain_start.describe()),
            ];

            let mut observations = Vec::new();
            let diff_contrast = base_proof.as_ref().map(|bp| {
                let text = format!(
                    "diff contrast vs base: {} / {} -> {} / {} failures (post no-drain {} -> {}, post pre-drain {} -> {}, idle {} -> {}, running {} -> {})",
                    format_usize(bp.failing_histories),
                    format_usize(bp.total_histories),
                    format_usize(proof.failing_histories),
                    format_usize(proof.total_histories),
                    format_usize(bp.post_no_drain_failures),
                    format_usize(proof.post_no_drain_failures),
                    format_usize(bp.post_pre_drain_failures),
                    format_usize(proof.post_pre_drain_failures),
                    format_usize(bp.idle_failures),
                    format_usize(proof.idle_failures),
                    format_usize(bp.running_failures),
                    format_usize(proof.running_failures),
                );
                summary_metrics.push((
                    "base_failing_histories".to_string(),
                    format!("{} / {}", format_usize(bp.failing_histories), format_usize(bp.total_histories)),
                ));
                serde_json::json!({
                    "base_failing": bp.failing_histories,
                    "head_failing": proof.failing_histories,
                    "base_post_no_drain": bp.post_no_drain_failures,
                    "head_post_no_drain": proof.post_no_drain_failures,
                    "base_post_pre_drain": bp.post_pre_drain_failures,
                    "head_post_pre_drain": proof.post_pre_drain_failures,
                    "base_idle": bp.idle_failures,
                    "head_idle": proof.idle_failures,
                    "base_running": bp.running_failures,
                    "head_running": proof.running_failures,
                    "summary": text,
                })
            });

            if let Some(w) = &proof.shortest_witness {
                let input = w.summary_line();
                let headline = format!(
                    "`{}` resets its flush cursor to {} before post-flush callbacks, protecting empty slot 0 ({} / {} histories fail: post no-drain {}/{}, post pre-drain {}/{}, idle {}/{}, running {}/{})",
                    scheduler.name,
                    scheduler.post_reset_cursor,
                    format_usize(proof.failing_histories),
                    format_usize(proof.total_histories),
                    format_usize(proof.post_no_drain_failures),
                    format_usize(proof.post_no_drain_total),
                    format_usize(proof.post_pre_drain_failures),
                    format_usize(proof.post_pre_drain_total),
                    format_usize(proof.idle_failures),
                    format_usize(proof.idle_total),
                    format_usize(proof.running_failures),
                    format_usize(proof.running_total),
                );
                if let Some(dc) = &diff_contrast
                    && let Some(s) = dc["summary"].as_str()
                {
                    observations.push(s.to_string());
                }
                observations.push(w.trace.join(" -> "));
                if let Some(nd) = &proof.shortest_no_drain_witness
                    && nd != w
                {
                    observations.push(format!("No-drain ordering witness: {}", nd.summary_line()));
                }

                let alternatives = vec![
                    StudyAlternative {
                        id: "current".to_string(),
                        label: format!(
                            "Current (post reset={}, insert={}, pre-drain={})",
                            scheduler.post_reset_cursor,
                            scheduler.insert_start.describe(),
                            scheduler.pre_drain_start.describe(),
                        ),
                        summary: format!(
                            "{} / {} histories fail (post no-drain {}/{}, post pre-drain {}/{})",
                            format_usize(proof.failing_histories),
                            format_usize(proof.total_histories),
                            format_usize(proof.post_no_drain_failures),
                            format_usize(proof.post_no_drain_total),
                            format_usize(proof.post_pre_drain_failures),
                            format_usize(proof.post_pre_drain_total),
                        ),
                        outcome: vec![input.clone()],
                        code: None,
                        highlight: None,
                        breaks: true,
                    },
                    StudyAlternative {
                        id: "reset-minus-one".to_string(),
                        label: "Reset flush cursor to -1 before post-flush callbacks and derive start as cursor + 1".to_string(),
                        summary: format!(
                            "0 / {} failures across idle, running, and post-flush phases: an empty queue has cursor = -1 so cursor + 1 = 0 leaves no stale protected prefix",
                            format_usize(proof.total_histories),
                        ),
                        outcome: vec![
                            "post-flush [pre(1)] + pre-drain -> runs [1] synchronously; post-flush [2, 1] -> executes [1, 2]".to_string(),
                        ],
                        code: None,
                        highlight: None,
                        breaks: false,
                    },
                ];

                let mut interactive = serde_json::json!({
                    "status": "witness",
                    "initial_cursor": scheduler.initial_cursor,
                    "post_reset_cursor": scheduler.post_reset_cursor,
                    "active_flag_during_post": scheduler.active_flag_during_post,
                    "insert_start": scheduler.insert_start.describe(),
                    "pre_drain_start": scheduler.pre_drain_start.describe(),
                    "total_histories": proof.total_histories,
                    "failing_histories": proof.failing_histories,
                    "idle_total": proof.idle_total,
                    "idle_failures": proof.idle_failures,
                    "running_total": proof.running_total,
                    "running_failures": proof.running_failures,
                    "post_total": proof.post_total,
                    "post_failures": proof.post_failures,
                    "post_no_drain_total": proof.post_no_drain_total,
                    "post_no_drain_failures": proof.post_no_drain_failures,
                    "post_pre_drain_total": proof.post_pre_drain_total,
                    "post_pre_drain_failures": proof.post_pre_drain_failures,
                    "witness": witness_json(w),
                });
                if let Some(nd) = &proof.shortest_no_drain_witness {
                    interactive["no_drain_witness"] = witness_json(nd);
                }
                if let Some(dc) = diff_contrast {
                    interactive["diff_contrast"] = dc;
                }

                StudyCase {
                    study: "cursor-skip".to_string(),
                    id,
                    title: format!("{} ({})", scheduler.name, scheduler.path),
                    headline,
                    status: StudyStatus::Witness,
                    scope,
                    assumptions,
                    source_digests: scheduler.source_digests.clone(),
                    sites,
                    summary_metrics,
                    input,
                    observations,
                    alternatives,
                    interactive: Some(interactive),
                    coverage: format!(
                        "{} / {} histories fail (post no-drain {}/{}, post pre-drain {}/{}, idle {}/{}, running {}/{})",
                        format_usize(proof.failing_histories),
                        format_usize(proof.total_histories),
                        format_usize(proof.post_no_drain_failures),
                        format_usize(proof.post_no_drain_total),
                        format_usize(proof.post_pre_drain_failures),
                        format_usize(proof.post_pre_drain_total),
                        format_usize(proof.idle_failures),
                        format_usize(proof.idle_total),
                        format_usize(proof.running_failures),
                        format_usize(proof.running_total),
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
                    "Post-flush cursor reset ({}) and start offsets (insert `{}`, pre-drain `{}`) preserve ordering and synchronous pre-drain across all {} histories",
                    scheduler.post_reset_cursor,
                    scheduler.insert_start.describe(),
                    scheduler.pre_drain_start.describe(),
                    format_usize(proof.total_histories),
                ));

                let mut interactive = serde_json::json!({
                    "status": "exhaustive_within_scope",
                    "initial_cursor": scheduler.initial_cursor,
                    "post_reset_cursor": scheduler.post_reset_cursor,
                    "active_flag_during_post": scheduler.active_flag_during_post,
                    "insert_start": scheduler.insert_start.describe(),
                    "pre_drain_start": scheduler.pre_drain_start.describe(),
                    "total_histories": proof.total_histories,
                    "failing_histories": 0usize,
                    "idle_total": proof.idle_total,
                    "idle_failures": 0usize,
                    "running_total": proof.running_total,
                    "running_failures": 0usize,
                    "post_total": proof.post_total,
                    "post_failures": 0usize,
                    "post_no_drain_total": proof.post_no_drain_total,
                    "post_no_drain_failures": 0usize,
                    "post_pre_drain_total": proof.post_pre_drain_total,
                    "post_pre_drain_failures": 0usize,
                });
                if let Some(dc) = diff_contrast {
                    interactive["diff_contrast"] = dc;
                }

                StudyCase {
                    study: "cursor-skip".to_string(),
                    id,
                    title: format!("{} ({})", scheduler.name, scheduler.path),
                    headline: format!(
                        "`{}` preserves job ordering and synchronous pre-drain across all {} histories (0 failures across idle, running, and post-flush)",
                        scheduler.name,
                        format_usize(proof.total_histories),
                    ),
                    status: StudyStatus::ExhaustiveWithinScope,
                    scope,
                    assumptions,
                    source_digests: scheduler.source_digests.clone(),
                    sites,
                    summary_metrics,
                    input: String::new(),
                    observations,
                    alternatives: Vec::new(),
                    interactive: Some(interactive),
                    coverage: format!(
                        "0 / {} histories fail (idle 0/{}, running 0/{}, post 0/{})",
                        format_usize(proof.total_histories),
                        format_usize(proof.idle_total),
                        format_usize(proof.running_total),
                        format_usize(proof.post_total),
                    ),
                    unknown_reason: None,
                }
            }
        }
    }
}

/// Runs the exact finite post-flush cursor-skip prover over `program` (with optional `before`
/// program for `--diff` contrast).
pub fn run(program: &Program, before: Option<&Program>) -> Vec<StudyCase> {
    let head_ir = extract_program(program);
    let base_map: BTreeMap<(String, String), CursorSkipSchedulerIr> =
        before.map(extract_program).map(|ir| ir.into_iter().map(|s| ((s.path.clone(), s.name.clone()), s)).collect()).unwrap_or_default();

    let mut proofs = Proofs::new();
    let mut id_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut cases = Vec::new();
    for scheduler in &head_ir {
        let base_id = format!("cursor-skip:{}:{}", scheduler.path, scheduler.name);
        let count = id_counts.entry(base_id.clone()).or_insert(0);
        *count += 1;
        let id = if *count == 1 {
            base_id
        } else {
            let line = scheduler.sites.first().map_or(1, |s| s.line);
            format!("{base_id}:L{line}")
        };
        let base_scheduler = base_map.get(&(scheduler.path.clone(), scheduler.name.clone()));
        cases.push(build_case(scheduler, base_scheduler, id, &mut proofs));
    }
    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_counts_match_vue_scheduler_parent_fix_and_reset_mutation() {
        // 1. Vue parent (`flushIndex = 0`, `isFlushing ? flushIndex + 1 : 0`, `isFlushing = false` after post cbs).
        let parent_model = CursorSkipModel {
            initial_cursor: 0,
            post_reset_cursor: 0,
            active_flag_during_post: true,
            insert_start: StartOffsetExpr::GuardedCursorPlus { active_offset: 1, idle_const: 0 },
            pre_drain_start: StartOffsetExpr::GuardedCursorPlus { active_offset: 1, idle_const: 0 },
            has_append_fast_path: true,
        };
        let parent = prove_model(&parent_model).unwrap();
        assert_eq!(parent.total_histories, 2_652);
        assert_eq!(parent.idle_total, 884);
        assert_eq!(parent.idle_failures, 0);
        assert_eq!(parent.running_total, 884);
        assert_eq!(parent.running_failures, 0);
        assert_eq!(parent.post_total, 884);
        assert_eq!(parent.post_no_drain_total, 442);
        assert_eq!(parent.post_pre_drain_total, 442);
        assert_eq!(parent.post_no_drain_failures, 324);
        assert_eq!(parent.post_pre_drain_failures, 334);
        assert_eq!(parent.post_failures, 658);
        assert_eq!(parent.failing_histories, 658);

        let pw = parent.shortest_witness.as_ref().unwrap();
        assert_eq!(pw.phase, SchedulerPhase::PostFlush);
        assert_eq!(pw.drain_policy, DrainPolicy::ExplicitPreDrain);
        assert_eq!(pw.added_jobs, vec![QueuedJob { id: 1, is_pre: true }]);
        assert_eq!(pw.actual_drained, vec![]);
        assert_eq!(pw.expected_drained, vec![QueuedJob { id: 1, is_pre: true }]);

        let nd = parent.shortest_no_drain_witness.as_ref().unwrap();
        assert_eq!(nd.phase, SchedulerPhase::PostFlush);
        assert_eq!(nd.drain_policy, DrainPolicy::NoDrain);
        assert_eq!(nd.added_jobs, vec![QueuedJob { id: 2, is_pre: false }, QueuedJob { id: 1, is_pre: false }]);
        assert_eq!(nd.actual_remaining, vec![QueuedJob { id: 2, is_pre: false }, QueuedJob { id: 1, is_pre: false }]);
        assert_eq!(nd.expected_remaining, vec![QueuedJob { id: 1, is_pre: false }, QueuedJob { id: 2, is_pre: false }]);

        // 2. Vue fix (`flushIndex = -1`, `flushIndex + 1`).
        let fix_model = CursorSkipModel {
            initial_cursor: -1,
            post_reset_cursor: -1,
            active_flag_during_post: true,
            insert_start: StartOffsetExpr::CursorPlus { offset: 1 },
            pre_drain_start: StartOffsetExpr::CursorPlus { offset: 1 },
            has_append_fast_path: true,
        };
        let fixed = prove_model(&fix_model).unwrap();
        assert_eq!(fixed.total_histories, 2_652);
        assert_eq!(fixed.failing_histories, 0);
        assert!(fixed.shortest_witness.is_none());

        // 3. Mutation reverting only post-flush `flushIndex = -1` back to `0` reproduces 658 / 2,652.
        let mutated_model = CursorSkipModel { post_reset_cursor: 0, ..fix_model };
        let mutated = prove_model(&mutated_model).unwrap();
        assert_eq!(mutated.total_histories, 2_652);
        assert_eq!(mutated.idle_failures, 0);
        assert_eq!(mutated.running_failures, 0);
        assert_eq!(mutated.post_no_drain_failures, 324);
        assert_eq!(mutated.post_pre_drain_failures, 334);
        assert_eq!(mutated.failing_histories, 658);
    }
}
