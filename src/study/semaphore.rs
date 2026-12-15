//! Pure-Rust Bounded Permit-Fragmentation Deadlock Prover (`fragmented-permit-deadlock`).
//!
//! Explores every finite release history over capacities `C = 1..=5`, `1..=4` distinct-partition
//! single-step jobs requesting `1..=C`, and all `2^(C-1)` ordered positive-batch release
//! compositions (`1,274` whole-release + `14,470` split-release = `15,744` histories, capped at
//! `20,000`), verifying permit conservation at every grant step and reporting:
//! - `StudyStatus::Witness` with the shortest reproducible deadlock trace when permits fragment
//!   across waiting partitions (`pending == 0`, no runnable job, `>= 1` unfinished waiter),
//! - `StudyStatus::ExhaustiveWithinScope` when all `15,744` histories restore full capacity `C`,
//! - `StudyStatus::Unknown` on extraction or soundness blockers (silent in default CLI).

use super::order_flow::{self, Action, Kind, Trace, Value};
use crate::flow::observe::ResolvedTarget;
use crate::model::{BinOp, CalleeRef, FunctionId, Op, Program, TyTag};
use crate::program::places::Body;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

pub const MAX_CAPACITY: usize = 5;
pub const MAX_PARTITIONS: usize = 4;
pub const MAX_HISTORIES: usize = 20_000;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum GrantMode {
    /// Decrements waiter residual and pending permits by 1 per loop step.
    UnitByUnit,
    /// Grants `Math.min(need, pending)` (in either operand order or equivalent ternary) per step.
    BulkMin,
}

impl GrantMode {
    pub const fn label(self) -> &'static str {
        match self {
            Self::UnitByUnit => "unit-by-unit (-= 1)",
            Self::BulkMin => "bulk Math.min(need, pending)",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PartialRetention {
    /// Remembers an unfinished partially-granted waiter across loop steps and split releases,
    /// clearing the slot on completion/cleanup.
    Sticky,
    /// Discards or lacks a partial-owner pointer, rotating to another partition on the next grant.
    Discarded,
}

impl PartialRetention {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Sticky => "sticky partial owner",
            Self::Discarded => "discarded partial owner",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum RotationMode {
    /// Advances a partition iterator/cursor on each waiter selection (wrapping around).
    RoundRobin,
    /// Always serves the first waiting entry in queue order without rotating past unfinished waiters.
    FifoHead,
}

impl RotationMode {
    pub const fn label(self) -> &'static str {
        match self {
            Self::RoundRobin => "round-robin partition iterator",
            Self::FifoHead => "FIFO head queue",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum QueueOrder {
    /// Proven deterministic insertion-ordered map/set/array or wrapper delegating `[Symbol.iterator]` to `Map`.
    InsertionOrder { backing: String },
    /// Container iteration order could not be proved deterministic insertion order.
    Unresolved { reason: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SemaphorePoolIr {
    pub path: String,
    pub pool_name: String,
    pub source_digests: Vec<(String, String)>,
    pub grant_mode: GrantMode,
    pub partial_retention: PartialRetention,
    pub rotation_mode: RotationMode,
    pub queue_order: QueueOrder,
    pub has_reentrancy_guard: bool,
    pub has_zero_resume_guard: bool,
    pub has_cleanup_delete: bool,
    pub cleanup_clears_partial: bool,
    pub has_scoped_release: bool,
    pub has_admission_check: bool,
    pub sites: Vec<StudySite>,
    pub unknown_reasons: Vec<String>,
}

// ---------------------------------------------------------------------------
// Proof Result Types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SemaphoreWitness {
    pub capacity: usize,
    pub requests: Vec<usize>,
    pub releases: Vec<usize>,
    pub residual: Vec<usize>,
    pub trace: Vec<String>,
}

impl SemaphoreWitness {
    fn sort_key(&self) -> (usize, usize, usize, usize, &[usize], &[usize]) {
        (
            self.releases.len(),
            self.requests.iter().sum(),
            self.capacity,
            self.requests.len(),
            self.requests.as_slice(),
            self.releases.as_slice(),
        )
    }

    pub fn summary_line(&self) -> String {
        format!(
            "C={}, requests={:?}, releases={:?} -> deadlock (pending=0, residual={:?})",
            self.capacity, self.requests, self.releases, self.residual
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SemaphoreProof {
    pub total_histories: usize,
    pub deadlock_histories: usize,
    pub whole_total: usize,
    pub whole_deadlocks: usize,
    pub split_total: usize,
    pub split_deadlocks: usize,
    pub shortest_witness: Option<SemaphoreWitness>,
}

impl SemaphoreProof {
    pub fn has_deadlock(&self) -> bool {
        self.deadlock_histories > 0
    }
}

// ---------------------------------------------------------------------------
// Exact Bounded Permit-Fragmentation Explorer
// ---------------------------------------------------------------------------

/// Runs the exact finite permit-fragmentation proof for one extracted semaphore policy.
pub fn prove_pool(pool: &SemaphorePoolIr) -> Result<SemaphoreProof, String> {
    cached(&mut ProofCache::new(), pool)
}

fn cached(cache: &mut ProofCache, pool: &SemaphorePoolIr) -> Result<SemaphoreProof, String> {
    if let Some(reason) = pool.unknown_reasons.first() {
        return Err(reason.clone());
    }
    if let QueueOrder::Unresolved { reason } = &pool.queue_order {
        return Err(format!("unresolved queue ordering: {reason}"));
    }
    cache
        .entry((pool.grant_mode, pool.partial_retention, pool.rotation_mode))
        .or_insert_with_key(|&(g, p, r)| prove_policy(g, p, r))
        .clone()
}

/// Pure policy prover over capacities `1..=5`, `1..=4` partitions, and all `2^(C-1)` ordered
/// positive-batch release compositions (`15,744` histories total).
pub fn prove_policy(
    grant_mode: GrantMode,
    partial_retention: PartialRetention,
    rotation_mode: RotationMode,
) -> Result<SemaphoreProof, String> {
    let mut proof = SemaphoreProof {
        total_histories: 0,
        deadlock_histories: 0,
        whole_total: 0,
        whole_deadlocks: 0,
        split_total: 0,
        split_deadlocks: 0,
        shortest_witness: None,
    };

    let mut req = Vec::with_capacity(MAX_PARTITIONS);
    let mut pieces = Vec::with_capacity(MAX_CAPACITY);
    let mut left = Vec::with_capacity(MAX_PARTITIONS);

    for cap in 1..=MAX_CAPACITY {
        let num_masks = 1usize << (cap - 1);
        for n in 1..=MAX_PARTITIONS {
            let word_count = cap.pow(n as u32);
            for mut code in 0..word_count {
                req.clear();
                req.resize(n, 0);
                for slot in req.iter_mut().rev() {
                    *slot = (code % cap) + 1;
                    code /= cap;
                }
                let max_grants: usize = req.iter().sum();

                for mask in 0..num_masks {
                    proof.total_histories += 1;
                    if proof.total_histories > MAX_HISTORIES {
                        return Err(format!("history search exceeded bound of {MAX_HISTORIES} histories"));
                    }

                    pieces.clear();
                    let mut prev = 0usize;
                    for k in 1..=cap {
                        if k == cap || (mask & (1usize << (k - 1))) != 0 {
                            pieces.push(k - prev);
                            prev = k;
                        }
                    }

                    let deadlocked =
                        simulate_history(cap, &req, &pieces, max_grants, grant_mode, partial_retention, rotation_mode, &mut left)?;

                    if mask == 0 {
                        proof.whole_total += 1;
                        if deadlocked {
                            proof.whole_deadlocks += 1;
                        }
                    } else {
                        proof.split_total += 1;
                        if deadlocked {
                            proof.split_deadlocks += 1;
                        }
                    }

                    if deadlocked {
                        proof.deadlock_histories += 1;
                        let candidate_key = (pieces.len(), max_grants, cap, n, req.as_slice(), pieces.as_slice());
                        let is_better = proof.shortest_witness.as_ref().is_none_or(|cur| candidate_key < cur.sort_key());
                        if is_better {
                            proof.shortest_witness = Some(SemaphoreWitness {
                                capacity: cap,
                                requests: req.clone(),
                                releases: pieces.clone(),
                                residual: left.clone(),
                                trace: Vec::new(),
                            });
                        }
                    }
                }
            }
        }
    }

    if let Some(ref mut w) = proof.shortest_witness {
        w.trace = replay_witness_trace(w.capacity, &w.requests, &w.releases, grant_mode, partial_retention, rotation_mode);
    }

    Ok(proof)
}

#[allow(clippy::too_many_arguments)]
fn simulate_history(
    cap: usize,
    req: &[usize],
    pieces: &[usize],
    max_grants: usize,
    grant_mode: GrantMode,
    partial_retention: PartialRetention,
    rotation_mode: RotationMode,
    left: &mut Vec<usize>,
) -> Result<bool, String> {
    let n = req.len();
    left.clear();
    left.extend_from_slice(req);

    let mut next = 0usize;
    let mut partial: Option<usize> = None;
    let mut pending = 0usize;
    let mut supplied = 0usize;
    let mut grant_steps = 0usize;

    for &batch in pieces {
        supplied += batch;
        pending += batch;

        while pending > 0 && left.iter().any(|&x| x > 0) {
            grant_steps += 1;
            if grant_steps > max_grants {
                return Err("allocator exceeded maximum grant step bound".to_string());
            }

            let idx = match rotation_mode {
                RotationMode::FifoHead => left.iter().position(|&x| x > 0).ok_or_else(|| "no live waiter".to_string())?,
                RotationMode::RoundRobin => match partial.take() {
                    Some(i) if left[i] > 0 => i,
                    _ => {
                        let mut scanned = 0usize;
                        while left[next] == 0 {
                            next = (next + 1) % n;
                            scanned += 1;
                            if scanned > n {
                                return Err("iterator scan failed to find live partition".to_string());
                            }
                        }
                        let i = next;
                        next = (i + 1) % n;
                        i
                    }
                },
            };

            let grant = match grant_mode {
                GrantMode::BulkMin => pending.min(left[idx]),
                GrantMode::UnitByUnit => 1,
            };
            left[idx] -= grant;
            pending -= grant;

            if left[idx] == 0 {
                // Resumed job runs synchronously and returns its full request through scoped release.
                pending += req[idx];
            } else if partial_retention == PartialRetention::Sticky {
                partial = Some(idx);
            }

            // Permit conservation check at every grant step.
            let reserved: usize = left.iter().zip(req).map(|(&l, &r)| if l == 0 { 0 } else { r - l }).sum();
            if pending + reserved != supplied {
                return Err(format!("permit conservation violated: pending({pending}) + reserved({reserved}) != supplied({supplied})"));
            }
        }
    }

    let deadlocked = left.iter().any(|&x| x > 0);
    let expected_pending = if deadlocked { 0 } else { cap };
    if pending != expected_pending {
        return Err(format!("terminal permit balance mismatch: pending={pending}, expected={expected_pending} (deadlocked={deadlocked})"));
    }
    Ok(deadlocked)
}

fn replay_witness_trace(
    cap: usize,
    req: &[usize],
    pieces: &[usize],
    grant_mode: GrantMode,
    partial_retention: PartialRetention,
    rotation_mode: RotationMode,
) -> Vec<String> {
    let n = req.len();
    let mut left = req.to_vec();
    let mut next = 0usize;
    let mut partial: Option<usize> = None;
    let mut pending = 0usize;
    let mut trace = vec![format!("Start saturated (capacity={cap}, available=0) with {n} waiting partitions requesting {req:?}")];

    for (batch_idx, &batch) in pieces.iter().enumerate() {
        pending += batch;
        trace.push(format!("Release #{}: +{batch} permit(s) -> pending={pending}", batch_idx + 1));

        while pending > 0 && left.iter().any(|&x| x > 0) {
            let idx = match rotation_mode {
                RotationMode::FifoHead => left.iter().position(|&x| x > 0).unwrap(),
                RotationMode::RoundRobin => match partial.take() {
                    Some(i) if left[i] > 0 => i,
                    _ => {
                        while left[next] == 0 {
                            next = (next + 1) % n;
                        }
                        let i = next;
                        next = (i + 1) % n;
                        i
                    }
                },
            };

            let grant = match grant_mode {
                GrantMode::BulkMin => pending.min(left[idx]),
                GrantMode::UnitByUnit => 1,
            };
            left[idx] -= grant;
            pending -= grant;

            let label = (b'A' + (idx as u8)) as char;
            if left[idx] == 0 {
                pending += req[idx];
                trace.push(format!(
                    "Grant {grant} to partition {label} -> residual=0, resumes and releases {}, pending={pending}",
                    req[idx]
                ));
            } else {
                let held = req[idx] - left[idx];
                if partial_retention == PartialRetention::Sticky {
                    partial = Some(idx);
                    trace.push(format!(
                        "Grant {grant} to partition {label} (held={held}/{}, residual={}) -> retained as partial owner, pending={pending}",
                        req[idx], left[idx]
                    ));
                } else {
                    trace.push(format!(
                        "Grant {grant} to partition {label} (held={held}/{}, residual={}) -> partial owner not retained, pending={pending}",
                        req[idx], left[idx]
                    ));
                }
            }
        }
    }

    trace.push(format!(
        "Deadlock: pending=0, no runnable waiter, unfinished residuals={left:?} (every permit is held in partial reservations)"
    ));
    trace
}

// ---------------------------------------------------------------------------
// StudyCase Builder & `--diff` Contrast
// ---------------------------------------------------------------------------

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

fn decrement(t: &Trace, cell: Value, v: Value) -> Option<Value> {
    let Kind::Binary(BinOp::Sub, old, amount) = t.values[t.resolve(v)] else { return None };
    (t.cell(old) == cell).then_some(amount)
}

fn grant_mode(t: &Trace, need: Value, pending: Value, amount: Value) -> Option<GrantMode> {
    let pair = |a, b| [t.cell(a), t.cell(b)] == [need, pending] || [t.cell(a), t.cell(b)] == [pending, need];
    match t.values[t.resolve(amount)] {
        Kind::Call(i) => {
            let c = t.events[i].call()?;
            let [a, b] = c.args.as_slice() else { return None };
            (c.name == "min" && matches!(t.values[c.receiver?], Kind::Global("Math")) && pair(*a, *b)).then_some(GrantMode::BulkMin)
        }
        Kind::Choice(a, b) if pair(a, b) => {
            let compared = t.events.iter().any(|e| {
                let Action::Branch { value, .. } = e.action else { return false };
                matches!(t.values[value], Kind::Binary(BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge, x, y) if pair(x, y))
            });
            compared.then_some(GrantMode::BulkMin)
        }
        _ => t.number(amount).map(|_| GrantMode::UnitByUnit),
    }
}

fn positive(t: &Trace, i: usize, cell: Value) -> bool {
    t.events[i].guards.iter().any(|&(v, holds)| match t.values[v] {
        Kind::Binary(BinOp::Gt, a, b) if holds => t.cell(a) == cell && t.number(b) == Some(0.),
        Kind::Binary(BinOp::Lt, a, b) if holds => t.cell(b) == cell && t.number(a) == Some(0.),
        _ => holds && t.cell(v) == cell,
    })
}

fn wakes(t: &Trace, grant: usize, end: usize, waiter: Value, need: Value) -> Option<usize> {
    for i in grant + 1..end {
        let Action::Branch { value, then, otherwise } = t.events[i].action else { continue };
        let zero = match t.values[value] {
            Kind::Binary(BinOp::Eq, a, b)
                if (t.cell(a) == need && t.number(b) == Some(0.)) || (t.cell(b) == need && t.number(a) == Some(0.)) =>
            {
                then
            }
            Kind::Binary(BinOp::Le, a, b) if t.cell(a) == need && t.number(b) == Some(0.) => then,
            _ if t.cell(value) == need => otherwise,
            _ => continue,
        };
        if let Some((j, _)) = t.calls(i + 1..end).find(|(j, c)| c.receiver == Some(waiter) && t.events[*j].on_edge(&t.events[i], zero)) {
            return Some(j);
        }
    }
    None
}

fn iterator(t: &Trace, v: Value) -> Option<Value> {
    let Kind::Call(i) = t.values[t.resolve(v)] else { return None };
    let c = t.events[i].call()?;
    if matches!(c.name, "values" | "entries" | "keys") {
        return c.receiver;
    }
    let Kind::Indexed(_, key) = t.values[c.callee?] else { return None };
    let Kind::Field(base, "iterator") = t.values[t.resolve(key)] else { return None };
    matches!(t.values[base], Kind::Global("Symbol")).then_some(c.receiver?)
}

fn selection(t: &Trace, range: Range<usize>, waiter: Value) -> Option<(Value, RotationMode)> {
    for (i, c) in t.calls(range.clone()) {
        if c.name != "next" || !t.depends_on(waiter, c.result, range.end) {
            continue;
        }
        let cursor = c.receiver?;
        if let Some(queue) = iterator(t, cursor) {
            let Kind::Call(init) = t.values[cursor] else { continue };
            let rotates = init < range.start
                || !t.events[init].in_loop(t.p)
                || t.calls(range.clone()).any(|(_, c)| c.receiver == Some(queue) && c.name == "delete")
                    && t.calls(range.clone()).any(|(_, c)| c.receiver == Some(queue) && c.name == "set");
            return Some((queue, if rotates { RotationMode::RoundRobin } else { RotationMode::FifoHead }));
        }
        if let Some(queue) = t.writes(i + 1..range.end).find_map(|(_, cell, v)| (cell == cursor).then(|| iterator(t, v)).flatten()) {
            return Some((queue, RotationMode::RoundRobin));
        }
    }
    None
}

fn builtin(t: &Trace, v: Value) -> bool {
    match t.values[t.resolve(v)] {
        Kind::Array(_) => true,
        Kind::Call(i) => t.events[i]
            .call()
            .is_some_and(|c| matches!(c.binding, ResolvedTarget::Global { name: "Map" | "Set" | "Array", constructor: true })),
        _ => false,
    }
}

fn backing(t: &Trace, queue: Value) -> Option<(Value, StudySite)> {
    for (i, cell, value) in t.writes(0..t.events.len()) {
        let Kind::Field(base, field) = t.values[cell] else { continue };
        if base != queue || !builtin(t, value) {
            continue;
        }
        let file = t.p.calls.functions[t.events[i].id()].0;
        for id in t.p.functions_of(file) {
            let mut probe = Trace::lifecycle(t.p);
            let run = probe.run(id, None, &[]);
            if let Some(result) = run.result
                && let Some(base) = iterator(&probe, result)
                && let Kind::Field(obj, key) = probe.values[base]
                && key == field
                && Some(obj) == probe.parameter(id, Body::Function(id).flow(t.p)?.this())
            {
                return Some((t.resolve(value), t.events[i].site(t.p, "insertion-ordered iterator backing")));
            }
        }
    }
    None
}

struct Grant<'a> {
    index: usize,
    wake: usize,
    queue: Value,
    mode: GrantMode,
    rotation: RotationMode,
    partial: Option<Value>,
    field: &'a str,
    reasons: Vec<String>,
}

fn grant<'p>(t: &Trace<'p>, range: Range<usize>, i: usize, need: Value, value: Value) -> Option<Grant<'p>> {
    let Kind::Field(waiter, field) = t.values[need] else { return None };
    let amount = decrement(t, need, value)?;
    if !t.events[i].in_loop(t.p) {
        return None;
    }
    let wake = wakes(t, i, range.end, waiter, need)?;
    let (queue, rotation) = selection(t, range.start..i, waiter)?;
    let (pending, mode) = t.writes(range.clone()).find_map(|(j, cell, v)| {
        if cell == need || !positive(t, j, cell) {
            return None;
        }
        let count = decrement(t, cell, v)?;
        if !t.same(amount, count) && !(t.number(amount).is_some() && t.number(amount) == t.number(count)) {
            return None;
        }
        let increment = t.writes(range.start..j).any(|(_, slot, v)| {
            slot == cell && matches!(t.values[t.resolve(v)], Kind::Binary(BinOp::Add, a, b) if t.cell(a) == cell || t.cell(b) == cell)
        });
        if !increment {
            return None;
        }
        Some((cell, grant_mode(t, need, cell, amount)?))
    })?;
    if !positive(t, i, pending) {
        return None;
    }
    let partial = t
        .writes(i + 1..range.end)
        .find_map(|(_, cell, v)| (t.same(v, waiter) && t.choices(waiter).iter().any(|&v| t.cell(v) == cell)).then_some(cell));
    let mut reasons = vec![];
    if t.calls(range.clone()).any(|(_, c)| c.name == "random" && c.receiver.is_some_and(|r| matches!(t.values[r], Kind::Global("Math")))) {
        reasons.push("unresolved queue ordering with randomized selection".into());
    }
    if let Some(n) = t.number(amount)
        && n != 1.
    {
        reasons.push("non-integer or unsupported grant size".into());
    }
    Some(Grant { index: i, wake, queue, mode, rotation, partial, field, reasons })
}

fn pool(t: &Trace, id: FunctionId, range: Range<usize>, mut g: Grant) -> Option<SemaphorePoolIr> {
    let p = t.p;
    let parent = order_flow::parent(p, id);
    let class = order_flow::declaring_class(p, id);
    let file = p.calls.functions[id].0;
    let wake = t.events[g.wake].call()?.name;
    let mut sites = vec![t.events[g.index].root_site(p, "allocator grant"), t.events[g.wake].site(p, "zero-residual resume guard")];
    if t.events[g.index].depth() > 0 {
        sites.push(t.events[g.index].site(p, "permit grant helper"));
    }
    let mut capacity = BTreeSet::new();
    let mut changed = BTreeSet::new();
    let mut entry = None;
    let mut cleanup = None;
    let mut clears_partial = t.writes(range.clone()).any(|(_, cell, v)| Some(cell) == g.partial && t.nullish(v));
    let mut scoped = None;
    let mut ordered_field = false;
    // Calls through a wrapper can read the underlying Map directly after inlining.
    let delegated = backing(t, g.queue);
    let receiver = t.parameter(id, Body::Function(id).flow(p)?.this());
    let mut scope = t.clone();
    if p.function(id).is_async || t.awaits(range.clone()).next().is_some() || p.function(t.events[g.index].id()).is_async {
        g.reasons.push("suspended or asynchronous permit release/allocation path".into());
    }
    for f in p.functions_of(file) {
        if id == f || Some(f) == parent {
            continue;
        }
        let root = std::iter::successors(Some(f), |&k| order_flow::parent(p, k)).take_while(|&k| Some(k) != parent).last()?;
        if parent.is_some() && order_flow::parent(p, root) != parent || class.is_some() && order_flow::declaring_class(p, root) != class {
            continue;
        }
        if class.is_some() && order_flow::name(p, f) == "constructor" {
            continue;
        }
        let run = scope.run_stopping_at(f, receiver, id);
        for (i, c) in scope.calls(run.events.clone()) {
            if c.receiver == Some(g.queue) {
                ordered_field |= matches!(scope.events[i].receiver_tag(p), Some(TyTag::Map | TyTag::Set));
            }
            if c.target == Some(id) {
                scoped = Some(scope.events[i].site(p, "scoped permit return"));
            }
            if c.name == wake && c.receiver.is_some() && scope.events[i].id() != t.events[g.wake].id() {
                g.reasons.push("external wake source outside the allocator".into());
            }
            if matches!(c.name, "delete" | "shift") {
                cleanup = Some(scope.events[i].site(p, "waiter cleanup"));
            }
            if matches!(c.name, "add" | "set" | "push")
                && c.receiver.is_some_and(|r| {
                    scope.depends_on(r, g.queue, i) || delegated.as_ref().is_some_and(|(map, _)| scope.depends_on(r, *map, i))
                })
                && let Some(&obj) = c.args.last()
                && scope.property(obj, g.field).is_some()
                && scope.property(obj, wake).is_some()
            {
                entry = Some(scope.events[i].site(p, "waiter entry construction and enqueue"));
            }
        }
        for i in run.events.clone() {
            if let Action::Branch { value, .. } = scope.events[i].action
                && let Kind::Binary(BinOp::Gt | BinOp::Ge, a, b) = scope.values[value]
                && matches!(scope.values[scope.resolve(a)], Kind::Binding(owner, _) if owner == f)
                && scope.shared(id, scope.cell(b))
            {
                capacity.insert(scope.cell(b));
            }
        }
        for (_, cell, v) in scope.writes(run.events) {
            changed.insert(cell);
            clears_partial |= Some(cell) == g.partial && scope.nullish(v);
        }
    }
    sites.push(entry?);
    if !capacity.is_disjoint(&changed) {
        g.reasons.push("dynamic capacity resizing".into());
    }
    if g.partial.is_some() && !clears_partial {
        g.reasons.push("sticky partial-owner slot is never cleared".into());
    }
    let queue_order = if builtin(t, g.queue) || ordered_field {
        QueueOrder::InsertionOrder { backing: "insertion-ordered collection".into() }
    } else if let Some((_, site)) = delegated {
        sites.push(site);
        QueueOrder::InsertionOrder { backing: "delegated Map iterator".into() }
    } else {
        QueueOrder::Unresolved { reason: "partition container has no verified insertion order".into() }
    };
    let has_scoped_release = scoped.is_some();
    let has_cleanup_delete = cleanup.is_some();
    sites.extend(cleanup);
    sites.extend(scoped);
    let pool_name = p.function(id).class.clone().unwrap_or_else(|| order_flow::name(p, parent.unwrap_or(id)).into());
    Some(SemaphorePoolIr {
        path: p.function_path(id).to_string(),
        pool_name,
        source_digests: order_flow::digests(p, &sites),
        grant_mode: g.mode,
        partial_retention: if g.partial.is_some() { PartialRetention::Sticky } else { PartialRetention::Discarded },
        rotation_mode: g.rotation,
        queue_order,
        has_reentrancy_guard: t.writes(range.start..g.index).any(|(_, _, v)| t.bool_value(v) == Some(true)),
        has_zero_resume_guard: true,
        has_cleanup_delete,
        cleanup_clears_partial: clears_partial,
        has_scoped_release,
        has_admission_check: !capacity.is_empty(),
        sites,
        unknown_reasons: g.reasons,
    })
}

fn extract(p: &Program) -> Vec<SemaphorePoolIr> {
    let mut out = vec![];
    let advances = order_flow::functions(p)
        .filter_map(|(id, body)| {
            let atoms = &p.files[p.calls.functions[id].0].atoms;
            let next = p.function(id).calls.iter().any(|c| c.name == "next")
                || body
                    .ops
                    .iter()
                    .any(|op| matches!(op, Op::Call { callee: CalleeRef::Member { key }, .. } if atoms[*key as usize] == "next"));
            next.then_some(id)
        })
        .collect();
    let callers = order_flow::callers_of(p, advances);
    let mut loops: Vec<_> =
        callers.keys().copied().filter(|&id| Body::Function(id).flow(p).is_some_and(|b| b.order.iter().any(|&(_, head)| head))).collect();
    let mut seen = BTreeSet::new();
    while let Some(id) = loops.pop() {
        if !seen.insert(id) {
            continue;
        }
        let mut t = Trace::lifecycle(p);
        if let Some(f) = order_flow::parent(p, id) {
            t.run_until(f, id);
        }
        let run = t.run(id, None, &[]);
        let before = out.len();
        for (i, cell, value) in t.writes(run.events.clone()) {
            if let Some(g) = grant(&t, run.events.clone(), i, cell, value)
                && let Some(pool) = pool(&t, id, run.events.clone(), g)
            {
                out.push(pool);
            }
        }
        // A caller can supply a shared partition map and the pending balance to a drain helper.
        if out.len() == before
            && t.writes(run.events).any(|(_, cell, v)| matches!(t.values[cell], Kind::Field(..)) && decrement(&t, cell, v).is_some())
        {
            loops.extend(&callers[&id]);
        }
    }
    out
}

type ProofCache = BTreeMap<(GrantMode, PartialRetention, RotationMode), Result<SemaphoreProof, String>>;

fn build_case(cache: &mut ProofCache, pool: &SemaphorePoolIr, base_pool: Option<&SemaphorePoolIr>, id: String) -> StudyCase {
    let scope = format!(
        "capacities C = 1..={MAX_CAPACITY}, 1..={MAX_PARTITIONS} distinct-partition single-step jobs requesting 1..=C, all 2^(C-1) ordered positive-batch release compositions (1,274 whole-release + 14,470 split-release = 15,744 histories, cap {MAX_HISTORIES})"
    );
    let assumptions = vec![
        "pool starts saturated (holder holds all C permits) with 1..=4 waiters queued in distinct partitions".to_string(),
        "backing partition container iterates deterministically in insertion order (ECMAScript Map / verified Map delegation)".to_string(),
        "a resumed waiter completes synchronously and releases its full request back into the allocator balance".to_string(),
        "no interruption, external wake source, dynamic capacity resizing, or fractional permit grant occurs".to_string(),
    ];
    let sites: Vec<StudySite> = pool.sites.clone();

    let base_proof = base_pool.and_then(|bp| cached(cache, bp).ok());

    match cached(cache, pool) {
        Err(reason) => {
            let interactive = serde_json::json!({
                "status": "unknown",
                "grant_mode": pool.grant_mode.label(),
                "partial_retention": pool.partial_retention.label(),
                "rotation_mode": pool.rotation_mode.label(),
                "unknown_reason": reason,
            });
            StudyCase {
                study: "semaphore".to_string(),
                id,
                title: format!("{} ({})", pool.pool_name, pool.path),
                headline: format!("`{}` could not be proved within scope: {reason}", pool.pool_name),
                status: StudyStatus::Unknown,
                scope,
                assumptions,
                source_digests: pool.source_digests.clone(),
                sites,
                summary_metrics: vec![
                    ("policy".to_string(), format!("{}, {}", pool.grant_mode.label(), pool.partial_retention.label())),
                    ("status".to_string(), "unknown".to_string()),
                ],
                input: String::new(),
                observations: vec![format!("Soundness blocker: {reason}")],
                alternatives: Vec::new(),
                interactive: Some(interactive),
                coverage: "0 / 15,744 histories evaluated (soundness blocker)".to_string(),
                unknown_reason: Some(reason),
            }
        }
        Ok(proof) => {
            let mut summary_metrics = vec![
                ("histories".to_string(), format_usize(proof.total_histories)),
                ("deadlocks".to_string(), format_usize(proof.deadlock_histories)),
                (
                    "whole_release_deadlocks".to_string(),
                    format!("{} / {}", format_usize(proof.whole_deadlocks), format_usize(proof.whole_total)),
                ),
                (
                    "split_release_deadlocks".to_string(),
                    format!("{} / {}", format_usize(proof.split_deadlocks), format_usize(proof.split_total)),
                ),
                ("grant_mode".to_string(), pool.grant_mode.label().to_string()),
                ("partial_retention".to_string(), pool.partial_retention.label().to_string()),
            ];

            let mut observations = Vec::new();
            let diff_contrast = base_proof.as_ref().map(|bp| {
                let text = format!(
                    "diff contrast vs base: {} / {} -> {} / {} deadlocks (whole {} -> {}, split {} -> {})",
                    format_usize(bp.deadlock_histories),
                    format_usize(bp.total_histories),
                    format_usize(proof.deadlock_histories),
                    format_usize(proof.total_histories),
                    format_usize(bp.whole_deadlocks),
                    format_usize(proof.whole_deadlocks),
                    format_usize(bp.split_deadlocks),
                    format_usize(proof.split_deadlocks),
                );
                summary_metrics.push((
                    "base_deadlocks".to_string(),
                    format!("{} / {}", format_usize(bp.deadlock_histories), format_usize(bp.total_histories)),
                ));
                serde_json::json!({
                    "base_deadlocks": bp.deadlock_histories,
                    "head_deadlocks": proof.deadlock_histories,
                    "base_whole_deadlocks": bp.whole_deadlocks,
                    "head_whole_deadlocks": proof.whole_deadlocks,
                    "base_split_deadlocks": bp.split_deadlocks,
                    "head_split_deadlocks": proof.split_deadlocks,
                    "summary": text,
                })
            });

            if let Some(w) = &proof.shortest_witness {
                let input = w.summary_line();
                let headline = format!(
                    "`{}` fragments permits across waiting partitions ({} / {} histories deadlock: {} / {} whole-release, {} / {} split-release)",
                    pool.pool_name,
                    format_usize(proof.deadlock_histories),
                    format_usize(proof.total_histories),
                    format_usize(proof.whole_deadlocks),
                    format_usize(proof.whole_total),
                    format_usize(proof.split_deadlocks),
                    format_usize(proof.split_total),
                );
                if let Some(dc) = &diff_contrast
                    && let Some(s) = dc["summary"].as_str()
                {
                    observations.push(s.to_string());
                }
                observations.push(format!(
                    "Policy: {}, {}, {}",
                    pool.grant_mode.label(),
                    pool.partial_retention.label(),
                    pool.rotation_mode.label(),
                ));
                observations.push(w.trace.join(" -> "));

                let alternatives = vec![
                    StudyAlternative {
                        id: "current".to_string(),
                        label: format!("Current ({}, {})", pool.grant_mode.label(), pool.partial_retention.label()),
                        summary: format!(
                            "{} / {} release histories deadlock ({} whole, {} split)",
                            format_usize(proof.deadlock_histories),
                            format_usize(proof.total_histories),
                            format_usize(proof.whole_deadlocks),
                            format_usize(proof.split_deadlocks),
                        ),
                        outcome: vec![input.clone()],
                        code: None,
                        highlight: None,
                        breaks: true,
                    },
                    StudyAlternative {
                        id: "bulk-sticky-partial".to_string(),
                        label: "Bulk Math.min(need, pending) grant with sticky partial owner".to_string(),
                        summary: format!(
                            "0 / {} deadlocks (0 whole, 0 split): grant Math.min(waiter.permits, pending), retain an unfinished waiter in a partial slot across split releases, and clear it on completion/cleanup",
                            format_usize(proof.total_histories),
                        ),
                        outcome: vec![format!(
                            "C={}, requests={:?}, releases={:?} -> all waiters complete and restore capacity {}",
                            w.capacity, w.requests, w.releases, w.capacity
                        )],
                        code: None,
                        highlight: None,
                        breaks: false,
                    },
                ];

                let mut interactive = serde_json::json!({
                    "status": "witness",
                    "grant_mode": pool.grant_mode.label(),
                    "partial_retention": pool.partial_retention.label(),
                    "rotation_mode": pool.rotation_mode.label(),
                    "total_histories": proof.total_histories,
                    "deadlock_histories": proof.deadlock_histories,
                    "whole_total": proof.whole_total,
                    "whole_deadlocks": proof.whole_deadlocks,
                    "split_total": proof.split_total,
                    "split_deadlocks": proof.split_deadlocks,
                    "witness": {
                        "capacity": w.capacity,
                        "requests": w.requests,
                        "releases": w.releases,
                        "residual": w.residual,
                        "trace": w.trace,
                    },
                });
                if let Some(dc) = diff_contrast {
                    interactive["diff_contrast"] = dc;
                }

                StudyCase {
                    study: "semaphore".to_string(),
                    id,
                    title: format!("{} ({})", pool.pool_name, pool.path),
                    headline,
                    status: StudyStatus::Witness,
                    scope,
                    assumptions,
                    source_digests: pool.source_digests.clone(),
                    sites,
                    summary_metrics,
                    input,
                    observations,
                    alternatives,
                    interactive: Some(interactive),
                    coverage: format!(
                        "{} / {} histories deadlock ({} / {} whole-release, {} / {} split-release)",
                        format_usize(proof.deadlock_histories),
                        format_usize(proof.total_histories),
                        format_usize(proof.whole_deadlocks),
                        format_usize(proof.whole_total),
                        format_usize(proof.split_deadlocks),
                        format_usize(proof.split_total),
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
                    "Policy: {}, {}, {} — permit conservation and full capacity restoration hold across all {} histories",
                    pool.grant_mode.label(),
                    pool.partial_retention.label(),
                    pool.rotation_mode.label(),
                    format_usize(proof.total_histories),
                ));

                let mut interactive = serde_json::json!({
                    "status": "exhaustive_within_scope",
                    "grant_mode": pool.grant_mode.label(),
                    "partial_retention": pool.partial_retention.label(),
                    "rotation_mode": pool.rotation_mode.label(),
                    "total_histories": proof.total_histories,
                    "deadlock_histories": 0usize,
                    "whole_total": proof.whole_total,
                    "whole_deadlocks": 0usize,
                    "split_total": proof.split_total,
                    "split_deadlocks": 0usize,
                });
                if let Some(dc) = diff_contrast {
                    interactive["diff_contrast"] = dc;
                }

                StudyCase {
                    study: "semaphore".to_string(),
                    id,
                    title: format!("{} ({})", pool.pool_name, pool.path),
                    headline: format!(
                        "`{}` is deadlock-free across all {} release histories (0 / {} whole-release, 0 / {} split-release)",
                        pool.pool_name,
                        format_usize(proof.total_histories),
                        format_usize(proof.whole_total),
                        format_usize(proof.split_total),
                    ),
                    status: StudyStatus::ExhaustiveWithinScope,
                    scope,
                    assumptions,
                    source_digests: pool.source_digests.clone(),
                    sites,
                    summary_metrics,
                    input: String::new(),
                    observations,
                    alternatives: Vec::new(),
                    interactive: Some(interactive),
                    coverage: format!(
                        "0 / {} histories deadlock (0 / {} whole-release, 0 / {} split-release)",
                        format_usize(proof.total_histories),
                        format_usize(proof.whole_total),
                        format_usize(proof.split_total),
                    ),
                    unknown_reason: None,
                }
            }
        }
    }
}

/// Runs the bounded permit-fragmentation deadlock prover over `program` (with optional `before`
/// program for `--diff` comparison).
pub fn run(program: &Program, before: Option<&Program>) -> Vec<StudyCase> {
    let head_ir = extract(program);
    let mut cache = ProofCache::new();
    let base_map: BTreeMap<(String, String), SemaphorePoolIr> =
        before.map(extract).map(|ir| ir.into_iter().map(|p| ((p.path.clone(), p.pool_name.clone()), p)).collect()).unwrap_or_default();

    let mut id_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut cases = Vec::new();
    for pool in head_ir.iter() {
        let base_id = format!("semaphore:{}:{}", pool.path, pool.pool_name);
        let count = id_counts.entry(base_id.clone()).or_insert(0);
        *count += 1;
        let id = if *count == 1 {
            base_id
        } else {
            let line = pool.sites.first().map_or(1, |s| s.line);
            format!("{base_id}:L{line}")
        };
        let base_pool = base_map.get(&(pool.path.clone(), pool.pool_name.clone()));
        cases.push(build_case(&mut cache, pool, base_pool, id));
    }
    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_counts_match_effect_parent_fix_and_discarded_partial_owner() {
        // 1. Effect parent: unit-by-unit rotation with no sticky partial owner.
        let parent = prove_policy(GrantMode::UnitByUnit, PartialRetention::Discarded, RotationMode::RoundRobin).unwrap();
        assert_eq!(parent.total_histories, 15_744);
        assert_eq!(parent.whole_total, 1_274);
        assert_eq!(parent.split_total, 14_470);
        assert_eq!(parent.deadlock_histories, 10_824);
        assert_eq!(parent.whole_deadlocks, 863);
        assert_eq!(parent.split_deadlocks, 9_961);
        let pw = parent.shortest_witness.as_ref().unwrap();
        assert_eq!(pw.capacity, 2);
        assert_eq!(pw.requests, vec![2, 2]);
        assert_eq!(pw.releases, vec![2]);
        assert_eq!(pw.residual, vec![1, 1]);

        // 2. Effect fix: bulk Math.min(need, pending) + sticky partial owner across split releases.
        let fixed = prove_policy(GrantMode::BulkMin, PartialRetention::Sticky, RotationMode::RoundRobin).unwrap();
        assert_eq!(fixed.total_histories, 15_744);
        assert_eq!(fixed.whole_total, 1_274);
        assert_eq!(fixed.split_total, 14_470);
        assert_eq!(fixed.deadlock_histories, 0);
        assert_eq!(fixed.whole_deadlocks, 0);
        assert_eq!(fixed.split_deadlocks, 0);
        assert!(fixed.shortest_witness.is_none());

        // 3. Partial-fix mutation: bulk Math.min but discards partial owner between split releases.
        let partial_fix = prove_policy(GrantMode::BulkMin, PartialRetention::Discarded, RotationMode::RoundRobin).unwrap();
        assert_eq!(partial_fix.total_histories, 15_744);
        assert_eq!(partial_fix.whole_total, 1_274);
        assert_eq!(partial_fix.split_total, 14_470);
        assert_eq!(partial_fix.deadlock_histories, 8_788);
        assert_eq!(partial_fix.whole_deadlocks, 0);
        assert_eq!(partial_fix.split_deadlocks, 8_788);
        let fw = partial_fix.shortest_witness.as_ref().unwrap();
        assert_eq!(fw.capacity, 2);
        assert_eq!(fw.requests, vec![2, 2]);
        assert_eq!(fw.releases, vec![1, 1]);
        assert_eq!(fw.residual, vec![1, 1]);

        // 4. FIFO head without rotation: deadlock-free even under unit-by-unit grants.
        let fifo = prove_policy(GrantMode::UnitByUnit, PartialRetention::Sticky, RotationMode::FifoHead).unwrap();
        assert_eq!(fifo.deadlock_histories, 0);
    }
}
