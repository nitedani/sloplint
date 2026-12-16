//! Lease renewal and expiry schedules over linked transport, timer and clock operations.

use super::order_flow::{self, Action, Call, Kind, Trace};
use crate::flow::observe::ResolvedTarget;
use crate::model::{BinOp, Const, FileId, FunctionId, Op, Program};
use crate::study::clocks::{
    LeaseCycleSpec, MAX_DBM_PATHS, RaceVerdict, closed_form_completion_ms, solve_lease_cycle_interval, solve_lease_cycle_point,
};
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum DurationValue {
    Known(u64),
    Symbolic(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum RenewerTopology {
    PostReplyTimeout,
    AsyncSleepLoop,
    FixedInterval,
    FixedIntervalGuarded,
}

impl RenewerTopology {
    pub fn is_blocking_reply_wait(self) -> bool {
        matches!(self, Self::PostReplyTimeout | Self::AsyncSleepLoop | Self::FixedIntervalGuarded)
    }

    pub fn label(self) -> &'static str {
        match self {
            Self::PostReplyTimeout => "post-reply setTimeout chain",
            Self::AsyncSleepLoop => "async await/sleep loop",
            Self::FixedInterval => "non-blocking setInterval",
            Self::FixedIntervalGuarded => "in-flight-guarded setInterval",
        }
    }
}

struct LeaseHolderIr {
    key: String,
    path: String,
    source_digest: String,
    owner_name: String,
    expire_ms: DurationValue,
    cancels_on_refresh: bool,
    guarded_state: String,
    release_action: String,
    timer_site: StudySite,
    refresh_site: Option<StudySite>,
    protocol_tokens: BTreeSet<String>,
    imported_const_modules: BTreeSet<String>,
}

struct LeaseRenewerIr {
    key: String,
    path: String,
    source_digest: String,
    owner_name: String,
    topology: RenewerTopology,
    renew_ms: DurationValue,
    unbounded_reply_wait: bool,
    reply_timeout_ms: Option<u64>,
    retries_on_failure: bool,
    stops_on_terminal_status: bool,
    unchanged_state_guard: Option<String>,
    timer_site: StudySite,
    send_site: StudySite,
    protocol_tokens: BTreeSet<String>,
    imported_const_modules: BTreeSet<String>,
}

struct RouteLinkIr {
    path: String,
    tokens: BTreeSet<String>,
    target_paths: Vec<String>,
}

#[derive(Default)]
struct LeaseProgramIr {
    holders: Vec<LeaseHolderIr>,
    renewers: Vec<LeaseRenewerIr>,
    route_links: Vec<RouteLinkIr>,
}

fn platform(t: &Trace, c: &Call, key: &str) -> bool {
    matches!(c.binding, ResolvedTarget::Global { name, constructor: false } if name == key)
        || (c.name == key && c.receiver.is_some_and(|v| matches!(t.values[v], Kind::Global("globalThis" | "window"))))
}

fn duration(t: &Trace, v: usize) -> DurationValue {
    let n = t.number(v).or_else(|| t.constant(v).map(|(n, _)| n));
    if let Some(n) = n
        && n.is_finite()
        && n >= 0.
        && n <= i32::MAX as f64
    {
        return DurationValue::Known(n as u64);
    }
    let label = t.module_binding(t.cell(v)).map_or_else(|| t.label(v), |(_, name)| name);
    DurationValue::Symbolic(label.into())
}

fn timeout(t: &Trace, send: &Call) -> Option<u64> {
    let opts = *send.args.get(1)?;
    let signal = t.property(opts, "signal")?;
    let Kind::Call(i) = t.values[t.resolve(signal)] else { return None };
    let call = t.events[i].call()?;
    if call.name != "timeout" || !matches!(t.values[call.receiver?], Kind::Global("AbortSignal")) {
        return None;
    }
    let DurationValue::Known(ms) = duration(t, *call.args.first()?) else { return None };
    Some(ms)
}

fn tokens(t: &Trace) -> BTreeSet<String> {
    t.values
        .iter()
        .filter_map(|v| match v {
            Kind::Text(s) if s.starts_with('/') || s.starts_with("x-") => Some(s.to_string()),
            Kind::Field(_, k) if !matches!(*k, "size" | "length" | "status" | "body" | "headers" | "signal" | "method") => {
                Some(k.to_string())
            }
            _ => None,
        })
        .collect()
}

fn imports(p: &Program, file: FileId) -> BTreeSet<String> {
    p.imports.of(file).map(|(_, target, _)| p.files[target].path.to_string()).collect()
}

fn owner(p: &Program, id: FunctionId) -> String {
    p.function(id).class.as_deref().unwrap_or_else(|| order_flow::name(p, id)).into()
}

fn release(t: &Trace, events: Range<usize>) -> Option<(String, String)> {
    let mutation = t.calls(events.clone()).find_map(|(_, c)| {
        if !matches!(c.name, "clear" | "delete" | "splice" | "pop" | "shift") {
            return None;
        }
        let base = c.receiver?;
        let key = t.module_binding(base).map_or_else(|| t.label(base), |(_, name)| name);
        Some((key.into(), format!("{key}.{}()", c.name)))
    });
    mutation.or_else(|| {
        t.writes(events).find_map(|(_, cell, v)| {
            if !(t.nullish(v) || t.bool_value(v) == Some(false) || t.number(v) == Some(0.)) {
                return None;
            }
            let key = t.module_binding(cell).map_or_else(|| t.label(cell), |(_, name)| name);
            Some((key.into(), format!("reset {key}")))
        })
    })
}

fn holder(t: &Trace, id: FunctionId, i: usize, delay: usize, refresh: Option<usize>, state: (String, String)) -> LeaseHolderIr {
    let timer_site = t.events[i].root_site(t.p, "server expiry");
    let file = t.p.calls.functions[id].0;
    LeaseHolderIr {
        key: format!("holder:{}:{}:{}", timer_site.path, timer_site.line, timer_site.column),
        path: timer_site.path.clone(),
        source_digest: order_flow::digest(t.p, t.p.function_path(id)),
        owner_name: owner(t.p, id),
        expire_ms: duration(t, delay),
        cancels_on_refresh: refresh.is_some(),
        guarded_state: state.0,
        release_action: state.1,
        timer_site,
        refresh_site: refresh.map(|j| t.events[j].root_site(t.p, "server refresh cancellation")),
        protocol_tokens: tokens(t),
        imported_const_modules: imports(t.p, file),
    }
}

fn renewer(t: &Trace, id: FunctionId, timer: usize, events: Range<usize>, topology: RenewerTopology) -> Option<LeaseRenewerIr> {
    let arm = t.events[timer].call()?;
    let (i, send) = t.calls(events.clone()).find(|(_, c)| platform(t, c, "fetch"))?;
    let awaited = t.awaits(events.clone()).any(|(_, v)| t.same(t.fulfilled(v), send.result));
    let rearm = t.calls(i + 1..events.end).find(|(_, c)| {
        platform(t, c, "setTimeout") && c.args.first().and_then(|v| t.closure(*v)) == arm.args.first().and_then(|v| t.closure(*v))
    });
    if topology == RenewerTopology::PostReplyTimeout && rearm.is_none() {
        return None;
    }
    let guarded = t.writes(events.start..i).any(|(_, cell, v)| {
        t.bool_value(v) == Some(true)
            && t.writes(i + 1..events.end).any(|(_, other, v)| other == cell && t.bool_value(v) == Some(false))
            && t.events[i].guards.iter().any(|&(v, _)| t.depends_on(v, cell, i))
    });
    let topology = if guarded && topology == RenewerTopology::FixedInterval { RenewerTopology::FixedIntervalGuarded } else { topology };
    let reply_timeout_ms = timeout(t, send);
    let timer_site = t.events[timer].root_site(t.p, "client renewal");
    let retries_on_failure = matches!(topology, RenewerTopology::FixedInterval | RenewerTopology::FixedIntervalGuarded)
        || t.events[i].flow(t.p).blocks[t.events[i].block() as usize].unwind.is_some()
        || rearm.is_some_and(|(j, _)| t.events[i].unwinds_through(t.p, &t.events[j]));
    let stops_on_terminal_status = t.events[events].iter().any(|e| {
        let Action::Branch { value, .. } = e.action else { return false };
        let Kind::Binary(BinOp::Eq | BinOp::StrictEq, a, b) = t.values[value] else { return false };
        matches!(t.values[t.cell(a)],Kind::Field(base,"status") if base == send.result) && matches!(t.number(b), Some(404. | 410.))
    });
    Some(LeaseRenewerIr {
        key: format!("renewer:{}:{}:{}", timer_site.path, timer_site.line, timer_site.column),
        path: timer_site.path.clone(),
        source_digest: order_flow::digest(t.p, t.p.function_path(id)),
        owner_name: owner(t.p, id),
        topology,
        renew_ms: duration(t, *arm.args.get(1)?),
        unbounded_reply_wait: topology.is_blocking_reply_wait() && awaited && reply_timeout_ms.is_none(),
        reply_timeout_ms,
        retries_on_failure,
        stops_on_terminal_status,
        unchanged_state_guard: t.events[timer].guards.last().map(|&(v, _)| t.label(v).into()),
        timer_site,
        send_site: t.events[i].site(t.p, "renewal transport"),
        protocol_tokens: tokens(t),
        imported_const_modules: imports(t.p, t.p.calls.functions[id].0),
    })
}

fn inspect_timer(t: &Trace, id: FunctionId, i: usize, c: &Call, ir: &mut LeaseProgramIr) {
    let Some(&delay) = c.args.get(1) else { return };
    let interval = platform(t, c, "setInterval");
    if !interval && !platform(t, c, "setTimeout") {
        return;
    }
    let Some(callback) = t.closure(c.args[0]) else {
        if t.events[i].in_loop(t.p)
            && t.calls(0..i).any(|(j, send)| platform(t, send, "fetch") && t.events[j].repeats_with(t.p, &t.events[i]))
            && t.awaits(i + 1..t.events.len())
                .any(|(_, v)| matches!(t.values[t.resolve(v)],Kind::Call(k) if k<i && t.events[k].call().is_some_and(|p| p.end>i)))
            && let Some(r) = renewer(t, id, i, 0..t.events.len(), RenewerTopology::AsyncSleepLoop)
        {
            ir.renewers.push(r);
        }
        return;
    };
    let mut tick = t.clone();
    let run = tick.run(callback, None, &[]);
    let topology = if interval { RenewerTopology::FixedInterval } else { RenewerTopology::PostReplyTimeout };
    if let Some(r) = renewer(&tick, id, i, run.events.clone(), topology) {
        ir.renewers.push(r);
        return;
    }
    if interval || tick.calls(run.events.clone()).any(|(_, c)| platform(&tick, c, "fetch")) {
        return;
    }
    let handle = t.writes(i + 1..t.events.len()).find_map(|(_, cell, v)| t.same(v, c.result).then_some(cell));
    let refresh = t.calls(0..i).find_map(|(j, clear)| {
        (platform(t, clear, "clearTimeout") && clear.args.first().is_some_and(|v| Some(t.cell(*v)) == handle)).then_some(j)
    });
    if handle.is_some()
        && let Some(state) = release(&tick, run.events)
    {
        ir.holders.push(holder(&tick, id, i, delay, refresh, state));
    }
}

fn clock(t: &Trace, v: usize) -> bool {
    let Kind::Call(i) = t.values[t.resolve(v)] else { return false };
    t.events[i]
        .call()
        .is_some_and(|c| c.name == "now" && c.receiver.is_some_and(|v| matches!(t.values[v], Kind::Global("Date" | "performance"))))
}

fn extract(p: &Program) -> LeaseProgramIr {
    let mut ir = LeaseProgramIr::default();
    let timers = order_flow::global_users(p, "setTimeout")
        .chain(order_flow::global_users(p, "setInterval"))
        .chain(order_flow::method_users(p, &["setTimeout", "setInterval"]))
        .collect::<Vec<_>>();
    if timers.is_empty() {
        return ir;
    }
    let mut pending = timers;
    // A promise executor schedules its resolver inside the sleep helper.
    pending.extend(pending.iter().filter_map(|&id| order_flow::parent(p, id)).collect::<Vec<_>>());
    pending.extend(order_flow::method_users(p, &["now"]));
    let callers = order_flow::callers_of(p, pending.clone());
    use rayon::prelude::*;
    let mut seen = BTreeSet::new();
    while !pending.is_empty() {
        let mut wave = Vec::new();
        for id in std::mem::take(&mut pending) {
            if seen.insert(id) {
                wave.push(id);
            }
        }
        if wave.is_empty() {
            break;
        }
        let traced: Vec<_> = wave
            .into_par_iter()
            .map(|id| {
                let mut local = LeaseProgramIr::default();
                let mut t = Trace::lifecycle(p);
                let run = t.run(id, None, &[]);
                for (i, c) in t.calls(run.events.clone()) {
                    inspect_timer(&t, id, i, c, &mut local);
                }
                for i in run.events.clone() {
                    match t.events[i].action {
                        Action::Write { cell, value } if t.shared(id, cell) => {
                            let Kind::Binary(BinOp::Add, a, b) = t.values[t.resolve(value)] else { continue };
                            let delay = if clock(&t, a) {
                                b
                            } else if clock(&t, b) {
                                a
                            } else {
                                continue;
                            };
                            local.holders.push(holder(&t, id, i, delay, Some(i), (t.label(cell).into(), "expires deadline".into())));
                        }
                        Action::Branch { value, .. } => {
                            let Kind::Binary(BinOp::Gt | BinOp::Ge | BinOp::Lt | BinOp::Le, a, b) = t.values[value] else { continue };
                            for (elapsed, delay) in [(a, b), (b, a)] {
                                if let Kind::Binary(BinOp::Sub, now, start) = t.values[t.resolve(elapsed)]
                                    && clock(&t, now)
                                    && t.shared(id, t.cell(start))
                                    && let Some(state) = release(&t, i + 1..run.events.end)
                                {
                                    local.holders.push(holder(&t, id, i, delay, None, state));
                                }
                            }
                        }
                        _ => {}
                    }
                }
                (id, local)
            })
            .collect();
        for (id, local) in traced {
            let empty = local.renewers.is_empty() && local.holders.is_empty();
            ir.renewers.extend(local.renewers);
            ir.holders.extend(local.holders);
            if empty {
                pending.extend(&callers[&id]);
            }
        }
    }
    if ir.holders.is_empty() || ir.renewers.is_empty() {
        return ir;
    }
    let holder_paths: BTreeSet<_> = ir.holders.iter().map(|h| &h.path).collect();
    for (file, facts) in p.files.iter().enumerate() {
        let target_paths: Vec<_> = imports(p, file).into_iter().filter(|path| holder_paths.contains(path)).collect();
        if target_paths.is_empty() {
            continue;
        }
        let tokens = facts
            .flows
            .iter()
            .flatten()
            .flat_map(|b| &b.ops)
            .filter_map(|op| match op {
                Op::Const { value: Const::String(a), .. } if facts.atoms[*a as usize].starts_with('/') => {
                    Some(facts.atoms[*a as usize].clone())
                }
                _ => None,
            })
            .collect::<BTreeSet<_>>();
        if !tokens.is_empty() {
            ir.route_links.push(RouteLinkIr { path: facts.path.to_string(), tokens, target_paths });
        }
    }
    ir.renewers.sort_by(|a, b| a.key.cmp(&b.key));
    ir.renewers.dedup_by(|a, b| a.key == b.key);
    ir.holders.sort_by(|a, b| a.key.cmp(&b.key));
    ir.holders.dedup_by(|a, b| a.key == b.key);
    ir
}

const DEFAULT_REPLY_MS: u64 = 5_000;
const DEFAULT_JITTER_MS: u64 = 2_000;
const DEFAULT_FAILED_MS: u64 = 6_000;
const DEFAULT_OUTBOUND_MS: u64 = 6_000;
const GRID_K_MAX: usize = 2;

#[derive(Debug, Clone, PartialEq, Eq)]
enum PairingBasis {
    VerifiedRoute { via_path: String, tokens: Vec<String> },
    ProtocolTokens { tokens: Vec<String>, shared_modules: Vec<String> },
    SameLiveOwnerAssumption,
}

impl PairingBasis {
    fn label(&self) -> &'static str {
        match self {
            Self::VerifiedRoute { .. } => "verified route",
            Self::ProtocolTokens { .. } => "paired by protocol tokens",
            Self::SameLiveOwnerAssumption => "same live owner (assumed)",
        }
    }

    fn assumption_line(&self) -> String {
        match self {
            Self::VerifiedRoute { via_path, tokens } => {
                format!(
                    "Endpoint pairing verified via {via_path} (tokens: {}); assumes subsequent renewals hit the same live owner.",
                    tokens.join(", ")
                )
            }
            Self::ProtocolTokens { tokens, shared_modules } => {
                let mut parts = Vec::new();
                if !tokens.is_empty() {
                    parts.push(format!("shared protocol tokens [{}]", tokens.join(", ")));
                }
                if !shared_modules.is_empty() {
                    parts.push(format!("shared modules [{}]", shared_modules.join(", ")));
                }
                format!("Paired by {}; assumes renewal requests reach the same live owner.", parts.join(" and "))
            }
            Self::SameLiveOwnerAssumption => {
                "Endpoint pairing is an explicit assumption (same live owner); no shared route literal was extracted.".to_string()
            }
        }
    }
}

struct LeasePair<'a> {
    renewer: &'a LeaseRenewerIr,
    holder: &'a LeaseHolderIr,
    basis: PairingBasis,
}

#[derive(Debug, Clone)]
struct TimelineEntry {
    time_ms: Option<u64>,
    label: String,
    role: &'static str,
}

#[derive(Debug, Clone)]
struct LeaseScenario {
    id: &'static str,
    label: String,
    verdict: &'static str,
    breaks: bool,
    stall: bool,
    reply_ms: Option<u64>,
    jitter_ms: u64,
    failed_attempts: usize,
    failed_ms: u64,
    outbound_ms: u64,
    apply_ms: Option<u64>,
    expire_ms: u64,
    gap_ms: u64,
    margin_ms: u64,
    summary: String,
    apply_wins_outcome: String,
    expire_wins_outcome: String,
    timeline: Vec<TimelineEntry>,
}

#[derive(Debug, Clone)]
struct KnownLeaseProof {
    renew_ms: u64,
    expire_ms: u64,
    blocking_reply_wait: bool,
    unbounded_reply_wait: bool,
    reply_timeout_ms: Option<u64>,
    formula: String,
    max_safe_failure_ms: Option<u64>,
    tie_failure_ms: Option<u64>,
    worst_gap_ms: u64,
    min_margin_ms: i64,
    grid_checked: usize,
    grid_early: usize,
    grid_tie: usize,
    grid_late: usize,
    status: StudyStatus,
}

#[derive(Debug, Clone)]
enum LeaseProof {
    Known(KnownLeaseProof),
    Unknown { reason: String },
}

/// Runs the `--study leases` prover against `head` (and optional `base` for `--diff`).
pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let mut cache = ProofCache::new();
    let head_ir = extract(head);
    let head_pairs = pair_automata(&head_ir);
    if head_pairs.is_empty() {
        return Vec::new();
    }

    let base_ir = base.map(extract);
    let mut base_by_pair: BTreeMap<(String, String), (LeaseProof, String, String)> = BTreeMap::new();
    if let Some(bir) = &base_ir {
        for bp in pair_automata(bir) {
            let proof = cached(&mut cache, &bp);
            base_by_pair.insert(
                (bp.renewer.path.clone(), bp.holder.path.clone()),
                (proof, bp.renewer.source_digest.clone(), bp.holder.source_digest.clone()),
            );
        }
    }

    let mut used_ids = BTreeSet::new();
    let mut cases = Vec::new();
    for pair in head_pairs {
        let proof = cached(&mut cache, &pair);
        let base_match = base_by_pair.get(&(pair.renewer.path.clone(), pair.holder.path.clone()));
        cases.push(build_case(&pair, &proof, base.is_some(), base_match, &mut used_ids));
    }
    cases
}

// ---------------------------------------------------------------------------
// Deterministic renewer <-> holder pairing
// ---------------------------------------------------------------------------

fn pair_automata(ir: &LeaseProgramIr) -> Vec<LeasePair<'_>> {
    if ir.renewers.is_empty() || ir.holders.is_empty() {
        return Vec::new();
    }
    let sole_pair = ir.renewers.len() == 1 && ir.holders.len() == 1;
    let mut pairs = Vec::new();
    let mut seen = BTreeSet::new();

    for renewer in &ir.renewers {
        let mut best: Option<(usize, &LeaseHolderIr, PairingBasis)> = None;
        for holder in &ir.holders {
            if renewer.key == holder.key {
                continue;
            }
            let (score, basis) = score_pair(renewer, holder, &ir.route_links, sole_pair);
            if score == 0 {
                continue;
            }
            let better = match &best {
                None => true,
                Some((best_score, best_h, _)) => {
                    score > *best_score
                        || (score == *best_score
                            && (&holder.path, holder.timer_site.line, &holder.key) < (&best_h.path, best_h.timer_site.line, &best_h.key))
                }
            };
            if better {
                best = Some((score, holder, basis));
            }
        }
        if let Some((_, holder, basis)) = best
            && seen.insert((renewer.key.clone(), holder.key.clone()))
        {
            pairs.push(LeasePair { renewer, holder, basis });
        }
    }

    pairs.sort_by(|a, b| {
        a.renewer
            .path
            .cmp(&b.renewer.path)
            .then_with(|| a.renewer.timer_site.line.cmp(&b.renewer.timer_site.line))
            .then_with(|| a.holder.path.cmp(&b.holder.path))
            .then_with(|| a.holder.timer_site.line.cmp(&b.holder.timer_site.line))
    });
    pairs
}

fn score_pair(renewer: &LeaseRenewerIr, holder: &LeaseHolderIr, route_links: &[RouteLinkIr], sole_pair: bool) -> (usize, PairingBasis) {
    // A renewer with a known interval strictly longer than the holder's known expiry cannot be
    // renewing that lease (e.g. a 20s renewer vs an unrelated 2s handshake timeout in the same repo).
    if !sole_pair
        && let (DurationValue::Known(r_ms), DurationValue::Known(h_ms)) = (&renewer.renew_ms, &holder.expire_ms)
        && *h_ms < *r_ms
    {
        return (0, PairingBasis::SameLiveOwnerAssumption);
    }

    let r_tokens = &renewer.protocol_tokens;
    let h_tokens = &holder.protocol_tokens;

    // Direct shared protocol tokens & shared imported constants modules.
    let shared_tokens: Vec<String> = r_tokens.intersection(h_tokens).cloned().collect();
    let shared_modules: Vec<_> = renewer.imported_const_modules.intersection(&holder.imported_const_modules).cloned().collect();

    let mut base_score = usize::from(renewer.path == holder.path) * 50;
    for tok in &shared_tokens {
        base_score += if tok.starts_with('/') || tok.starts_with("x-") { 35 } else { 12 };
    }
    base_score += shared_modules.len() * 25;
    let common_prefix = common_dir_depth(&renewer.path, &holder.path);
    base_score += common_prefix * 3;

    // 1. Check verified route/dispatcher files linking renewer tokens -> holder path (pick highest-scoring link).
    let mut best_route: Option<(usize, PairingBasis)> = None;
    for link in route_links {
        if !link.target_paths.iter().any(|p| p == &holder.path) {
            continue;
        }
        let shared: Vec<String> = link.tokens.iter().filter(|t| r_tokens.contains(t.as_str())).cloned().collect();
        if !shared.is_empty() {
            let bonus = shared.iter().map(|t| if t.starts_with('/') || t.starts_with("x-") { 40 } else { 15 }).sum::<usize>();
            let total = 100 + bonus + base_score;
            if best_route.as_ref().is_none_or(|(best, _)| total > *best) {
                best_route = Some((total, PairingBasis::VerifiedRoute { via_path: link.path.clone(), tokens: shared }));
            }
        }
    }
    if let Some(found) = best_route {
        return found;
    }

    if !shared_tokens.is_empty() || !shared_modules.is_empty() {
        return (base_score, PairingBasis::ProtocolTokens { tokens: shared_tokens, shared_modules });
    }

    if sole_pair || renewer.path == holder.path {
        return (base_score.max(1), PairingBasis::SameLiveOwnerAssumption);
    }

    (0, PairingBasis::SameLiveOwnerAssumption)
}

fn common_dir_depth(a: &str, b: &str) -> usize {
    let da: Vec<&str> = a.rsplit_once('/').map_or(Vec::new(), |(dir, _)| dir.split('/').collect());
    let db: Vec<&str> = b.rsplit_once('/').map_or(Vec::new(), |(dir, _)| dir.split('/').collect());
    da.iter().zip(db.iter()).take_while(|(x, y)| x == y).count()
}

// ---------------------------------------------------------------------------
// Closed-form + DBM Prover
// ---------------------------------------------------------------------------

type ProofCache = BTreeMap<(DurationValue, DurationValue, bool, bool, bool, Option<u64>), LeaseProof>;

fn cached(cache: &mut ProofCache, pair: &LeasePair) -> LeaseProof {
    let r = pair.renewer;
    let key = (
        r.renew_ms.clone(),
        pair.holder.expire_ms.clone(),
        r.topology.is_blocking_reply_wait(),
        r.unbounded_reply_wait,
        r.retries_on_failure,
        r.reply_timeout_ms,
    );
    cache.entry(key).or_insert_with(|| prove_pair(r, pair.holder)).clone()
}

fn prove_pair(renewer: &LeaseRenewerIr, holder: &LeaseHolderIr) -> LeaseProof {
    let renew_ms = match &renewer.renew_ms {
        DurationValue::Known(ms) if *ms > 0 => *ms,
        DurationValue::Known(_) => return LeaseProof::Unknown { reason: "renewal interval resolved to 0 ms".to_string() },
        DurationValue::Symbolic(expr) => {
            return LeaseProof::Unknown { reason: format!("renewal interval `{expr}` is symbolic/non-constant") };
        }
    };
    let expire_ms = match &holder.expire_ms {
        DurationValue::Known(ms) if *ms > 0 => *ms,
        DurationValue::Known(_) => return LeaseProof::Unknown { reason: "server expiry timeout resolved to 0 ms".to_string() },
        DurationValue::Symbolic(expr) => {
            return LeaseProof::Unknown { reason: format!("server expiry timeout `{expr}` is symbolic/non-constant") };
        }
    };

    let blocking = renewer.topology.is_blocking_reply_wait();
    let (reply_bound, fail_bound, outbound_bound) = match renewer.reply_timeout_ms {
        Some(t) => (t, t, t),
        None => (DEFAULT_REPLY_MS, DEFAULT_FAILED_MS, DEFAULT_OUTBOUND_MS),
    };
    let jitter_bound = DEFAULT_JITTER_MS;

    let formula = if blocking {
        format!("G = R + (k + 1) * {renew_ms} + sum(J_i) + sum(F_i) + U < {expire_ms}")
    } else {
        format!("G = (k + 1) * {renew_ms} + J + U < {expire_ms}")
    };

    // Evaluate deterministic scenario grid across k in 0..=GRID_K_MAX and representative delay scales.
    let mut grid_checked = 0usize;
    let mut grid_early = 0usize;
    let mut grid_tie = 0usize;
    let mut grid_late = 0usize;
    let mut worst_gap_ms = 0u64;
    let mut min_margin_ms = i64::MAX;

    let reply_samples = if blocking { vec![0u64, reply_bound] } else { vec![0u64] };
    let jitter_samples = vec![0u64, jitter_bound / 2, jitter_bound];
    let fail_samples = if blocking { vec![0u64, fail_bound] } else { vec![0u64] };
    let outbound_samples = vec![0u64, outbound_bound];
    let k_max = if renewer.retries_on_failure { GRID_K_MAX } else { 0 };

    for k in 0..=k_max {
        for &r in &reply_samples {
            for &j in &jitter_samples {
                for &f in &fail_samples {
                    for &u in &outbound_samples {
                        if grid_checked >= MAX_DBM_PATHS {
                            return LeaseProof::Unknown { reason: format!("DBM path budget exceeded ({MAX_DBM_PATHS} paths)") };
                        }
                        let spec = LeaseCycleSpec {
                            expire_ms,
                            renew_ms,
                            failed_attempts: k,
                            reply_ms: r,
                            wake_jitter_ms: j,
                            failed_attempt_ms: f,
                            outbound_ms: u,
                            blocking_reply_wait: blocking,
                        };
                        let closed = closed_form_completion_ms(&spec);
                        let point = match solve_lease_cycle_point(&spec) {
                            Ok(res) => res,
                            Err(e) => return LeaseProof::Unknown { reason: format!("DBM event bound exceeded: {e:?}") },
                        };
                        debug_assert_eq!(point.max_apply_ms, Some(closed as i64));

                        // Also cross-check the full interval hyper-rectangle at the upper-bound corner.
                        if r == reply_bound
                            && j == jitter_bound
                            && f == fail_bound
                            && u == outbound_bound
                            && let Err(e) = solve_lease_cycle_interval(&spec)
                        {
                            return LeaseProof::Unknown { reason: format!("DBM interval bound exceeded: {e:?}") };
                        }

                        grid_checked += 1;
                        match point.verdict {
                            RaceVerdict::StrictlySafe => grid_early += 1,
                            RaceVerdict::TieAmbiguous => grid_tie += 1,
                            RaceVerdict::EarlyExpiryGap => grid_late += 1,
                        }
                        let margin = (expire_ms as i64).saturating_sub(closed as i64);
                        if margin < min_margin_ms {
                            min_margin_ms = margin;
                        }
                        let gap = closed.saturating_sub(expire_ms);
                        if gap > worst_gap_ms {
                            worst_gap_ms = gap;
                        }
                    }
                }
            }
        }
    }

    // Exact 1-failure critical threshold for F (holding R, J, U at modeled bounds).
    let base_k1_without_f = if blocking {
        reply_bound
            .saturating_add(2u64.saturating_mul(renew_ms))
            .saturating_add(2u64.saturating_mul(jitter_bound))
            .saturating_add(outbound_bound)
    } else {
        2u64.saturating_mul(renew_ms).saturating_add(jitter_bound).saturating_add(outbound_bound)
    };

    let (tie_failure_ms, max_safe_failure_ms) = if blocking && renewer.retries_on_failure {
        if expire_ms > base_k1_without_f {
            let tie = expire_ms - base_k1_without_f;
            (Some(tie), Some(tie.saturating_sub(1)))
        } else if expire_ms == base_k1_without_f {
            (Some(0), None)
        } else {
            (None, None)
        }
    } else {
        (None, None)
    };

    let has_finite_violation = grid_late > 0 || grid_tie > 0;
    let status =
        if renewer.unbounded_reply_wait || has_finite_violation { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };

    LeaseProof::Known(KnownLeaseProof {
        renew_ms,
        expire_ms,
        blocking_reply_wait: blocking,
        unbounded_reply_wait: renewer.unbounded_reply_wait,
        reply_timeout_ms: renewer.reply_timeout_ms,
        formula,
        max_safe_failure_ms,
        tie_failure_ms,
        worst_gap_ms,
        min_margin_ms: if min_margin_ms == i64::MAX { 0 } else { min_margin_ms },
        grid_checked,
        grid_early,
        grid_tie,
        grid_late,
        status,
    })
}

#[allow(clippy::too_many_arguments)]
fn build_scenarios(
    renewer: &LeaseRenewerIr,
    holder: &LeaseHolderIr,
    renew_ms: u64,
    expire_ms: u64,
    blocking: bool,
    reply_ms: u64,
    jitter_ms: u64,
    fail_ms: u64,
    outbound_ms: u64,
    tie_failure_ms: Option<u64>,
    max_safe_failure_ms: Option<u64>,
    state_label: &str,
) -> Vec<LeaseScenario> {
    let mut out = Vec::new();
    let cancels = holder.cancels_on_refresh;

    if blocking
        && renewer.retries_on_failure
        && let (Some(safe_f), Some(tie_f)) = (max_safe_failure_ms, tie_failure_ms)
    {
        // 1. Safe margin right below threshold (e.g. F = 4,999ms -> 59,999ms).
        out.push(eval_concrete_scenario(
            "safe",
            format!("Safe margin (F = {}ms)", fmt_num(safe_f)),
            LeaseCycleSpec {
                expire_ms,
                renew_ms,
                failed_attempts: 1,
                reply_ms,
                wake_jitter_ms: jitter_ms,
                failed_attempt_ms: safe_f,
                outbound_ms,
                blocking_reply_wait: true,
            },
            cancels,
            state_label,
        ));

        // 2. Exact tie at deadline (e.g. F = 5,000ms -> 60,000ms).
        out.push(eval_concrete_scenario(
            "tie",
            format!("Tie at deadline (F = {}ms)", fmt_num(tie_f)),
            LeaseCycleSpec {
                expire_ms,
                renew_ms,
                failed_attempts: 1,
                reply_ms,
                wake_jitter_ms: jitter_ms,
                failed_attempt_ms: tie_f,
                outbound_ms,
                blocking_reply_wait: true,
            },
            cancels,
            state_label,
        ));

        // 3. 1-failure gap past deadline (e.g. F = 6,000ms -> 61,000ms).
        let gap_f = fail_ms.max(tie_f.saturating_add(1_000));
        out.push(eval_concrete_scenario(
            "gap",
            format!("1-failure gap (F = {}ms)", fmt_num(gap_f)),
            LeaseCycleSpec {
                expire_ms,
                renew_ms,
                failed_attempts: 1,
                reply_ms,
                wake_jitter_ms: jitter_ms,
                failed_attempt_ms: gap_f,
                outbound_ms,
                blocking_reply_wait: true,
            },
            cancels,
            state_label,
        ));
    } else {
        // Non-blocking interval or threshold already exceeded at F=0: show k = 0, k = 1, k = 2.
        out.push(eval_concrete_scenario(
            "safe",
            "0 failures (k = 0)".to_string(),
            LeaseCycleSpec {
                expire_ms,
                renew_ms,
                failed_attempts: 0,
                reply_ms,
                wake_jitter_ms: jitter_ms,
                failed_attempt_ms: fail_ms,
                outbound_ms,
                blocking_reply_wait: blocking,
            },
            cancels,
            state_label,
        ));
        out.push(eval_concrete_scenario(
            "tie",
            "1 failed attempt (k = 1)".to_string(),
            LeaseCycleSpec {
                expire_ms,
                renew_ms,
                failed_attempts: 1,
                reply_ms,
                wake_jitter_ms: jitter_ms,
                failed_attempt_ms: fail_ms,
                outbound_ms,
                blocking_reply_wait: blocking,
            },
            cancels,
            state_label,
        ));
        out.push(eval_concrete_scenario(
            "gap",
            "2 failed attempts (k = 2)".to_string(),
            LeaseCycleSpec {
                expire_ms,
                renew_ms,
                failed_attempts: 2,
                reply_ms,
                wake_jitter_ms: jitter_ms,
                failed_attempt_ms: fail_ms,
                outbound_ms,
                blocking_reply_wait: blocking,
            },
            cancels,
            state_label,
        ));
    }

    // 4. Unanswered reply scenario.
    if renewer.unbounded_reply_wait {
        out.push(LeaseScenario {
            id: "stall",
            label: "Unanswered reply stall (R = ∞)".to_string(),
            verdict: "stall",
            breaks: true,
            stall: true,
            reply_ms: None,
            jitter_ms,
            failed_attempts: 0,
            failed_ms: 0,
            outbound_ms,
            apply_ms: None,
            expire_ms,
            gap_ms: expire_ms,
            margin_ms: 0,
            summary: format!(
                "Renewer awaits prior reply without a timeout; an unanswered reply stalls renewal permanently while server expires `{state_label}` at {}.",
                fmt_ms(expire_ms)
            ),
            apply_wins_outcome: format!("Renewal never starts (R = ∞); server expires `{state_label}` at {}.", fmt_ms(expire_ms)),
            expire_wins_outcome: format!("Renewal never starts (R = ∞); server expires `{state_label}` at {}.", fmt_ms(expire_ms)),
            timeline: vec![
                TimelineEntry { time_ms: Some(0), label: format!("Server arms `{state_label}` expiry timer"), role: "server" },
                TimelineEntry { time_ms: None, label: "Client awaits unanswered reply forever (R = ∞)".to_string(), role: "client" },
                TimelineEntry {
                    time_ms: Some(expire_ms),
                    label: format!("Server expires `{state_label}` while client still assumes lease held"),
                    role: "expire",
                },
            ],
        });
    } else {
        let bounded_note = if let Some(t) = renewer.reply_timeout_ms {
            format!("Unanswered reply aborts at {} timeout", fmt_ms(t))
        } else {
            "Non-blocking interval fires next tick independently of stalled reply".to_string()
        };
        let recovery_spec = LeaseCycleSpec {
            expire_ms,
            renew_ms,
            failed_attempts: 1,
            reply_ms,
            wake_jitter_ms: jitter_ms,
            failed_attempt_ms: fail_ms,
            outbound_ms,
            blocking_reply_wait: blocking,
        };
        let mut sc = eval_concrete_scenario("stall", "Unanswered reply (bounded)".to_string(), recovery_spec, cancels, state_label);
        sc.summary = format!("{bounded_note}; renewal completes at {} vs {} expiry.", fmt_ms(sc.apply_ms.unwrap_or(0)), fmt_ms(expire_ms));
        out.push(sc);
    }

    out
}

fn eval_concrete_scenario(
    id: &'static str,
    label: String,
    spec: LeaseCycleSpec,
    cancels_on_refresh: bool,
    state_label: &str,
) -> LeaseScenario {
    let apply_ms = closed_form_completion_ms(&spec);
    let analysis = solve_lease_cycle_point(&spec).expect("bounded scenario fits DBM");
    let (verdict, breaks, gap_ms, margin_ms) = match analysis.verdict {
        RaceVerdict::StrictlySafe => ("safe", false, 0, spec.expire_ms.saturating_sub(apply_ms)),
        RaceVerdict::TieAmbiguous => ("tie", true, 0, 0),
        RaceVerdict::EarlyExpiryGap => ("gap", true, apply_ms.saturating_sub(spec.expire_ms), 0),
    };

    let summary = match analysis.verdict {
        RaceVerdict::StrictlySafe => format!(
            "Renewal applies at {} ({} before {} server expiry) — `{state_label}` stays continuously held.",
            fmt_ms(apply_ms),
            fmt_ms(margin_ms),
            fmt_ms(spec.expire_ms),
        ),
        RaceVerdict::TieAmbiguous => format!(
            "Exact deadline tie at {}: both callback orders are feasible (apply before expiry vs expiry before apply).",
            fmt_ms(spec.expire_ms),
        ),
        RaceVerdict::EarlyExpiryGap => format!(
            "Server expires `{state_label}` at {} before renewal applies at {} — {} disagreement gap.",
            fmt_ms(spec.expire_ms),
            fmt_ms(apply_ms),
            fmt_ms(gap_ms),
        ),
    };

    let apply_wins_outcome = match analysis.verdict {
        RaceVerdict::StrictlySafe => format!("Apply lands at {}; `{state_label}` stays held without interruption.", fmt_ms(apply_ms)),
        RaceVerdict::TieAmbiguous if cancels_on_refresh => {
            format!(
                "Apply runs first at {} and cancels the expiry timer (`clearTimeout`); `{state_label}` stays held.",
                fmt_ms(spec.expire_ms)
            )
        }
        RaceVerdict::TieAmbiguous => {
            format!(
                "Apply runs first at {}, but without `clearTimeout` the old timer still fires on the same tick.",
                fmt_ms(spec.expire_ms)
            )
        }
        RaceVerdict::EarlyExpiryGap => {
            format!(
                "Even preferring apply on ties cannot prevent the {} gap ({} > {}).",
                fmt_ms(gap_ms),
                fmt_ms(apply_ms),
                fmt_ms(spec.expire_ms)
            )
        }
    };

    let expire_wins_outcome = match analysis.verdict {
        RaceVerdict::StrictlySafe => format!("Apply lands strictly early at {}; expiry callback cannot fire first.", fmt_ms(apply_ms)),
        RaceVerdict::TieAmbiguous => {
            format!(
                "Expiry callback fires first at {}, releasing `{state_label}` before renewal reapplies on the same millisecond.",
                fmt_ms(spec.expire_ms)
            )
        }
        RaceVerdict::EarlyExpiryGap => {
            format!(
                "Server releases `{state_label}` at {} and stays open for {} until renewal reapplies at {}.",
                fmt_ms(spec.expire_ms),
                fmt_ms(gap_ms),
                fmt_ms(apply_ms)
            )
        }
    };

    let timeline = build_timeline(&spec, apply_ms, state_label);

    LeaseScenario {
        id,
        label,
        verdict,
        breaks,
        stall: false,
        reply_ms: Some(spec.reply_ms),
        jitter_ms: spec.wake_jitter_ms,
        failed_attempts: spec.failed_attempts,
        failed_ms: spec.failed_attempt_ms,
        outbound_ms: spec.outbound_ms,
        apply_ms: Some(apply_ms),
        expire_ms: spec.expire_ms,
        gap_ms,
        margin_ms,
        summary,
        apply_wins_outcome,
        expire_wins_outcome,
        timeline,
    }
}

fn build_timeline(spec: &LeaseCycleSpec, apply_ms: u64, state_label: &str) -> Vec<TimelineEntry> {
    let mut entries = vec![TimelineEntry {
        time_ms: Some(0),
        label: format!("Server applies lease and arms {} expiry timer", fmt_ms(spec.expire_ms)),
        role: "server",
    }];

    if spec.blocking_reply_wait {
        let mut t = spec.reply_ms;
        entries.push(TimelineEntry {
            time_ms: Some(t),
            label: "Client finishes reading prior reply and arms renew timer".to_string(),
            role: "client",
        });
        for i in 0..spec.failed_attempts {
            t = t.saturating_add(spec.renew_ms).saturating_add(spec.wake_jitter_ms);
            entries.push(TimelineEntry { time_ms: Some(t), label: format!("Renewal attempt {} starts", i + 1), role: "client" });
            t = t.saturating_add(spec.failed_attempt_ms);
            entries.push(TimelineEntry {
                time_ms: Some(t),
                label: format!("Attempt {} fails before server delivery; re-arms timer", i + 1),
                role: "fail",
            });
        }
        t = t.saturating_add(spec.renew_ms).saturating_add(spec.wake_jitter_ms);
        entries.push(TimelineEntry {
            time_ms: Some(t),
            label: if spec.failed_attempts > 0 { "Retry starts".to_string() } else { "Renewal starts".to_string() },
            role: "client",
        });
    } else {
        let mut t = 0u64;
        for i in 0..spec.failed_attempts {
            t = t.saturating_add(spec.renew_ms);
            entries.push(TimelineEntry { time_ms: Some(t), label: format!("Interval tick {} fires (attempt fails)", i + 1), role: "fail" });
        }
        t = t.saturating_add(spec.renew_ms).saturating_add(spec.wake_jitter_ms);
        entries.push(TimelineEntry { time_ms: Some(t), label: "Interval tick fires renewal".to_string(), role: "client" });
    }

    entries.push(TimelineEntry {
        time_ms: Some(spec.expire_ms),
        label: if apply_ms < spec.expire_ms {
            format!("Original expiry deadline ({}, cancelled by renewal)", fmt_ms(spec.expire_ms))
        } else if apply_ms == spec.expire_ms {
            format!("Server expiry deadline ties with renewal apply on `{state_label}`")
        } else {
            format!("Server expires `{state_label}` (gap opens)")
        },
        role: if apply_ms < spec.expire_ms { "deadline" } else { "expire" },
    });
    entries.push(TimelineEntry {
        time_ms: Some(apply_ms),
        label: format!("Renewal applied on server (`{state_label}` refreshed)"),
        role: "apply",
    });

    entries.sort_by_key(|e| (e.time_ms.unwrap_or(u64::MAX), role_order(e.role)));
    entries
}

fn role_order(role: &str) -> u8 {
    match role {
        "server" => 0,
        "client" => 1,
        "fail" => 2,
        "expire" => 3,
        "apply" => 4,
        "deadline" => 5,
        _ => 6,
    }
}

// ---------------------------------------------------------------------------
// StudyCase construction
// ---------------------------------------------------------------------------

fn build_case(
    pair: &LeasePair<'_>,
    proof: &LeaseProof,
    has_base: bool,
    base_match: Option<&(LeaseProof, String, String)>,
    used_ids: &mut BTreeSet<String>,
) -> StudyCase {
    let base_id = format!(
        "leases:{}:{:05}->{}:{:05}",
        pair.renewer.path, pair.renewer.timer_site.line, pair.holder.path, pair.holder.timer_site.line
    );
    let mut id = base_id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{base_id}-{suffix}");
        suffix += 1;
    }

    let mut sites = vec![StudySite {
        path: pair.renewer.timer_site.path.clone(),
        line: pair.renewer.timer_site.line,
        column: pair.renewer.timer_site.column,
        label: format!("client renewer ({})", pair.renewer.topology.label()),
        excerpt: pair.renewer.timer_site.excerpt.clone(),
    }];
    {
        let send = &pair.renewer.send_site;
        sites.push(StudySite {
            path: send.path.clone(),
            line: send.line,
            column: send.column,
            label: if pair.renewer.unbounded_reply_wait {
                "awaited reply without timeout".to_string()
            } else if let Some(t) = pair.renewer.reply_timeout_ms {
                format!("timeout-bounded transport ({})", fmt_ms(t))
            } else {
                "renewal transport call".to_string()
            },
            excerpt: send.excerpt.clone(),
        });
    }
    sites.push(StudySite {
        path: pair.holder.timer_site.path.clone(),
        line: pair.holder.timer_site.line,
        column: pair.holder.timer_site.column,
        label: format!("server expiry timer ({})", pair.holder.release_action),
        excerpt: pair.holder.timer_site.excerpt.clone(),
    });
    if let Some(refresh) = &pair.holder.refresh_site {
        sites.push(StudySite {
            path: refresh.path.clone(),
            line: refresh.line,
            column: refresh.column,
            label: "server refresh cancellation".to_string(),
            excerpt: refresh.excerpt.clone(),
        });
    }

    let mut source_digests = vec![
        (pair.renewer.path.clone(), pair.renewer.source_digest.clone()),
        (pair.holder.path.clone(), pair.holder.source_digest.clone()),
    ];
    if let Some((_, br, bh)) = base_match {
        if br != &pair.renewer.source_digest {
            source_digests.push((format!("{} (base)", pair.renewer.path), br.clone()));
        }
        if bh != &pair.holder.source_digest {
            source_digests.push((format!("{} (base)", pair.holder.path), bh.clone()));
        }
    }

    let title = format!("{} → {} lease deadline", pair.renewer.owner_name, pair.holder.owner_name);
    let scope = format!("{} · {} · {}", pair.renewer.topology.label(), pair.basis.label(), "monotone reference clock");
    let assumptions = vec![
        pair.basis.assumption_line(),
        "Uses one monotone reference clock with no early timer expiration; scheduling overhead is folded into jitter J_i.".to_string(),
    ];

    match proof {
        LeaseProof::Unknown { reason } => StudyCase {
            study: "leases".to_string(),
            id,
            title,
            headline: format!("Cannot prove lease gap bound: {reason}"),
            status: StudyStatus::Unknown,
            scope,
            assumptions,
            source_digests,
            sites,
            summary_metrics: vec![("Status".to_string(), "unknown".to_string())],
            input: String::new(),
            observations: vec![format!("Static duration extraction stopped: {reason}.")],
            alternatives: Vec::new(),
            interactive: None,
            coverage: "incomplete (symbolic or over-budget)".to_string(),
            unknown_reason: Some(reason.clone()),
        },
        LeaseProof::Known(kp) => build_known_case(id, title, scope, assumptions, source_digests, sites, pair, kp, has_base, base_match),
    }
}

#[allow(clippy::too_many_arguments)]
fn build_known_case(
    id: String,
    title: String,
    scope: String,
    assumptions: Vec<String>,
    source_digests: Vec<(String, String)>,
    sites: Vec<StudySite>,
    pair: &LeasePair<'_>,
    kp: &KnownLeaseProof,
    has_base: bool,
    base_match: Option<&(LeaseProof, String, String)>,
) -> StudyCase {
    let diff_note = compute_diff_note(has_base, base_match, kp);
    let is_regression = diff_note.as_deref().is_some_and(|n| n.starts_with("regression:"));
    let state_label = &pair.holder.guarded_state;
    let scenarios = build_scenarios(
        pair.renewer,
        pair.holder,
        kp.renew_ms,
        kp.expire_ms,
        kp.blocking_reply_wait,
        kp.reply_timeout_ms.unwrap_or(DEFAULT_REPLY_MS),
        DEFAULT_JITTER_MS,
        kp.reply_timeout_ms.unwrap_or(DEFAULT_FAILED_MS),
        kp.reply_timeout_ms.unwrap_or(DEFAULT_OUTBOUND_MS),
        kp.tie_failure_ms,
        kp.max_safe_failure_ms,
        state_label,
    );

    let raw_headline = match kp.status {
        StudyStatus::Witness => {
            if let Some(tie_f) = kp.tie_failure_ms {
                let stall_part = if kp.unbounded_reply_wait { "; unanswered reply stalls renewal permanently (R = ∞)" } else { "" };
                format!(
                    "1-failure renewal requires F < {} (tie at {}, gap past {}) against {} server expiry{stall_part}",
                    fmt_ms(tie_f),
                    fmt_ms(tie_f),
                    fmt_ms(kp.expire_ms),
                    fmt_ms(kp.expire_ms),
                )
            } else if kp.unbounded_reply_wait && kp.worst_gap_ms == 0 {
                format!(
                    "Unanswered reply (R = ∞) stalls renewal permanently while server expires `{state_label}` at {}",
                    fmt_ms(kp.expire_ms),
                )
            } else {
                format!(
                    "Renewal can trail {} server expiry by {} (max G = {} > {})",
                    fmt_ms(kp.expire_ms),
                    fmt_ms(kp.worst_gap_ms),
                    fmt_ms(kp.expire_ms.saturating_add(kp.worst_gap_ms)),
                    fmt_ms(kp.expire_ms),
                )
            }
        }
        StudyStatus::ExhaustiveWithinScope => format!(
            "Gap-free within modeled bounds across k ∈ 0..={GRID_K_MAX}: minimum margin {} before {} server expiry",
            fmt_ms(kp.min_margin_ms.max(0) as u64),
            fmt_ms(kp.expire_ms),
        ),
        StudyStatus::Unknown => "Unknown lease deadline status".to_string(),
    };
    let headline = if is_regression { format!("Regression: {raw_headline}") } else { raw_headline };

    let mut summary_metrics = vec![
        ("Renew / Expire".to_string(), format!("{} / {}", fmt_ms(kp.renew_ms), fmt_ms(kp.expire_ms))),
        (
            "Reply wait".to_string(),
            if kp.unbounded_reply_wait {
                "unbounded (R = ∞ stall)".to_string()
            } else if let Some(t) = kp.reply_timeout_ms {
                format!("bounded ({} timeout)", fmt_ms(t))
            } else {
                "non-blocking interval".to_string()
            },
        ),
        (
            "DBM grid".to_string(),
            format!("{} early · {} tie · {} late ({} runs)", kp.grid_early, kp.grid_tie, kp.grid_late, kp.grid_checked),
        ),
    ];
    if let Some(safe_f) = kp.max_safe_failure_ms {
        summary_metrics.push((
            "Max safe F (k=1)".to_string(),
            format!("{}ms (tie at {}ms)", fmt_num(safe_f), fmt_num(kp.tie_failure_ms.unwrap_or(safe_f + 1))),
        ));
    } else if kp.worst_gap_ms > 0 {
        summary_metrics.push(("Worst gap".to_string(), fmt_ms(kp.worst_gap_ms)));
    } else {
        summary_metrics.push(("Min safety margin".to_string(), fmt_ms(kp.min_margin_ms.max(0) as u64)));
    }
    if let Some(note) = diff_note {
        summary_metrics.push(("Diff vs base".to_string(), note));
    }

    let mut observations = vec![format!("Closed-form deadline inequality: `{}` (verified against Floyd–Warshall DBM).", kp.formula)];
    if let (Some(safe_f), Some(tie_f)) = (kp.max_safe_failure_ms, kp.tie_failure_ms) {
        observations.push(format!(
            "With R = 5s, J = 2s each, k = 1, U = 6s: F = {}ms lands safely at {}ms; F = {}ms ties at {}ms (both apply-first and expiry-first orders feasible); F = {}ms leaves a {} gap.",
            fmt_num(safe_f),
            fmt_num(kp.expire_ms.saturating_sub(1)),
            fmt_num(tie_f),
            fmt_num(kp.expire_ms),
            fmt_num(tie_f.saturating_add(1_000)),
            fmt_ms(1_000),
        ));
    }
    if kp.unbounded_reply_wait {
        observations.push(format!(
            "Unanswered reply (R = ∞): client awaits reply without an AbortSignal/timeout bound, so renewal never starts while server expires `{state_label}` at {}.",
            fmt_ms(kp.expire_ms),
        ));
    } else if kp.status == StudyStatus::ExhaustiveWithinScope {
        observations.push(format!(
            "Every modeled schedule across k ∈ 0..={GRID_K_MAX} finishes at least {} before the {} server expiry deadline (0 gaps, 0 ties, 0 stalls).",
            fmt_ms(kp.min_margin_ms.max(0) as u64),
            fmt_ms(kp.expire_ms),
        ));
    }
    if pair.renewer.stops_on_terminal_status {
        observations.push("Terminal server status (404/410) stops the client renewer on a separate exit path.".to_string());
    }
    if let Some(guard) = &pair.renewer.unchanged_state_guard {
        observations.push(format!("Unchanged-state guard `{guard}` gates re-arming when no lease is active."));
    }

    let alternatives: Vec<StudyAlternative> = scenarios
        .iter()
        .map(|sc| {
            let outcome = sc
                .timeline
                .iter()
                .map(|e| match e.time_ms {
                    Some(ms) => format!("{:>7}  {}", fmt_ms(ms), e.label),
                    None => format!("      ∞  {}", e.label),
                })
                .collect();
            StudyAlternative {
                id: sc.id.to_string(),
                label: sc.label.clone(),
                summary: sc.summary.clone(),
                outcome,
                code: None,
                highlight: Some(if sc.verdict == "tie" {
                    format!("Apply wins: {} | Expiry wins: {}", sc.apply_wins_outcome, sc.expire_wins_outcome)
                } else {
                    sc.expire_wins_outcome.clone()
                }),
                breaks: sc.breaks,
            }
        })
        .collect();

    let default_scenario =
        scenarios.iter().find(|s| s.verdict == "gap").or_else(|| scenarios.iter().find(|s| s.breaks)).map_or("safe", |s| s.id);

    let interactive = json!({
        "kind": "leases",
        "renewer_name": pair.renewer.owner_name,
        "holder_name": pair.holder.owner_name,
        "guarded_state": state_label,
        "topology": pair.renewer.topology.label(),
        "blocking_reply_wait": kp.blocking_reply_wait,
        "unbounded_reply_wait": kp.unbounded_reply_wait,
        "cancels_on_refresh": pair.holder.cancels_on_refresh,
        "renew_ms": kp.renew_ms,
        "expire_ms": kp.expire_ms,
        "reply_timeout_ms": kp.reply_timeout_ms,
        "formula": kp.formula,
        "max_safe_failure_ms": kp.max_safe_failure_ms,
        "tie_failure_ms": kp.tie_failure_ms,
        "default_scenario": default_scenario,
        "scenarios": scenarios.iter().map(scenario_to_json).collect::<Vec<Value>>(),
    });

    StudyCase {
        study: "leases".to_string(),
        id,
        title,
        headline,
        status: kp.status,
        scope,
        assumptions,
        source_digests,
        sites,
        summary_metrics,
        input: kp.formula.clone(),
        observations,
        alternatives,
        interactive: Some(interactive),
        coverage: format!("{} DBM-verified schedules across k ∈ 0..={GRID_K_MAX} + unbounded-reply check", kp.grid_checked),
        unknown_reason: None,
    }
}

fn scenario_to_json(sc: &LeaseScenario) -> Value {
    json!({
        "id": sc.id,
        "label": sc.label,
        "verdict": sc.verdict,
        "breaks": sc.breaks,
        "stall": sc.stall,
        "reply_ms": sc.reply_ms,
        "jitter_ms": sc.jitter_ms,
        "failed_attempts": sc.failed_attempts,
        "failed_ms": sc.failed_ms,
        "outbound_ms": sc.outbound_ms,
        "apply_ms": sc.apply_ms,
        "expire_ms": sc.expire_ms,
        "gap_ms": sc.gap_ms,
        "margin_ms": sc.margin_ms,
        "summary": sc.summary,
        "apply_wins_outcome": sc.apply_wins_outcome,
        "expire_wins_outcome": sc.expire_wins_outcome,
        "timeline": sc.timeline.iter().map(|e| json!({
            "time_ms": e.time_ms,
            "label": e.label,
            "role": e.role,
        })).collect::<Vec<Value>>(),
    })
}

fn compute_diff_note(has_base: bool, base_match: Option<&(LeaseProof, String, String)>, head: &KnownLeaseProof) -> Option<String> {
    if !has_base {
        return None;
    }
    let Some((base_proof, _, _)) = base_match else {
        return Some(match head.status {
            StudyStatus::Witness => "regression: new lease pair with expiry gap or stall".to_string(),
            StudyStatus::ExhaustiveWithinScope => "new lease pair (gap-free within modeled bounds)".to_string(),
            StudyStatus::Unknown => "new lease pair (unknown)".to_string(),
        });
    };
    let LeaseProof::Known(bp) = base_proof else {
        return Some("base was unknown".to_string());
    };
    match (bp.status, head.status) {
        (StudyStatus::Witness, StudyStatus::ExhaustiveWithinScope) => {
            Some("resolved: witness -> gap-free within modeled bounds".to_string())
        }
        (StudyStatus::ExhaustiveWithinScope, StudyStatus::Witness) => Some("regression: gap-free -> witness".to_string()),
        (StudyStatus::Witness, StudyStatus::Witness) => {
            if bp.worst_gap_ms == head.worst_gap_ms && bp.unbounded_reply_wait == head.unbounded_reply_wait {
                Some("unchanged: witness".to_string())
            } else {
                Some(format!("changed: worst gap {} -> {}", fmt_ms(bp.worst_gap_ms), fmt_ms(head.worst_gap_ms)))
            }
        }
        _ => Some("unchanged: gap-free within modeled bounds".to_string()),
    }
}

fn fmt_ms(ms: u64) -> String {
    if ms >= 1_000 && ms.is_multiple_of(1_000) { format!("{}s", ms / 1_000) } else { format!("{}ms", fmt_num(ms)) }
}

fn fmt_num(n: u64) -> String {
    let s = n.to_string();
    let mut out = String::with_capacity(s.len() + s.len() / 3);
    for (i, ch) in s.chars().rev().enumerate() {
        if i > 0 && i % 3 == 0 {
            out.push(',');
        }
        out.push(ch);
    }
    out.chars().rev().collect()
}
