//! Pure Rust Bounded History Subscription-Gap Stale Snapshot Prover
//! (`--study subscribe-gap`).
//!
//! Starts the authoritative store at `0` and streams all words of `0..=5` writes
//! over `{0, 1, 2}` split into `(prefix before construct, gap between construct
//! and subscribe, suffix after subscribe)` = `sum_{n=0..5} 3^n * (n+1)*(n+2)/2`
//! = `6,652` histories (`<= 10,000` budget, constant memory, deterministic tie
//! breaking by word length, split positions, and lexicographic symbol order).
//!
//! Measures both stale reads at registration return (`3,098/6,652` when refresh
//! is missing or guarded -> `0` on dominating refresh, synchronous attach replay,
//! or direct store getter) and stale reads remaining at the final read
//! (`1,094/6,652` -> `0`), plus empty-gap controls (`2,005/2,005` clean).

use super::order_flow::{self, Kind, Run, Trace, Value};
use crate::model::{BinOp, FunctionId, Op, Program};
use crate::study::{StudyCase, StudySite, StudyStatus};
use std::collections::{BTreeMap, BTreeSet};

pub const INITIAL_VALUE: u8 = 0;
pub const ALPHABET_SIZE: usize = 3;
pub const MAX_WRITES: usize = 5;
/// Exact bounded history count: sum_{n=0..=5} 3^n * (n+1)*(n+2)/2 = 6,652.
pub const EXPECTED_HISTORIES: usize = 6_652;
/// Exact empty-gap control count: sum_{n=0..=5} 3^n * (n+1) = 2,005.
pub const EXPECTED_EMPTY_GAP_CONTROLS: usize = 2_005;
pub const MAX_HISTORIES: usize = 10_000;
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CachedProjectionIr {
    pub field_name: String,
    pub getter_name: String,
    pub getter_site: StudySite,
    pub init_site: Option<StudySite>,
    pub update_method: Option<String>,
    pub update_site: Option<StudySite>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SnapshotSourceIr {
    /// Snapshot getter reads directly from authoritative store state on every call.
    DirectStoreRead { description: String, getter_site: StudySite },
    /// Snapshot getter returns a cached projection field on the observer.
    CachedProjection(Box<CachedProjectionIr>),
    /// Projection depends on external/unmodeled state or getter cannot be resolved.
    Unmodeled { reason: String, site: Option<StudySite> },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SubscribeRefreshIr {
    /// Dominating unconditional refresh of the cached projection in the subscribe callback
    /// before returning the disposer.
    DominatingCallbackRefresh { method_name: String, site: StudySite },
    /// Synchronous unconditional refresh/replay of the cached projection on attach /
    /// first-listener (`subscribe`, `onSubscribe`, or `store.addObserver`).
    SynchronousAttachRefresh { mechanism: String, site: StudySite },
    /// Observer attaches eagerly to the store in its constructor and updates on delivery.
    EagerConstructorAttach { site: StudySite },
    /// Refresh call exists but is guarded by a condition that does NOT dominate the
    /// subscribe path (e.g., restoration flag or conditional fetch guard).
    GuardedRefresh { method_name: String, guard_excerpt: String, contradicts_subscribe: bool, site: StudySite },
    /// No refresh occurs on subscribe/attach before returning the disposer.
    MissingRefresh,
    /// Not applicable (direct store read).
    NotNeeded,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SubscribeGapPipelineIr {
    pub adapter_path: String,
    pub adapter_fn: String,
    pub hook_name: String,
    pub observer_path: Option<String>,
    pub observer_name: String,
    pub subscribable_path: Option<String>,
    pub subscribable_name: Option<String>,
    pub subscribe_method: Option<String>,
    pub listener_field: Option<String>,
    pub store_path: Option<String>,
    pub store_name: Option<String>,
    pub store_write_method: Option<String>,
    pub store_state_field: Option<String>,
    pub snapshot_source: SnapshotSourceIr,
    pub subscribe_refresh: SubscribeRefreshIr,
    pub updates_on_delivery: bool,
    pub store_write_before_attach: bool,
    pub blocking_reasons: Vec<String>,
    pub sites: Vec<StudySite>,
    pub source_digests: Vec<(String, String)>,
}

// ---------------------------------------------------------------------------
// Pure Rust Bounded History Prover
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct GapModelSpec {
    pub direct_store_read: bool,
    pub eager_attach_at_construct: bool,
    pub refresh_on_subscribe: bool,
    pub update_on_delivery: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HistoryOutcome {
    pub value_at_construct: u8,
    pub store_at_subscribe: u8,
    pub read_at_subscribe: u8,
    pub stale_at_subscribe: bool,
    pub store_at_end: u8,
    pub read_at_end: u8,
    pub stale_at_end: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SubscribeGapWitness {
    pub prefix: Vec<u8>,
    pub gap: Vec<u8>,
    pub suffix: Vec<u8>,
    pub outcome: HistoryOutcome,
}

impl SubscribeGapWitness {
    pub fn format_trace(&self) -> String {
        let mut steps = Vec::new();
        for &v in &self.prefix {
            steps.push(format!("write {v} (before construct)"));
        }
        steps.push(format!("construct at {}", self.outcome.value_at_construct));
        for &v in &self.gap {
            steps.push(format!("write {v} (during gap)"));
        }
        steps.push("subscribe".to_string());
        steps.push(format!("read returns {} (store holds {})", self.outcome.read_at_subscribe, self.outcome.store_at_subscribe));
        if !self.suffix.is_empty() {
            for &v in &self.suffix {
                steps.push(format!("write {v} (after subscribe)"));
            }
            steps.push(format!("final read returns {} (store holds {})", self.outcome.read_at_end, self.outcome.store_at_end));
        }
        steps.join(" -> ")
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SubscribeGapProof {
    pub total_histories: usize,
    pub empty_gap_controls: usize,
    pub empty_gap_clean: usize,
    pub nonempty_gap_histories: usize,
    pub stale_at_registration: usize,
    pub stale_at_end: usize,
    pub shortest_registration_witness: Option<SubscribeGapWitness>,
    pub shortest_end_witness: Option<SubscribeGapWitness>,
}

impl SubscribeGapProof {
    pub fn has_bug(&self) -> bool {
        self.stale_at_registration > 0 || self.stale_at_end > 0
    }

    pub fn primary_witness(&self) -> Option<&SubscribeGapWitness> {
        self.shortest_registration_witness.as_ref().or(self.shortest_end_witness.as_ref())
    }
}

/// Simulates one concrete write history `word` split at `(a, b)` where:
/// - `word[..a]` commits before observer construction,
/// - `word[a..b]` commits during the gap between construction and subscription,
/// - `word[b..]` commits after listener subscription.
pub fn simulate_history(spec: GapModelSpec, word: &[u8], a: usize, b: usize) -> HistoryOutcome {
    let mut store = INITIAL_VALUE;
    for &val in &word[..a] {
        store = val;
    }

    let value_at_construct = store;
    let mut obs = store;

    for &val in &word[a..b] {
        store = val;
        if spec.eager_attach_at_construct && spec.update_on_delivery {
            obs = store;
        }
    }

    if spec.refresh_on_subscribe {
        obs = store;
    }
    let store_at_subscribe = store;
    let read_at_subscribe = if spec.direct_store_read { store } else { obs };
    let stale_at_subscribe = read_at_subscribe != store_at_subscribe;

    for &val in &word[b..] {
        store = val;
        if spec.update_on_delivery {
            obs = store;
        }
    }
    let store_at_end = store;
    let read_at_end = if spec.direct_store_read { store } else { obs };
    let stale_at_end = read_at_end != store_at_end;

    HistoryOutcome {
        value_at_construct,
        store_at_subscribe,
        read_at_subscribe,
        stale_at_subscribe,
        store_at_end,
        read_at_end,
        stale_at_end,
    }
}

pub fn model_spec_from_ir(pipe: &SubscribeGapPipelineIr) -> Result<GapModelSpec, String> {
    if !pipe.blocking_reasons.is_empty() {
        return Err(pipe.blocking_reasons.join("; "));
    }
    match &pipe.snapshot_source {
        SnapshotSourceIr::Unmodeled { reason, .. } => Err(reason.clone()),
        SnapshotSourceIr::DirectStoreRead { .. } => {
            if pipe.subscribe_method.is_none() {
                return Err("unproved registration boundary: missing listener-set subscribe method".to_string());
            }
            Ok(GapModelSpec {
                direct_store_read: true,
                eager_attach_at_construct: false,
                refresh_on_subscribe: true,
                update_on_delivery: true,
            })
        }
        SnapshotSourceIr::CachedProjection(proj) => {
            if proj.init_site.is_none() {
                return Err("unproved initial projection copy during observer construction or pre-subscribe setup".to_string());
            }
            if pipe.subscribe_method.is_none() {
                return Err("unproved registration boundary: missing listener-set subscribe method".to_string());
            }
            let eager_attach = matches!(pipe.subscribe_refresh, SubscribeRefreshIr::EagerConstructorAttach { .. });
            if !pipe.store_write_before_attach && !eager_attach {
                return Err("unproved store write path mutating authoritative state before notifying observers".to_string());
            }
            if !pipe.updates_on_delivery {
                return Err("unproved synchronous cached-projection update on delivered store writes".to_string());
            }
            let refresh_on_subscribe = matches!(
                pipe.subscribe_refresh,
                SubscribeRefreshIr::DominatingCallbackRefresh { .. } | SubscribeRefreshIr::SynchronousAttachRefresh { .. }
            );
            Ok(GapModelSpec {
                direct_store_read: false,
                eager_attach_at_construct: eager_attach,
                refresh_on_subscribe,
                update_on_delivery: true,
            })
        }
    }
}

pub fn prove_pipeline(pipe: &SubscribeGapPipelineIr) -> Result<SubscribeGapProof, String> {
    prove(model_spec_from_ir(pipe)?)
}

fn prove(spec: GapModelSpec) -> Result<SubscribeGapProof, String> {
    let mut total_histories = 0usize;
    let mut empty_gap_controls = 0usize;
    let mut empty_gap_clean = 0usize;
    let mut nonempty_gap_histories = 0usize;
    let mut stale_at_registration = 0usize;
    let mut stale_at_end = 0usize;
    let mut shortest_registration_witness: Option<SubscribeGapWitness> = None;
    let mut shortest_end_witness: Option<SubscribeGapWitness> = None;

    let mut word = [0u8; MAX_WRITES];
    for n in 0..=MAX_WRITES {
        let word_count = ALPHABET_SIZE.pow(n as u32);
        for a in 0..=n {
            for b in a..=n {
                let is_empty_gap = a == b;
                for code in 0..word_count {
                    let mut rem = code;
                    for pos in (0..n).rev() {
                        word[pos] = (rem % ALPHABET_SIZE) as u8;
                        rem /= ALPHABET_SIZE;
                    }
                    total_histories += 1;
                    if total_histories > MAX_HISTORIES {
                        return Err(format!("history budget exceeded ({total_histories} > {MAX_HISTORIES})"));
                    }
                    let outcome = simulate_history(spec, &word[..n], a, b);
                    if is_empty_gap {
                        empty_gap_controls += 1;
                        if !outcome.stale_at_subscribe && !outcome.stale_at_end {
                            empty_gap_clean += 1;
                        }
                    } else {
                        nonempty_gap_histories += 1;
                    }
                    if outcome.stale_at_subscribe {
                        stale_at_registration += 1;
                        if shortest_registration_witness.is_none() {
                            shortest_registration_witness = Some(SubscribeGapWitness {
                                prefix: word[..a].to_vec(),
                                gap: word[a..b].to_vec(),
                                suffix: word[b..n].to_vec(),
                                outcome,
                            });
                        }
                    }
                    if outcome.stale_at_end {
                        stale_at_end += 1;
                        if shortest_end_witness.is_none() {
                            shortest_end_witness = Some(SubscribeGapWitness {
                                prefix: word[..a].to_vec(),
                                gap: word[a..b].to_vec(),
                                suffix: word[b..n].to_vec(),
                                outcome,
                            });
                        }
                    }
                }
            }
        }
    }

    Ok(SubscribeGapProof {
        total_histories,
        empty_gap_controls,
        empty_gap_clean,
        nonempty_gap_histories,
        stale_at_registration,
        stale_at_end,
        shortest_registration_witness,
        shortest_end_witness,
    })
}

fn replay_witness(pipe: &SubscribeGapPipelineIr, w: &SubscribeGapWitness) -> Option<HistoryOutcome> {
    let spec = model_spec_from_ir(pipe).ok()?;
    let mut word = Vec::with_capacity(w.prefix.len() + w.gap.len() + w.suffix.len());
    word.extend_from_slice(&w.prefix);
    word.extend_from_slice(&w.gap);
    word.extend_from_slice(&w.suffix);
    let a = w.prefix.len();
    let b = a + w.gap.len();
    Some(simulate_history(spec, &word, a, b))
}

// ---------------------------------------------------------------------------
// Top-Level Study Entry Point & `--diff` Contrast
// ---------------------------------------------------------------------------

fn extract_program(p: &Program) -> Vec<SubscribeGapPipelineIr> {
    use rayon::prelude::*;
    let ids: Vec<FunctionId> = order_flow::functions(p)
        .filter_map(|(id, body)| {
            (body.ops.iter().any(|op| matches!(op, Op::Call { args, .. } if args.len() >= 2))
                && body.ops.iter().any(|op| matches!(op, Op::Closure { .. })))
            .then_some(id)
        })
        .collect();
    ids.into_par_iter()
        .flat_map(|id| {
            let mut local = Vec::new();
            let mut trace = Trace::new(p);
            let setup = trace.run(id, None, &[]);
            for (hook, call) in trace.calls(setup.events) {
                let [sub, get, ..] = call.args.as_slice() else { continue };
                if call.target.is_some() && trace.calls(hook + 1..call.end).any(|(_, nested)| nested.args.starts_with(&[*sub, *get])) {
                    continue;
                }
                let Some(getter) = trace.closure(*get) else { continue };
                if !p.function(getter).params.is_empty() {
                    continue;
                }
                let subscribe = trace.closure(*sub).or_else(|| {
                    let Kind::Call(i) = trace.values[trace.resolve(*sub)] else { return None };
                    trace.closure(*trace.events[i].call()?.args.first()?)
                });
                if let Some(pipe) = pipeline(trace.clone(), id, hook, subscribe, getter) {
                    local.push(pipe);
                }
            }
            local
        })
        .collect()
}

fn pipeline(
    mut trace: Trace,
    owner: FunctionId,
    hook: usize,
    subscribe: Option<FunctionId>,
    getter: FunctionId,
) -> Option<SubscribeGapPipelineIr> {
    let p = trace.p;
    let read = trace.run(getter, None, &[]);
    let value = read.result?;
    let cache = trace.cell(value);
    let initial = trace.writes(0..hook).rfind(|(_, cell, _)| *cell == cache);
    let direct = initial.is_none();
    if !matches!(trace.values[cache], Kind::Field(..) | Kind::Binding(..)) {
        return None;
    }
    let observer = match trace.values[cache] {
        Kind::Field(base, _) => Some(base),
        _ => None,
    };
    let mut sites = vec![trace.events[hook].site(p, "Snapshot and subscription handoff")];
    let mut reasons = Vec::new();
    let registration = subscribe.map(|id| trace.run(id, None, &[]));
    let attach = registration.as_ref().and_then(|run| {
        trace.calls(run.events.clone()).find_map(|(i, c)| {
            if c.target.is_some() && c.receiver.is_some() && trace.registrations(i + 1..c.end).next().is_some() { Some(i) } else { None }
        })
    });
    if attach.is_none() {
        if initial.is_none() || observer.is_none() || subscribe.is_some() {
            return None;
        }
        reasons.push("unresolved subscription callback".to_owned());
    }
    let mut refresh = SubscribeRefreshIr::MissingRefresh;
    let mut delivered = None;
    let mut listener = None;
    if let Some(cut) = attach {
        let run = registration.as_ref().unwrap();
        let receiver = trace.events[cut].call()?.receiver?;
        if !direct && observer.is_some_and(|base| base != receiver) {
            return None;
        }
        sites.push(trace.events[cut].site(p, "Listener registration"));
        let (added, collection) = trace.registrations(cut + 1..trace.events[cut].call()?.end).next()?;
        listener = Some(collection);
        sites.push(trace.events[added].site(p, "Add listener"));
        if trace.deferred(run.events.clone()) || p.function(subscribe?).is_async {
            reasons.push("batched/async subscription".to_owned());
        }
        if let Some((_, _, source)) = initial {
            delivered = delivery(&trace, cache, source, run, &mut reasons);
            if let Some(delivery) = &delivered {
                refresh = if delivery.registered < hook {
                    SubscribeRefreshIr::EagerConstructorAttach { site: trace.events[delivery.registered].site(p, "Eager store attachment") }
                } else {
                    refresh_after(&trace, cut, run, cache, delivery.state, listener)
                };
                sites.extend([delivery.write.clone(), delivery.update.clone()]);
            }
        }
    }
    let getter_site = read.events.clone().next().map(|i| trace.events[i].site(p, "Snapshot getter")).unwrap_or_else(|| sites[0].clone());
    if !read.events.is_empty() {
        sites.push(getter_site.clone());
    }
    let snapshot_source = if let Some((init, _, source)) = initial {
        let init_site = trace.events[init].site(p, "Initial cached projection");
        sites.push(init_site.clone());
        if let Some((_, c)) = trace.calls(0..init).find(|(_, c)| {
            matches!(
                (c.receiver.map(|v| trace.values[v]), c.name),
                (Some(Kind::Global("Date")), "now") | (Some(Kind::Global("Math")), "random")
            ) && trace.depends_on(source, c.result, init)
        }) {
            reasons.push(format!("projection depends on {}.{}", trace.label(c.receiver?), c.name));
        }
        SnapshotSourceIr::CachedProjection(Box::new(CachedProjectionIr {
            field_name: trace.label(cache).into(),
            getter_name: order_flow::name(p, getter).into(),
            getter_site,
            init_site: Some(init_site),
            update_method: Some(order_flow::name(p, trace.events[init].id()).into()),
            update_site: delivered.as_ref().map(|d| d.update.clone()),
        }))
    } else {
        refresh = SubscribeRefreshIr::NotNeeded;
        SnapshotSourceIr::DirectStoreRead { description: trace.label(cache).into(), getter_site }
    };
    match &refresh {
        SubscribeRefreshIr::SynchronousAttachRefresh { site, .. }
        | SubscribeRefreshIr::DominatingCallbackRefresh { site, .. }
        | SubscribeRefreshIr::GuardedRefresh { site, .. }
        | SubscribeRefreshIr::EagerConstructorAttach { site } => sites.push(site.clone()),
        _ => {}
    }
    if trace.incomplete {
        reasons.push("unresolved recursive call".to_owned());
    }
    let class = |v: Value| trace.classes.get(&v).map(|&(file, i)| &p.files[file].types[i].name);
    let observer_name = observer.and_then(class).cloned().unwrap_or_else(|| trace.label(cache).into());
    let sub = attach.and_then(|i| trace.events[i].call());
    let method = sub.and_then(|c| c.target);
    let store = delivered.as_ref().map(|d| d.writer);
    Some(SubscribeGapPipelineIr {
        adapter_path: p.function_path(owner).to_string(),
        adapter_fn: order_flow::name(p, owner).into(),
        hook_name: trace.events[hook].call()?.name.into(),
        observer_path: observer.and_then(|v| trace.classes.get(&v)).map(|&(file, _)| p.files[file].path.to_string()),
        observer_name,
        subscribable_path: method.map(|id| p.function_path(id).to_string()),
        subscribable_name: method.and_then(|id| p.function(id).class.clone()),
        subscribe_method: sub.map(|c| c.name.into()),
        listener_field: listener.map(|v| trace.label(v).into()),
        store_path: store.map(|id| p.function_path(id).to_string()),
        store_name: store.and_then(|id| p.function(id).class.clone()),
        store_write_method: store.map(|id| order_flow::name(p, id).into()),
        store_state_field: delivered.as_ref().map(|d| trace.label(d.state).into()),
        snapshot_source,
        subscribe_refresh: refresh,
        updates_on_delivery: delivered.is_some(),
        store_write_before_attach: delivered.is_some(),
        blocking_reasons: reasons,
        source_digests: order_flow::digests(p, &sites),
        sites,
    })
}

struct Delivery {
    writer: FunctionId,
    state: Value,
    registered: usize,
    write: StudySite,
    update: StudySite,
}

fn delivery(trace: &Trace, cache: Value, source: Value, run: &Run, reasons: &mut Vec<String>) -> Option<Delivery> {
    let p = trace.p;
    for (registered, collection) in trace.registrations(0..run.events.end) {
        let Kind::Field(store, _) = trace.values[collection] else { continue };
        let Some(&class) = trace.classes.get(&store) else { continue };
        if !trace.depends_on(source, store, run.events.start) {
            continue;
        }
        for id in order_flow::methods(p, class) {
            if order_flow::name(p, id) == "constructor" {
                continue;
            }
            let mut probe = trace.clone();
            let dispatch = probe.run(id, Some(store), &[]);
            for (write, state, _) in probe.writes(dispatch.events.clone()) {
                if !matches!(probe.values[state], Kind::Field(base, _) if base == store)
                    || !trace.depends_on(source, state, run.events.start)
                {
                    continue;
                }
                if probe.deferred(dispatch.events.clone()) || p.function(id).is_async {
                    reasons.push("batched/async delivery to cached projection".to_owned());
                    continue;
                }
                if let Some((update, _, _)) = probe
                    .writes(write + 1..dispatch.events.end)
                    .find(|&(i, cell, next)| cell == cache && probe.read_between(next, state, write + 1..i))
                {
                    return Some(Delivery {
                        writer: probe.events[write].id(),
                        state,
                        registered,
                        write: probe.events[write].site(p, "Authoritative store mutation"),
                        update: probe.events[update].site(p, "Synchronous delivery updates the cache"),
                    });
                }
            }
        }
    }
    None
}

fn refresh_after(trace: &Trace, cut: usize, run: &Run, cache: Value, state: Value, listener: Option<Value>) -> SubscribeRefreshIr {
    let attach = &trace.events[cut];
    let mut refresh = SubscribeRefreshIr::MissingRefresh;
    for (i, cell, value) in trace.writes(cut + 1..run.events.end) {
        if cell != cache || !trace.read_between(value, state, cut + 1..i) {
            continue;
        }
        let event = &trace.events[i];
        let site = event.site(trace.p, "Refresh cached projection");
        let method_name = order_flow::name(trace.p, event.id()).to_owned();
        let extra = event.guards.iter().find(|&&(guard, holds)| {
            if attach.guards.iter().any(|&(v, h)| trace.same(v, guard) && h == holds) {
                return false;
            }
            if let Kind::Binary(BinOp::Eq, a, b) = trace.values[guard]
                && holds
                && matches!(trace.values[b], Kind::One)
                && matches!(trace.values[trace.cell(a)], Kind::Field(base, "size") if Some(base) == listener)
            {
                return false;
            }
            if !holds
                && let Kind::Call(index) = trace.values[guard]
                && let Some(predicate) = trace.events[index].call()
                && predicate.args.contains(&value)
                && predicate.args.iter().any(|&a| trace.cell(a) == cache)
            {
                return false;
            }
            true
        });
        if let Some(&(guard, holds)) = extra {
            refresh = SubscribeRefreshIr::GuardedRefresh {
                method_name,
                guard_excerpt: trace.label(guard).into(),
                contradicts_subscribe: attach.guards.iter().any(|&(v, h)| trace.same(v, guard) && h != holds),
                site,
            };
        } else if i < attach.call().unwrap().end {
            return SubscribeRefreshIr::SynchronousAttachRefresh { mechanism: method_name, site };
        } else {
            return SubscribeRefreshIr::DominatingCallbackRefresh { method_name, site };
        }
    }
    refresh
}

type BasePipeEntry<'a> = (&'a SubscribeGapPipelineIr, Result<SubscribeGapProof, String>);

pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let mut cache = BTreeMap::new();
    let mut evaluate = |pipe: &SubscribeGapPipelineIr| {
        let spec = model_spec_from_ir(pipe)?;
        cache.entry(spec).or_insert_with(|| prove(spec)).clone()
    };
    let head_ir = extract_program(head);
    let base_ir = base.map(extract_program);

    let mut base_by_full: BTreeMap<(String, String, String), BasePipeEntry<'_>> = BTreeMap::new();
    let mut base_by_adapter: BTreeMap<(String, String), BasePipeEntry<'_>> = BTreeMap::new();
    let mut base_by_fn_obs: BTreeMap<(String, String), BasePipeEntry<'_>> = BTreeMap::new();
    let mut single_base: Option<BasePipeEntry<'_>> = None;

    if let Some(ref b_ir) = base_ir {
        for bp in b_ir {
            let res = evaluate(bp);
            base_by_full.insert((bp.adapter_path.clone(), bp.adapter_fn.clone(), bp.observer_name.clone()), (bp, res.clone()));
            base_by_adapter.entry((bp.adapter_path.clone(), bp.adapter_fn.clone())).or_insert((bp, res.clone()));
            base_by_fn_obs.entry((bp.adapter_fn.clone(), bp.observer_name.clone())).or_insert((bp, res.clone()));
            if b_ir.len() == 1 {
                single_base = Some((bp, res));
            }
        }
    }

    let mut used_ids = BTreeSet::new();
    let mut cases = Vec::new();
    for pipe in &head_ir {
        let fallback_single = if head_ir.len() == 1 { single_base.as_ref() } else { None };
        let base_match = base_by_full
            .get(&(pipe.adapter_path.clone(), pipe.adapter_fn.clone(), pipe.observer_name.clone()))
            .or_else(|| base_by_adapter.get(&(pipe.adapter_path.clone(), pipe.adapter_fn.clone())))
            .or_else(|| base_by_fn_obs.get(&(pipe.adapter_fn.clone(), pipe.observer_name.clone())))
            .or(fallback_single);
        cases.push(build_case(pipe, evaluate(pipe), base.is_some(), base_match, &mut used_ids));
    }

    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

fn build_case(
    pipe: &SubscribeGapPipelineIr,
    result: Result<SubscribeGapProof, String>,
    has_base: bool,
    base_match: Option<&BasePipeEntry<'_>>,
    used_ids: &mut BTreeSet<String>,
) -> StudyCase {
    let base_id = format!("subscribe-gap:{}:{}:{}", pipe.adapter_path, pipe.adapter_fn, pipe.observer_name);
    let mut id = base_id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{base_id}-{suffix}");
        suffix += 1;
    }

    let title = format!("Subscription-gap snapshot freshness: `{}` -> `{}`", pipe.adapter_fn, pipe.observer_name);
    let sites = pipe.sites.clone();

    match result {
        Err(reason) => build_unknown_case(id, title, pipe, reason, sites),
        Ok(proof) => build_proved_case(id, title, pipe, &proof, has_base, base_match, sites),
    }
}

fn build_proved_case(
    id: String,
    title: String,
    pipe: &SubscribeGapPipelineIr,
    proof: &SubscribeGapProof,
    has_base: bool,
    base_match: Option<&BasePipeEntry<'_>>,
    sites: Vec<StudySite>,
) -> StudyCase {
    let status = if proof.has_bug() { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };
    let (diff_note, replay_notes) = compute_diff_contrast(has_base, base_match, pipe, proof);

    let headline = if proof.has_bug() {
        let witness = proof.primary_witness().expect("buggy proof has witness");
        format!(
            "`{}` returns stale cached snapshots on {}/{} histories at registration return ({} still stale at end; {}/{} empty-gap controls clean; shortest witness: {}).",
            pipe.adapter_fn,
            proof.stale_at_registration,
            proof.total_histories,
            proof.stale_at_end,
            proof.empty_gap_clean,
            proof.empty_gap_controls,
            witness.format_trace(),
        )
    } else {
        format!(
            "`{}` returns fresh snapshots across all {}/{} histories ({} stale at registration return, {} stale at end, {}/{} empty-gap controls clean; discharged by {}).",
            pipe.adapter_fn,
            proof.total_histories,
            proof.total_histories,
            proof.stale_at_registration,
            proof.stale_at_end,
            proof.empty_gap_clean,
            proof.empty_gap_controls,
            discharge_label(pipe),
        )
    };

    let mut summary_metrics = vec![
        ("Stale reads at registration return".to_string(), format!("{}/{}", proof.stale_at_registration, proof.total_histories)),
        ("Stale reads at end".to_string(), proof.stale_at_end.to_string()),
        ("Empty-gap controls clean".to_string(), format!("{}/{}", proof.empty_gap_clean, proof.empty_gap_controls)),
        ("Non-empty gap histories".to_string(), proof.nonempty_gap_histories.to_string()),
        ("Snapshot source".to_string(), snapshot_source_label(&pipe.snapshot_source)),
        ("Subscribe refresh".to_string(), refresh_label(&pipe.subscribe_refresh)),
        ("Total histories".to_string(), format!("{}/{}", proof.total_histories, MAX_HISTORIES)),
    ];
    if let Some(ref note) = diff_note {
        summary_metrics.push(("Diff contrast".to_string(), note.clone()));
    }

    let input = match proof.primary_witness() {
        Some(w) => w.format_trace(),
        None => format!(
            "0..={MAX_WRITES} writes over {{0, 1, 2}} split into (prefix, gap, suffix) · {EXPECTED_HISTORIES} histories ({EXPECTED_EMPTY_GAP_CONTROLS} empty-gap controls)"
        ),
    };

    let mut observations = Vec::new();
    if let Some(ref w) = proof.shortest_registration_witness {
        observations.push(format!("Shortest stale-read witness at registration return: {}.", w.format_trace()));
    }
    observations.push(format!(
        "Bounded history breakdown (initial store 0, 0..={MAX_WRITES} writes over {{0, 1, 2}}): {}/{} stale at registration return, {} still stale at final read (later delivered writes overwrite stale projections), {}/{} empty-gap controls agree.",
        proof.stale_at_registration,
        proof.total_histories,
        proof.stale_at_end,
        proof.empty_gap_clean,
        proof.empty_gap_controls,
    ));
    observations.push(format!(
        "Joined external-store pipeline: adapter `{}` (`{}`) -> observer `{}` (subscribe `{}` via `{}`, snapshot: {}, refresh: {}) <- store `{}` (write `{}`).",
        pipe.adapter_fn,
        pipe.hook_name,
        pipe.observer_name,
        pipe.subscribe_method.as_deref().unwrap_or("?"),
        pipe.subscribable_name.as_deref().unwrap_or(&pipe.observer_name),
        snapshot_source_label(&pipe.snapshot_source),
        refresh_label(&pipe.subscribe_refresh),
        pipe.store_name.as_deref().unwrap_or("direct"),
        pipe.store_write_method.as_deref().unwrap_or("direct"),
    ));
    if let Some(ref note) = diff_note {
        observations.push(format!("Diff contrast vs base: {note}."));
    }
    for replay in replay_notes {
        observations.push(replay);
    }

    let assumptions = vec![
        "Single store and single observer over plain values {0, 1, 2} starting at 0, outside hydration/restoration and without external selector state."
            .to_string(),
        "Synchronous store writes commit to authoritative store state before walking currently registered observers; delivered post-subscribe writes synchronously update the observer projection."
            .to_string(),
        "External-store adapter expects `getSnapshot()` to reflect every store write committed before `subscribe()` returns its disposer."
            .to_string(),
    ];

    let coverage = format!(
        "exhaustive bounded history exploration over 0..={MAX_WRITES} writes in {{0, 1, 2}} x all (prefix, gap, suffix) splits ({} histories <= {MAX_HISTORIES} cap; {} empty-gap controls)",
        proof.total_histories, proof.empty_gap_controls,
    );

    StudyCase {
        study: "subscribe-gap".to_string(),
        id,
        title,
        headline,
        status,
        scope: format!("0..={MAX_WRITES} writes over {{0, 1, 2}} · {EXPECTED_HISTORIES} histories · <= {MAX_HISTORIES} cap"),
        assumptions,
        source_digests: pipe.source_digests.clone(),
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

fn build_unknown_case(id: String, title: String, pipe: &SubscribeGapPipelineIr, reason: String, sites: Vec<StudySite>) -> StudyCase {
    StudyCase {
        study: "subscribe-gap".to_string(),
        id,
        title,
        headline: format!("Subscription-gap snapshot freshness for `{}` is unknown: {reason}.", pipe.adapter_fn),
        status: StudyStatus::Unknown,
        scope: format!("0..={MAX_WRITES} writes over {{0, 1, 2}} · {EXPECTED_HISTORIES} histories · <= {MAX_HISTORIES} cap"),
        assumptions: vec![
            "Soundness requires resolved subscribe and snapshot callbacks, a proved listener-set registration boundary, synchronous projection updates without external state, and a resolved store write path."
                .to_string(),
        ],
        source_digests: pipe.source_digests.clone(),
        sites,
        summary_metrics: vec![
            ("Status".to_string(), "unknown".to_string()),
            ("Snapshot source".to_string(), snapshot_source_label(&pipe.snapshot_source)),
            ("Subscribe refresh".to_string(), refresh_label(&pipe.subscribe_refresh)),
        ],
        input: String::new(),
        observations: vec![format!("Subscription-gap freshness proof blocked: {reason}.")],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "unknown (soundness precondition unsatisfied)".to_string(),
        unknown_reason: Some(reason),
    }
}

fn compute_diff_contrast(
    has_base: bool,
    base_match: Option<&BasePipeEntry<'_>>,
    head_pipe: &SubscribeGapPipelineIr,
    head_proof: &SubscribeGapProof,
) -> (Option<String>, Vec<String>) {
    if !has_base {
        return (None, Vec::new());
    }
    let Some((base_pipe, base_res)) = base_match else {
        return (
            Some(format!(
                "new in head ({}/{} stale at registration return, {} stale at end)",
                head_proof.stale_at_registration, head_proof.total_histories, head_proof.stale_at_end,
            )),
            Vec::new(),
        );
    };
    let Ok(base_proof) = base_res else {
        return (
            Some(format!(
                "base unknown -> head ({}/{} stale at registration return, {} stale at end)",
                head_proof.stale_at_registration, head_proof.total_histories, head_proof.stale_at_end,
            )),
            Vec::new(),
        );
    };

    let mut replays = Vec::new();
    match (base_proof.has_bug(), head_proof.has_bug()) {
        (true, false) => {
            let note = format!(
                "resolved: {} -> 0 stale reads at registration return ({} -> 0 stale at end)",
                base_proof.stale_at_registration, base_proof.stale_at_end,
            );
            if let Some(bw) = base_proof.primary_witness()
                && let Some(head_out) = replay_witness(head_pipe, bw)
            {
                replays.push(format!(
                    "Witness replay on `{}`: base reads {} (stale, store holds {}), head reads {} ({}).",
                    bw.format_trace(),
                    bw.outcome.read_at_subscribe,
                    bw.outcome.store_at_subscribe,
                    head_out.read_at_subscribe,
                    if head_out.stale_at_subscribe { "stale" } else { "fresh" },
                ));
            }
            (Some(note), replays)
        }
        (false, true) => {
            let note = format!(
                "regression: 0 -> {} stale reads at registration return (0 -> {} stale at end)",
                head_proof.stale_at_registration, head_proof.stale_at_end,
            );
            if let Some(hw) = head_proof.primary_witness()
                && let Some(base_out) = replay_witness(base_pipe, hw)
            {
                replays.push(format!(
                    "Witness replay on `{}`: base reads {} ({}), head reads {} (stale, store holds {}).",
                    hw.format_trace(),
                    base_out.read_at_subscribe,
                    if base_out.stale_at_subscribe { "stale" } else { "fresh" },
                    hw.outcome.read_at_subscribe,
                    hw.outcome.store_at_subscribe,
                ));
            }
            (Some(note), replays)
        }
        (true, true) => (
            Some(format!(
                "still broken: {} -> {} stale reads at registration return ({} -> {} stale at end)",
                base_proof.stale_at_registration, head_proof.stale_at_registration, base_proof.stale_at_end, head_proof.stale_at_end,
            )),
            replays,
        ),
        (false, false) => (
            Some(format!("clean in both base and head (0/{} stale at registration return, 0 stale at end)", head_proof.total_histories,)),
            replays,
        ),
    }
}

// ---------------------------------------------------------------------------
// Formatting Helpers
// ---------------------------------------------------------------------------

fn snapshot_source_label(src: &SnapshotSourceIr) -> String {
    match src {
        SnapshotSourceIr::DirectStoreRead { description, .. } => format!("direct store read ({description})"),
        SnapshotSourceIr::CachedProjection(proj) => {
            format!("cached projection `{}` via `{}()`", proj.field_name, proj.getter_name)
        }
        SnapshotSourceIr::Unmodeled { reason, .. } => format!("unmodeled ({reason})"),
    }
}

fn refresh_label(r: &SubscribeRefreshIr) -> String {
    match r {
        SubscribeRefreshIr::DominatingCallbackRefresh { method_name, .. } => {
            format!("dominating unconditional `{method_name}()` before returning disposer")
        }
        SubscribeRefreshIr::SynchronousAttachRefresh { mechanism, .. } => format!("synchronous attach refresh ({mechanism})"),
        SubscribeRefreshIr::EagerConstructorAttach { .. } => "eager store attachment in constructor".to_string(),
        SubscribeRefreshIr::GuardedRefresh { method_name, guard_excerpt, contradicts_subscribe, .. } => {
            if *contradicts_subscribe {
                format!("guarded `{method_name}()` behind `{guard_excerpt}` (contradicts subscribe branch)")
            } else {
                format!("guarded `{method_name}()` behind `{guard_excerpt}` (non-dominating)")
            }
        }
        SubscribeRefreshIr::MissingRefresh => "missing (no refresh before returning disposer)".to_string(),
        SubscribeRefreshIr::NotNeeded => "not needed (direct store getter)".to_string(),
    }
}

fn discharge_label(pipe: &SubscribeGapPipelineIr) -> String {
    match &pipe.snapshot_source {
        SnapshotSourceIr::DirectStoreRead { .. } => "direct store getter".to_string(),
        _ => refresh_label(&pipe.subscribe_refresh),
    }
}

// ---------------------------------------------------------------------------
// Unit Tests (Pure Rust Bounded History Prover Verification)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_site(label: &str) -> StudySite {
        StudySite { path: "src/useBaseQuery.ts".to_string(), line: 1, column: 1, label: label.to_string(), excerpt: label.to_string() }
    }

    fn mk_cached_pipeline(refresh: SubscribeRefreshIr) -> SubscribeGapPipelineIr {
        SubscribeGapPipelineIr {
            adapter_path: "src/useBaseQuery.ts".to_string(),
            adapter_fn: "useBaseQuery".to_string(),
            hook_name: "React.useSyncExternalStore".to_string(),
            observer_path: Some("src/queryObserver.ts".to_string()),
            observer_name: "QueryObserver".to_string(),
            subscribable_path: Some("src/subscribable.ts".to_string()),
            subscribable_name: Some("Subscribable".to_string()),
            subscribe_method: Some("subscribe".to_string()),
            listener_field: Some("listeners".to_string()),
            store_path: Some("src/query.ts".to_string()),
            store_name: Some("Query".to_string()),
            store_write_method: Some("dispatch".to_string()),
            store_state_field: Some("state".to_string()),
            snapshot_source: SnapshotSourceIr::CachedProjection(Box::new(CachedProjectionIr {
                field_name: "#currentResult".to_string(),
                getter_name: "getCurrentResult".to_string(),
                getter_site: mk_site("getter"),
                init_site: Some(mk_site("init")),
                update_method: Some("updateResult".to_string()),
                update_site: Some(mk_site("update")),
            })),
            subscribe_refresh: refresh,
            updates_on_delivery: true,
            store_write_before_attach: true,
            blocking_reasons: Vec::new(),
            sites: Vec::new(),
            source_digests: Vec::new(),
        }
    }

    #[test]
    fn missing_refresh_proves_exact_3098_stale_registration_1094_end_and_2005_controls() {
        let pipe = mk_cached_pipeline(SubscribeRefreshIr::MissingRefresh);
        let proof = prove_pipeline(&pipe).expect("proof succeeds");
        assert!(proof.has_bug());
        assert_eq!(proof.total_histories, 6_652);
        assert_eq!(proof.empty_gap_controls, 2_005);
        assert_eq!(proof.empty_gap_clean, 2_005);
        assert_eq!(proof.nonempty_gap_histories, 4_647);
        assert_eq!(proof.stale_at_registration, 3_098);
        assert_eq!(proof.stale_at_end, 1_094);

        let w = proof.shortest_registration_witness.as_ref().unwrap();
        assert_eq!(w.prefix, Vec::<u8>::new());
        assert_eq!(w.gap, vec![1]);
        assert_eq!(w.suffix, Vec::<u8>::new());
        assert_eq!(w.outcome.value_at_construct, 0);
        assert_eq!(w.outcome.store_at_subscribe, 1);
        assert_eq!(w.outcome.read_at_subscribe, 0);
        assert!(w.outcome.stale_at_subscribe);
        assert!(w.outcome.stale_at_end);
        assert_eq!(w.format_trace(), "construct at 0 -> write 1 (during gap) -> subscribe -> read returns 0 (store holds 1)");
    }

    #[test]
    fn guarded_refresh_restores_exact_3098_and_1094_failures() {
        let pipe = mk_cached_pipeline(SubscribeRefreshIr::GuardedRefresh {
            method_name: "updateResult".to_string(),
            guard_excerpt: "isRestoring".to_string(),
            contradicts_subscribe: true,
            site: mk_site("guarded"),
        });
        let proof = prove_pipeline(&pipe).expect("proof succeeds");
        assert!(proof.has_bug());
        assert_eq!(proof.stale_at_registration, 3_098);
        assert_eq!(proof.stale_at_end, 1_094);
        assert_eq!(proof.empty_gap_clean, 2_005);
    }

    #[test]
    fn dominating_refresh_and_attach_refresh_and_direct_getter_prove_zero_stale() {
        for refresh in [
            SubscribeRefreshIr::DominatingCallbackRefresh { method_name: "updateResult".to_string(), site: mk_site("dom") },
            SubscribeRefreshIr::SynchronousAttachRefresh {
                mechanism: "`onSubscribe()` calls `updateResult()`".to_string(),
                site: mk_site("attach"),
            },
            SubscribeRefreshIr::EagerConstructorAttach { site: mk_site("eager") },
        ] {
            let pipe = mk_cached_pipeline(refresh);
            let proof = prove_pipeline(&pipe).expect("proof succeeds");
            assert!(!proof.has_bug());
            assert_eq!(proof.total_histories, 6_652);
            assert_eq!(proof.stale_at_registration, 0);
            assert_eq!(proof.stale_at_end, 0);
            assert_eq!(proof.empty_gap_clean, 2_005);
        }

        let mut direct = mk_cached_pipeline(SubscribeRefreshIr::NotNeeded);
        direct.snapshot_source = SnapshotSourceIr::DirectStoreRead { description: "direct".to_string(), getter_site: mk_site("direct") };
        let proof = prove_pipeline(&direct).expect("proof succeeds");
        assert!(!proof.has_bug());
        assert_eq!(proof.stale_at_registration, 0);
        assert_eq!(proof.stale_at_end, 0);
        assert_eq!(proof.empty_gap_clean, 2_005);
    }

    #[test]
    fn soundness_blocker_returns_unknown() {
        let mut pipe = mk_cached_pipeline(SubscribeRefreshIr::MissingRefresh);
        pipe.blocking_reasons.push("unresolved subscribe callback `externalSub`".to_string());
        let err = prove_pipeline(&pipe).unwrap_err();
        assert!(err.contains("externalSub"), "got: {err}");
    }
}
