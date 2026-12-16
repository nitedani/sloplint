//! Pure Rust Stale Removal Identity & Observation Prover (`--study removal`).
//!
//! For each keyed handle-registry class or closure
//! with a verified add/remove subscriber protocol, explores reference handle histories
//! via bounded BFS (`<= 2` keys, `<= 6` calls, `<= 6` handles, `<= 4,096` states) in
//! call-count order (ties broken by key then handle), comparing every legal `remove(h)`
//! call's ordered effects (`destroy`, `delete`, `notify`) against the identity contract
//! (effects occur iff `map[key] === h`).

use super::order_flow::{self, Action, Kind, Run, Trace, Value};
use crate::model::{FunctionId, Op, Program};
use crate::study::{StudyCase, StudySite, StudyStatus};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub const MAX_KEYS: usize = 2;
pub const MAX_CALLS: usize = 6;
pub const MAX_HANDLES: usize = 6;
pub const MAX_STATES: usize = 4_096;
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StoreBackingKind {
    Map,
    RecordObject,
    WeakMap,
}

impl StoreBackingKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::Map => "Map",
            Self::RecordObject => "Record object",
            Self::WeakMap => "WeakMap",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum GuardExpr {
    True,
    /// `current !== undefined` / `if (current)` / `store.has(key)` / `key in store`
    SlotPresent,
    /// `current === handle` / `handle === current` / `Object.is(current, handle)`
    IdentityMatch,
    Not(Box<GuardExpr>),
    And(Box<GuardExpr>, Box<GuardExpr>),
    Or(Box<GuardExpr>, Box<GuardExpr>),
    Unmodeled(String),
}

impl GuardExpr {
    pub fn is_true(&self) -> bool {
        matches!(self, Self::True)
    }

    pub fn first_unmodeled(&self) -> Option<&str> {
        match self {
            Self::Unmodeled(msg) => Some(msg.as_str()),
            Self::Not(inner) => inner.first_unmodeled(),
            Self::And(a, b) | Self::Or(a, b) => a.first_unmodeled().or_else(|| b.first_unmodeled()),
            Self::True | Self::SlotPresent | Self::IdentityMatch => None,
        }
    }

    pub fn display(&self) -> String {
        match self {
            Self::True => "unconditional".to_string(),
            Self::SlotPresent => "slot_present".to_string(),
            Self::IdentityMatch => "current === handle".to_string(),
            Self::Not(inner) => format!("!({})", inner.display()),
            Self::And(a, b) => format!("{} && {}", a.display(), b.display()),
            Self::Or(a, b) => format!("({} || {})", a.display(), b.display()),
            Self::Unmodeled(s) => format!("unmodeled({s})"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EffectTarget {
    /// The handle argument passed into `remove(handle)`.
    HandleArg,
    /// The slot handle looked up via `store.get(handle.key)`.
    CurrentSlot,
}

impl EffectTarget {
    pub fn label(self) -> &'static str {
        match self {
            Self::HandleArg => "arg",
            Self::CurrentSlot => "current",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RemovalEffectKind {
    Destroy { method_name: String, receiver: EffectTarget },
    StoreDelete,
    Notify { notifier: String, event_tag: String, payload_target: EffectTarget },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RemovalEffectIr {
    pub kind: RemovalEffectKind,
    pub guard: GuardExpr,
    pub site: StudySite,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RemoveMethodIr {
    pub method_name: String,
    pub effects: Vec<RemovalEffectIr>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HandleRegistryIr {
    pub path: String,
    pub registry_name: String,
    pub store_name: String,
    pub store_kind: StoreBackingKind,
    pub key_field: String,
    pub build_method: Option<String>,
    pub remove_method: RemoveMethodIr,
    /// Positive add/remove subscriber protocol evidence: `(notifier, add_tag, remove_tag)`.
    pub subscriber_protocol: Option<(String, String, String)>,
    /// Soundness blockers forcing `StudyStatus::Unknown`.
    pub blocking_reasons: Vec<String>,
    pub source_digests: Vec<(String, String)>,
    pub extra_sites: Vec<StudySite>,
}

// ---------------------------------------------------------------------------
// Bounded Handle-History BFS Prover
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HistoryAction {
    Build { key: usize, returned_handle: usize },
    Remove { handle: usize, key: usize },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RemovalWitness {
    pub trace: Vec<HistoryAction>,
    pub target_handle: usize,
    pub target_key: usize,
    pub live_before: Option<usize>,
    pub live_after_ref: Option<usize>,
    pub live_after_impl: Option<usize>,
    pub fired_effects: Vec<String>,
    pub expected_effects: Vec<String>,
    pub wrong_destroy: bool,
    pub wrong_delete: bool,
    pub wrong_notify: bool,
    pub missed_effect: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RemovalProof {
    pub states_explored: usize,
    pub total_removals: usize,
    pub live_controls: usize,
    pub empty_controls: usize,
    pub displaced_removals: usize,
    pub live_controls_clean: usize,
    pub empty_controls_clean: usize,
    pub displaced_clean: usize,
    pub wrong_removals: usize,
    pub wrong_destroys: usize,
    pub wrong_deletes: usize,
    pub wrong_notifies: usize,
    pub missed_effects: usize,
    pub shortest_witness: Option<RemovalWitness>,
    pub first_wrong_delete_witness: Option<RemovalWitness>,
}

impl RemovalProof {
    pub fn has_bug(&self) -> bool {
        self.wrong_removals > 0
    }
}

#[derive(Debug, Clone)]
struct BfsState {
    live: [Option<usize>; MAX_KEYS],
    handle_keys: Vec<usize>,
    trace: Vec<HistoryAction>,
}

#[derive(Debug, Clone)]
struct EffectEvalOutcome {
    any_violation: bool,
    wrong_destroy: bool,
    wrong_delete: bool,
    wrong_notify: bool,
    missed_effect: bool,
    live_after_impl: Option<usize>,
    fired_effects: Vec<String>,
    expected_effects: Vec<String>,
}

pub fn eval_guard(guard: &GuardExpr, live_slot: Option<usize>, target: usize) -> Result<bool, String> {
    match guard {
        GuardExpr::True => Ok(true),
        GuardExpr::SlotPresent => Ok(live_slot.is_some()),
        GuardExpr::IdentityMatch => Ok(live_slot == Some(target)),
        GuardExpr::Not(inner) => Ok(!eval_guard(inner, live_slot, target)?),
        GuardExpr::And(a, b) => Ok(eval_guard(a, live_slot, target)? && eval_guard(b, live_slot, target)?),
        GuardExpr::Or(a, b) => Ok(eval_guard(a, live_slot, target)? || eval_guard(b, live_slot, target)?),
        GuardExpr::Unmodeled(s) => Err(format!("unmodeled guard predicate `{s}`")),
    }
}

fn eval_removal_effects(
    effects: &[RemovalEffectIr],
    live_slot: Option<usize>,
    target: usize,
    key: usize,
) -> Result<EffectEvalOutcome, String> {
    let same = live_slot == Some(target);
    let is_displaced = live_slot.is_some() && !same;
    let mut wrong_destroy = false;
    let mut wrong_delete = false;
    let mut wrong_notify = false;
    let mut missed_effect = false;
    let mut live_after_impl = live_slot;
    let mut fired_effects = Vec::new();
    let mut expected_effects = Vec::new();

    for eff in effects {
        let fires = eval_guard(&eff.guard, live_slot, target)?;
        match &eff.kind {
            RemovalEffectKind::Destroy { method_name, receiver } => {
                let target_label = format_target(*receiver, live_slot, target);
                if same {
                    expected_effects.push(format!("{method_name}({})", handle_name(target)));
                }
                if fires {
                    fired_effects.push(format!("{method_name}({target_label})"));
                }
                if fires && !same {
                    wrong_destroy = true;
                } else if !fires && same {
                    missed_effect = true;
                }
            }
            RemovalEffectKind::StoreDelete => {
                let mutates_map = fires && live_slot.is_some();
                if same {
                    expected_effects.push(format!("delete(k{key})"));
                }
                if mutates_map {
                    fired_effects.push(format!("delete(k{key})"));
                    live_after_impl = None;
                }
                if is_displaced && mutates_map {
                    wrong_delete = true;
                } else if same && !mutates_map {
                    missed_effect = true;
                }
            }
            RemovalEffectKind::Notify { notifier, event_tag, payload_target } => {
                let target_label = format_target(*payload_target, live_slot, target);
                if same {
                    expected_effects.push(format!("{notifier}('{event_tag}', {})", handle_name(target)));
                }
                if fires {
                    fired_effects.push(format!("{notifier}('{event_tag}', {target_label})"));
                }
                if fires && !same {
                    wrong_notify = true;
                } else if !fires && same {
                    missed_effect = true;
                }
            }
        }
    }

    let any_violation = wrong_destroy || wrong_delete || wrong_notify || missed_effect;
    Ok(EffectEvalOutcome {
        any_violation,
        wrong_destroy,
        wrong_delete,
        wrong_notify,
        missed_effect,
        live_after_impl,
        fired_effects,
        expected_effects,
    })
}

fn format_target(target_kind: EffectTarget, live_slot: Option<usize>, arg: usize) -> String {
    match target_kind {
        EffectTarget::HandleArg => handle_name(arg),
        EffectTarget::CurrentSlot => live_slot.map_or_else(|| "undefined".to_string(), handle_name),
    }
}

fn validate(reg: &HandleRegistryIr) -> Result<(), String> {
    if !reg.blocking_reasons.is_empty() {
        return Err(reg.blocking_reasons.join("; "));
    }
    if reg.store_kind == StoreBackingKind::WeakMap {
        return Err(format!("backing store `{}` is a WeakMap", reg.store_name));
    }
    if reg.subscriber_protocol.is_none() {
        return Err(
            "no matching add/remove subscriber notification protocol; private cleanup is not condemned without subscriber protocol evidence"
                .to_string(),
        );
    }
    if reg.build_method.is_none() {
        return Err(format!("no get-or-create allocation method found for `{}`", reg.store_name));
    }
    for eff in &reg.remove_method.effects {
        if let Some(u) = eff.guard.first_unmodeled() {
            return Err(format!("unmodeled guard predicate `{u}`"));
        }
    }

    Ok(())
}

pub fn prove_registry(reg: &HandleRegistryIr) -> Result<RemovalProof, String> {
    validate(reg)?;
    let mut queue = VecDeque::from([BfsState { live: [None; MAX_KEYS], handle_keys: Vec::new(), trace: Vec::new() }]);

    let mut states_explored = 0usize;
    let mut total_removals = 0usize;
    let mut live_controls = 0usize;
    let mut empty_controls = 0usize;
    let mut displaced_removals = 0usize;
    let mut live_controls_clean = 0usize;
    let mut empty_controls_clean = 0usize;
    let mut displaced_clean = 0usize;
    let mut wrong_removals = 0usize;
    let mut wrong_destroys = 0usize;
    let mut wrong_deletes = 0usize;
    let mut wrong_notifies = 0usize;
    let mut missed_effects = 0usize;
    let mut shortest_witness: Option<RemovalWitness> = None;
    let mut first_wrong_delete_witness: Option<RemovalWitness> = None;

    while let Some(state) = queue.pop_front() {
        states_explored += 1;
        if states_explored > MAX_STATES {
            return Err(format!("handle-history BFS exceeded {MAX_STATES} state bound"));
        }
        if state.trace.len() >= MAX_CALLS {
            continue;
        }
        let next_len = state.trace.len() + 1;

        // 1. Try `build(k)` for each key in ascending order (canonicalizing newly allocated handles).
        for k in 0..MAX_KEYS {
            let mut next_live = state.live;
            let mut next_keys = state.handle_keys.clone();
            if next_live[k].is_none() {
                if next_keys.len() >= MAX_HANDLES {
                    continue;
                }
                let id = next_keys.len();
                next_live[k] = Some(id);
                next_keys.push(k);
            }
            let returned = next_live[k].expect("slot populated by build");
            if next_len < MAX_CALLS {
                let mut next_trace = state.trace.clone();
                next_trace.push(HistoryAction::Build { key: k, returned_handle: returned });
                queue.push_back(BfsState { live: next_live, handle_keys: next_keys, trace: next_trace });
            }
        }

        // 2. Try every legal `remove(h)` for every previously allocated handle in ascending handle order.
        for (handle_id, &key) in state.handle_keys.iter().enumerate() {
            let live_slot = state.live[key];
            let same = live_slot == Some(handle_id);
            total_removals += 1;

            if same {
                live_controls += 1;
            } else if live_slot.is_none() {
                empty_controls += 1;
            } else {
                displaced_removals += 1;
            }

            let eval = eval_removal_effects(&reg.remove_method.effects, live_slot, handle_id, key)?;
            let mut next_live = state.live;
            if same {
                next_live[key] = None;
            }

            if !eval.any_violation {
                if same {
                    live_controls_clean += 1;
                } else if live_slot.is_none() {
                    empty_controls_clean += 1;
                } else {
                    displaced_clean += 1;
                }
            } else {
                wrong_removals += 1;
                if eval.wrong_destroy {
                    wrong_destroys += 1;
                }
                if eval.wrong_delete {
                    wrong_deletes += 1;
                }
                if eval.wrong_notify {
                    wrong_notifies += 1;
                }
                if eval.missed_effect {
                    missed_effects += 1;
                }

                let need_shortest = shortest_witness.is_none();
                let need_wrong_del = eval.wrong_delete && first_wrong_delete_witness.is_none();
                if need_shortest || need_wrong_del {
                    let mut witness_trace = state.trace.clone();
                    witness_trace.push(HistoryAction::Remove { handle: handle_id, key });
                    let witness = RemovalWitness {
                        trace: witness_trace,
                        target_handle: handle_id,
                        target_key: key,
                        live_before: live_slot,
                        live_after_ref: next_live[key],
                        live_after_impl: eval.live_after_impl,
                        fired_effects: eval.fired_effects,
                        expected_effects: eval.expected_effects,
                        wrong_destroy: eval.wrong_destroy,
                        wrong_delete: eval.wrong_delete,
                        wrong_notify: eval.wrong_notify,
                        missed_effect: eval.missed_effect,
                    };
                    if need_shortest {
                        shortest_witness = Some(witness.clone());
                    }
                    if need_wrong_del {
                        first_wrong_delete_witness = Some(witness);
                    }
                }
            }

            if next_len < MAX_CALLS {
                let mut next_trace = state.trace.clone();
                next_trace.push(HistoryAction::Remove { handle: handle_id, key });
                queue.push_back(BfsState { live: next_live, handle_keys: state.handle_keys.clone(), trace: next_trace });
            }
        }
    }

    Ok(RemovalProof {
        states_explored,
        total_removals,
        live_controls,
        empty_controls,
        displaced_removals,
        live_controls_clean,
        empty_controls_clean,
        displaced_clean,
        wrong_removals,
        wrong_destroys,
        wrong_deletes,
        wrong_notifies,
        missed_effects,
        shortest_witness,
        first_wrong_delete_witness,
    })
}

fn replay_witness(reg: &HandleRegistryIr, witness: &RemovalWitness) -> Result<EffectEvalOutcome, String> {
    eval_removal_effects(&reg.remove_method.effects, witness.live_before, witness.target_handle, witness.target_key)
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Effect {
    Destroy,
    Delete,
    Notify,
}

fn cached_proof(proofs: &mut BTreeMap<Vec<(Effect, GuardExpr)>, RemovalProof>, reg: &HandleRegistryIr) -> Result<RemovalProof, String> {
    validate(reg)?;
    let key = reg
        .remove_method
        .effects
        .iter()
        .map(|eff| {
            let kind = match eff.kind {
                RemovalEffectKind::Destroy { .. } => Effect::Destroy,
                RemovalEffectKind::StoreDelete => Effect::Delete,
                RemovalEffectKind::Notify { .. } => Effect::Notify,
            };
            (kind, eff.guard.clone())
        })
        .collect();
    if let Some(proof) = proofs.get(&key) {
        let mut proof = proof.clone();
        for witness in [&mut proof.shortest_witness, &mut proof.first_wrong_delete_witness].into_iter().flatten() {
            let eval = replay_witness(reg, witness)?;
            witness.fired_effects = eval.fired_effects;
            witness.expected_effects = eval.expected_effects;
        }
        return Ok(proof);
    }
    let proof = prove_registry(reg)?;
    proofs.insert(key, proof.clone());
    Ok(proof)
}

fn extract_program(p: &Program) -> Vec<HandleRegistryIr> {
    let mut groups = BTreeMap::<_, Vec<_>>::new();
    for (id, body) in order_flow::functions(p) {
        let f = p.function(id);
        if f.is_async || f.is_generator || !body.ops.iter().any(|op| matches!(op, Op::Call { .. } | Op::Delete { .. } | Op::Load { .. })) {
            continue;
        }
        let class = order_flow::declaring_class(p, id);
        if class.is_none() && f.parent.is_none() {
            continue;
        }
        groups.entry((p.calls.functions[id].0, class, f.parent)).or_default().push(id);
    }
    use rayon::prelude::*;
    let groups: Vec<_> = groups.into_iter().filter(|(_, ids)| ids.len() >= 2).collect();
    groups
        .into_par_iter()
        .flat_map(|((file, class, parent), ids)| {
            let mut local = vec![];
            let mut t = Trace::expanded(p);
            let receiver = class.map(|c| t.instance(c));
            let registry_name = if let Some((file, index)) = class {
                &p.files[file].types[index].name
            } else {
                order_flow::name(p, p.functions_of(file).start + parent.unwrap())
            };
            let runs: Vec<_> = ids.iter().map(|&id| (id, t.run(id, receiver, &[]))).collect();
            for (remove, run) in &runs {
                for at in run.events.clone() {
                    if let Some(reg) = registry(&t, &runs, registry_name, *remove, run, at) {
                        local.push(reg);
                    }
                }
            }
            local
        })
        .collect()
}

fn registration(t: &Trace, build: &Run, store: Value, field: &str) -> Option<(usize, Value)> {
    let result = build.result?;
    build.events.clone().find_map(|i| {
        let (key, value) = match &t.events[i].action {
            Action::Call(c) if c.receiver == Some(store) && c.name == "set" && c.target.is_none() => (*c.args.first()?, *c.args.get(1)?),
            Action::Write { cell, value } => {
                let Kind::Indexed(base, key) = t.values[*cell] else { return None };
                if base != store {
                    return None;
                }
                (key, *value)
            }
            _ => return None,
        };
        let value = t.resolve(value);
        let allocated = match t.values[value] {
            Kind::Call(call) => t.events[call].call()?.new,
            Kind::Unknown => {
                t.writes(build.events.clone()).any(|(_, cell, _)| matches!(t.values[cell], Kind::Field(base,_) if base == value))
            }
            _ => false,
        };
        let keyed = matches!(t.values[t.cell(key)],Kind::Field(base,k) if base==value && k==field)
            || t.writes(build.events.clone())
                .any(|(_, cell, v)| matches!(t.values[cell],Kind::Field(base,k) if base==value && k==field) && t.same(v, key));
        (allocated && keyed && t.choices(result).iter().any(|&v| t.same(v, value))).then_some((i, value))
    })
}

fn registry(
    t: &Trace,
    runs: &[(FunctionId, Run)],
    registry_name: &str,
    remove: FunctionId,
    run: &Run,
    at: usize,
) -> Option<HandleRegistryIr> {
    let p = t.p;
    let (store, key, mut kind) = match &t.events[at].action {
        Action::Call(c) if c.name == "delete" && c.target.is_none() => {
            let (Some(store), Some(&key)) = (c.receiver, c.args.first()) else { return None };
            (store, key, StoreBackingKind::Map)
        }
        Action::Delete(cell) => {
            let Kind::Indexed(store, key) = t.values[*cell] else { return None };
            (store, key, StoreBackingKind::RecordObject)
        }
        _ => return None,
    };
    let Kind::Field(handle, field) = t.values[t.cell(key)] else { return None };
    if !matches!(t.values[handle],Kind::Binding(f,l) if f == remove && (l as usize) < p.function(f).params.len()) {
        return None;
    }
    let slot = Slot { store, handle, field };
    let (build, insert, fresh, build_run) = runs.iter().find_map(|(id, run)| {
        let (insert, fresh) = registration(t, run, store, field)?;
        Some((*id, insert, fresh, run))
    })?;
    let (added, notifier, add_tag) =
        t.calls(insert + 1..build_run.events.end).find_map(|(i, c)| notification(t, c, fresh).map(|tag| (i, c, tag)))?;
    let mut effects = vec![];
    let mut sites = vec![
        t.events[at].root_site(p, "Remove keyed registration"),
        t.events[insert].site(p, "Register fresh handle"),
        t.events[added].site(p, "Notify registration"),
    ];
    let mut protocol = None;
    let mut reasons = vec![];
    for i in run.events.clone() {
        let event = &t.events[i];
        let effect = if i == at {
            RemovalEffectKind::StoreDelete
        } else if let Some(c) = event.call() {
            if let Some(target) = c.receiver.and_then(|v| slot.target(t, v))
                && c.args.is_empty()
            {
                if t.calls(i + 1..c.end).any(|(_, call)| {
                    call.target == Some(remove) || call.name == order_flow::name(p, remove) || call.receiver == Some(store)
                }) {
                    reasons.push("destructor may reentrantly change the registration".into());
                }
                RemovalEffectKind::Destroy { method_name: c.name.into(), receiver: target }
            } else if c.name == notifier.name
                && c.receiver == notifier.receiver
                && c.target == notifier.target
                && let Some((payload_target, tag)) = c.args.iter().flat_map(|&v| payload(t, v)).find_map(|v| {
                    let target = slot.target(t, v)?;
                    Some((target, notification(t, c, v)?))
                })
                && tag != add_tag
            {
                protocol = Some((c.name.into(), add_tag.into(), tag.into()));
                RemovalEffectKind::Notify { notifier: c.name.into(), event_tag: tag.into(), payload_target }
            } else {
                continue;
            }
        } else {
            continue;
        };
        let guard = event.guards.iter().fold(GuardExpr::True, |prev, &(v, holds)| {
            let mut g = slot.guard(t, v);
            if !holds {
                g = GuardExpr::Not(Box::new(g));
            }
            if prev.is_true() { g } else { GuardExpr::And(Box::new(prev), Box::new(g)) }
        });
        let site = event.site(p, effect_label(&effect));
        sites.push(site.clone());
        effects.push(RemovalEffectIr { kind: effect, guard, site });
    }
    if runs.iter().any(|(_, r)| r.result.is_some_and(|v| t.same(v, store)))
        || t.calls(0..t.events.len()).any(|(_, c)| c.target.is_none() && c.args.iter().any(|&v| t.same(v, store)))
    {
        reasons.push("backing store escapes the registry".into());
    }
    if let Some(&class) = t.classes.get(&fresh) {
        for method in order_flow::methods(p, class).filter(|&id| order_flow::name(p, id) != "constructor") {
            let mut check = Trace::new(p);
            let this = check.instance(class);
            let test = check.run(method, Some(this), &[]);
            if check
                .writes(test.events.clone())
                .any(|(_, cell, _)| matches!(check.values[cell], Kind::Field(base,k) if base==this && k==field))
            {
                reasons.push("handle key is mutated after construction".into());
            }
        }
    }
    // Class field initializers can leave only the key type as evidence of a weak store.
    if let Kind::Call(i) = t.values[store] {
        if matches!(t.events[i].call()?.binding, crate::flow::observe::ResolvedTarget::Global {name:"WeakMap", constructor:true}) {
            kind = StoreBackingKind::WeakMap;
        }
    } else if kind == StoreBackingKind::Map && t.writes(build_run.events.clone()).any(|(_,cell,v)| {
        matches!(t.values[cell],Kind::Field(base,k) if base==fresh && k==field)
            && matches!(t.values[t.resolve(v)],Kind::Binding(f,l) if f==build && p.function(f).params.get(l as usize).and_then(|param|param.type_text.as_deref())==Some("object"))
    }) {
        reasons.push("object-key lifetime is unknown for a possible WeakMap".into());
    }
    Some(HandleRegistryIr {
        path: p.function_path(remove).to_string(),
        registry_name: registry_name.into(),
        store_name: t.label(store).into(),
        store_kind: kind,
        key_field: field.into(),
        build_method: Some(order_flow::name(p, build).into()),
        remove_method: RemoveMethodIr { method_name: order_flow::name(p, remove).into(), effects },
        subscriber_protocol: protocol,
        blocking_reasons: reasons,
        source_digests: order_flow::digests(p, &sites),
        extra_sites: sites,
    })
}

fn payload<'a>(t: &'a Trace, v: Value) -> impl Iterator<Item = Value> + 'a {
    let v = t.resolve(v);
    std::iter::once(v).chain(
        t.writes(0..t.events.len())
            .filter_map(move |(_, cell, value)| matches!(t.values[cell],Kind::Field(base,_) if base == v).then_some(t.resolve(value))),
    )
}

fn notification<'p>(t: &Trace<'p>, c: &order_flow::Call, handle: Value) -> Option<&'p str> {
    let values: Vec<_> = c.args.iter().flat_map(|&v| payload(t, v)).collect();
    if !values.iter().any(|&v| t.same(v, handle)) {
        return None;
    }
    values.into_iter().find_map(|v| match t.values[v] {
        Kind::Text(s) => Some(s),
        _ => None,
    })
}

struct Slot<'p> {
    store: Value,
    handle: Value,
    field: &'p str,
}

impl Slot<'_> {
    fn lookup(&self, t: &Trace, v: Value) -> bool {
        let key = match t.values[t.resolve(v)] {
            Kind::Indexed(store, key) if store == self.store => key,
            Kind::Call(i) => {
                let c = t.events[i].call().unwrap();
                if c.receiver != Some(self.store) || !matches!(c.name, "get" | "has") || c.args.is_empty() {
                    return false;
                }
                c.args[0]
            }
            _ => return false,
        };
        matches!(t.values[t.cell(key)],Kind::Field(base,k) if base == self.handle && k == self.field)
    }

    fn target(&self, t: &Trace, v: Value) -> Option<EffectTarget> {
        if t.same(v, self.handle) {
            Some(EffectTarget::HandleArg)
        } else if self.lookup(t, v) {
            Some(EffectTarget::CurrentSlot)
        } else {
            None
        }
    }

    fn guard(&self, t: &Trace, v: Value) -> GuardExpr {
        use crate::model::BinOp;
        if self.lookup(t, v) {
            return GuardExpr::SlotPresent;
        }
        let (a, b) = match t.values[t.resolve(v)] {
            Kind::Binary(BinOp::Eq | BinOp::StrictEq, a, b) => (a, b),
            Kind::Binary(BinOp::In, key, base)
                if t.resolve(base) == self.store && matches!(t.values[t.cell(key)],Kind::Field(h,k) if h==self.handle && k==self.field) =>
            {
                return GuardExpr::SlotPresent;
            }
            Kind::Call(i) => {
                let c = t.events[i].call().unwrap();
                if c.name != "is" || c.args.len() != 2 || !c.receiver.is_some_and(|v| matches!(t.values[v], Kind::Global("Object"))) {
                    return GuardExpr::Unmodeled(c.name.into());
                }
                (c.args[0], c.args[1])
            }
            _ => return GuardExpr::Unmodeled(t.label(v).into()),
        };
        if (self.lookup(t, a) && t.same(b, self.handle)) || (self.lookup(t, b) && t.same(a, self.handle)) {
            return GuardExpr::IdentityMatch;
        }
        if let (Kind::Field(x, k), Kind::Field(y, l)) = (t.values[t.cell(a)], t.values[t.cell(b)])
            && k == l
            && k != self.field
            && ((self.lookup(t, x) && t.same(y, self.handle)) || (self.lookup(t, y) && t.same(x, self.handle)))
        {
            return GuardExpr::IdentityMatch;
        }
        GuardExpr::Unmodeled("unresolved handle identity".into())
    }
}

// ---------------------------------------------------------------------------
// Top-Level Study Entry Point & `--diff` Contrast
// ---------------------------------------------------------------------------

type BaseRegistryEntry<'a> = (&'a HandleRegistryIr, Result<RemovalProof, String>);

pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let mut proofs = BTreeMap::new();
    let head_ir = extract_program(head);
    let base_ir = base.map(extract_program);

    let mut base_by_full: BTreeMap<(String, String, String), BaseRegistryEntry<'_>> = BTreeMap::new();
    let mut base_by_class: BTreeMap<(String, String), BaseRegistryEntry<'_>> = BTreeMap::new();
    let mut base_by_name: BTreeMap<(String, String), BaseRegistryEntry<'_>> = BTreeMap::new();

    if let Some(ref b_ir) = base_ir {
        for br in b_ir {
            let res = cached_proof(&mut proofs, br);
            base_by_full.insert((br.path.clone(), br.registry_name.clone(), br.remove_method.method_name.clone()), (br, res.clone()));
            base_by_class.entry((br.path.clone(), br.registry_name.clone())).or_insert((br, res.clone()));
            base_by_name.entry((br.registry_name.clone(), br.remove_method.method_name.clone())).or_insert((br, res));
        }
    }

    let mut used_ids = BTreeSet::new();
    let mut cases = Vec::new();
    for reg in head_ir.iter() {
        let base_match = base_by_full
            .get(&(reg.path.clone(), reg.registry_name.clone(), reg.remove_method.method_name.clone()))
            .or_else(|| base_by_class.get(&(reg.path.clone(), reg.registry_name.clone())))
            .or_else(|| base_by_name.get(&(reg.registry_name.clone(), reg.remove_method.method_name.clone())));
        cases.push(build_case(cached_proof(&mut proofs, reg), reg, base.is_some(), base_match, &mut used_ids));
    }

    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

fn build_case(
    result: Result<RemovalProof, String>,
    reg: &HandleRegistryIr,
    has_base: bool,
    base_match: Option<&BaseRegistryEntry<'_>>,
    used_ids: &mut BTreeSet<String>,
) -> StudyCase {
    let base_id = format!("removal:{}:{}:{}", reg.path, reg.registry_name, reg.remove_method.method_name);
    let mut id = base_id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{base_id}-{suffix}");
        suffix += 1;
    }

    let title = format!("Stale removal identity: `{}.{}` (`{}`)", reg.registry_name, reg.remove_method.method_name, reg.store_name);
    let sites = collect_sites(reg);

    match result {
        Err(reason) => build_unknown_case(id, title, reg, reason, sites),
        Ok(proof) => build_proved_case(id, title, reg, &proof, has_base, base_match, sites),
    }
}

fn build_proved_case(
    id: String,
    title: String,
    reg: &HandleRegistryIr,
    proof: &RemovalProof,
    has_base: bool,
    base_match: Option<&BaseRegistryEntry<'_>>,
    sites: Vec<StudySite>,
) -> StudyCase {
    let status = if proof.has_bug() { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };
    let build_name = reg.build_method.as_deref().unwrap_or("build");
    let remove_name = reg.remove_method.method_name.as_str();
    let (diff_note, replay_note) = compute_diff_contrast(has_base, base_match, reg, proof, build_name, remove_name);

    let headline = if proof.has_bug() {
        if proof.wrong_deletes == 0 {
            format!(
                "`{}.{}` fires stale effects on {}/{} removals ({} redundant destroys, {} false notifications, 0 wrong map deletes; {}/{} live + {}/{} empty controls clean).",
                reg.registry_name,
                remove_name,
                proof.wrong_removals,
                proof.total_removals,
                proof.wrong_destroys,
                proof.wrong_notifies,
                proof.live_controls_clean,
                proof.live_controls,
                proof.empty_controls_clean,
                proof.empty_controls,
            )
        } else {
            format!(
                "`{}.{}` violates handle identity on {}/{} removals ({} wrong map deletes, {} redundant destroys, {} false notifications; {}/{} live + {}/{} empty controls clean).",
                reg.registry_name,
                remove_name,
                proof.wrong_removals,
                proof.total_removals,
                proof.wrong_deletes,
                proof.wrong_destroys,
                proof.wrong_notifies,
                proof.live_controls_clean,
                proof.live_controls,
                proof.empty_controls_clean,
                proof.empty_controls,
            )
        }
    } else {
        format!(
            "`{}.{}` satisfies handle-identity removal on all {}/{} removals (0/{} violations; {} live + {} empty + {} displaced removals clean).",
            reg.registry_name,
            remove_name,
            proof.total_removals,
            proof.total_removals,
            proof.total_removals,
            proof.live_controls,
            proof.empty_controls,
            proof.displaced_removals,
        )
    };

    let protocol_label = reg.subscriber_protocol.as_ref().map_or_else(|| "none".to_string(), |(n, a, r)| format!("{n} ('{a}' / '{r}')"));

    let mut summary_metrics = vec![
        ("Wrong removals".to_string(), format!("{}/{}", proof.wrong_removals, proof.total_removals)),
        ("Displaced removals".to_string(), proof.displaced_removals.to_string()),
        ("Wrong map deletes".to_string(), proof.wrong_deletes.to_string()),
        ("Redundant destroys".to_string(), proof.wrong_destroys.to_string()),
        ("False notifications".to_string(), proof.wrong_notifies.to_string()),
        ("Live controls clean".to_string(), format!("{}/{}", proof.live_controls_clean, proof.live_controls)),
        ("Empty controls clean".to_string(), format!("{}/{}", proof.empty_controls_clean, proof.empty_controls)),
        ("States explored".to_string(), format!("{}/{}", proof.states_explored, MAX_STATES)),
        ("Backing store".to_string(), format!("{} ({})", reg.store_name, reg.store_kind.label())),
        ("Subscriber protocol".to_string(), protocol_label),
    ];
    if let Some(ref note) = diff_note {
        summary_metrics.push(("Diff contrast".to_string(), note.clone()));
    }

    let input = if let Some(ref w) = proof.shortest_witness {
        format_trace(&w.trace, build_name, remove_name)
    } else {
        format!(
            "<= {MAX_KEYS} keys · <= {MAX_CALLS} calls · <= {MAX_HANDLES} handles · {} removals ({} live + {} empty + {} displaced)",
            proof.total_removals, proof.live_controls, proof.empty_controls, proof.displaced_removals
        )
    };

    let mut observations = Vec::new();
    if let Some(ref w) = proof.shortest_witness {
        let trace_str = format_trace(&w.trace, build_name, remove_name);
        let fired = if w.fired_effects.is_empty() { "no effects".to_string() } else { w.fired_effects.join(", ") };
        let expected = if w.expected_effects.is_empty() { "no effects".to_string() } else { w.expected_effects.join(", ") };
        let ref_slot = w.live_after_ref.map_or_else(|| "empty".to_string(), handle_name);
        let impl_slot = w.live_after_impl.map_or_else(|| "empty".to_string(), handle_name);
        observations.push(format!(
            "Shortest witness ({} calls): {trace_str} -> reference map retains {ref_slot} (expected: {expected}); implementation fires [{fired}] and leaves slot {impl_slot}.",
            w.trace.len(),
        ));
    }

    if let Some(ref wd) = proof.first_wrong_delete_witness {
        let trace_str = format_trace(&wd.trace, build_name, remove_name);
        let displaced_live = wd.live_before.map_or_else(|| "none".to_string(), handle_name);
        observations.push(format!(
            "Wrong map deletion witness: {trace_str} deletes live replacement {displaced_live} when removing stale handle {}.",
            handle_name(wd.target_handle)
        ));
    }

    let controls_clean = proof.live_controls_clean + proof.empty_controls_clean;
    let controls_total = proof.live_controls + proof.empty_controls;
    observations.push(format!(
        "Controls: {controls_clean}/{controls_total} clean ({}/{} live handle + {}/{} empty slot); {} displaced removals ({} clean, {} wrong).",
        proof.live_controls_clean,
        proof.live_controls,
        proof.empty_controls_clean,
        proof.empty_controls,
        proof.displaced_removals,
        proof.displaced_clean,
        proof.displaced_removals.saturating_sub(proof.displaced_clean),
    ));

    let guard_summary = reg
        .remove_method
        .effects
        .iter()
        .map(|eff| format!("{} under [{}]", effect_label(&eff.kind), eff.guard.display()))
        .collect::<Vec<_>>()
        .join("; ");
    observations.push(format!("Dominating guards in `{remove_name}`: {guard_summary}."));

    if let Some(ref note) = diff_note {
        observations.push(format!("Diff contrast vs base: {note}."));
    }
    if let Some(ref replay) = replay_note {
        observations.push(replay.clone());
    }

    let assumptions = vec![
        format!(
            "Keyed handle store `{}` (`{}`) is encapsulated within `{}`; handle key `{}` is immutable after allocation.",
            reg.store_name,
            reg.store_kind.label(),
            reg.registry_name,
            reg.key_field
        ),
        "Synchronous handle-history semantics; handle destructors do not reentrantly mutate the registry store.".to_string(),
        "Identity contract: removal effects (destroy, store delete, subscriber removal notification) fire iff `store.get(handle.key) === handle`."
            .to_string(),
    ];

    let coverage = format!(
        "exhaustive BFS across {} prefix states and {} legal removals (bounds: <= {MAX_KEYS} keys, <= {MAX_CALLS} calls, <= {MAX_HANDLES} handles, <= {MAX_STATES} states)",
        proof.states_explored, proof.total_removals
    );

    StudyCase {
        study: "removal".to_string(),
        id,
        title,
        headline,
        status,
        scope: format!("<= {MAX_KEYS} keys · <= {MAX_CALLS} calls · <= {MAX_HANDLES} handles · <= {MAX_STATES} states"),
        assumptions,
        source_digests: reg.source_digests.clone(),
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

fn build_unknown_case(id: String, title: String, reg: &HandleRegistryIr, reason: String, sites: Vec<StudySite>) -> StudyCase {
    StudyCase {
        study: "removal".to_string(),
        id,
        title,
        headline: format!("Stale removal identity for `{}.{}` is unknown: {reason}.", reg.registry_name, reg.remove_method.method_name),
        status: StudyStatus::Unknown,
        scope: format!("<= {MAX_KEYS} keys · <= {MAX_CALLS} calls · <= {MAX_HANDLES} handles · <= {MAX_STATES} states"),
        assumptions: vec![
            "Identity proof requires an encapsulated Map/Record store, immutable handle key, non-reentrant destructor, lowerable guards, and a matching add/remove subscriber protocol."
                .to_string(),
        ],
        source_digests: reg.source_digests.clone(),
        sites,
        summary_metrics: vec![
            ("Status".to_string(), "unknown".to_string()),
            ("Backing store".to_string(), format!("{} ({})", reg.store_name, reg.store_kind.label())),
            ("Key field".to_string(), reg.key_field.clone()),
        ],
        input: String::new(),
        observations: vec![format!("Removal identity proof blocked: {reason}.")],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "unknown (soundness precondition or scope bound unsatisfied)".to_string(),
        unknown_reason: Some(reason),
    }
}

fn compute_diff_contrast(
    has_base: bool,
    base_match: Option<&BaseRegistryEntry<'_>>,
    head_reg: &HandleRegistryIr,
    head_proof: &RemovalProof,
    build_name: &str,
    remove_name: &str,
) -> (Option<String>, Option<String>) {
    if !has_base {
        return (None, None);
    }
    let Some((base_reg, base_res)) = base_match else {
        return (Some(format!("new in head ({}/{} wrong removals)", head_proof.wrong_removals, head_proof.total_removals)), None);
    };
    let Ok(base_proof) = base_res else {
        return (Some(format!("base unknown -> head {}/{} wrong removals", head_proof.wrong_removals, head_proof.total_removals)), None);
    };

    match (base_proof.has_bug(), head_proof.has_bug()) {
        (true, false) => {
            let note = format!(
                "fixed: {}/{} -> {}/{} wrong removals ({} -> 0 redundant destroys, {} -> 0 false notifications, {} -> 0 wrong map deletes)",
                base_proof.wrong_removals,
                base_proof.total_removals,
                head_proof.wrong_removals,
                head_proof.total_removals,
                base_proof.wrong_destroys,
                base_proof.wrong_notifies,
                base_proof.wrong_deletes,
            );
            let replay = base_proof.shortest_witness.as_ref().and_then(|bw| {
                let head_replay = replay_witness(head_reg, bw).ok()?;
                let trace_str = format_trace(&bw.trace, build_name, remove_name);
                let base_fired = if bw.fired_effects.is_empty() { "no effects".to_string() } else { bw.fired_effects.join(", ") };
                let head_fired =
                    if head_replay.fired_effects.is_empty() { "no effects".to_string() } else { head_replay.fired_effects.join(", ") };
                let retained = head_replay.live_after_impl.map_or_else(|| "empty".to_string(), handle_name);
                Some(format!(
                    "Witness replay on {trace_str}: base fired [{base_fired}], head fires [{head_fired}] (map retains {retained})."
                ))
            });
            (Some(note), replay)
        }
        (false, true) => {
            let note = format!(
                "regression: 0/{} -> {}/{} wrong removals (0 -> {} redundant destroys, 0 -> {} false notifications, 0 -> {} wrong map deletes)",
                base_proof.total_removals,
                head_proof.wrong_removals,
                head_proof.total_removals,
                head_proof.wrong_destroys,
                head_proof.wrong_notifies,
                head_proof.wrong_deletes,
            );
            let replay = head_proof.shortest_witness.as_ref().and_then(|hw| {
                let base_replay = replay_witness(base_reg, hw).ok()?;
                let trace_str = format_trace(&hw.trace, build_name, remove_name);
                let base_fired =
                    if base_replay.fired_effects.is_empty() { "no effects".to_string() } else { base_replay.fired_effects.join(", ") };
                let head_fired = if hw.fired_effects.is_empty() { "no effects".to_string() } else { hw.fired_effects.join(", ") };
                Some(format!("Witness replay on {trace_str}: base fired [{base_fired}], head fires [{head_fired}]."))
            });
            (Some(note), replay)
        }
        (true, true) => {
            let note = format!(
                "still broken: {}/{} -> {}/{} wrong removals ({} -> {} wrong map deletes)",
                base_proof.wrong_removals,
                base_proof.total_removals,
                head_proof.wrong_removals,
                head_proof.total_removals,
                base_proof.wrong_deletes,
                head_proof.wrong_deletes,
            );
            (Some(note), None)
        }
        (false, false) => (Some(format!("clean in both base and head (0/{})", head_proof.total_removals)), None),
    }
}

// ---------------------------------------------------------------------------
// Formatting & Site Helpers
// ---------------------------------------------------------------------------

fn handle_name(id: usize) -> String {
    if id < 26 { ((b'A' + id as u8) as char).to_string() } else { format!("H{id}") }
}

fn format_trace(trace: &[HistoryAction], build_name: &str, remove_name: &str) -> String {
    let items: Vec<String> = trace
        .iter()
        .map(|a| match a {
            HistoryAction::Build { key, returned_handle } => format!("{build_name}(k{key}) -> {}", handle_name(*returned_handle)),
            HistoryAction::Remove { handle, .. } => format!("{remove_name}({})", handle_name(*handle)),
        })
        .collect();
    format!("[{}]", items.join(", "))
}

fn effect_label(kind: &RemovalEffectKind) -> String {
    match kind {
        RemovalEffectKind::Destroy { method_name, receiver } => format!("destroy({}.{})", receiver.label(), method_name),
        RemovalEffectKind::StoreDelete => "store.delete".to_string(),
        RemovalEffectKind::Notify { notifier, event_tag, payload_target } => {
            format!("{notifier}('{event_tag}', {})", payload_target.label())
        }
    }
}

fn collect_sites(reg: &HandleRegistryIr) -> Vec<StudySite> {
    let mut sites = Vec::new();
    for s in &reg.extra_sites {
        let converted = s.clone();
        if !sites.iter().any(|x: &StudySite| {
            x.path == converted.path && x.line == converted.line && x.column == converted.column && x.label == converted.label
        }) {
            sites.push(converted);
        }
    }
    sites
}

// ---------------------------------------------------------------------------
// Unit Tests (Pure Rust BFS Prover Verification)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_site(label: &str) -> StudySite {
        StudySite { path: "src/cache.ts".to_string(), line: 10, column: 2, label: label.to_string(), excerpt: label.to_string() }
    }

    fn mk_registry(destroy_guard: GuardExpr, delete_guard: GuardExpr, notify_guard: GuardExpr) -> HandleRegistryIr {
        HandleRegistryIr {
            path: "src/cache.ts".to_string(),
            registry_name: "HandleCache".to_string(),
            store_name: "this.#store".to_string(),
            store_kind: StoreBackingKind::Map,
            key_field: "hash".to_string(),
            build_method: Some("build".into()),
            remove_method: RemoveMethodIr {
                method_name: "remove".to_string(),
                effects: vec![
                    RemovalEffectIr {
                        kind: RemovalEffectKind::Destroy { method_name: "destroy".to_string(), receiver: EffectTarget::HandleArg },
                        guard: destroy_guard,
                        site: mk_site("destroy"),
                    },
                    RemovalEffectIr { kind: RemovalEffectKind::StoreDelete, guard: delete_guard, site: mk_site("delete") },
                    RemovalEffectIr {
                        kind: RemovalEffectKind::Notify {
                            notifier: "notify".to_string(),
                            event_tag: "removed".to_string(),
                            payload_target: EffectTarget::HandleArg,
                        },
                        guard: notify_guard,
                        site: mk_site("notify removed"),
                    },
                ],
            },
            subscriber_protocol: Some(("notify".to_string(), "added".to_string(), "removed".to_string())),
            blocking_reasons: Vec::new(),
            source_digests: vec![("src/cache.ts".to_string(), "fnv1a:0000000000000000".to_string())],
            extra_sites: Vec::new(),
        }
    }

    #[test]
    fn displaced_removal_proves_exact_124_of_866_with_zero_wrong_deletes() {
        let parent = mk_registry(
            GuardExpr::SlotPresent,
            GuardExpr::And(Box::new(GuardExpr::SlotPresent), Box::new(GuardExpr::IdentityMatch)),
            GuardExpr::SlotPresent,
        );
        let proof = prove_registry(&parent).expect("parent proof");
        assert_eq!(proof.total_removals, 866);
        assert_eq!(proof.live_controls, 438);
        assert_eq!(proof.empty_controls, 304);
        assert_eq!(proof.displaced_removals, 124);
        assert_eq!(proof.live_controls_clean, 438);
        assert_eq!(proof.empty_controls_clean, 304);
        assert_eq!(proof.displaced_clean, 0);
        assert_eq!(proof.wrong_removals, 124);
        assert_eq!(proof.wrong_destroys, 124);
        assert_eq!(proof.wrong_deletes, 0);
        assert_eq!(proof.wrong_notifies, 124);
        assert_eq!(proof.missed_effects, 0);
        assert!(proof.states_explored <= MAX_STATES);

        let w = proof.shortest_witness.expect("shortest witness");
        assert_eq!(format_trace(&w.trace, "build", "remove"), "[build(k0) -> A, remove(A), build(k0) -> B, remove(A)]");
        assert_eq!(w.live_after_ref, Some(1));
        assert_eq!(w.live_after_impl, Some(1));
        assert!(w.wrong_destroy && !w.wrong_delete && w.wrong_notify);
    }

    #[test]
    fn identity_guarded_removal_proves_exact_0_of_866_exhaustive() {
        let fixed = mk_registry(GuardExpr::IdentityMatch, GuardExpr::IdentityMatch, GuardExpr::IdentityMatch);
        let proof = prove_registry(&fixed).expect("fixed proof");
        assert_eq!(proof.total_removals, 866);
        assert_eq!(proof.live_controls_clean, 438);
        assert_eq!(proof.empty_controls_clean, 304);
        assert_eq!(proof.displaced_clean, 124);
        assert_eq!(proof.wrong_removals, 0);
        assert_eq!(proof.wrong_destroys, 0);
        assert_eq!(proof.wrong_deletes, 0);
        assert_eq!(proof.wrong_notifies, 0);
        assert!(proof.shortest_witness.is_none());
    }

    #[test]
    fn presence_only_guard_proves_124_wrong_map_deletes() {
        let presence_only = mk_registry(GuardExpr::SlotPresent, GuardExpr::SlotPresent, GuardExpr::SlotPresent);
        let proof = prove_registry(&presence_only).expect("presence-only proof");
        assert_eq!(proof.total_removals, 866);
        assert_eq!(proof.wrong_removals, 124);
        assert_eq!(proof.wrong_destroys, 124);
        assert_eq!(proof.wrong_deletes, 124);
        assert_eq!(proof.wrong_notifies, 124);
        let w = proof.first_wrong_delete_witness.expect("wrong delete witness");
        assert_eq!(w.live_after_ref, Some(1));
        assert_eq!(w.live_after_impl, None);
    }
}
