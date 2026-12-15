//! Compare the first source to abort at return and after each possible future transition.

use super::order_flow::{self, Action, Call, Kind, Trace, Value};
use super::{StudyCase, StudySite, StudyStatus};
use crate::flow::observe::ResolvedTarget;
use crate::model::{BinOp, FunctionId, Local, Op, Program};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum InitialCheck {
    None,
    ChecksAbortedAndStops,
    ChecksAbortedWithoutStopping,
    InvertedCheck,
}

struct Composition {
    name: String,
    path: String,
    sites: Vec<StudySite>,
    check: Result<InitialCheck, &'static str>,
}

fn native_parameter(p: &Program, id: FunctionId, local: Local, array: bool) -> bool {
    let Some(param) = p.function(id).params.get(local as usize) else { return false };
    param.default.is_none()
        && matches!(
            (array, param.type_text.as_deref()),
            (_, None)
                | (false, Some("AbortSignal"))
                | (true, Some("AbortSignal[]" | "readonlyAbortSignal[]" | "Array<AbortSignal>" | "ReadonlyArray<AbortSignal>"))
        )
}

fn aborted(t: &Trace, v: Value) -> Option<(Value, bool)> {
    match t.kind(v) {
        Kind::Field(base, "aborted") => Some((base, true)),
        Kind::Not(inner) => aborted(t, inner).map(|(item, positive)| (item, !positive)),
        Kind::Binary(BinOp::Eq | BinOp::StrictEq, a, b) => {
            let (item, positive) = aborted(t, a)?;
            Some((item, positive == t.bool_value(b)?))
        }
        _ => None,
    }
}

fn controller(c: &Call) -> bool {
    matches!(c.binding, ResolvedTarget::Global { name: "AbortController", constructor: true }) && c.args.is_empty()
}

fn incoming(t: &Trace, at: usize, arg: Value) -> bool {
    let (source, array) = match t.elements(arg) {
        [] => (arg, true),
        [item] => (*item, false),
        _ => return false,
    };
    match t.kind(source) {
        Kind::Binding(id, local) if native_parameter(t.p, id, local, array) => {
            for (i, event) in t.events[..at].iter().enumerate() {
                if let Action::Branch { value, .. } = event.action
                    && aborted(t, value).is_some_and(|(item, _)| t.same(item, source))
                    && !t
                        .calls(i + 1..at)
                        .any(|(_, c)| c.callee.is_some_and(|v| matches!(t.kind(v), Kind::Binding(owner, _) if owner == id)))
                {
                    return false;
                }
            }
            true
        }
        Kind::Field(base, "signal") if t.origin(base).is_some_and(|(_, c)| controller(c)) => {
            t.calls(0..at).any(|(_, c)| c.receiver == Some(base) && c.name == "abort")
        }
        Kind::Call(i) if !array => t.events[i]
            .call()
            .is_some_and(|c| c.name == "abort" && c.receiver.is_some_and(|v| matches!(t.kind(v), Kind::Global("AbortSignal")))),
        _ => false,
    }
}

type Callers = BTreeMap<FunctionId, Vec<FunctionId>>;

fn reachable(t: &Trace, id: FunctionId, inputs: Value, callers: &Callers) -> bool {
    let Some(local) = t.p.function(id).params.iter().enumerate().find_map(|(index, _)| {
        let local = index as Local;
        let param = t.parameter(id, local)?;
        (t.depends_on(inputs, param, t.events.len()) && native_parameter(t.p, id, local, true)).then_some(local)
    }) else {
        return false;
    };
    if !t.p.function(id).exported_as.is_empty() {
        return true;
    }
    let mut pending = callers[&id].clone();
    let mut seen = BTreeSet::new();
    while let Some(parent) = pending.pop() {
        if !seen.insert(parent) {
            continue;
        }
        if t.p.function(parent).exported_as.is_empty() {
            pending.extend(&callers[&parent]);
            continue;
        }
        let mut caller = Trace::lifecycle(t.p);
        let run = caller.run_until(parent, id);
        if caller
            .calls(run.events)
            .any(|(i, c)| c.target == Some(id) && c.args.get(local as usize).is_some_and(|&v| incoming(&caller, i, v)))
        {
            return true;
        }
    }
    false
}

fn forwards(t: &Trace, handler: FunctionId, sink: Value) -> bool {
    if t.p.function(handler).is_async {
        return false;
    }
    let mut delivery = t.clone();
    let run = delivery.run(handler, None, &[]);
    let mut sent = false;
    for (i, c) in delivery.calls(run.events.clone()) {
        if c.receiver == Some(sink) && c.name == "abort" {
            if delivery.events[i].guards.iter().any(|&(v, _)| delivery.bool_value(v).is_none()) {
                return false;
            }
            sent = true;
        } else if c.target.is_none()
            && !matches!(c.api(), Some("removeEventListener" | "unsubscribe" | "clearTimeout" | "forEach"))
            && !matches!(c.binding, ResolvedTarget::Global { name: "Error", constructor: true })
        {
            return false;
        }
    }
    sent && delivery.awaits(run.events).next().is_none()
}

fn initial_check(t: &Trace, at: usize, item: Value, handler: FunctionId, sink: Value) -> Option<InitialCheck> {
    let registration = &t.events[at];
    // A negated condition can place the registration ahead of the forwarder in block order.
    for (i, call) in t.calls(0..t.events.len()) {
        let direct = call.target == Some(handler) || (call.name == "abort" && call.receiver == Some(sink));
        let bound = call.name == "call" && call.receiver.and_then(|v| t.closure(v)) == Some(handler);
        if !direct && !bound {
            continue;
        }
        if bound && !call.args.first().is_some_and(|&v| t.same(v, item)) {
            return None;
        }
        let forward = &t.events[i];
        for branch in t.events[..i.min(at)].iter().rev() {
            let Action::Branch { value, then, otherwise } = branch.action else { continue };
            let Some((source, positive)) = aborted(t, value) else { continue };
            let taken = forward.on_edge(branch, then);
            if !taken && !forward.on_edge(branch, otherwise) {
                continue;
            }
            if !t.same(item, source) {
                return None;
            }
            return Some(if taken != positive {
                InitialCheck::InvertedCheck
            } else if registration.guards.iter().any(|&(v, _)| aborted(t, v).is_some_and(|(s, _)| t.same(s, item))) {
                InitialCheck::ChecksAbortedAndStops
            } else {
                InitialCheck::ChecksAbortedWithoutStopping
            });
        }
        return None;
    }
    if t.events.iter().any(|e| matches!(e.action, Action::Branch { value, .. } if aborted(t, value).is_some())) {
        return None;
    }
    Some(InitialCheck::None)
}

fn supported_setup(c: &Call) -> bool {
    const OPERATIONS: &[&str] = &[
        "abort",
        "call",
        "filter",
        "forEach",
        "addEventListener",
        "subscribe",
        "setTimeout",
        "clearTimeout",
        "removeEventListener",
        "unsubscribe",
    ];
    c.target.is_some() || controller(c) || c.api().is_some_and(|api| OPERATIONS.contains(&api))
}

fn composition(t: &Trace, root: FunctionId, callers: &Callers, at: usize, call: &Call) -> Option<Composition> {
    let item = call.receiver?;
    let Kind::Element(inputs) = t.kind(item) else { return None };
    let native = call.name == "addEventListener" && matches!(t.kind(*call.args.first()?), Kind::Text("abort"));
    if !native
        && (call.name != "subscribe" || t.calls(0..t.events.len()).any(|(_, c)| c.receiver == Some(item) && c.name == "addEventListener"))
    {
        return None;
    }
    let returned = t.events.iter().find_map(|e| {
        if e.depth() == 0
            && let Action::Exit(Some(v)) = e.action
            && let Kind::Field(base, "signal") = t.kind(v)
        {
            return Some((e, base));
        }
        None
    });
    // The function allocating the output owns the composition, even when its caller supplies another controller.
    if let Some((_, sink)) = returned
        && let Some((i, _)) = t.origin(sink)
        && t.events[i].id() != root
    {
        return None;
    }
    let registration = &t.events[at];
    let mut sites = vec![registration.site(t.p, "Register the abort listener")];
    if t.p.calls.functions[registration.id()].0 != t.p.calls.functions[root].0 {
        sites.insert(0, registration.root_site(t.p, "Subscribe to each source"));
    }
    let check = (|| {
        if !native {
            return Err("A custom subscription may replay a prior abort");
        }
        let (output, sink) = returned.ok_or("No direct return of the fresh controller's signal")?;
        sites.push(output.site(t.p, "Observe the composed signal"));
        if !reachable(t, root, inputs, callers) {
            return Err("No proven incoming path for an already-aborted native signal");
        }
        if !t.origin(sink).is_some_and(|(_, c)| controller(c))
            || t.p.function(root).is_async
            || t.awaits(0..t.events.len()).next().is_some()
            || !t.calls(0..t.events.len()).all(|(_, c)| supported_setup(c))
        {
            return Err("Custom controller or unsupported effect before registration");
        }
        let handler = call
            .args
            .get(1)
            .and_then(|v| t.closure(*v))
            .filter(|&id| forwards(t, id, sink))
            .ok_or("Cannot prove synchronous forwarding to the same controller")?;
        initial_check(t, at, item, handler, sink).ok_or("Unsupported control flow before registration")
    })();
    Some(Composition {
        name: order_flow::name(t.p, root).into(),
        path: t.p.files[t.p.calls.functions[root].0].path.to_string(),
        sites,
        check,
    })
}

fn extract_program(p: &Program) -> Vec<Composition> {
    let seeds = order_flow::method_users(p, &["addEventListener", "subscribe"]).collect();
    let mut callers = order_flow::callers_of(p, seeds);
    // A forEach callback has a lexical parent but no direct call edge.
    let parents = callers.keys().filter_map(|&id| order_flow::parent(p, id)).collect();
    callers.extend(order_flow::callers_of(p, parents));
    let mut result = Vec::new();
    for &root in callers.keys() {
        let (file, index) = p.calls.functions[root];
        let Some(body) = &p.files[file].flows[index] else { continue };
        if !body.ops.iter().any(|op| matches!(op, Op::Call { new: true, .. })) {
            continue;
        }
        let mut trace = Trace::for_each(p);
        let run = trace.run(root, None, &[]);
        for (i, c) in trace.calls(run.events) {
            if matches!(c.name, "addEventListener" | "subscribe")
                && let Some(helper) = composition(&trace, root, &callers, i, c)
            {
                result.push(helper);
            }
        }
    }
    result
}

#[derive(Default, Serialize)]
struct Proof {
    total_histories: usize,
    failing_histories: usize,
    witness: Option<Witness>,
}

#[derive(Serialize)]
struct Witness {
    initially_aborted: Vec<bool>,
    future_events: Vec<usize>,
    expected_owner: Option<usize>,
    actual_owner: Option<usize>,
}

fn prove(check: InitialCheck) -> Proof {
    let mut proof = Proof::default();
    for count in 1..=2 {
        for mask in 0..1 << count {
            let initial: Vec<_> = (0..count).map(|i| mask & (1 << i) != 0).collect();
            // The only ordered subsets of two sources, shortest first. Each source can fire once.
            for events in [&[][..], &[0], &[1], &[0, 1], &[1, 0]] {
                if events.iter().all(|&i| initial.get(i) == Some(&false)) {
                    proof.total_histories += 1;
                    if let Some(witness) = replay(check, &initial, events) {
                        proof.failing_histories += 1;
                        proof.witness.get_or_insert(witness);
                    }
                }
            }
        }
    }
    proof
}

fn replay(check: InitialCheck, initial: &[bool], events: &[usize]) -> Option<Witness> {
    let mut listening = [false; 2];
    let mut actual = None;
    for (i, &aborted) in initial.iter().enumerate() {
        let forward = match check {
            InitialCheck::None => false,
            InitialCheck::ChecksAbortedAndStops | InitialCheck::ChecksAbortedWithoutStopping => aborted,
            InitialCheck::InvertedCheck => !aborted,
        };
        if forward {
            actual.get_or_insert(i);
            if check != InitialCheck::ChecksAbortedWithoutStopping {
                break;
            }
        } else {
            listening[i] = true;
        }
    }
    let mut expected = initial.iter().position(|&aborted| aborted);
    for step in 0..=events.len() {
        if actual != expected {
            return Some(Witness {
                initially_aborted: initial.to_vec(),
                future_events: events[..step].to_vec(),
                expected_owner: expected,
                actual_owner: actual,
            });
        }
        if let Some(&i) = events.get(step) {
            expected.get_or_insert(i);
            if listening[i] {
                actual.get_or_insert(i);
            }
        }
    }
    None
}

fn study(p: &Program, helper: &Composition, base: Option<InitialCheck>, proofs: &BTreeMap<InitialCheck, Proof>) -> StudyCase {
    let path = &helper.path;
    let mut case = StudyCase {
        study: "missed-abort".into(),
        id: format!("missed-abort:{path}:{}", helper.name),
        title: format!("AbortSignal composition in {}", helper.name),
        headline: String::new(),
        status: StudyStatus::Unknown,
        scope: "One or two distinct native signals, observed at return and after every ordered subset of future aborts".into(),
        assumptions: vec!["Ordinary Error reasons, no timeout or manual unsubscribe. The first source to abort owns cancellation.".into()],
        source_digests: order_flow::digests(p, &helper.sites),
        sites: helper.sites.clone(),
        summary_metrics: vec![],
        input: String::new(),
        observations: vec![],
        alternatives: vec![],
        interactive: None,
        coverage: String::new(),
        unknown_reason: helper.check.err().map(String::from),
    };
    let Ok(check) = helper.check else { return case };
    let proof = &proofs[&check];
    let mut data = serde_json::json!(proof);
    data["initial_check"] = serde_json::json!(format!("{check:?}"));
    if let Some(previous) = base {
        data["diff_contrast"] =
            serde_json::json!({"base_failing": proofs[&previous].failing_histories, "head_failing": proof.failing_histories});
    }
    case.interactive = Some(data);
    case.coverage = format!("{} / {} histories disagree with the first abort", proof.failing_histories, proof.total_histories);
    case.summary_metrics =
        vec![("histories".into(), proof.total_histories.to_string()), ("failing_histories".into(), proof.failing_histories.to_string())];
    case.status = StudyStatus::ExhaustiveWithinScope;
    case.headline = case.coverage.clone();
    if let Some(w) = &proof.witness {
        case.status = StudyStatus::Witness;
        let (input, outcome) = if w.initially_aborted[0] {
            case.observations.push("An abort listener receives no event for a signal that already aborted.".into());
            ("already-aborted", "returns a live signal instead of an aborted signal")
        } else {
            ("live", "returns an aborted signal instead of a live signal")
        };
        case.input = format!("one {input} input signal, no future events");
        case.headline = format!("{} {outcome} ({})", helper.name, case.coverage);
    }
    case
}

pub fn run(program: &Program, before: Option<&Program>) -> Vec<StudyCase> {
    let helpers = extract_program(program);
    let base = before.map(extract_program).unwrap_or_default();
    let mut proofs = BTreeMap::new();
    for check in helpers.iter().chain(&base).filter_map(|h| h.check.ok()) {
        proofs.entry(check).or_insert_with(|| prove(check));
    }
    let previous: BTreeMap<_, _> = base.iter().map(|h| ((&h.path, &h.name), h.check.ok())).collect();
    helpers
        .iter()
        .map(|helper| {
            let check = previous.get(&(&helper.path, &helper.name)).copied().flatten();
            study(program, helper, check, &proofs)
        })
        .collect()
}
