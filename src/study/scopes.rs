//! Pure Rust Dual-Machine Concurrent Scope Ownership & Predecessor-Chain Prover
//! (`--study scopes`).
//!
//! Replays all `4! × 4! = 576` out-of-order `(entry_order, exit_order)` schedules across
//! 4 concurrent scopes `{A, B, C, D}` over root parent `P` (plus `24` LIFO controls and
//! a nested re-entry control), registers a synthetic cleanup callback after every exit,
//! stops every scope, and compares actual vs specification disposal ownership.

use super::order_flow::{self, Action, Kind, Trace};
use crate::model::{BinOp, FunctionId, Op, Program};
use crate::program::places::Body;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

const ROOT_PARENT: usize = 4;
const TOTAL_SCHEDULES: usize = 576;
const TOTAL_STEPS: usize = 2_304;
const TOTAL_LIFO_CONTROLS: usize = 24;

const SCOPE_LABELS: [&str; 5] = ["A", "B", "C", "D", "P"];

const PREDECESSOR_SPLICE_SNIPPET: &str = "if (activeScope === this) {\n  activeScope = this.prevScope\n} else {\n  let current = activeScope\n  while (current) {\n    if (current.prevScope === this) {\n      current.prevScope = this.prevScope\n      break\n    }\n    current = current.prevScope\n  }\n}\nthis.prevScope = undefined";

const ARRAY_SPLICE_SNIPPET: &str = "const idx = scopeStack.lastIndexOf(this)\nif (idx !== -1) {\n  scopeStack.splice(idx, 1)\n}\nactiveScope = scopeStack[scopeStack.length - 1]";

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum StorageKind {
    PredecessorChain,
    ArrayStack,
}

impl StorageKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::PredecessorChain => "predecessor-pointer chain",
            Self::ArrayStack => "explicit array stack",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum RefCountKind {
    None,
    Guarded,
    UnguardedReentry,
}

impl RefCountKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::None => "none (single-activation)",
            Self::Guarded => "ref-counted (0->1 enter, 1->0 exit)",
            Self::UnguardedReentry => "ref-counted with unguarded re-entry overwrite",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum ExitStrategy {
    UnconditionalRestore,
    SplicePredecessorChain,
    StackTopOnlyGuarded,
    ArrayStackSplice,
    ArrayStackPop,
    ArrayStackTopOnlyGuarded,
    Opaque { reason: String },
}

impl ExitStrategy {
    pub fn id(&self) -> &'static str {
        match self {
            Self::UnconditionalRestore => "unconditional_restore",
            Self::SplicePredecessorChain => "splice_predecessor_chain",
            Self::StackTopOnlyGuarded => "stack_top_only_guarded",
            Self::ArrayStackSplice => "array_stack_splice",
            Self::ArrayStackPop => "array_stack_pop",
            Self::ArrayStackTopOnlyGuarded => "array_stack_top_only_guarded",
            Self::Opaque { .. } => "opaque",
        }
    }

    pub fn label(&self) -> &'static str {
        match self {
            Self::UnconditionalRestore => "unconditional restore (active = this.prev)",
            Self::SplicePredecessorChain => "predecessor-chain splice on non-current exit",
            Self::StackTopOnlyGuarded => "stack-top-only guard (skips non-current unlink)",
            Self::ArrayStackSplice => "array-stack splice by identity",
            Self::ArrayStackPop => "unconditional array stack.pop()",
            Self::ArrayStackTopOnlyGuarded => "array-stack top-only pop guard",
            Self::Opaque { .. } => "opaque external/dynamic restoration",
        }
    }
}

struct ScopeProtocolIr {
    path: String,
    owner_name: String,
    active_var: String,
    enter_name: String,
    exit_name: String,
    storage: StorageKind,
    ref_counted: RefCountKind,
    clears_prev_on_exit: bool,
    exit_strategy: ExitStrategy,
    exit_site: StudySite,
    consumer_name: Option<String>,
    sites: Vec<StudySite>,
    overlap_evidence: Vec<StudySite>,
    source_digests: Vec<(String, String)>,
}

// The same ambient slot may be reached through a getter, an import or a helper parameter.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Ambient {
    source: Body,
    name: String,
}

fn ambient(t: &Trace, v: usize) -> Option<Ambient> {
    let v = t.resolve(v);
    if let Some((file, name)) = t.module_binding(v) {
        return Some(Ambient { source: Body::Module(file), name: name.into() });
    }
    match t.values[v] {
        Kind::Binding(id, local) if Body::Function(id).flow(t.p)?.locals[local as usize].captured => {
            Some(Ambient { source: Body::Function(id), name: t.label(v).into() })
        }
        Kind::Field(base, key) => {
            let mut slot = ambient(t, base)?;
            slot.name.push('.');
            slot.name.push_str(key);
            Some(slot)
        }
        Kind::Indexed(base, _) => ambient(t, base),
        _ => None,
    }
}

impl Ambient {
    fn site(&self, p: &Program) -> Option<StudySite> {
        let file = self.source.file(p);
        let facts = &p.files[file];
        let key = self.name.split('.').next()?;
        let span = match self.source {
            Body::Module(_) => facts.decls.iter().find(|d| d.names.iter().any(|n| n == key))?.span,
            Body::Function(_) => self.source.flow(p)?.locals.iter().find(|l| l.name.is_some_and(|a| facts.atoms[a as usize] == key))?.span,
        };
        Some(order_flow::site(p, file, span, "ambient active-scope binding"))
    }
}

struct Entry {
    id: FunctionId,
    active: Ambient,
    stack: Option<Ambient>,
    previous: Option<String>,
    counter: RefCountKind,
    site: StudySite,
}

fn counter(t: &Trace, owner: usize, op: BinOp) -> Option<usize> {
    t.writes(0..t.events.len()).find_map(|(_, cell, value)| {
        let Kind::Field(base, _) = t.values[cell] else { return None };
        let Kind::Binary(operator, old, delta) = t.values[t.resolve(value)] else { return None };
        (base == owner && operator == op && t.cell(old) == cell && t.number(delta) == Some(1.)).then_some(cell)
    })
}

fn entry(t: &Trace, id: FunctionId, owner: usize) -> Option<Entry> {
    let publish =
        t.writes(0..t.events.len()).filter(|&(_, _, v)| t.resolve(v) == owner).find_map(|(i, cell, _)| Some((i, ambient(t, cell)?)));
    let stack = t.calls(0..t.events.len()).find_map(|(i, call)| {
        if call.name != "push" || t.resolve(*call.args.first()?) != owner {
            return None;
        }
        Some((i, ambient(t, call.receiver?)?))
    });
    let (at, active) = publish.or_else(|| stack.clone())?;
    let previous = t.writes(0..at).find_map(|(_, cell, value)| {
        let Kind::Field(base, key) = t.values[cell] else { return None };
        (base == owner && ambient(t, value).as_ref() == Some(&active)).then(|| key.to_string())
    });
    if previous.is_none() && stack.is_none() {
        return None;
    }
    let counter = match counter(t, owner, BinOp::Add) {
        None => RefCountKind::None,
        Some(cell) if t.events[at].guards.iter().any(|&(v, _)| t.depends_on(v, cell, at)) => RefCountKind::Guarded,
        Some(_) => RefCountKind::UnguardedReentry,
    };
    Some(Entry { id, active, stack: stack.map(|(_, slot)| slot), previous, counter, site: t.events[at].root_site(t.p, "scope activation") })
}

struct Exit {
    id: FunctionId,
    strategy: ExitStrategy,
    clears: bool,
    decrements: bool,
    site: StudySite,
}

fn exit(t: &Trace, id: FunctionId, owner: usize, e: &Entry) -> Option<Exit> {
    let events = 0..t.events.len();
    let guarded = |i: usize| {
        t.events[i].guards.iter().any(|&(v, _)| {
            let Kind::Binary(BinOp::Eq | BinOp::StrictEq | BinOp::NotEq | BinOp::StrictNotEq, a, b) = t.values[v] else { return false };
            [(a, b), (b, a)]
                .into_iter()
                .any(|(a, b)| t.resolve(a) == owner && ambient(t, b).is_some_and(|s| s == e.active || Some(&s) == e.stack.as_ref()))
        })
    };
    let own_link = |v| matches!(t.values[t.cell(v)], Kind::Field(base,key) if base == owner && Some(key) == e.previous.as_deref());
    let (at, strategy) = if let Some(stack) = &e.stack {
        let stack_call = |c: &order_flow::Call| c.receiver.and_then(|v| ambient(t, v)).as_ref() == Some(stack);
        t.calls(events.clone()).find_map(|(i, c)| {
            if !stack_call(c) {
                return None;
            }
            let strategy = match c.name {
                "pop" if guarded(i) => ExitStrategy::ArrayStackTopOnlyGuarded,
                "pop" => ExitStrategy::ArrayStackPop,
                "splice"
                    if t.calls(0..i).any(|(_, find)| {
                        stack_call(find)
                            && matches!(find.name, "lastIndexOf" | "indexOf")
                            && find.args.first().is_some_and(|a| t.resolve(*a) == owner)
                            && c.args.first().is_some_and(|a| t.same(*a, find.result))
                    }) =>
                {
                    ExitStrategy::ArrayStackSplice
                }
                _ => return None,
            };
            Some((i, strategy))
        })?
    } else {
        let (i, _, value) = t.writes(events.clone()).find(|&(_, cell, _)| ambient(t, cell).as_ref() == Some(&e.active))?;
        let strategy = if !own_link(value) {
            if !matches!(t.values[t.resolve(value)], Kind::Call(_) | Kind::Indexed(..)) {
                return None;
            }
            ExitStrategy::Opaque { reason: "external or dynamic predecessor restoration".into() }
        } else if guarded(i)
            && t.writes(events.clone()).any(|(j, cell, v)| {
                matches!(t.values[cell], Kind::Field(base,key) if base != owner && Some(key) == e.previous.as_deref())
                    && own_link(v)
                    && t.events[..j].iter().any(|event| {
                        let Action::Branch { value, .. } = event.action else { return false };
                        matches!(t.values[value],Kind::Binary(BinOp::Eq | BinOp::StrictEq,a,b)
                        if (t.cell(a)==cell && t.resolve(b)==owner) || (t.cell(b)==cell && t.resolve(a)==owner))
                    })
            })
        {
            ExitStrategy::SplicePredecessorChain
        } else if guarded(i) {
            ExitStrategy::StackTopOnlyGuarded
        } else {
            ExitStrategy::UnconditionalRestore
        };
        (i, strategy)
    };
    Some(Exit {
        id,
        strategy,
        clears: t.writes(events).any(|(_, cell, v)| own_link(cell) && t.nullish(v)),
        decrements: counter(t, owner, BinOp::Sub).is_some(),
        site: t.events[at].root_site(t.p, "scope deactivation"),
    })
}

fn owner(t: &Trace, id: FunctionId) -> Option<usize> {
    let body = Body::Function(id).flow(t.p)?;
    let local = if t.p.function(id).class.is_some() {
        body.this()
    } else if body.params > 0 {
        0
    } else {
        return None;
    };
    t.parameter(id, local)
}

fn overlap(p: &Program, enter: FunctionId) -> Vec<StudySite> {
    let mut out = vec![];
    for (id, body) in order_flow::functions(p) {
        if id == enter
            || !p.function(id).calls.iter().any(|c| c.name == order_flow::name(p, enter)) && !p.calls.targets[id].contains(&Some(enter))
        {
            continue;
        }
        if !body.ops.iter().any(|op| matches!(op, Op::Await { .. } | Op::Closure { .. })) {
            continue;
        }
        let mut t = Trace::lifecycle(p);
        let run = t.run(id, None, &[]);
        if let Some((i, _)) = t.calls(run.events).find(|(_, c)| c.target == Some(enter)) {
            out.push(t.events[i].root_site(p, format!("{} defers restoration", order_flow::name(p, id))));
        }
    }
    out
}

fn disposal(p: &Program, class: order_flow::Class, collection: Option<&str>) -> Option<StudySite> {
    for id in order_flow::methods(p, class) {
        let mut t = Trace::lifecycle(p);
        let run = t.run(id, None, &[]);
        let Some(this) = owner(&t, id) else { continue };
        for (i, c) in t.calls(run.events) {
            let item = c.callee.and_then(|v| match t.values[t.resolve(v)] {
                Kind::Element(base) | Kind::Indexed(base, _) => Some(base),
                _ => None,
            });
            let Some(base) = item.or_else(|| c.receiver.filter(|_| c.name == "forEach")) else { continue };
            if matches!(t.values[base],Kind::Field(parent,key) if parent==this && collection.is_none_or(|k| k==key)) {
                return Some(t.events[i].root_site(p, "scope disposal"));
            }
        }
    }
    None
}

fn extract(p: &Program) -> Vec<ScopeProtocolIr> {
    let mut seeds: Vec<_> = order_flow::method_users(p, &["push", "add", "pop", "splice"]).collect();
    let mut getters = BTreeMap::new();
    for (id, b) in order_flow::functions(p) {
        if b.ops.iter().any(|op| matches!(op, Op::StoreOuter { .. })) {
            seeds.push(id);
        } else if b.params == 0
            && b.ops.iter().any(|op| matches!(op, Op::LoadOuter { .. }))
            && !b.ops.iter().any(|op| matches!(op, Op::Call { .. } | Op::Store { .. }))
        {
            let mut t = Trace::lifecycle(p);
            if let Some(v) = t.run(id, None, &[]).result
                && let Some(slot) = ambient(&t, v)
            {
                getters.insert(slot, id);
            }
        }
    }
    use rayon::prelude::*;
    let mut entries = vec![];
    let mut consumers = BTreeMap::new();
    let mut exits = BTreeMap::<_, Vec<_>>::new();
    let candidate_ids: Vec<FunctionId> = order_flow::callers_of(p, seeds)
        .into_keys()
        .filter(|&id| {
            let f = p.function(id);
            f.class.is_some() || !f.params.is_empty()
        })
        .collect();
    let traced: Vec<_> = candidate_ids
        .into_par_iter()
        .map(|id| {
            let f = p.function(id);
            let mut t = Trace::lifecycle(p);
            let run = t.run(id, None, &[]);
            let Some(target) = owner(&t, id) else { return (Vec::new(), None, Vec::new()) };
            let mut local_consumers = Vec::new();
            for (i, c) in t.calls(run.events.clone()) {
                if matches!(c.name, "push" | "add")
                    && let Some(base) = c.receiver
                    && let Kind::Field(active, collection) = t.values[base]
                    && let Some(slot) = ambient(&t, active)
                    && c.args
                        .iter()
                        .any(|a| matches!(t.values[t.resolve(*a)], Kind::Binding(fid, l) if fid == id && (l as usize) < f.params.len()))
                {
                    local_consumers.push((slot, (id, collection, t.events[i].root_site(p, "cleanup registration"))));
                }
            }
            if let Some(e) = entry(&t, id, target) {
                return (local_consumers, Some(e), Vec::new());
            }
            let writes = t.writes(run.events.clone()).filter_map(|(_, cell, _)| ambient(&t, cell));
            let stacks = t.calls(run.events).filter_map(|(_, c)| matches!(c.name, "splice" | "pop").then(|| ambient(&t, c.receiver?))?);
            let local_exits: Vec<_> = writes.chain(stacks).collect::<BTreeSet<_>>().into_iter().map(|slot| (slot, id)).collect();
            (local_consumers, None, local_exits)
        })
        .collect();
    for (local_consumers, maybe_entry, local_exits) in traced {
        for (slot, consumer) in local_consumers {
            consumers.insert(slot, consumer);
        }
        if let Some(e) = maybe_entry {
            entries.push(e);
        }
        for (slot, id) in local_exits {
            exits.entry(slot).or_default().push(id);
        }
    }
    let mut protocols = vec![];
    let mut seen = BTreeSet::new();
    entries.sort_by_key(|e| p.function(e.id).class.is_none());
    for e in entries {
        let registration = consumers.get(&e.active).or_else(|| consumers.get(e.stack.as_ref()?));
        let getter = getters.get(&e.active);
        if registration.is_none() && getter.is_none() {
            continue;
        }
        let class = order_flow::declaring_class(p, e.id);
        let Some(candidates) = exits.get(e.stack.as_ref().unwrap_or(&e.active)) else { continue };
        let Some(x) = candidates.iter().find_map(|&id| {
            if order_flow::declaring_class(p, id) != class {
                return None;
            }
            let mut t = Trace::lifecycle(p);
            t.run(id, None, &[]);
            exit(&t, id, owner(&t, id)?, &e)
        }) else {
            continue;
        };
        let stop = class.and_then(|class| disposal(p, class, registration.map(|r| r.1)));
        if registration.is_none() && stop.is_none() {
            continue;
        }
        if !seen.insert((e.active.clone(), class)) {
            continue;
        }
        let enter_name = order_flow::name(p, e.id).to_string();
        let exit_name = order_flow::name(p, x.id).to_string();
        let owner_name = p.function(e.id).class.clone().unwrap_or_else(|| format!("{enter_name} / {exit_name}"));
        let overlap_evidence = overlap(p, e.id);
        let mut sites: Vec<_> = e.active.site(p).into_iter().collect();
        sites.extend([e.site, x.site.clone()]);
        if let Some((_, _, site)) = registration {
            sites.push(site.clone())
        } else if let Some(&getter) = getter {
            sites.push(order_flow::site(p, p.calls.functions[getter].0, p.function(getter).span, "active scope getter"));
        }
        sites.extend(stop);
        sites.extend(overlap_evidence.iter().cloned());
        protocols.push(ScopeProtocolIr {
            path: p.function_path(e.id).to_string(),
            owner_name,
            active_var: e.active.name,
            enter_name,
            exit_name,
            storage: if e.stack.is_some() { StorageKind::ArrayStack } else { StorageKind::PredecessorChain },
            ref_counted: if e.counter == RefCountKind::Guarded && !x.decrements { RefCountKind::None } else { e.counter },
            clears_prev_on_exit: x.clears,
            exit_strategy: x.strategy,
            exit_site: x.site,
            consumer_name: registration.map(|r| order_flow::name(p, r.0).into()),
            source_digests: order_flow::digests(p, &sites),
            sites,
            overlap_evidence,
        });
    }
    protocols
}

fn scope_name(id: Option<usize>) -> &'static str {
    match id {
        Some(i) if i < SCOPE_LABELS.len() => SCOPE_LABELS[i],
        _ => "undefined",
    }
}

// ---------------------------------------------------------------------------
// Dual-Machine Simulator (Reference Spec vs Extracted Implementation)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct ScopeModel {
    storage: StorageKind,
    strategy: ExitStrategy,
    ref_counted: RefCountKind,
    clears_prev_on_exit: bool,
}

impl ScopeModel {
    fn from_ir(proto: &ScopeProtocolIr) -> Self {
        Self {
            storage: proto.storage,
            strategy: proto.exit_strategy.clone(),
            ref_counted: proto.ref_counted,
            clears_prev_on_exit: proto.clears_prev_on_exit,
        }
    }
}

#[derive(Debug, Clone)]
struct SpecMachine {
    live: Vec<usize>,
    counts: [u32; 5],
}

impl SpecMachine {
    fn new() -> Self {
        let mut counts = [0u32; 5];
        counts[ROOT_PARENT] = 1;
        Self { live: vec![ROOT_PARENT], counts }
    }

    fn enter(&mut self, scope: usize) {
        if self.counts[scope] == 0 {
            self.live.push(scope);
        }
        self.counts[scope] += 1;
    }

    fn exit(&mut self, scope: usize) {
        if self.counts[scope] == 0 {
            return;
        }
        self.counts[scope] -= 1;
        if self.counts[scope] == 0
            && let Some(pos) = self.live.iter().position(|&x| x == scope)
        {
            self.live.remove(pos);
        }
    }

    fn current(&self) -> Option<usize> {
        self.live.last().copied()
    }
}

#[derive(Debug, Clone)]
struct ImplMachine {
    active: Option<usize>,
    prev: [Option<usize>; 5],
    stack: Vec<usize>,
    counts: [u32; 5],
    cleanups: [Vec<usize>; 5],
    orphaned: Vec<usize>,
}

impl ImplMachine {
    fn new() -> Self {
        let mut counts = [0u32; 5];
        counts[ROOT_PARENT] = 1;
        Self {
            active: Some(ROOT_PARENT),
            prev: [None; 5],
            stack: vec![ROOT_PARENT],
            counts,
            cleanups: Default::default(),
            orphaned: Vec::new(),
        }
    }

    fn enter(&mut self, scope: usize, model: &ScopeModel) {
        self.counts[scope] += 1;
        if model.ref_counted == RefCountKind::Guarded && self.counts[scope] > 1 {
            return;
        }
        match model.storage {
            StorageKind::PredecessorChain => {
                self.prev[scope] = self.active;
                self.active = Some(scope);
            }
            StorageKind::ArrayStack => {
                self.stack.push(scope);
                self.active = Some(scope);
            }
        }
    }

    fn exit(&mut self, scope: usize, model: &ScopeModel) {
        if model.ref_counted != RefCountKind::None {
            if self.counts[scope] == 0 {
                return;
            }
            self.counts[scope] -= 1;
            if self.counts[scope] > 0 {
                return;
            }
        }
        match &model.strategy {
            ExitStrategy::UnconditionalRestore => {
                self.active = self.prev[scope];
                if model.clears_prev_on_exit {
                    self.prev[scope] = None;
                }
            }
            ExitStrategy::SplicePredecessorChain => {
                if self.active == Some(scope) {
                    self.active = self.prev[scope];
                } else {
                    let mut cur = self.active;
                    let mut steps = 0usize;
                    while let Some(c) = cur {
                        steps += 1;
                        if steps > 16 {
                            break;
                        }
                        if self.prev[c] == Some(scope) {
                            self.prev[c] = self.prev[scope];
                            break;
                        }
                        cur = self.prev[c];
                    }
                }
                if model.clears_prev_on_exit {
                    self.prev[scope] = None;
                }
            }
            ExitStrategy::StackTopOnlyGuarded => {
                if self.active == Some(scope) {
                    self.active = self.prev[scope];
                    if model.clears_prev_on_exit {
                        self.prev[scope] = None;
                    }
                }
            }
            ExitStrategy::ArrayStackSplice => {
                if let Some(pos) = self.stack.iter().rposition(|&x| x == scope) {
                    self.stack.remove(pos);
                }
                self.active = self.stack.last().copied();
            }
            ExitStrategy::ArrayStackPop => {
                self.stack.pop();
                self.active = self.stack.last().copied();
            }
            ExitStrategy::ArrayStackTopOnlyGuarded => {
                if self.stack.last().copied() == Some(scope) {
                    self.stack.pop();
                }
                self.active = self.stack.last().copied();
            }
            ExitStrategy::Opaque { .. } => {}
        }
    }

    fn register_cleanup(&mut self, cb_id: usize) {
        if let Some(owner) = self.active {
            self.cleanups[owner].push(cb_id);
        } else {
            self.orphaned.push(cb_id);
        }
    }

    fn dispose_all(&self, total_callbacks: usize) -> Vec<Option<usize>> {
        let mut disposed_by = vec![None; total_callbacks];
        for (owner, list) in self.cleanups.iter().enumerate() {
            for &cb_id in list {
                if cb_id < total_callbacks {
                    disposed_by[cb_id] = Some(owner);
                }
            }
        }
        disposed_by
    }

    fn format_chain(&self, model: &ScopeModel) -> String {
        match model.storage {
            StorageKind::ArrayStack => {
                if self.stack.is_empty() {
                    return "[]".to_string();
                }
                let items: Vec<&str> = self.stack.iter().map(|&s| SCOPE_LABELS[s]).collect();
                format!("[{}]", items.join(", "))
            }
            StorageKind::PredecessorChain => {
                let mut nodes = Vec::new();
                let mut cur = self.active;
                let mut seen = [false; 5];
                while let Some(c) = cur {
                    if seen[c] {
                        nodes.push(format!("{}(cycle)", SCOPE_LABELS[c]));
                        break;
                    }
                    seen[c] = true;
                    nodes.push(SCOPE_LABELS[c].to_string());
                    cur = self.prev[c];
                }
                if nodes.is_empty() { "undefined".to_string() } else { nodes.join(" → ") }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Proof Result & Trace Structures
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct TraceStep {
    op: String,
    expected_active: String,
    actual_active: String,
    chain: String,
    cleanup: String,
    mismatch: bool,
}

#[derive(Debug, Clone)]
struct ScenarioTrace {
    id: &'static str,
    label: String,
    breaks: bool,
    quiescence_hidden: bool,
    final_owner: String,
    expected_final: String,
    summary: String,
    steps: Vec<TraceStep>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ReentryOutcome {
    Clean,
    BrokenSelfLink,
    SingleActivationAssumed,
}

impl ReentryOutcome {
    fn label(self) -> &'static str {
        match self {
            Self::Clean => "clean (ref-counted)",
            Self::BrokenSelfLink => "broken (re-entry self-link)",
            Self::SingleActivationAssumed => "clean (sequential single-activation)",
        }
    }
}

#[derive(Debug, Clone)]
pub struct ScopeProof {
    pub total_schedules: usize,
    pub total_steps: usize,
    pub wrong_disposal_schedules: usize,
    pub wrong_intermediate_owners: usize,
    pub wrong_final_owners: usize,
    pub quiescence_hidden_schedules: usize,
    pub lifo_controls_total: usize,
    pub lifo_wrong: usize,
    reentry: ReentryOutcome,
    out_of_order_trace: ScenarioTrace,
    quiescence_trace: ScenarioTrace,
    lifo_trace: ScenarioTrace,
}

impl ScopeProof {
    pub fn has_bug(&self) -> bool {
        self.wrong_disposal_schedules > 0
            || self.wrong_intermediate_owners > 0
            || self.wrong_final_owners > 0
            || self.reentry == ReentryOutcome::BrokenSelfLink
    }
}

fn permutations_4() -> Vec<[usize; 4]> {
    let mut out = Vec::with_capacity(24);
    for a in 0..4 {
        for b in 0..4 {
            if b == a {
                continue;
            }
            for c in 0..4 {
                if c == a || c == b {
                    continue;
                }
                let d = 6 - a - b - c;
                out.push([a, b, c, d]);
            }
        }
    }
    out
}

#[derive(Clone, Copy)]
struct Schedules {
    wrong_disposal_schedules: usize,
    wrong_intermediate_owners: usize,
    wrong_final_owners: usize,
    quiescence_hidden_schedules: usize,
    lifo_wrong: usize,
    first_quiescence_pair: Option<([usize; 4], [usize; 4])>,
}

type ProofCache = BTreeMap<ScopeModel, Schedules>;

fn schedules(model: &ScopeModel) -> Schedules {
    let orders = permutations_4();
    let mut wrong_disposal_schedules = 0usize;
    let mut wrong_intermediate_owners = 0usize;
    let mut wrong_final_owners = 0usize;
    let mut quiescence_hidden_schedules = 0usize;
    let mut lifo_wrong = 0usize;
    let mut first_quiescence_pair: Option<([usize; 4], [usize; 4])> = None;

    for &entry_order in &orders {
        for &exit_order in &orders {
            let is_lifo = exit_order == [entry_order[3], entry_order[2], entry_order[1], entry_order[0]];
            let mut spec = SpecMachine::new();
            let mut imp = ImplMachine::new();

            for &s in &entry_order {
                spec.enter(s);
                imp.enter(s, model);
            }

            let mut expected_owners = [None; 4];
            let mut schedule_wrong_owner = false;
            for (step, &s) in exit_order.iter().enumerate() {
                spec.exit(s);
                imp.exit(s, model);
                let expected = spec.current();
                expected_owners[step] = expected;
                if imp.active != expected {
                    wrong_intermediate_owners += 1;
                    schedule_wrong_owner = true;
                }
                imp.register_cleanup(step);
            }

            let final_matches_p = imp.active == Some(ROOT_PARENT);
            if !final_matches_p {
                wrong_final_owners += 1;
            }

            let disposed_by = imp.dispose_all(4);
            let wrong_disposal = (0..4).any(|cb| disposed_by[cb] != expected_owners[cb]);
            if wrong_disposal {
                wrong_disposal_schedules += 1;
                if final_matches_p {
                    quiescence_hidden_schedules += 1;
                    if first_quiescence_pair.is_none() {
                        first_quiescence_pair = Some((entry_order, exit_order));
                    }
                }
            }
            if is_lifo && (wrong_disposal || schedule_wrong_owner || !final_matches_p) {
                lifo_wrong += 1;
            }
        }
    }

    Schedules {
        wrong_disposal_schedules,
        wrong_intermediate_owners,
        wrong_final_owners,
        quiescence_hidden_schedules,
        lifo_wrong,
        first_quiescence_pair,
    }
}

#[cfg(test)]
fn prove_model(model: &ScopeModel, enter_name: &str, exit_name: &str, consumer_name: &str) -> ScopeProof {
    cached(&mut ProofCache::new(), model, enter_name, exit_name, consumer_name)
}

fn cached(cache: &mut ProofCache, model: &ScopeModel, enter_name: &str, exit_name: &str, consumer_name: &str) -> ScopeProof {
    let Schedules {
        wrong_disposal_schedules,
        wrong_intermediate_owners,
        wrong_final_owners,
        quiescence_hidden_schedules,
        lifo_wrong,
        first_quiescence_pair,
    } = *cache.entry(model.clone()).or_insert_with(|| schedules(model));
    let reentry = check_reentry_control(model);
    let out_of_order_trace = build_two_scope_trace(
        model,
        "out_of_order",
        format!("Out-of-order (A, B → {exit_name}(A))"),
        &[0, 1],
        &[0, 1],
        enter_name,
        exit_name,
        consumer_name,
    );
    let (q_enter, q_exit) = first_quiescence_pair.unwrap_or(([0, 1, 2, 3], [1, 2, 3, 0]));
    let quiescence_trace = build_schedule_trace(
        model,
        "quiescence_hidden",
        "Quiescence-hidden (ends at P)".to_string(),
        &q_enter,
        &q_exit,
        enter_name,
        exit_name,
        consumer_name,
    );
    let lifo_trace = build_two_scope_trace(
        model,
        "lifo_control",
        format!("LIFO control (A, B → {exit_name}(B), {exit_name}(A))"),
        &[0, 1],
        &[1, 0],
        enter_name,
        exit_name,
        consumer_name,
    );

    ScopeProof {
        total_schedules: TOTAL_SCHEDULES,
        total_steps: TOTAL_STEPS,
        wrong_disposal_schedules,
        wrong_intermediate_owners,
        wrong_final_owners,
        quiescence_hidden_schedules,
        lifo_controls_total: TOTAL_LIFO_CONTROLS,
        lifo_wrong,
        reentry,
        out_of_order_trace,
        quiescence_trace,
        lifo_trace,
    }
}

fn check_reentry_control(model: &ScopeModel) -> ReentryOutcome {
    match model.ref_counted {
        RefCountKind::None => {
            // Sequential re-activation control: Enter P -> A -> Exit A -> Enter A -> Exit A.
            let mut imp = ImplMachine::new();
            imp.enter(0, model);
            imp.exit(0, model);
            imp.enter(0, model);
            imp.exit(0, model);
            if imp.active == Some(ROOT_PARENT) { ReentryOutcome::SingleActivationAssumed } else { ReentryOutcome::BrokenSelfLink }
        }
        RefCountKind::Guarded | RefCountKind::UnguardedReentry => {
            // Nested re-entry control: Enter P -> Enter A -> Enter A -> Exit A (still A) -> Exit A (back to P).
            let mut spec = SpecMachine::new();
            let mut imp = ImplMachine::new();
            spec.enter(0);
            imp.enter(0, model);
            spec.enter(0);
            imp.enter(0, model);
            spec.exit(0);
            imp.exit(0, model);
            let mid_ok = imp.active == spec.current();
            spec.exit(0);
            imp.exit(0, model);
            let end_ok = imp.active == spec.current() && imp.active == Some(ROOT_PARENT);
            if mid_ok && end_ok { ReentryOutcome::Clean } else { ReentryOutcome::BrokenSelfLink }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn build_two_scope_trace(
    model: &ScopeModel,
    id: &'static str,
    label: String,
    enter_order: &[usize],
    exit_order: &[usize],
    enter_name: &str,
    exit_name: &str,
    consumer_name: &str,
) -> ScenarioTrace {
    build_schedule_trace(model, id, label, enter_order, exit_order, enter_name, exit_name, consumer_name)
}

#[allow(clippy::too_many_arguments)]
fn build_schedule_trace(
    model: &ScopeModel,
    id: &'static str,
    label: String,
    enter_order: &[usize],
    exit_order: &[usize],
    enter_name: &str,
    exit_name: &str,
    consumer_name: &str,
) -> ScenarioTrace {
    let mut spec = SpecMachine::new();
    let mut imp = ImplMachine::new();
    let mut steps = Vec::new();

    for &s in enter_order {
        spec.enter(s);
        imp.enter(s, model);
    }
    let entered: Vec<&str> = std::iter::once("P").chain(enter_order.iter().map(|&s| SCOPE_LABELS[s])).collect();
    steps.push(TraceStep {
        op: format!("{enter_name}({})", entered.join(" → ")),
        expected_active: scope_name(spec.current()).to_string(),
        actual_active: scope_name(imp.active).to_string(),
        chain: imp.format_chain(model),
        cleanup: "—".to_string(),
        mismatch: imp.active != spec.current(),
    });

    let mut any_mismatch = false;
    let mut first_bad_desc: Option<String> = None;
    for (idx, &s) in exit_order.iter().enumerate() {
        spec.exit(s);
        imp.exit(s, model);
        let expected = spec.current();
        let actual = imp.active;
        let mismatch = actual != expected;
        if mismatch {
            any_mismatch = true;
            if first_bad_desc.is_none() {
                first_bad_desc = Some(format!(
                    "{exit_name}({}) sets active to {} while {} is still live; cb{} attaches to {} instead of {}",
                    SCOPE_LABELS[s],
                    scope_name(actual),
                    scope_name(expected),
                    idx + 1,
                    scope_name(actual),
                    scope_name(expected),
                ));
            }
        }
        imp.register_cleanup(idx);
        let cleanup = if mismatch {
            format!("cb{} → {} (expected {})", idx + 1, scope_name(actual), scope_name(expected))
        } else {
            format!("cb{} → {} (matches)", idx + 1, scope_name(actual))
        };
        steps.push(TraceStep {
            op: format!("{exit_name}({}) + {consumer_name}(cb{})", SCOPE_LABELS[s], idx + 1),
            expected_active: scope_name(expected).to_string(),
            actual_active: scope_name(actual).to_string(),
            chain: imp.format_chain(model),
            cleanup,
            mismatch,
        });
    }

    let final_owner = scope_name(imp.active).to_string();
    let final_is_p = imp.active == Some(ROOT_PARENT);
    let breaks = any_mismatch || !final_is_p;
    let quiescence_hidden = any_mismatch && final_is_p;

    let summary = if quiescence_hidden {
        format!(
            "Final quiescence still returns to P, hiding intermediate corruption: {}.",
            first_bad_desc.unwrap_or_else(|| "a cleanup attached to the wrong owner".to_string())
        )
    } else if breaks {
        format!(
            "{} Final active scope ends at {} instead of P.",
            first_bad_desc.unwrap_or_else(|| "Active scope diverges from live stack.".to_string()),
            final_owner
        )
    } else {
        format!("Every exit preserves the live owner and returns cleanly to P ({} steps matched).", exit_order.len())
    };

    ScenarioTrace { id, label, breaks, quiescence_hidden, final_owner, expected_final: "P".to_string(), summary, steps }
}

// ---------------------------------------------------------------------------
// Public Study Entry Point
// ---------------------------------------------------------------------------

/// Runs the `--study scopes` prover against `head` (and optional `base` for `--diff`).
pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let mut cache = ProofCache::new();
    let head_ir = extract(head);
    if head_ir.is_empty() {
        return Vec::new();
    }

    let base_ir = base.map(extract);
    let mut base_by_key: BTreeMap<(String, String, String), (&ScopeProtocolIr, Option<ScopeProof>)> = BTreeMap::new();
    let mut base_by_var: BTreeMap<(String, String), (&ScopeProtocolIr, Option<ScopeProof>)> = BTreeMap::new();
    if let Some(bir) = &base_ir {
        for bp in bir {
            let bp_proof = prove_if_known(&mut cache, bp);
            base_by_key.insert((bp.path.clone(), bp.owner_name.clone(), bp.active_var.clone()), (bp, bp_proof.clone()));
            base_by_var.insert((bp.path.clone(), bp.active_var.clone()), (bp, bp_proof));
        }
    }

    let mut used_ids = BTreeSet::new();
    let mut cases = Vec::new();
    for proto in &head_ir {
        let proof = prove_if_known(&mut cache, proto);
        let base_match = base_by_key
            .get(&(proto.path.clone(), proto.owner_name.clone(), proto.active_var.clone()))
            .or_else(|| base_by_var.get(&(proto.path.clone(), proto.active_var.clone())));
        cases.push(build_case(&mut cache, proto, proof.as_ref(), base.is_some(), base_match, &mut used_ids));
    }
    cases
}

fn prove_if_known(cache: &mut ProofCache, proto: &ScopeProtocolIr) -> Option<ScopeProof> {
    if matches!(proto.exit_strategy, ExitStrategy::Opaque { .. }) {
        return None;
    }
    let model = ScopeModel::from_ir(proto);
    let consumer = proto.consumer_name.as_deref().unwrap_or("registerCleanup");
    Some(cached(cache, &model, &proto.enter_name, &proto.exit_name, consumer))
}

fn build_case(
    cache: &mut ProofCache,
    proto: &ScopeProtocolIr,
    proof: Option<&ScopeProof>,
    has_base: bool,
    base_match: Option<&(&ScopeProtocolIr, Option<ScopeProof>)>,
    used_ids: &mut BTreeSet<String>,
) -> StudyCase {
    let base_id = format!("scopes:{}:{:05}:{:04}", proto.path, proto.exit_site.line, proto.exit_site.column);
    let mut id = base_id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{base_id}-{suffix}");
        suffix += 1;
    }

    let sites = proto.sites.clone();
    let source_digests = proto.source_digests.clone();

    if let ExitStrategy::Opaque { reason } = &proto.exit_strategy {
        return build_unknown_case(id, proto, reason, sites, source_digests);
    }
    let Some(proof) = proof else {
        return build_unknown_case(id, proto, "scope restoration strategy could not be statically resolved", sites, source_digests);
    };

    let status = if proof.has_bug() { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };
    let diff_note = compute_diff_note(has_base, base_match, proof);
    let is_regression = diff_note.as_deref().is_some_and(|n| n.starts_with("regression:"));

    let raw_headline = match &proto.exit_strategy {
        ExitStrategy::UnconditionalRestore if proof.has_bug() => format!(
            "When A finishes before B, the next cleanup attaches to P even though B is active ({}/{} out-of-order schedules misroute disposal, including {} hidden at quiescence)",
            proof.wrong_disposal_schedules, proof.total_schedules, proof.quiescence_hidden_schedules,
        ),
        ExitStrategy::StackTopOnlyGuarded | ExitStrategy::ArrayStackTopOnlyGuarded if proof.has_bug() => format!(
            "When A finishes before B, skipping non-current unlink leaves A in the chain and resurrects A on B's exit ({}/{} schedules misroute disposal)",
            proof.wrong_disposal_schedules, proof.total_schedules,
        ),
        ExitStrategy::ArrayStackPop if proof.has_bug() => format!(
            "When A finishes before B, unconditional pop drops B and attaches the next cleanup to A ({}/{} schedules misroute disposal, {} hidden at quiescence)",
            proof.wrong_disposal_schedules, proof.total_schedules, proof.quiescence_hidden_schedules,
        ),
        _ if proof.reentry == ReentryOutcome::BrokenSelfLink => format!(
            "Repeated activation of A overwrites its predecessor link with itself and traps active ownership on A ({}/{} out-of-order schedules wrong)",
            proof.wrong_disposal_schedules, proof.total_schedules,
        ),
        ExitStrategy::SplicePredecessorChain => format!(
            "Predecessor-chain splice preserves active ownership across all {} out-of-order schedules (0/{} wrong disposals, {}/{} LIFO controls clean)",
            proof.total_schedules,
            proof.total_schedules,
            proof.lifo_controls_total - proof.lifo_wrong,
            proof.lifo_controls_total,
        ),
        ExitStrategy::ArrayStackSplice => format!(
            "Explicit array-stack splice preserves active ownership across all {} out-of-order schedules (0/{} wrong disposals, {}/{} LIFO controls clean)",
            proof.total_schedules,
            proof.total_schedules,
            proof.lifo_controls_total - proof.lifo_wrong,
            proof.lifo_controls_total,
        ),
        _ => format!(
            "Scope ownership verified across all {} schedules ({}/{} wrong disposals)",
            proof.total_schedules, proof.wrong_disposal_schedules, proof.total_schedules,
        ),
    };
    let headline = if is_regression { format!("Regression: {raw_headline}") } else { raw_headline };

    let mut summary_metrics = vec![
        ("Wrong disposal schedules".to_string(), format!("{}/{}", proof.wrong_disposal_schedules, proof.total_schedules)),
        ("Wrong intermediate owners".to_string(), format!("{}/{}", proof.wrong_intermediate_owners, proof.total_steps)),
        ("Wrong final owners".to_string(), format!("{}/{}", proof.wrong_final_owners, proof.total_schedules)),
        ("Quiescence-hidden schedules".to_string(), format!("{}", proof.quiescence_hidden_schedules)),
        ("LIFO controls wrong".to_string(), format!("{}/{}", proof.lifo_wrong, proof.lifo_controls_total)),
        ("Nested re-entry control".to_string(), proof.reentry.label().to_string()),
    ];
    if let Some(note) = &diff_note {
        summary_metrics.push(("Diff contrast".to_string(), note.clone()));
    }

    let input = if proof.has_bug() {
        format!(
            "Enter P → A → B; {}(A) → {}(cb1) → {}(B) → {}(cb2) (and all 4! × 4! = 576 4-scope schedules)",
            proto.exit_name,
            proto.consumer_name.as_deref().unwrap_or("registerCleanup"),
            proto.exit_name,
            proto.consumer_name.as_deref().unwrap_or("registerCleanup"),
        )
    } else {
        "All 4! × 4! = 576 entry × exit permutations over 4 scopes {A, B, C, D} + root P, 24 LIFO controls, and nested re-entry control"
            .to_string()
    };

    let mut observations = vec![
        format!(
            "Protocol: {} manages `{}` via {} ({}, ref-count: {}).",
            proto.owner_name,
            proto.active_var,
            proto.storage.label(),
            proto.exit_strategy.label(),
            proto.ref_counted.label(),
        ),
        format!(
            "576-schedule matrix: {}/{} wrong disposal schedules, {}/{} wrong intermediate owners, {}/{} wrong final owners, {} quiescence-hidden leaks, {}/{} LIFO controls wrong.",
            proof.wrong_disposal_schedules,
            proof.total_schedules,
            proof.wrong_intermediate_owners,
            proof.total_steps,
            proof.wrong_final_owners,
            proof.total_schedules,
            proof.quiescence_hidden_schedules,
            proof.lifo_wrong,
            proof.lifo_controls_total,
        ),
        format!("Shortest out-of-order witness: {}", proof.out_of_order_trace.summary),
    ];
    if proof.quiescence_hidden_schedules > 0 {
        observations
            .push(format!("Quiescence-hidden leak ({} schedules): {}", proof.quiescence_hidden_schedules, proof.quiescence_trace.summary));
    }
    if proto.overlap_evidence.is_empty() {
        observations.push(
            "Async overlap callers: none detected in this repository; out-of-order schedules model legal concurrent calls to the public enter/exit API.".to_string(),
        );
    } else {
        for ov in &proto.overlap_evidence {
            observations.push(format!("Async overlap evidence: {} at {}:{}.", ov.label, ov.path, ov.line));
        }
    }
    if let Some(note) = &diff_note {
        observations.push(format!("Diff contrast vs base: {note}."));
    }

    let mut assumptions = vec![
        "Specification machine keeps live owners in activation order [P, ...], appends on first activation, removes on final deactivation, and expects active ownership to equal live.last().".to_string(),
        "Each schedule registers a synthetic cleanup callback after every exit step and stops scopes A, B, C, D, P to observe actual vs expected disposal owner.".to_string(),
        "No automatic rewrite is emitted because predecessor-chain unlinking assumes an acyclic chain, a defined re-entry policy, and exclusive mutation rights.".to_string(),
    ];
    if proto.overlap_evidence.is_empty() {
        assumptions.push(
            "Out-of-order schedules are synthetic legal API calls because no async overlapping caller was extracted in the same repository.".to_string(),
        );
    }

    let alternatives = build_alternatives(cache, proto, proof);
    let interactive = build_interactive(proto, proof);

    StudyCase {
        study: "scopes".to_string(),
        id,
        title: format!("{} ({} / {})", proto.owner_name, proto.enter_name, proto.exit_name),
        headline,
        status,
        scope: "All 4! × 4! = 576 (entry, exit) schedules on 4 distinct scopes {A, B, C, D} over root P + 24 LIFO controls + nested re-entry control".to_string(),
        assumptions,
        source_digests,
        sites,
        summary_metrics,
        input,
        observations,
        alternatives,
        interactive: Some(interactive),
        coverage: format!(
            "Exhaustive over all 576 4-scope schedules (2,304 exit steps, 24 LIFO controls, nested re-entry; {}/{} wrong disposals)",
            proof.wrong_disposal_schedules, proof.total_schedules,
        ),
        unknown_reason: None,
    }
}

fn build_unknown_case(
    id: String,
    proto: &ScopeProtocolIr,
    reason: &str,
    sites: Vec<StudySite>,
    source_digests: Vec<(String, String)>,
) -> StudyCase {
    StudyCase {
        study: "scopes".to_string(),
        id,
        title: format!("{} ({} / {})", proto.owner_name, proto.enter_name, proto.exit_name),
        headline: format!("Scope ownership transition cannot be proved statically: {reason}"),
        status: StudyStatus::Unknown,
        scope: "Dual-machine concurrent scope ownership over explicit predecessor chains and array stacks".to_string(),
        assumptions: vec![
            "External helpers, Proxy traps, Reflect operations, or dynamically evaluated code hide the exact active-scope pointer transition.".to_string(),
        ],
        source_digests,
        sites,
        summary_metrics: vec![
            ("Verdict".to_string(), "Unknown (opaque transition)".to_string()),
            ("Ambient binding".to_string(), proto.active_var.clone()),
        ],
        input: format!("Blocked at {}:{}:{}", proto.exit_site.path, proto.exit_site.line, proto.exit_site.column),
        observations: vec![
            format!("Scope protocol: {} ({} / {}) over `{}`.", proto.owner_name, proto.enter_name, proto.exit_name, proto.active_var),
            format!("Blocking construct: {reason}."),
        ],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "Blocked before 576-schedule proof due to opaque restoration semantics".to_string(),
        unknown_reason: Some(reason.to_string()),
    }
}

fn build_alternatives(cache: &mut ProofCache, proto: &ScopeProtocolIr, proof: &ScopeProof) -> Vec<StudyAlternative> {
    let consumer = proto.consumer_name.as_deref().unwrap_or("registerCleanup");
    let mut alts = vec![StudyAlternative {
        id: "current".to_string(),
        label: format!("Current ({})", proto.exit_strategy.label()),
        summary: if proof.has_bug() {
            format!(
                "{}/{} schedules misroute cleanup disposal ({}/{} wrong intermediate owners, {} quiescence-hidden).",
                proof.wrong_disposal_schedules,
                proof.total_schedules,
                proof.wrong_intermediate_owners,
                proof.total_steps,
                proof.quiescence_hidden_schedules,
            )
        } else {
            format!("0/{} wrong disposal schedules across all 576 permutations.", proof.total_schedules)
        },
        outcome: vec![
            format!("Wrong disposal schedules: {}/{}", proof.wrong_disposal_schedules, proof.total_schedules),
            format!("Wrong intermediate owners: {}/{}", proof.wrong_intermediate_owners, proof.total_steps),
            format!("Quiescence-hidden schedules: {}", proof.quiescence_hidden_schedules),
        ],
        code: Some(proto.exit_site.excerpt.clone()),
        highlight: proof.has_bug().then(|| proof.out_of_order_trace.summary.clone()),
        breaks: proof.has_bug(),
    }];

    if proof.has_bug() {
        let (alt_id, alt_label, repaired_model, snippet) = match proto.storage {
            StorageKind::PredecessorChain => (
                "splice-predecessor",
                "Splice non-current scope out of predecessor chain",
                ScopeModel {
                    storage: StorageKind::PredecessorChain,
                    strategy: ExitStrategy::SplicePredecessorChain,
                    ref_counted: if proto.ref_counted == RefCountKind::UnguardedReentry {
                        RefCountKind::Guarded
                    } else {
                        proto.ref_counted
                    },
                    clears_prev_on_exit: true,
                },
                PREDECESSOR_SPLICE_SNIPPET,
            ),
            StorageKind::ArrayStack => (
                "splice-array-stack",
                "Splice scope out of explicit array stack by identity",
                ScopeModel {
                    storage: StorageKind::ArrayStack,
                    strategy: ExitStrategy::ArrayStackSplice,
                    ref_counted: if proto.ref_counted == RefCountKind::UnguardedReentry {
                        RefCountKind::Guarded
                    } else {
                        proto.ref_counted
                    },
                    clears_prev_on_exit: false,
                },
                ARRAY_SPLICE_SNIPPET,
            ),
        };
        let repaired = cached(cache, &repaired_model, &proto.enter_name, &proto.exit_name, consumer);
        alts.push(StudyAlternative {
            id: alt_id.to_string(),
            label: alt_label.to_string(),
            summary: format!(
                "Keeps the O(1) top-of-stack fast path while unlinking non-current scopes: {}/{} wrong disposal schedules, {}/{} wrong intermediate owners.",
                repaired.wrong_disposal_schedules,
                repaired.total_schedules,
                repaired.wrong_intermediate_owners,
                repaired.total_steps,
            ),
            outcome: vec![
                format!("Wrong disposal schedules: {}/{}", repaired.wrong_disposal_schedules, repaired.total_schedules),
                format!("Wrong intermediate owners: {}/{}", repaired.wrong_intermediate_owners, repaired.total_steps),
                format!("Quiescence-hidden schedules: {}", repaired.quiescence_hidden_schedules),
            ],
            code: Some(snippet.to_string()),
            highlight: Some("Advisory alternative: verify chain acyclicity and re-entry contract before applying.".to_string()),
            breaks: repaired.has_bug(),
        });
    }

    alts.push(StudyAlternative {
        id: "lifo-control".to_string(),
        label: "Strict LIFO nesting (24 controls)".to_string(),
        summary: format!(
            "All {}/{} strictly nested LIFO schedules pass cleanly, which is why LIFO-only and quiescence-only tests miss {} hidden out-of-order leaks.",
            proof.lifo_controls_total - proof.lifo_wrong,
            proof.lifo_controls_total,
            proof.quiescence_hidden_schedules,
        ),
        outcome: vec![
            format!("LIFO controls wrong: {}/{}", proof.lifo_wrong, proof.lifo_controls_total),
            format!("Final active owner on LIFO: {}", proof.lifo_trace.final_owner),
        ],
        code: None,
        highlight: None,
        breaks: proof.lifo_wrong > 0,
    });

    alts
}

fn build_interactive(proto: &ScopeProtocolIr, proof: &ScopeProof) -> Value {
    let serialize_trace = |tr: &ScenarioTrace| {
        let steps: Vec<Value> = tr
            .steps
            .iter()
            .map(|st| {
                json!({
                    "op": st.op,
                    "expected_active": st.expected_active,
                    "actual_active": st.actual_active,
                    "chain": st.chain,
                    "cleanup": st.cleanup,
                    "mismatch": st.mismatch,
                })
            })
            .collect();
        json!({
            "id": tr.id,
            "label": tr.label,
            "breaks": tr.breaks,
            "quiescence_hidden": tr.quiescence_hidden,
            "final_owner": tr.final_owner,
            "expected_final": tr.expected_final,
            "summary": tr.summary,
            "steps": steps,
        })
    };

    json!({
        "kind": "scopes",
        "scope_name": proto.owner_name,
        "active_var": proto.active_var,
        "exit_strategy": proto.exit_strategy.id(),
        "default_scenario": "out_of_order",
        "scenarios": [
            serialize_trace(&proof.out_of_order_trace),
            serialize_trace(&proof.quiescence_trace),
            serialize_trace(&proof.lifo_trace),
        ],
    })
}

fn compute_diff_note(
    has_base: bool,
    base_match: Option<&(&ScopeProtocolIr, Option<ScopeProof>)>,
    head_proof: &ScopeProof,
) -> Option<String> {
    if !has_base {
        return None;
    }
    let Some((_, Some(base_proof))) = base_match else {
        return Some(if head_proof.has_bug() {
            format!(
                "new scope ownership bug in head: {}/{} wrong disposal schedules ({} quiescence-hidden)",
                head_proof.wrong_disposal_schedules, head_proof.total_schedules, head_proof.quiescence_hidden_schedules,
            )
        } else {
            "new clean scope protocol in head (0/576 wrong disposal schedules)".to_string()
        });
    };
    let b = base_proof.wrong_disposal_schedules;
    let h = head_proof.wrong_disposal_schedules;
    if b == 0 && h > 0 {
        Some(format!("regression: wrong disposal schedules increased from 0/576 to {h}/576"))
    } else if b > 0 && h == 0 {
        Some(format!("resolved: wrong disposal schedules dropped from {b}/576 to 0/576"))
    } else if b != h {
        Some(format!("changed: wrong disposal schedules moved from {b}/576 to {h}/576"))
    } else {
        Some(format!("unchanged: {h}/576 wrong disposal schedules in both base and head"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn model(storage: StorageKind, strategy: ExitStrategy, ref_counted: RefCountKind) -> ScopeModel {
        ScopeModel { storage, strategy, ref_counted, clears_prev_on_exit: true }
    }

    #[test]
    fn unconditional_restore_proves_exact_vue_counts() {
        let proof = prove_model(
            &model(StorageKind::PredecessorChain, ExitStrategy::UnconditionalRestore, RefCountKind::Guarded),
            "on",
            "off",
            "onScopeDispose",
        );
        assert_eq!(proof.total_schedules, 576);
        assert_eq!(proof.total_steps, 2_304);
        assert_eq!(proof.wrong_disposal_schedules, 552);
        assert_eq!(proof.wrong_intermediate_owners, 1_728);
        assert_eq!(proof.wrong_final_owners, 432);
        assert_eq!(proof.quiescence_hidden_schedules, 120);
        assert_eq!(proof.lifo_wrong, 0);
        assert_eq!(proof.reentry, ReentryOutcome::Clean);
        assert!(proof.has_bug());
        assert!(proof.out_of_order_trace.breaks);
        assert_eq!(proof.out_of_order_trace.final_owner, "A");
        assert!(proof.quiescence_trace.quiescence_hidden);
        assert_eq!(proof.quiescence_trace.final_owner, "P");
        assert!(!proof.lifo_trace.breaks);
    }

    #[test]
    fn predecessor_splice_proves_zero_wrong_schedules() {
        let proof = prove_model(
            &model(StorageKind::PredecessorChain, ExitStrategy::SplicePredecessorChain, RefCountKind::Guarded),
            "on",
            "off",
            "onScopeDispose",
        );
        assert_eq!(proof.wrong_disposal_schedules, 0);
        assert_eq!(proof.wrong_intermediate_owners, 0);
        assert_eq!(proof.wrong_final_owners, 0);
        assert_eq!(proof.quiescence_hidden_schedules, 0);
        assert_eq!(proof.lifo_wrong, 0);
        assert_eq!(proof.reentry, ReentryOutcome::Clean);
        assert!(!proof.has_bug());
        assert!(!proof.out_of_order_trace.breaks);
        assert!(!proof.quiescence_trace.breaks);
        assert!(!proof.lifo_trace.breaks);
    }

    #[test]
    fn stack_top_only_guard_resurrects_stale_predecessor() {
        let proof = prove_model(
            &model(StorageKind::PredecessorChain, ExitStrategy::StackTopOnlyGuarded, RefCountKind::Guarded),
            "on",
            "off",
            "onScopeDispose",
        );
        assert!(proof.wrong_disposal_schedules > 0);
        assert_eq!(proof.lifo_wrong, 0);
        assert!(proof.has_bug());
        // Enter P -> A -> B; Exit A skipped (stays B); Exit B pops to stale A!
        assert_eq!(proof.out_of_order_trace.final_owner, "A");
        assert!(proof.out_of_order_trace.breaks);
    }

    #[test]
    fn array_stack_splice_is_clean_while_unconditional_pop_hides_all_leaks_at_quiescence() {
        let splice =
            prove_model(&model(StorageKind::ArrayStack, ExitStrategy::ArrayStackSplice, RefCountKind::None), "enter", "exit", "onCleanup");
        assert_eq!(splice.wrong_disposal_schedules, 0);
        assert_eq!(splice.wrong_intermediate_owners, 0);
        assert_eq!(splice.wrong_final_owners, 0);
        assert_eq!(splice.quiescence_hidden_schedules, 0);
        assert!(!splice.has_bug());

        let pop =
            prove_model(&model(StorageKind::ArrayStack, ExitStrategy::ArrayStackPop, RefCountKind::None), "enter", "exit", "onCleanup");
        assert_eq!(pop.wrong_disposal_schedules, 552);
        assert_eq!(pop.wrong_final_owners, 0);
        assert_eq!(pop.quiescence_hidden_schedules, 552);
        assert_eq!(pop.lifo_wrong, 0);
        assert!(pop.has_bug());
    }

    #[test]
    fn unguarded_reentry_creates_self_link_witness() {
        let proof = prove_model(
            &model(StorageKind::PredecessorChain, ExitStrategy::SplicePredecessorChain, RefCountKind::UnguardedReentry),
            "on",
            "off",
            "onScopeDispose",
        );
        assert_eq!(proof.wrong_disposal_schedules, 0);
        assert_eq!(proof.reentry, ReentryOutcome::BrokenSelfLink);
        assert!(proof.has_bug());
    }
}
