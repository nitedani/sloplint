//! Engine 3, settlement: a promise whose resolver a path never calls, a rejection nobody listens to
//! while the function waits on something else, and an `async` callback whose promise the callee
//! drops. A resolver passed to a callee, stored or captured is delegated: whoever holds it settles.

use super::interp::{Cx, Target, resolve};
use super::protocol::{
    Edge, Leave, Walk, aliases, bypassed, callee_name, callee_slot, captured, closure_id, def, def_op, edge_block, finding, functions,
    global, index, method, name, quoted, reaching, returned, root, skips, step, target, throws, walk,
};
use crate::model::{BlockId, CalleeRef, FlowFinding, FlowKind, FunctionId, Key, Local, Op, Program, PromiseFact, Slot, Term};
use std::collections::{BTreeMap, BTreeSet};

/// Methods whose callback runs after the current tick.
pub(super) const LATER_METHODS: &[&str] = &["then", "catch", "finally", "nextTick"];
/// Global functions whose callback runs after the current tick.
pub(super) const LATER_GLOBALS: &[&str] = &["setTimeout", "setInterval", "setImmediate", "queueMicrotask", "requestAnimationFrame"];
/// Combinators that attach a handler to every promise of the array they are given.
const COMBINATORS: &[&str] = &["all", "allSettled", "any", "race"];

// ---- `unsettled-promise`, form 1: an executor with a path that neither settles nor delegates.

/// Whether a closure created at `local`, or a function written inside it, reads one of `locals` of
/// the function at `owner` (the file's index): the closure holds the resolver from then on.
fn closure_reads(cx: &Cx, local: Local, owner: usize, locals: &BTreeSet<Local>) -> bool {
    let Some(id) = closure_id(cx, local) else { return false };
    let (file, root) = cx.program.calls.functions[id];
    let facts = &cx.program.files[file];
    let inside = |mut index: usize| loop {
        if index == root {
            return true;
        }
        match facts.functions[index].parent {
            Some(parent) => index = parent,
            None => return false,
        }
    };
    facts.flows.iter().enumerate().filter(|(i, _)| inside(*i)).filter_map(|(_, b)| b.as_ref()).any(|body| {
        body.ops.iter().any(|op| matches!(op, Op::LoadOuter { slot: Slot::Captured { function, local }, .. } if *function == owner && locals.contains(local)))
    })
}

/// What settles the executor's promise along a path: a call of a resolver, or handing one over.
fn settles_or_delegates(cx: &Cx, at: u32, resolvers: &BTreeSet<Local>) -> bool {
    let op = &cx.body.ops[at as usize];
    match op {
        Op::Call { callee: CalleeRef::Value(v), .. } if resolvers.contains(v) => true,
        Op::Closure { to, .. } => closure_reads(cx, *to, index(cx), resolvers),
        Op::Copy { .. } | Op::Assert { .. } => false,
        op => op.uses().iter().any(|l| resolvers.contains(l)),
    }
}

/// One path state: whether some path reached here without settling.
struct Executor<'r> {
    resolvers: &'r BTreeSet<Local>,
    open: Option<BlockId>,
}

impl Walk for Executor<'_> {
    type State = bool;

    fn entry(&self, _cx: &Cx) -> bool {
        true
    }
    fn join(&self, into: &mut bool, other: &bool) {
        *into |= *other;
    }
    fn op(&mut self, cx: &Cx, at: u32, _op: &Op, pending: &mut bool) {
        if settles_or_delegates(cx, at, self.resolvers) {
            *pending = false;
        }
    }
    fn leave(&mut self, cx: &Cx, leave: Leave, pending: &bool) {
        // A throw inside an executor rejects the promise; only a return can leave it pending.
        if let Leave::Return { block, value } = leave
            && *pending
            && !value.is_some_and(|v| self.resolvers.contains(&root(cx, v)))
        {
            self.open = Some(self.open.map_or(block, |b| b.min(block)));
        }
    }
}

fn unsettled_executors(program: &Program, out: &mut Vec<FlowFinding>) {
    for cx in functions(program) {
        for at in 0..cx.body.ops.len() as u32 {
            let Op::Call { new: true, callee: CalleeRef::Global(g), args, .. } = &cx.body.ops[at as usize] else { continue };
            if cx.atom(*g) != "Promise" {
                continue;
            }
            let Some(executor) = args.first().and_then(|a| closure_id(&cx, a.value)) else { continue };
            let Some(inner) = Cx::new(program, &program.summaries, executor) else { continue };
            if inner.function.is_async || inner.body.params == 0 {
                continue;
            }
            let resolvers: BTreeSet<Local> = (0..Local::from(inner.body.params.min(2))).flat_map(|p| aliases(&inner, p)).collect();
            // An executor that never touches its resolvers means to stay pending.
            let used = resolvers.iter().any(|l| inner.reads[*l as usize] > 0 || inner.body.locals[*l as usize].captured);
            if !used {
                continue;
            }
            let mut check = Executor { resolvers: &resolvers, open: None };
            if !walk(&inner, &mut check) {
                continue;
            }
            let Some(block) = check.open else { continue };
            let settle = (0..inner.body.ops.len() as u32).find(|a| settles_or_delegates(&inner, *a, &resolvers));
            let names: Vec<&str> = (0..Local::from(inner.body.params.min(2))).filter_map(|p| name(&inner, p)).collect();
            let named = match names[..] {
                [one] => format!("`{one}`"),
                [a, b] => format!("`{a}` or `{b}`"),
                _ => "its resolvers".to_string(),
            };
            let message =
                format!("a path through this promise's executor returns without calling {named}: whoever awaits the promise waits forever");
            let mut steps = vec![step(&cx, cx.body.spans[at as usize], "creates the promise")];
            if let Some(settle) = settle {
                steps.push(step(&inner, inner.body.spans[settle as usize], "settles it on this path"));
            }
            let span = inner.body.blocks[block as usize].span;
            let span = if span.start == 0 && span.end == 0 { inner.function.span } else { span };
            steps.push(step(&inner, span, format!("returns here without calling {named}")));
            out.push(finding(&cx, FlowKind::UnsettledPromise, cx.body.spans[at as usize], message, steps));
        }
    }
}

// ---- `unsettled-promise`, form 2: a stored resolver a throw skips while the promise is published.

/// What one file proves about resolvers outside the function that calls them.
#[derive(Default)]
struct Resolvers {
    /// Per function returning a deferred: the fields of its result that hold a resolver.
    factories: BTreeMap<FunctionId, Vec<String>>,
    /// Per module `let` an executor stores its resolver in: the module bindings the promise went to.
    slots: BTreeMap<(usize, String), Vec<String>>,
}

impl Resolvers {
    fn of(program: &Program) -> Resolvers {
        let mut found = Resolvers::default();
        for cx in functions(program) {
            for at in 0..cx.body.ops.len() as u32 {
                let Op::Call { new: true, callee: CalleeRef::Global(g), args, .. } = &cx.body.ops[at as usize] else { continue };
                if cx.atom(*g) != "Promise" {
                    continue;
                }
                let Some(executor) = args.first().and_then(|a| closure_id(&cx, a.value)) else { continue };
                let Some(inner) = Cx::new(program, &program.summaries, executor) else { continue };
                found.executor(Some(&cx), &inner);
            }
            // Module-level code is not lowered: an executor there is known by the text around it.
            if cx.function.parent.is_none() && !cx.function.top_level && cx.body.params > 0 {
                let text = program.snapshot.text(&cx.facts.path).map_or("", AsRef::as_ref);
                let start = cx.function.span.start as usize;
                let executes = cx.facts.decls.iter().any(|d| {
                    d.span.contains(cx.function.span)
                        && text.get(d.span.start as usize..start).is_some_and(|before| {
                            let before = before.trim_end().trim_end_matches('(').trim_end();
                            let before = before.strip_suffix('>').map_or(before, |b| b.rsplit_once('<').map_or(b, |(head, _)| head));
                            before.trim_end().ends_with("new Promise")
                        })
                });
                if executes {
                    found.executor(None, &cx);
                }
            }
        }
        found
    }

    /// Where an executor puts its resolvers: a variable of the function around it, which that
    /// function returns in a field, or a module `let`.
    fn executor(&mut self, outer: Option<&Cx>, inner: &Cx) {
        let inner_index = index(inner);
        let resolver = |l: Local| {
            let l = root(inner, l);
            l < Local::from(inner.body.params.min(2))
                || match def(inner, l).map(|d| &inner.body.ops[d as usize]) {
                    Some(Op::Closure { .. }) => {
                        let wrapper = closure_id(inner, l).and_then(|id| Cx::new(inner.program, &inner.program.summaries, id));
                        wrapper.is_some_and(|w| {
                            (0..w.body.ops.len() as u32).any(|at| {
                                matches!(callee_slot(&w, at), Some(Slot::Captured { function, local }) if function == inner_index && local < Local::from(inner.body.params.min(2)))
                            })
                        })
                    }
                    _ => false,
                }
        };
        for op in &inner.body.ops {
            let Op::StoreOuter { slot, from } = op else { continue };
            if !resolver(*from) {
                continue;
            }
            match (slot, outer) {
                (Slot::Captured { function, local }, Some(outer)) if *function == index(outer) => {
                    // The function returns an object whose field holds this variable. The executor's
                    // store is no definition in this body, so the variable is matched as written.
                    let held = aliases(outer, *local);
                    let keys: Vec<String> = outer
                        .body
                        .ops
                        .iter()
                        .filter_map(|o| match o {
                            Op::Store { base, key: Key::Static(k), from }
                                if held.contains(from) && returned(outer, &aliases(outer, root(outer, *base))) =>
                            {
                                Some(outer.atom(*k).to_string())
                            }
                            _ => None,
                        })
                        .collect();
                    if !keys.is_empty() {
                        self.factories.entry(outer.id).or_default().extend(keys);
                    }
                }
                (Slot::Module(atom), None) => {
                    let decls = &inner.facts.decls;
                    let promise: Vec<String> =
                        decls.iter().filter(|d| d.span.contains(inner.function.span)).flat_map(|d| d.names.iter().cloned()).collect();
                    self.slots.entry((inner.file, inner.atom(*atom).to_string())).or_default().extend(promise);
                }
                _ => {}
            }
        }
    }
}

/// A deferred one function settles: where its resolvers come from.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Origin {
    /// The result of the call at this op: a factory's or `Promise.withResolvers()`.
    Call(u32),
    /// A module `let` an executor stored its resolver in.
    Slot(String),
}

struct Deferreds {
    origins: Vec<Origin>,
    /// Per deferred, the locals holding one of its resolvers.
    resolvers: Vec<BTreeSet<Local>>,
    /// Per deferred, the ops that call one of its resolvers.
    settles: Vec<Vec<u32>>,
    reach: Vec<Vec<bool>>,
    /// Per deferred, the `await`s of the promise an earlier call published where this one publishes
    /// its own: a chain of such promises, each settled by its own call, rejects nowhere.
    chained: Vec<BTreeSet<u32>>,
    found: BTreeMap<usize, (Edge, Leave)>,
}

impl Deferreds {
    fn skipped(&self, cx: &Cx, d: usize, block: BlockId, edge: Edge, pending: &Pending) -> bool {
        pending.bits & PENDING != 0
            && !edge.op().is_some_and(|at| self.chained[d].contains(&at))
            && skips(cx, &self.reach[d], &self.settles[d], block, edge)
    }
}

const PENDING: u8 = 1;
const DONE: u8 = 1 << 1;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Pending {
    bits: u8,
    unwound: Option<Edge>,
}

impl Walk for Deferreds {
    type State = Vec<Pending>;

    fn entry(&self, _cx: &Cx) -> Vec<Pending> {
        self.origins.iter().map(|o| Pending { bits: if matches!(o, Origin::Slot(_)) { PENDING } else { 0 }, unwound: None }).collect()
    }

    fn join(&self, into: &mut Vec<Pending>, other: &Vec<Pending>) {
        for (a, b) in into.iter_mut().zip(other) {
            a.bits |= b.bits;
            a.unwound = match (a.unwound, b.unwound) {
                (Some(x), Some(y)) => Some(x.min(y)),
                (x, y) => x.or(y),
            };
        }
    }

    fn op(&mut self, cx: &Cx, at: u32, op: &Op, state: &mut Vec<Pending>) {
        for (d, pending) in state.iter_mut().enumerate() {
            if self.origins[d] == Origin::Call(at) {
                *pending = Pending { bits: PENDING, unwound: None };
            } else if self.settles[d].contains(&at) {
                pending.bits = DONE;
            } else if !matches!(op, Op::Copy { .. } | Op::Assert { .. } | Op::Call { .. })
                && op.uses().iter().any(|l| self.resolvers[d].contains(l))
                || matches!(op, Op::Call { args, .. } if args.iter().any(|a| self.resolvers[d].contains(&a.value)))
                || matches!(op, Op::Closure { to, .. } if closure_reads(cx, *to, index(cx), &self.resolvers[d]))
            {
                // Handed over: whoever holds it now settles.
                pending.bits = DONE;
            }
        }
    }

    fn unwind(&self, cx: &Cx, block: BlockId, edge: Edge, state: &mut Vec<Pending>) {
        for d in 0..state.len() {
            // A resolver call that throws has still settled the promise.
            if edge.op().is_some_and(|at| self.settles[d].contains(&at)) {
                state[d].bits = DONE;
            }
            if self.skipped(cx, d, block, edge, &state[d]) {
                let pending = &mut state[d];
                pending.unwound = Some(pending.unwound.map_or(edge, |e| e.min(edge)));
            }
        }
    }

    fn leave(&mut self, cx: &Cx, leave: Leave, state: &Vec<Pending>) {
        for (d, pending) in state.iter().enumerate() {
            let handed = matches!(leave, Leave::Return { value: Some(v), .. } if self.resolvers[d].contains(&root(cx, v)));
            let own = match leave {
                Leave::Throw(edge) => edge_block(cx, edge).filter(|b| self.skipped(cx, d, *b, edge, pending)).map(|_| edge),
                Leave::Return { .. } => None,
            };
            if let Some(edge) = own.or(pending.unwound)
                && pending.bits & PENDING != 0
                && !handed
            {
                let entry = self.found.entry(d).or_insert((edge, leave));
                if edge < entry.0 {
                    *entry = (edge, leave);
                }
            }
        }
    }
}

/// The deferreds a function settles itself, with what proves its promise has a waiter.
fn deferreds(cx: &Cx, known: &Resolvers) -> Option<(Deferreds, Vec<Option<u32>>)> {
    let mut origins: Vec<Origin> = Vec::new();
    let mut resolvers: Vec<BTreeSet<Local>> = Vec::new();
    let mut settles: Vec<Vec<u32>> = Vec::new();
    let mut published: Vec<Option<u32>> = Vec::new();
    let mut add = |origin: Origin, locals: BTreeSet<Local>, calls: Vec<u32>, publish: Option<u32>| {
        if let Some(d) = origins.iter().position(|o| *o == origin) {
            resolvers[d].extend(locals);
            settles[d].extend(calls);
            published[d] = published[d].or(publish);
        } else {
            origins.push(origin);
            resolvers.push(locals);
            settles.push(calls);
            published.push(publish);
        }
    };
    for op in &cx.body.ops {
        match op {
            Op::Load { to, base, key: Key::Static(key) } => {
                let Some(call) = def(cx, root(cx, *base)) else { continue };
                let field = cx.atom(*key);
                let keys: Vec<String> = match target(cx, call) {
                    Some(id) => known.factories.get(&id).cloned().unwrap_or_default(),
                    None if method(cx, call).is_some_and(|(_, m)| m == "withResolvers") => {
                        vec!["resolve".to_string(), "reject".to_string()]
                    }
                    None => Vec::new(),
                };
                if !keys.iter().any(|k| k == field) {
                    continue;
                }
                let names = aliases(cx, *to);
                if captured(cx, &names) {
                    continue;
                }
                let calls: Vec<u32> = (0..cx.body.ops.len() as u32)
                    .filter(|a| matches!(&cx.body.ops[*a as usize], Op::Call { callee: CalleeRef::Value(v), .. } if names.contains(v)))
                    .collect();
                let publish = publication(cx, call, &keys);
                add(Origin::Call(call), names, calls, publish);
            }
            Op::LoadOuter { to, slot: Slot::Module(atom) } => {
                let slot = cx.atom(*atom).to_string();
                let Some(promises) = known.slots.get(&(cx.file, slot.clone())) else { continue };
                let calls: Vec<u32> = (0..cx.body.ops.len() as u32)
                    .filter(|a| callee_slot(cx, *a).is_some_and(|s| s == Slot::Module(*atom)))
                    .chain((0..cx.body.ops.len() as u32).filter(
                        |a| matches!(&cx.body.ops[*a as usize], Op::Call { callee: CalleeRef::Value(v), .. } if root(cx, *v) == *to),
                    ))
                    .collect();
                let waiter = waiter(cx, promises);
                add(Origin::Slot(slot), aliases(cx, *to), calls, waiter);
            }
            _ => {}
        }
    }
    let keep: Vec<usize> = (0..origins.len()).filter(|d| !settles[*d].is_empty() && published[*d].is_some()).collect();
    if keep.is_empty() {
        return None;
    }
    let settles: Vec<Vec<u32>> = pick(&keep, &settles);
    let reach = settles.iter().map(|s| reaching(cx, s)).collect();
    let chained = keep.iter().map(|d| published[*d].map_or_else(BTreeSet::new, |at| chained(cx, at))).collect();
    let deferreds =
        Deferreds { origins: pick(&keep, &origins), resolvers: pick(&keep, &resolvers), settles, reach, chained, found: BTreeMap::new() };
    Some((deferreds, pick(&keep, &published)))
}

fn pick<T: Clone>(keep: &[usize], values: &[T]) -> Vec<T> {
    keep.iter().map(|d| values[*d].clone()).collect()
}

/// The op that hands the deferred's promise out: a field other than the resolvers, or the whole
/// result, stored, returned or passed on.
fn publication(cx: &Cx, call: u32, resolvers: &[String]) -> Option<u32> {
    let result = cx.body.ops[call as usize].defines()?;
    let mut held: BTreeSet<Local> = aliases(cx, result);
    for op in &cx.body.ops {
        if let Op::Load { to, base, key } = op
            && held.contains(base)
            && !matches!(key, Key::Static(k) if resolvers.iter().any(|r| r == cx.atom(*k)))
        {
            held.extend(aliases(cx, *to));
        }
    }
    held.remove(&result);
    let escapes = |at: usize, op: &Op| match op {
        Op::Store { from, .. } | Op::StoreOuter { from, .. } => held.contains(from).then_some(at as u32),
        Op::Call { args, .. } => args.iter().any(|a| held.contains(&a.value)).then_some(at as u32),
        _ => None,
    };
    cx.body.ops.iter().enumerate().find_map(|(at, op)| escapes(at, op))
}

/// The `await`s of what the store at `published` overwrites: the promise an earlier call put there.
fn chained(cx: &Cx, published: u32) -> BTreeSet<u32> {
    let place = |op: &Op| match op {
        Op::Store { base, key: Key::Static(k), .. } | Op::Load { base, key: Key::Static(k), .. } => Some((place_of(cx, *base)?, *k)),
        _ => None,
    };
    let Some(target) = cx.body.ops.get(published as usize).and_then(place) else { return BTreeSet::new() };
    cx.body
        .ops
        .iter()
        .enumerate()
        .filter_map(|(at, op)| match op {
            Op::Await { of, .. } if def_op(cx, *of).and_then(place) == Some(target.clone()) => Some(at as u32),
            _ => None,
        })
        .collect()
}

/// What an object a store or load goes through is: `this`, a parameter, or outer state.
fn place_of(cx: &Cx, base: Local) -> Option<Slot> {
    let base = root(cx, base);
    match def(cx, base).map(|d| &cx.body.ops[d as usize]) {
        Some(Op::LoadOuter { slot, .. }) => Some(slot.clone()),
        None if base <= Local::from(cx.body.params) => Some(Slot::Captured { function: index(cx), local: base }),
        _ => None,
    }
}

/// An `await` in the file of one of the module bindings that hold the promise.
fn waiter(cx: &Cx, promises: &[String]) -> Option<u32> {
    // Any function of the file may wait; this one's own `await` is the one a trace can show.
    let own = cx.body.ops.iter().enumerate().find_map(|(at, op)| match op {
        Op::Await { of, .. } => match def_op(cx, *of) {
            Some(Op::LoadOuter { slot: Slot::Module(p), .. }) if promises.iter().any(|n| n == cx.atom(*p)) => Some(at as u32),
            _ => None,
        },
        _ => None,
    });
    if own.is_some() {
        return own;
    }
    let facts = cx.facts;
    let awaited = facts.flows.iter().flatten().any(|body| {
        body.ops.iter().any(|op| match op {
            Op::Await { of, .. } => body.ops.iter().any(
                |o| matches!(o, Op::LoadOuter { to, slot: Slot::Module(p) } if to == of && promises.iter().any(|n| n == &facts.atoms[*p as usize])),
            ),
            _ => false,
        })
    });
    // The waiter is in another function: point at the first settle instead.
    awaited.then_some(u32::MAX)
}

fn skipped_resolvers(program: &Program, out: &mut Vec<FlowFinding>) {
    let known = Resolvers::of(program);
    if known.factories.is_empty() && known.slots.is_empty() && !uses_with_resolvers(program) {
        return;
    }
    for cx in functions(program) {
        let Some((mut deferreds, published)) = deferreds(&cx, &known) else { continue };
        if !walk(&cx, &mut deferreds) {
            continue;
        }
        for (d, (edge, leave)) in &deferreds.found {
            let settle = bypassed(&deferreds.settles[*d], *edge);
            let resolver = quoted(callee_name(&cx, settle), "the resolver");
            let mut steps = Vec::new();
            let span = match &deferreds.origins[*d] {
                Origin::Call(call) => {
                    let factory = callee_name(&cx, *call).unwrap_or("the call");
                    steps.push(step(
                        &cx,
                        cx.body.spans[*call as usize],
                        format!("`{factory}()` returns {resolver}, which settles the promise it returns"),
                    ));
                    cx.body.spans[*call as usize]
                }
                Origin::Slot(slot) => {
                    steps.push(step(
                        &cx,
                        cx.body.spans[settle as usize],
                        format!("`{slot}` holds the resolver of a promise other code awaits"),
                    ));
                    cx.body.spans[settle as usize]
                }
            };
            if let Some(at) = published[*d].filter(|at| *at != u32::MAX) {
                let note = if matches!(cx.body.ops[at as usize], Op::Await { .. }) {
                    "the promise is awaited here"
                } else {
                    "the promise is handed out here"
                };
                steps.push(step(&cx, cx.body.spans[at as usize], note));
            }
            steps.push(step(&cx, edge.span(&cx), edge.note(&cx)));
            match leave {
                Leave::Return { block, .. } => {
                    steps.push(step(&cx, cx.body.blocks[*block as usize].span, format!("returns without calling {resolver}")))
                }
                Leave::Throw(_) => {
                    steps.push(step(&cx, edge.span(&cx), format!("the throw leaves the function without calling {resolver}")))
                }
            }
            steps.push(step(&cx, cx.body.spans[settle as usize], format!("{resolver} is called only on the path without the throw")));
            let message = format!("when {}, {resolver} is never called and whoever awaits its promise waits forever", edge.cause(&cx));
            out.push(finding(&cx, FlowKind::UnsettledPromise, span, message, steps));
        }
    }
}

fn uses_with_resolvers(program: &Program) -> bool {
    program.files.iter().flat_map(|f| &f.functions).flat_map(|f| &f.calls).any(|c| c.name == "withResolvers")
}

pub fn unsettled_promises(program: &Program) -> Vec<FlowFinding> {
    let mut out = Vec::new();
    unsettled_executors(program, &mut out);
    skipped_resolvers(program, &mut out);
    out
}

// ---- `delayed-rejection`.

const CREATED: u8 = 1;
const HANDLED: u8 = 1 << 1;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Waiting {
    bits: u8,
    /// The earliest `await` of something else while the promise had no handler.
    exposed: Option<u32>,
}

struct Rejections {
    /// Per promise, the call that makes it.
    calls: Vec<u32>,
    names: Vec<BTreeSet<Local>>,
    /// Per promise, the ops that wait for it: an `await` of it, a combinator given an array holding it.
    waits: Vec<BTreeSet<u32>>,
    /// Per promise, the stores that put it in an array a combinator receives.
    gathered: Vec<BTreeSet<u32>>,
    found: BTreeMap<usize, (u32, u32)>,
}

impl Walk for Rejections {
    type State = Vec<Waiting>;

    fn entry(&self, _cx: &Cx) -> Vec<Waiting> {
        vec![Waiting::default(); self.calls.len()]
    }

    fn join(&self, into: &mut Vec<Waiting>, other: &Vec<Waiting>) {
        for (a, b) in into.iter_mut().zip(other) {
            a.bits |= b.bits;
            a.exposed = match (a.exposed, b.exposed) {
                (Some(x), Some(y)) => Some(x.min(y)),
                (x, y) => x.or(y),
            };
        }
    }

    fn op(&mut self, cx: &Cx, at: u32, op: &Op, state: &mut Vec<Waiting>) {
        for (p, waiting) in state.iter_mut().enumerate() {
            let names = &self.names[p];
            if self.calls[p] == at {
                *waiting = Waiting { bits: CREATED, exposed: None };
                continue;
            }
            let handles = match op {
                Op::Await { of, .. } => {
                    if waiting.bits & CREATED != 0 && !names.contains(&root(cx, *of)) && !self.waits[p].contains(&at) {
                        waiting.exposed = Some(waiting.exposed.map_or(at, |e| e.min(at)));
                    }
                    false
                }
                Op::Call { this, args, .. } => {
                    let reacts = this.is_some_and(|t| names.contains(&t))
                        && method(cx, at).is_some_and(|(_, m)| matches!(m, "then" | "catch" | "finally"));
                    reacts || (!self.waits[p].contains(&at) && args.iter().any(|a| names.contains(&a.value)))
                }
                Op::Store { from, .. } => names.contains(from) && !self.gathered[p].contains(&at),
                Op::StoreOuter { from, .. } | Op::Spread { from, .. } => names.contains(from),
                Op::Closure { .. } => false,
                _ => false,
            };
            if handles {
                waiting.bits |= HANDLED;
            }
        }
    }

    fn before(&mut self, _cx: &Cx, at: u32, _op: &Op, state: &Vec<Waiting>) {
        for (p, waiting) in state.iter().enumerate() {
            if self.waits[p].contains(&at)
                && waiting.bits & HANDLED == 0
                && let Some(exposed) = waiting.exposed
            {
                self.found.entry(p).or_insert((exposed, at));
            }
        }
    }
}

/// Whether the call at `at` makes a promise that may reject: an `async` function proved to, or `fetch`.
fn may_reject(cx: &Cx, at: u32) -> bool {
    match resolve(cx, at) {
        Target::Function { summary, .. } => summary.ret.promise == PromiseFact::MayReject,
        _ => global(cx, at) == Some("fetch"),
    }
}

pub fn delayed_rejections(program: &Program) -> Vec<FlowFinding> {
    let mut out = Vec::new();
    for cx in functions(program) {
        if !cx.function.is_async || cx.body.ops.iter().filter(|op| matches!(op, Op::Await { .. })).count() < 2 {
            continue;
        }
        let mut check =
            Rejections { calls: Vec::new(), names: Vec::new(), waits: Vec::new(), gathered: Vec::new(), found: BTreeMap::new() };
        for (at, op) in cx.body.ops.iter().enumerate() {
            let Op::Call { to, new: false, .. } = op else { continue };
            if !may_reject(&cx, at as u32) {
                continue;
            }
            let names = aliases(&cx, *to);
            if captured(&cx, &names) || returned(&cx, &names) {
                continue;
            }
            let mut waits: BTreeSet<u32> = (0..cx.body.ops.len() as u32)
                .filter(|a| matches!(&cx.body.ops[*a as usize], Op::Await { of, .. } if names.contains(&root(&cx, *of))))
                .collect();
            let mut gathered = BTreeSet::new();
            for (s, op) in cx.body.ops.iter().enumerate() {
                let Op::Store { base, from, .. } = op else { continue };
                if !names.contains(from) || !matches!(def_op(&cx, *base), Some(Op::Alloc { .. })) {
                    continue;
                }
                let array = aliases(&cx, root(&cx, *base));
                let combined = (0..cx.body.ops.len() as u32).find(|c| {
                    matches!(&cx.body.ops[*c as usize], Op::Call { args, .. } if args.iter().any(|a| array.contains(&a.value)))
                        && method(&cx, *c).is_some_and(|(_, m)| COMBINATORS.contains(&m))
                });
                if let Some(c) = combined {
                    gathered.insert(s as u32);
                    waits.insert(c);
                }
            }
            if waits.is_empty() || check.calls.len() >= 31 {
                continue;
            }
            check.calls.push(at as u32);
            check.names.push(names);
            check.waits.push(waits);
            check.gathered.push(gathered);
        }
        if check.calls.is_empty() || !walk(&cx, &mut check) {
            continue;
        }
        for (p, (exposed, waited)) in &check.found {
            let call = check.calls[*p];
            let promise = quoted(name(&cx, cx.body.ops[call as usize].defines().expect("a call defines its result")), "the promise");
            let made = callee_name(&cx, call).unwrap_or("the call");
            let message =
                format!("{promise} from `{made}()` can reject while the function awaits something else first: that rejection is unhandled");
            let steps = vec![
                step(&cx, cx.body.spans[call as usize], format!("starts {promise} with no handler attached")),
                step(&cx, cx.body.spans[*exposed as usize], "suspends on another promise first; a rejection now has no handler"),
                step(&cx, cx.body.spans[*waited as usize], "the handler only arrives here"),
            ];
            out.push(finding(&cx, FlowKind::DelayedRejection, cx.body.spans[call as usize], message, steps));
        }
    }
    out
}

// ---- `dropped-callback-promise`.

/// The first awaited operation or `throw` an `async` function does not catch: its promise may
/// reject from there.
fn uncaught(cx: &Cx) -> Option<Edge> {
    cx.body.order.iter().find_map(|(block, _)| {
        let b = &cx.body.blocks[*block as usize];
        if b.unwind.is_some() {
            return None;
        }
        let awaited = cx
            .body
            .block_ops(*block)
            .find(|(at, op)| matches!(op, Op::Await { .. }) && throws(cx, *at, op))
            .map(|(at, _)| Edge::Suspend(at));
        awaited.or_else(|| matches!(b.term, Term::Throw(_)).then_some(Edge::Throw(*block)))
    })
}

/// The argument positions whose callback the call runs and drops the result of.
fn dropped_callbacks(cx: &Cx, at: u32) -> Vec<usize> {
    if let Some(callee) = target(cx, at) {
        return cx.program.summaries[callee]
            .params
            .iter()
            .enumerate()
            .filter(|(_, p)| (p.invoked.now || p.invoked.later) && p.invoked.result_dropped)
            .map(|(i, _)| i)
            .collect();
    }
    match (method(cx, at), global(cx, at)) {
        (Some((_, "forEach")), _) => vec![0],
        (Some((_, "addEventListener")), _) => vec![1],
        (_, Some(g)) if LATER_GLOBALS.contains(&g) => vec![0],
        _ => Vec::new(),
    }
}

pub fn dropped_callback_promises(program: &Program) -> Vec<FlowFinding> {
    let mut out = Vec::new();
    for cx in functions(program) {
        for at in 0..cx.body.ops.len() as u32 {
            let Op::Call { args, .. } = &cx.body.ops[at as usize] else { continue };
            for position in dropped_callbacks(&cx, at) {
                let Some(arg) = args.get(position).filter(|a| !a.spread) else { continue };
                let Some(callback) = closure_id(&cx, arg.value) else { continue };
                let Some(inner) = Cx::new(program, &program.summaries, callback) else { continue };
                if !inner.function.is_async || inner.body.opaque {
                    continue;
                }
                let Some(edge) = uncaught(&inner) else { continue };
                let called = callee_name(&cx, at).unwrap_or("the callee");
                let message =
                    format!("this `async` callback can reject, and `{called}()` drops the promise it returns: the rejection is unhandled");
                let steps = vec![
                    step(&cx, cx.body.spans[at as usize], format!("`{called}()` calls the callback and ignores what it returns")),
                    step(&inner, edge.span(&inner), format!("{}, and nothing in the callback catches it", edge.note(&inner))),
                ];
                out.push(finding(&cx, FlowKind::DroppedCallbackPromise, cx.body.spans[at as usize], message, steps));
            }
        }
    }
    out
}
