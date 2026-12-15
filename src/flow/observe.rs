//! Read-only observations at a use in a lowered function.

use super::interp::{Cx, Target, resolve};
use super::platform::{self, Row};
use super::{protocol, query};
use crate::model::{Callee, CalleeRef, FileId, FunctionId, Key, Local, Op, Program, PromiseFact, Resolution, Slot, Term, Test, Throws};
use crate::program::places::{Body, Edge, Site};
use crate::program::semantics::{self, Answer, Context, Observation};
use std::collections::BTreeSet;

#[derive(Debug, PartialEq, Eq)]
pub enum Certainty<W> {
    Established,
    Violated(W),
    Open(&'static str),
}

/// The op that defines `local`, when exactly one does.
pub(super) fn def(cx: &Cx, local: Local) -> Option<u32> {
    cx.defs[local as usize]
}

/// The op that defines `local` after `Copy` and `Assert` are followed back.
pub(super) fn def_op<'p>(cx: &Cx<'p>, local: Local) -> Option<&'p Op> {
    def(cx, root(cx, local)).map(|d| &cx.body.ops[d as usize])
}

/// The local a value was first computed in: `Copy` and `Assert` followed back.
pub(super) fn root(cx: &Cx, mut local: Local) -> Local {
    let mut remaining = cx.body.locals.len();
    // A longer chain revisits a local, so it cannot lead to a unique definition.
    while remaining > 0 {
        remaining -= 1;
        match def(cx, local).map(|d| &cx.body.ops[d as usize]) {
            Some(Op::Copy { from, .. } | Op::Assert { from, .. }) => local = *from,
            _ => break,
        }
    }
    local
}

/// `local` and every local it is copied into.
pub(super) fn aliases(cx: &Cx, local: Local) -> BTreeSet<Local> {
    let mut seen = BTreeSet::from([local]);
    let mut stack = vec![local];
    while let Some(from) = stack.pop() {
        for op in &cx.body.ops {
            if let Op::Copy { to, from: f } | Op::Assert { to, from: f, .. } = *op
                && f == from
                && seen.insert(to)
            {
                stack.push(to);
            }
        }
    }
    seen
}

/// Whether a closure written in the function can see one of `names`.
pub(super) fn captured(cx: &Cx, names: &BTreeSet<Local>) -> bool {
    names.iter().any(|l| cx.body.locals[*l as usize].captured)
}

/// The name a value goes by: its variable's, or the variable it is copied into.
pub(super) fn name<'p>(cx: &Cx<'p>, local: Local) -> Option<&'p str> {
    let params = Local::from(cx.body.params);
    aliases(cx, local).into_iter().find_map(|l| match cx.body.locals[l as usize].name {
        Some(atom) => Some(cx.atom(atom)),
        None if l < params => cx.function.params.get(l as usize).and_then(|p| p.name.as_deref()),
        None => None,
    })
}

/// The name the call at `at` goes by: `push` in `items.push(x)`, `f` in `f()`.
pub(super) fn callee_name<'p>(cx: &Cx<'p>, at: u32) -> Option<&'p str> {
    let Op::Call { callee, .. } = &cx.body.ops[at as usize] else { return None };
    match callee {
        CalleeRef::Site(site) => cx.function.calls.get(*site as usize).map(|c| c.name.as_str()),
        CalleeRef::Member { key } | CalleeRef::Global(key) => Some(cx.atom(*key)),
        CalleeRef::Value(value) => name(cx, *value),
    }
}

/// A method call `receiver.name(…)`: the receiver and the method's name.
pub(super) fn method<'p>(cx: &Cx<'p>, at: u32) -> Option<(Local, &'p str)> {
    let Op::Call { this: Some(receiver), new: false, .. } = &cx.body.ops[at as usize] else { return None };
    Some((*receiver, callee_name(cx, at)?))
}

/// The function a `Closure` op creates.
pub(super) fn closure_id(cx: &Cx, local: Local) -> Option<FunctionId> {
    match def_op(cx, local) {
        Some(Op::Closure { function, .. }) => Some(cx.program.functions_of(cx.file).start + function),
        _ => None,
    }
}

/// The outer state a plain call `f(…)` loads its callee from: the lowering reads the callee just
/// before the arguments, into a local only the call uses.
pub(super) fn callee_slot(cx: &Cx, at: u32) -> Option<Slot> {
    let Op::Call { callee: CalleeRef::Site(_), this: None, .. } = &cx.body.ops[at as usize] else { return None };
    let start = cx.body.spans[at as usize].start;
    for i in (0..at as usize).rev().filter(|&i| cx.body.spans[i].start == start) {
        match &cx.body.ops[i] {
            Op::LoadOuter { to, slot } if cx.reads[*to as usize] == 0 => return Some(slot.clone()),
            Op::Call { .. } => return None,
            _ => {}
        }
    }
    None
}

/// A binding can be exact even when its behavior has no summary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResolvedTarget<'p> {
    Function(FunctionId),
    Global { name: &'p str, constructor: bool },
    Imported { module: &'p str, name: &'p str, resolution: &'p Resolution },
    Method { receiver: Local, name: &'p str },
    Ambiguous(&'p [(FileId, u32)]),
    Unknown(&'static str),
}

impl ResolvedTarget<'_> {
    pub fn platform(self, cx: &Cx) -> Option<&'static Row> {
        match self {
            Self::Global { name, constructor: true } => platform::constructor(name),
            Self::Global { name, constructor: false } => platform::function(name),
            Self::Imported { module, name, resolution } => platform::import(resolution, module, name),
            Self::Method { receiver, name } => match def_op(cx, receiver) {
                Some(Op::LoadOuter { slot: Slot::Global(owner), .. }) => platform::namespace(cx.atom(*owner), name),
                _ => platform::method(cx.body.locals[receiver as usize].tag, name),
            },
            _ => None,
        }
    }
}

/// The graph includes linked re-exports and the unique targets connected by the boundary index.
pub fn target<'p>(cx: &Cx<'p>, at: u32) -> ResolvedTarget<'p> {
    use ResolvedTarget::*;
    let Op::Call { callee, this, new, .. } = &cx.body.ops[at as usize] else { return Unknown("not a call") };
    let imported = |import: usize, name| Imported {
        module: &cx.facts.imports[import].specifier,
        name,
        resolution: &cx.program.resolutions[cx.file][import],
    };
    let global = |atom| Global { name: cx.atom(atom), constructor: *new };
    let method = match *callee {
        CalleeRef::Site(site) => {
            if let Some(id) = cx.program.calls.targets[cx.id][site as usize] {
                return Function(id);
            }
            let call = &cx.function.calls[site as usize];
            if let Callee::Import { import, name } = &call.callee {
                return imported(*import, name);
            }
            if this.is_none()
                && let Some(Slot::Global(atom)) = callee_slot(cx, at)
            {
                return global(atom);
            }
            Some(call.name.as_str())
        }
        CalleeRef::Member { key } => Some(cx.atom(key)),
        CalleeRef::Global(atom) => return global(atom),
        CalleeRef::Value(value) => match cx.definition(value, at).map(|d| &cx.body.ops[d as usize]) {
            Some(Op::Closure { function, .. }) => return Function(cx.program.functions_of(cx.file).start + function),
            Some(Op::LoadOuter { slot: Slot::Global(atom), .. }) => return global(*atom),
            Some(Op::LoadOuter { slot: Slot::Import { import, name }, .. }) => return imported(*import, cx.atom(*name)),
            _ => None,
        },
    };
    let span = cx.body.spans[at as usize];
    if let Some(answer) = cx.facts.oracle_types.get(&(span.start, span.end)) {
        if let Some(id) = answer.callee.and_then(|declaration| crate::front::oracle::implementation(cx.program, declaration)) {
            return Function(id);
        }
        if answer.callee.is_none() && !answer.callee_candidates.is_empty() {
            return Ambiguous(&answer.callee_candidates);
        }
    }
    let Some((receiver, name)) = this.zip(method) else { return Unknown("no unique binding") };
    match def_op(cx, receiver) {
        Some(Op::LoadOuter { slot: Slot::Import { import, name: binding }, .. }) if matches!(cx.atom(*binding), "default" | "*") => {
            imported(*import, name)
        }
        Some(Op::Load { base, key: Key::Static(key), .. })
            if cx.atom(*key) == "promises"
                && let Some(Op::LoadOuter { slot: Slot::Import { import, name: binding }, .. }) = def_op(cx, *base)
                && matches!(cx.atom(*binding), "default" | "*")
                && let Imported { module: "fs" | "node:fs", resolution: resolution @ Resolution::Builtin, .. } =
                    imported(*import, name) =>
        {
            Imported { module: "fs/promises", name, resolution }
        }
        _ => Method { receiver, name },
    }
}

pub(super) fn function_id(cx: &Cx, at: u32) -> Option<FunctionId> {
    if let ResolvedTarget::Function(id) = target(cx, at) { Some(id) } else { None }
}

pub(super) fn global<'p>(cx: &Cx<'p>, at: u32) -> Option<&'p str> {
    if let ResolvedTarget::Global { name, .. } = target(cx, at) { Some(name) } else { None }
}

pub(super) fn builtin<'p>(cx: &Cx<'p>, at: u32) -> Option<(&'p str, &'p str)> {
    match target(cx, at) {
        ResolvedTarget::Imported { module, name, resolution: Resolution::Builtin } => Some((module.trim_start_matches("node:"), name)),
        _ => None,
    }
}

/// Structural reachability needs every possible edge. A finding needs evidence for the edge it names.
pub enum ThrowMode<'a> {
    Structural,
    /// Taint propagates pre-call and pre-await state into handlers even for unmodeled APIs.
    Handler,
    /// Include unknown effects and the domain's current evidence for nullish loads.
    Interpreted(&'a Cx<'a>, u32, &'a dyn Fn(Local) -> bool),
    /// Only synchronous failures can skip a release. Rejection matters at the await.
    Proven(&'a Cx<'a>, u32),
}

pub fn may_throw(op: &Op, mode: ThrowMode) -> bool {
    use ThrowMode::*;
    match op {
        Op::Call { .. } => {
            let (cx, at) = match mode {
                Structural | Handler => return true,
                Interpreted(cx, at, _) | Proven(cx, at) => (cx, at),
            };
            let proven = matches!(mode, Proven(..));
            match resolve(cx, at) {
                Target::Function { summary, .. } if proven => matches!(summary.throws, Throws::May { sync: true, .. }),
                Target::Function { summary, .. } => summary.throws.may(),
                Target::Platform(row) => row.throws,
                Target::Unknown => !proven,
            }
        }
        Op::Await { of, .. } => match mode {
            Proven(cx, _) => !def(cx, root(cx, *of)).is_some_and(|d| fulfils(cx, d, 1)),
            _ => true,
        },
        Op::Yield { .. } => !matches!(mode, Handler),
        Op::Load { base, .. } => match mode {
            Interpreted(_, _, load) => load(*base),
            _ => matches!(mode, Structural),
        },
        Op::Store { .. } | Op::Delete { .. } | Op::Spread { .. } | Op::Iterate { .. } => matches!(mode, Structural),
        _ => false,
    }
}

/// Whether the promise the call at `at` returns cannot reject: a function proved to settle, a
/// `new Promise` whose executor takes no `reject`, a `.catch` whose handler cannot throw, or a
/// function (`depth` deep) that returns one of those on every path.
fn fulfils(cx: &Cx, at: u32, depth: u8) -> bool {
    let Op::Call { new, args, .. } = &cx.body.ops[at as usize] else { return false };
    let executor = |local: Local| closure_id(cx, local).and_then(|id| Cx::new(cx.program, cx.summaries, id));
    if *new && global(cx, at) == Some("Promise") {
        return args.first().and_then(|a| executor(a.value)).is_some_and(|e| e.body.params < 2 && !e.function.is_async);
    }
    if method(cx, at).is_some_and(|(_, m)| m == "catch") {
        return args.first().and_then(|a| executor(a.value)).is_some_and(|handler| !handler.function.is_async && cannot_throw(&handler));
    }
    match resolve(cx, at) {
        Target::Function { summary, .. } if summary.ret.promise == PromiseFact::Settles => true,
        Target::Function { id, .. } if depth > 0 => Cx::new(cx.program, cx.summaries, id).is_some_and(|f| {
            let returns: Vec<Local> =
                f.body.blocks.iter().filter_map(|b| if let Term::Return(v) = b.term { Some(v) } else { None }).flatten().collect();
            !f.function.is_async
                && !returns.is_empty()
                && returns.iter().all(|v| def(&f, root(&f, *v)).is_some_and(|d| fulfils(&f, d, depth - 1)))
        }),
        _ => false,
    }
}

/// Whether no op or `throw` of the body can leave it by a throw.
fn cannot_throw(cx: &Cx) -> bool {
    cx.body.order.iter().all(|(block, _)| {
        let b = &cx.body.blocks[*block as usize];
        b.unwind.is_some()
            || !matches!(b.term, Term::Throw(_)) && !cx.body.block_ops(*block).any(|(at, op)| may_throw(op, ThrowMode::Proven(cx, at)))
    })
}

/// All definitions visible immediately before this op, including the entry value.
pub fn reaching(cx: &Cx, local: Local, at: u32) -> Vec<query::Def> {
    let Some(block) = protocol::block_of(cx, at) else { return Vec::new() };
    query::definitions(cx.body, local, block, at)
}

#[derive(Debug, PartialEq)]
pub struct Guard<'p> {
    pub on: Local,
    pub test: &'p Test,
    pub holds: bool,
    pub versions: Vec<query::Def>,
}

/// A guard constrains the value tested at its branch, even if the slot has since been assigned.
pub fn guards<'p>(cx: &Cx<'p>, at: u32) -> Vec<Guard<'p>> {
    let Some(block) = protocol::block_of(cx, at) else { return Vec::new() };
    query::guard_edges(cx.body, block)
        .filter_map(|(id, holds)| {
            let branch = &cx.body.blocks[id as usize];
            let Term::Branch { on, ref test, .. } = branch.term else { return None };
            let versions = query::definitions(cx.body, on, id, branch.ops.end);
            Some(Guard { on, test, holds, versions })
        })
        .collect()
}

/// Preserve each invocation's continuation set. An unsolved context has no observation.
pub fn events<'p>(program: &'p Program, context: &Context) -> Option<&'p BTreeSet<Site>> {
    program.calls.semantics.cases.get(context).map(|case| &case.events)
}

/// A nullish receiver is a violation only in the context that supplies it.
pub fn readable(program: &Program, query: Observation) -> Certainty<Site> {
    let site = query.at;
    match semantics::check(&program.calls.semantics, query) {
        Answer::Established => Certainty::Established,
        Answer::Violated => Certainty::Violated(site),
        Answer::Open => Certainty::Open("unknown receiver"),
    }
}

pub use protocol::Edge as Cut;

/// Possible cuts between two ops, including explicit throws that resume in a handler.
pub fn cuts(cx: &Cx, context: &Context, from: u32, to: u32) -> Option<Vec<Cut>> {
    if context.body != Body::Function(cx.id) {
        return None;
    }
    let events = events(cx.program, context)?;
    let between = query::between(cx.body, (protocol::block_of(cx, from)?, from), (protocol::block_of(cx, to)?, to));
    let mut cuts = Vec::new();
    for &(id, _) in &cx.body.order {
        let block = &cx.body.blocks[id as usize];
        for (at, _) in cx.body.block_ops(id) {
            let event = |continuation| events.contains(&Site { body: context.body, op: at, continuation });
            if event(Edge::Suspend) && between(id, at, None) {
                cuts.push(Cut::Suspend(at));
            }
            if event(Edge::Throw) && block.unwind.is_some() && between(id, at, block.unwind) {
                cuts.push(Cut::Op(at));
            }
        }
        if matches!(block.term, Term::Throw(_)) && block.unwind.is_some() && between(id, block.ops.end, block.unwind) {
            cuts.push(Cut::Throw(id));
        }
    }
    Some(cuts)
}
