//! Follow the value a callback actually returns and each use of the invocation result.
//! A contextual void signature says nothing about either. An adopted promise can
//! reject after a surrounding try has finished, while an await uses its unwind edge.

mod storage;

use super::interp::{Cx, Target, resolve};
use super::platform::Of;
use super::protocol::{callee_name, closure_id, def, def_op, global, index, method, root, step, target};
use super::settle::LATER_GLOBALS;
use crate::finding::{Span, TraceStep};
use crate::model::{CalleeRef, FunctionId, Local, Op, Program, PromiseFact, Slot, Term, Throws, TyTag};
use crate::program::places::{Body, Place, Root, Selector, Site};
use std::collections::{BTreeMap, BTreeSet};

pub enum Rejection {
    Contained,
    Escapes(TraceStep),
    Open,
}

pub enum Consumption {
    Observed,
    Unused,
    Dropped(TraceStep),
    Open,
}

/// Keep the same path when the TypeScript and flow checks both see the loss.
pub fn discarded(cx: &Cx, at: u32, drop: TraceStep, rejection: TraceStep) -> (String, Vec<TraceStep>) {
    let span = cx.body.spans[at as usize];
    let called = callee_name(cx, at).map_or_else(|| "The caller".into(), |name| format!("`{name}()`"));
    let mut trace = vec![step(cx, span, format!("{called} receives this callback"))];
    if drop.path != cx.facts.path || drop.span != span {
        trace.push(drop);
    }
    trace.push(rejection);
    (format!("{called} discards a callback promise that can reject"), trace)
}

/// Resolve function values by their original binding, including renamed re-exports.
pub fn callback(cx: &Cx, value: Local) -> Option<FunctionId> {
    if let Some(id) = closure_id(cx, value) {
        return Some(id);
    }
    let Op::LoadOuter { slot, .. } = def_op(cx, value)? else { return None };
    let Place(Root::Module(file), Selector::Field(name)) = Place::binding(cx.program, cx.file, slot, None)? else { return None };
    let mut ids = cx.program.functions_of(file).filter(|&id| {
        let f = cx.program.function(id);
        f.top_level && (f.name.as_deref() == Some(&*name) || f.exported_as.iter().any(|e| e == &*name))
    });
    let id = ids.next()?;
    ids.next().is_none().then_some(id)
}

fn typed_promise(cx: &Cx, at: u32) -> bool {
    let span = cx.body.spans[at as usize];
    cx.facts.oracle_types.get(&(span.start, span.end)).is_some_and(|ty| ty.tag == TyTag::Promise)
}

fn chain<'a>(cx: &Cx<'a>, at: u32) -> Option<(Local, &'a str)> {
    let (receiver, name @ ("catch" | "then" | "finally")) = method(cx, at)? else { return None };
    if target(cx, at).is_some() {
        return None;
    }
    let known = cx.body.locals[receiver as usize].tag == TyTag::Promise
        || def(cx, root(cx, receiver)).is_some_and(|d| {
            typed_promise(cx, d)
                || target(cx, d).is_some_and(|id| cx.program.function(id).is_async)
                || matches!(resolve(cx,d), Target::Platform(r) if r.tag == TyTag::Promise)
        });
    known.then_some((receiver, name))
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Need {
    /// Include uncaught synchronous throws when invoking a reaction or async body.
    Body(FunctionId, bool),
    Value(FunctionId, Local),
}

fn inspect(cx: &Cx, need: Need, next: &mut Vec<Need>) -> Rejection {
    let mut open = false;
    match need {
        Need::Body(_, reaction) => {
            let rejects = reaction || cx.function.is_async;
            for &(block, _) in &cx.body.order {
                let b = &cx.body.blocks[block as usize];
                // An async return adopts its operand even if the return crosses a catch.
                if let Term::Return(Some(local)) = b.term {
                    next.push(Need::Value(cx.id, local));
                }
                if !rejects || b.unwind.is_some() {
                    continue;
                }
                if matches!(b.term, Term::Throw(_)) {
                    return Rejection::Escapes(step(cx, b.span, "This throw rejects the promise"));
                }
                for (at, op) in cx.body.block_ops(block) {
                    let span = cx.body.spans[at as usize];
                    let site = Site::new(Body::Function(cx.id), at);
                    match op {
                        Op::Await { of, .. } => next.push(Need::Value(cx.id, *of)),
                        Op::Call { .. } => {
                            if target(cx, at).is_some_and(|id| cx.program.function(id).is_async) || chain(cx, at).is_some() {
                                continue;
                            }
                            let throws = match resolve(cx, at) {
                                Target::Platform(row) => row.throws && row.tag != TyTag::Promise,
                                Target::Function { summary, .. } => matches!(summary.throws, Throws::May { sync: true, .. }),
                                Target::Unknown => {
                                    open = true;
                                    false
                                }
                            };
                            if throws {
                                return Rejection::Escapes(step(cx, span, "This call can throw before the function returns"));
                            }
                        }
                        Op::Load { .. } | Op::Store { .. } | Op::Delete { .. } => {
                            if cx.program.calls.semantics.may_throw.contains(&site) {
                                return Rejection::Escapes(step(cx, span, "This property access can throw"));
                            }
                            open |= cx.program.calls.semantics.unresolved_exits.contains(&site);
                        }
                        Op::Yield { .. } | Op::Iterate { .. } | Op::Spread { .. } => open = true,
                        _ => {}
                    }
                }
            }
        }
        Need::Value(_, value) => {
            let value = root(cx, value);
            let Some(at) = def(cx, value) else { return Rejection::Open };
            let span = cx.body.spans[at as usize];
            match &cx.body.ops[at as usize] {
                Op::Const { .. } | Op::Await { .. } | Op::Unary { .. } | Op::Binary { .. } | Op::Concat { .. } => {}
                Op::Call { args, .. } => {
                    if let Some(id) = target(cx, at) {
                        next.push(Need::Body(id, false));
                    } else if let Some((receiver, name)) = chain(cx, at) {
                        // A finally reaction cannot consume rejection. Both arms of then
                        // can independently create a new rejecting promise.
                        let reject = match name {
                            "catch" => Some(0),
                            "then" => Some(1),
                            _ => None,
                        };
                        let mut handles = false;
                        for (i, arg) in args.iter().take(if name == "then" { 2 } else { 1 }).enumerate() {
                            if matches!(def_op(cx, arg.value), Some(Op::Const { .. })) {
                                continue;
                            }
                            // An unknown handler leaves the resulting promise open. Its
                            // receiver's rejection alone no longer proves an escape.
                            handles |= reject == Some(i) || (arg.spread && reject.is_some_and(|r| i < r));
                            if !arg.spread
                                && let Some(id) = callback(cx, arg.value)
                            {
                                next.push(Need::Body(id, true));
                            } else {
                                open = true;
                            }
                        }
                        if !handles {
                            next.push(Need::Value(cx.id, receiver));
                        }
                    } else {
                        let possible =
                            || Rejection::Escapes(step(cx, span, format!("`{}()` can reject", callee_name(cx, at).unwrap_or("callback"))));
                        match resolve(cx, at) {
                            Target::Platform(r) if r.of == Of::Namespace("Promise") && r.member == "resolve" => {
                                if let Some(arg) = args.first() {
                                    if arg.spread {
                                        open = true;
                                    } else {
                                        next.push(Need::Value(cx.id, arg.value));
                                    }
                                }
                            }
                            Target::Platform(r) if r.of == Of::Namespace("Promise") && r.member == "reject" => {
                                return Rejection::Escapes(step(cx, span, "`Promise.reject()` creates the rejection"));
                            }
                            Target::Platform(r) if r.tag == TyTag::Promise && r.of != Of::New => return possible(),
                            Target::Function { summary, .. } if summary.ret.promise == PromiseFact::MayReject => return possible(),
                            Target::Unknown if typed_promise(cx, at) => return possible(),
                            Target::Platform(r) if r.tag != TyTag::Promise && r.tag != TyTag::Unknown => {}
                            _ => open = true,
                        }
                    }
                }
                _ => open = true,
            }
        }
    }
    if open { Rejection::Open } else { Rejection::Contained }
}

/// An unresolved dependency or recursive cycle cannot close an obligation. Keep
/// looking after an open edge since another reachable exit may supply a witness.
fn prove(program: &Program, start: Need) -> Rejection {
    let mut work = vec![(start, false)];
    let mut visiting = BTreeSet::new();
    let mut done = BTreeSet::new();
    let mut open = false;
    while let Some((need, leave)) = work.pop() {
        if leave {
            visiting.remove(&need);
            done.insert(need);
            continue;
        }
        if done.contains(&need) {
            continue;
        }
        if !visiting.insert(need) {
            open = true;
            continue;
        }
        work.push((need, true));
        let id = match need {
            Need::Body(id, _) | Need::Value(id, _) => id,
        };
        let Some(cx) = Cx::new(program, &program.summaries, id).filter(|cx| !cx.body.opaque) else {
            open = true;
            continue;
        };
        let mut next = Vec::new();
        match inspect(&cx, need, &mut next) {
            result @ Rejection::Escapes(_) => return result,
            Rejection::Open => open = true,
            Rejection::Contained => {}
        }
        work.extend(next.into_iter().map(|n| (n, false)));
    }
    if open { Rejection::Open } else { Rejection::Contained }
}

pub fn rejection(program: &Program, id: FunctionId) -> Rejection {
    prove(program, Need::Body(id, false))
}

pub(super) fn returned_promise(cx: &Cx, at: u32) -> Rejection {
    let Op::Call { to, .. } = cx.body.ops[at as usize] else { return Rejection::Open };
    prove(cx.program, Need::Value(cx.id, to))
}

/// Resolve the enclosing registration, rather than selecting the innermost function
/// around the diagnostic (which can be its argument).
pub fn registration<'p>(program: &'p Program, path: &crate::model::RepoPath, span: Span) -> Option<(Cx<'p>, u32)> {
    let caller = program.function_at(path, span)?;
    let cx = Cx::new(program, &program.summaries, caller)?;
    let at = cx
        .body
        .spans
        .iter()
        .enumerate()
        .position(|(i, s)| s.start == span.start && s.end == span.end && matches!(cx.body.ops[i], Op::Call { .. }))?;
    Some((cx, at as u32))
}

/// Outcome inside one body. Returning a promise transfers responsibility to
/// the call site that supplied this callback, including through wrappers.
enum ResultUse {
    Observed,
    Returned,
    Dropped(TraceStep),
    Open,
}

fn use_of_result(cx: &Cx, at: u32) -> ResultUse {
    let Op::Call { to: result, .. } = cx.body.ops[at as usize] else { return ResultUse::Open };
    let Some(start) = cx.body.blocks.iter().position(|b| b.ops.contains(&at)) else { return ResultUse::Open };
    let mut pending = vec![(start as u32, at + 1, result, false)];
    let mut seen = BTreeSet::new();
    let mut observed = false;
    let mut forwarded = false;
    let mut open = false;
    let lost = || ResultUse::Dropped(step(cx, cx.body.spans[at as usize], "The caller discards the returned promise"));
    'path: while let Some((block, from, result, batch)) = pending.pop() {
        if !seen.insert((block, from, result, batch)) {
            continue;
        }
        let same = |v| root(cx, v) == result;
        let b = &cx.body.blocks[block as usize];
        for i in from..b.ops.end {
            let op = &cx.body.ops[i as usize];
            if batch {
                match op {
                    Op::Call { args, to, .. }
                        if args.first().is_some_and(|a| !a.spread && same(a.value))
                            && matches!(resolve(cx, i), Target::Platform(r) if r.of == Of::Namespace("Promise") && r.member == "all") =>
                    {
                        pending.push((block, i + 1, *to, false));
                        continue 'path;
                    }
                    Op::Call { .. } if method(cx, i).is_some_and(|(v, name)| same(v) && name == "push") => {}
                    Op::Copy { from, to } | Op::Assert { from, to, .. } if same(*from) && same(*to) => {}
                    _ if op.uses().into_iter().any(same) => {
                        open = true;
                        continue 'path;
                    }
                    _ => {}
                }
                continue;
            }
            match op {
                Op::Await { of, .. } if same(*of) => {
                    observed = true;
                    continue 'path;
                }
                Op::Call { this: Some(local), to, args, .. } if same(*local) => {
                    // The value here is the promise produced by the actual callback,
                    // even if its formal return annotation erased the type.
                    let Some((_, name @ ("then" | "catch" | "finally"))) = method(cx, i) else {
                        open = true;
                        continue 'path;
                    };
                    let rejection = match name {
                        "catch" => args.first(),
                        "then" => args.get(1),
                        _ => None,
                    };
                    if let Some(handler) = rejection.filter(|arg| !matches!(def_op(cx, arg.value), Some(Op::Const { .. }))) {
                        let outcome = (!handler.spread)
                            .then(|| callback(cx, handler.value))
                            .flatten()
                            .map(|id| prove(cx.program, Need::Body(id, true)));
                        match outcome {
                            Some(Rejection::Contained) => {
                                observed = true;
                                continue 'path;
                            }
                            Some(Rejection::Escapes(_)) => {}
                            _ => {
                                open = true;
                                continue 'path;
                            }
                        }
                    }
                    // A chain with no rejection handler (including finally) carries
                    // the rejection to the next promise, which may itself be awaited.
                    pending.push((block, i + 1, *to, false));
                    continue 'path;
                }
                Op::Copy { from, to } | Op::Assert { from, to, .. } if same(*from) && same(*to) => {}
                Op::Call { args, to, .. }
                    if args.first().is_some_and(|a| !a.spread && same(a.value))
                        && matches!(resolve(cx,i), Target::Platform(row) if row.of==Of::Namespace("Promise") && row.member=="resolve") =>
                {
                    pending.push((block, i + 1, *to, false));
                    continue 'path;
                }
                Op::Call { args, this: Some(array), .. }
                    if args.iter().any(|a| !a.spread && same(a.value))
                        && callee_name(cx, i) == Some("push")
                        && matches!(def_op(cx, *array), Some(Op::Alloc { kind: crate::model::AllocKind::Array, .. })) =>
                {
                    pending.push((block, i + 1, root(cx, *array), true));
                    continue 'path;
                }
                Op::Store { base, from, key: crate::model::Key::Index(_), .. }
                    if same(*from) && matches!(def_op(cx, *base), Some(Op::Alloc { kind: crate::model::AllocKind::Array, .. })) =>
                {
                    pending.push((block, i + 1, root(cx, *base), true));
                    continue 'path;
                }
                Op::Store { from, .. } | Op::StoreOuter { from, .. } | Op::Copy { from, .. } | Op::Assert { from, .. } if same(*from) => {
                    open = true;
                    continue 'path;
                }
                Op::Call { args, .. } if args.iter().any(|a| same(a.value)) => {
                    open = true;
                    continue 'path;
                }
                _ => {}
            }
        }
        if !batch && matches!(b.term,Term::Return(Some(local)) if same(local)) {
            forwarded = true;
            continue;
        }
        if matches!(b.term, Term::Return(_) | Term::Throw(_)) {
            return lost();
        }
        for succ in cx.body.successors(block) {
            if succ as usize == start {
                return lost();
            }
            pending.push((succ, cx.body.blocks[succ as usize].ops.start, result, batch));
        }
    }
    if forwarded {
        ResultUse::Returned
    } else if observed && !open {
        ResultUse::Observed
    } else {
        ResultUse::Open
    }
}

fn host_drop(cx: &Cx, at: u32, position: usize) -> bool {
    if let Target::Function { summary, .. } = resolve(cx, at) {
        return summary.params.get(position).is_some_and(|p| p.invoked.result_dropped && (p.invoked.now || p.invoked.later));
    }
    if global(cx, at).is_some_and(|name| LATER_GLOBALS.contains(&name)) {
        return position == 0;
    }
    let span = cx.body.spans[at as usize];
    let builtin = cx.facts.oracle_types.get(&(span.start, span.end)).is_some_and(|ty| ty.bundled);
    match (method(cx, at), position) {
        (Some((_, "forEach")), 0) => {
            builtin
                || matches!(resolve(cx, at), Target::Platform(row) if matches!(row.of, Of::Method(TyTag::Array | TyTag::Set | TyTag::Map)))
        }
        (Some((_, "addEventListener")), 1) => builtin,
        _ => false,
    }
}

/// The parameter receiving a callback or the local loading it from a closure.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Binding {
    Argument(FunctionId, Local),
    Captured(FunctionId, Local),
}

impl Binding {
    fn owner(self) -> FunctionId {
        match self {
            Self::Argument(id, _) | Self::Captured(id, _) => id,
        }
    }

    fn local(self, f: &Cx) -> Option<Local> {
        match self {
            Self::Captured(_, local) => Some(local),
            Self::Argument(_, param)
                if param < f.body.this()
                    && !(f.body.rest && param + 1 == f.body.this())
                    && !f.body.ops.iter().any(|op| op.defines() == Some(param)) =>
            {
                Some(param)
            }
            _ => None,
        }
    }
}

pub fn consumption(cx: &Cx, at: u32, position: usize) -> Consumption {
    if position == 1
        && let Some((receiver, "set")) = method(cx, at)
        && let Some(result) = storage::consumption(cx, at, receiver)
    {
        return result;
    }
    let Some(id) = target(cx, at) else {
        return if host_drop(cx, at, position) {
            Consumption::Dropped(step(
                cx,
                cx.body.spans[at as usize],
                format!("`{}()` ignores the callback result", callee_name(cx, at).unwrap_or("callback")),
            ))
        } else {
            Consumption::Open
        };
    };
    let entry = Binding::Argument(id, position as Local);
    let mut pending = vec![entry];
    let mut callers = BTreeMap::<Binding, Vec<(Binding, u32)>>::new();
    let mut seen = BTreeSet::new();
    let mut returned = BTreeSet::new();
    let mut observed = false;
    let mut open = false;
    while let Some(binding) = pending.pop() {
        if !seen.insert(binding) {
            continue;
        }
        let Some(f) = Cx::new(cx.program, cx.summaries, binding.owner()).filter(|f| !f.body.opaque) else {
            open = true;
            continue;
        };
        let Some(param) = binding.local(&f) else {
            open = true;
            continue;
        };
        let same = |v| root(&f, v) == param;
        for &(block, _) in &f.body.order {
            for (i, op) in f.body.block_ops(block) {
                match op {
                    Op::Call { callee: CalleeRef::Value(local), .. } if same(*local) => match use_of_result(&f, i) {
                        ResultUse::Observed => observed = true,
                        ResultUse::Returned => {
                            returned.insert(binding);
                        }
                        ResultUse::Dropped(drop) => return Consumption::Dropped(drop),
                        ResultUse::Open => open = true,
                    },
                    Op::Call { args, this, .. } => {
                        open |= this.is_some_and(same);
                        for (p, a) in args.iter().enumerate().filter(|(_, a)| same(a.value)) {
                            if a.spread || args[..p].iter().any(|arg| arg.spread) {
                                open = true;
                            } else if let Some(to) = target(&f, i) {
                                let key = Binding::Argument(to, p as Local);
                                callers.entry(key).or_default().push((binding, i));
                                pending.push(key);
                            } else if host_drop(&f, i, p) {
                                return Consumption::Dropped(step(
                                    &f,
                                    f.body.spans[i as usize],
                                    "The scheduled callback's return value is ignored",
                                ));
                            } else {
                                open = true;
                            }
                        }
                    }
                    Op::Copy { from, to } | Op::Assert { from, to, .. } if same(*from) => open |= !same(*to),
                    Op::LoadOuter { slot: Slot::Global(name), .. } if f.atom(*name) == "arguments" => open = true,
                    _ if op.uses().into_iter().any(same) => open = true,
                    _ => {}
                }
            }
            if matches!(f.body.blocks[block as usize].term,Term::Return(Some(value)) | Term::Throw(value) if same(value)) {
                open = true;
            }
        }
        // Slots carry the lexical owner's file-local function index. Following
        // declarations by spelling here would conflate shadowed parameters.
        if f.body.locals.iter().enumerate().any(|(i, l)| l.captured && same(i as Local)) {
            let owner = index(&f);
            for nested in
                cx.program.functions_of(f.file).skip(owner + 1).take_while(|&n| f.function.span.contains(cx.program.function(n).span))
            {
                let decl = cx.program.function(nested);
                if !decl.inline
                    && !decl.used_as_value
                    && cx.program.demand.callers[nested].is_empty()
                    && !cx.program.calls.semantics.reached(Body::Function(nested))
                {
                    continue;
                }
                let Some(body) = Body::Function(nested).flow(cx.program).filter(|b| !b.opaque) else {
                    open = true;
                    continue;
                };
                for (_, op) in body.order.iter().flat_map(|&(b, _)| body.block_ops(b)) {
                    match op {
                        Op::LoadOuter { to, slot: Slot::Captured { function, local } } if *function == owner && same(*local) => {
                            pending.push(Binding::Captured(nested, *to));
                        }
                        Op::StoreOuter { slot: Slot::Captured { function, local }, .. } if *function == owner && same(*local) => {
                            open = true
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    // A forwarded result follows only callers on this registration's argument
    // path. Other uses of the same helper may have different owners.
    seen.clear();
    while let Some(binding) = returned.pop_first() {
        if !seen.insert(binding) {
            continue;
        }
        if binding == entry {
            match use_of_result(cx, at) {
                ResultUse::Dropped(drop) => return Consumption::Dropped(drop),
                ResultUse::Observed | ResultUse::Returned => observed = true,
                ResultUse::Open => open = true,
            }
        }
        if matches!(binding, Binding::Captured(..)) {
            open = true
        }
        for &(parent, site) in callers.get(&binding).into_iter().flatten() {
            let Some(f) = Cx::new(cx.program, cx.summaries, parent.owner()) else {
                open = true;
                continue;
            };
            match use_of_result(&f, site) {
                ResultUse::Dropped(drop) => return Consumption::Dropped(drop),
                ResultUse::Returned => {
                    returned.insert(parent);
                }
                ResultUse::Observed => observed = true,
                ResultUse::Open => open = true,
            }
        }
    }
    if open {
        Consumption::Open
    } else if observed {
        Consumption::Observed
    } else {
        Consumption::Unused
    }
}
