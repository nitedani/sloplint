//! Control-flow questions about one `FlowBody`, answered from its blocks and edges alone: how
//! control leaves, which blocks never run, which of two places runs first, whether code runs with
//! the function or later, which writes of a local reach a place, and whether something between a
//! test and a read may change what the test saw. Places are given as source spans: a `finally` is
//! lowered once per way into it, so one span may stand for several places.

use super::observe::{self, ThrowMode};
use crate::finding::Span;
use crate::model::{BlockId, CalleeRef, Effects, FlowBody, Invoked, Key, Local, Op, Slot, Term};
use std::collections::BTreeSet;

/// How control that enters a block can leave the function.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Exits {
    /// Past the last statement: the lowering ends the body with a `return` of no width there.
    pub falls_off: bool,
    /// Through a `return`.
    pub returns: bool,
    /// Through a `throw` nothing in the function catches.
    pub throws: bool,
}

/// Whether one place runs before another.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Order {
    /// Every path that reaches the second place runs the first before it.
    Always,
    /// Some path runs the first and then the second, and some path reaches the second without it.
    Sometimes,
    /// No path runs the first and then the second: they are on exclusive branches, or the first
    /// only follows the second.
    Never,
}

/// A write that reaches a place.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Def {
    /// The value the local holds when the function starts: an argument, or `undefined`.
    Entry,
    /// The op at this index of `ops`.
    Op(u32),
}

/// The ways out of the function from `block`, through every edge a throw can take to a `catch` or
/// a `finally`.
pub fn can_complete(body: &FlowBody, block: BlockId) -> Exits {
    if body.blocks.is_empty() {
        return Exits::default();
    }
    let mut seen = reachable(body, [block]);
    seen[block as usize] = true;
    let mut exits = Exits::default();
    for block in body.blocks.iter().zip(seen).filter_map(|(block, seen)| seen.then_some(block)) {
        exits.throws |= block.unwind.is_none() && block.ops.clone().any(|at| implicit_throw(&body.ops[at as usize]));
        match block.term {
            Term::Return(_) if block.span.start == block.span.end => exits.falls_off = true,
            Term::Return(_) => exits.returns = true,
            Term::Throw(_) if block.unwind.is_none() => exits.throws = true,
            _ => {}
        }
    }
    exits
}

/// The blocks no path from the entry reaches, in order.
pub fn unreachable_blocks(body: &FlowBody) -> Vec<BlockId> {
    if body.blocks.is_empty() {
        return Vec::new();
    }
    let mut seen = reachable(body, [0]);
    seen[0] = true;
    (0..body.blocks.len() as BlockId).filter(|b| !seen[*b as usize]).collect()
}

/// Whether the code at `a` runs before the code at `b`.
pub fn order(body: &FlowBody, a: Span, b: Span) -> Order {
    let (a, b) = (points(body, a, false), points(body, b, false));
    let then = a.iter().any(|from| {
        let after = reachable(body, [from.block]);
        b.iter().any(|to| (to.block == from.block && from.at < to.at) || after[to.block as usize])
    });
    match then {
        false => Order::Never,
        true if bypassed(body, &a, &b) => Order::Sometimes,
        true => Order::Always,
    }
}

/// A stored callback can run later. Passing one to a call only runs it synchronously
/// if the target invokes that argument now and never keeps it.
pub fn runs_later(body: &FlowBody, span: Span, timing: impl Fn(u32, usize) -> Option<Invoked>) -> bool {
    let Some(closure) = body.ops.iter().zip(&body.spans).find_map(|(op, at)| match op {
        Op::Closure { to, .. } if at.contains(span) => Some(*to),
        _ => None,
    }) else {
        return false;
    };
    let mut aliases = BTreeSet::from([closure]);
    let mut used = false;
    for (at, op) in body.ops.iter().enumerate() {
        if let Op::Copy { to, from } | Op::Assert { to, from, .. } = op
            && aliases.contains(from)
        {
            aliases.insert(*to);
            continue;
        }
        if !op.uses().iter().any(|local| aliases.contains(local)) {
            continue;
        }
        used = true;
        let Op::Call { callee, args, this, .. } = op else { return true };
        if this.is_some_and(|local| aliases.contains(&local)) {
            return true;
        }
        if matches!(callee, CalleeRef::Value(v) if aliases.contains(v)) {
            continue;
        }
        for (i, arg) in args.iter().enumerate().filter(|(_, arg)| aliases.contains(&arg.value)) {
            if arg.spread || timing(at as u32, i).is_none_or(|t| t.later || !t.now) {
                return true;
            }
        }
    }
    !used
}

/// The writes of `local` that reach the code at `at`, in order. A function written inside the body
/// may write a captured local too: those writes are ops of its own body.
pub fn reaching_writes(body: &FlowBody, local: Local, at: Span) -> Vec<Def> {
    let entering = reaching(body, local);
    let defs = points(body, at, false)
        .into_iter()
        .filter(|p| !entering[p.block as usize].is_empty())
        .flat_map(|point| writes_at(body, &entering, local, point));
    defs.collect::<BTreeSet<_>>().into_iter().collect()
}

/// Whether, on some path from the test at `test` to the read of `member` at `read`, a write to that
/// member, a call that may write it, a suspension, or a write rebinding the object it is read from
/// lies in between. `effects` gives what the call at an op index may do; `None` for a call nothing
/// resolves.
pub fn clobbered_between(body: &FlowBody, test: Span, read: Span, member: &Key, effects: impl Fn(u32) -> Option<Effects>) -> bool {
    let tests = points(body, test, true);
    let reads = points(body, read, false);
    let load = body.blocks.iter().enumerate().find_map(|(b, block)| {
        block.ops.clone().find_map(|i| match &body.ops[i as usize] {
            Op::Load { base, key, .. } if key == member && read.contains(body.spans[i as usize]) => {
                Some((Point { block: b as BlockId, at: i }, *base))
            }
            _ => None,
        })
    });
    let named = load.map(|(_, base)| base).filter(|b| body.locals.get(*b as usize).is_some_and(|l| l.name.is_some()));
    let slots: BTreeSet<&Slot> = load
        .map(|(at, base)| writes_at(body, &reaching(body, base), base, at))
        .unwrap_or_default()
        .into_iter()
        .filter_map(|def| match def {
            Def::Op(i) => match &body.ops[i as usize] {
                Op::LoadOuter { slot, .. } => Some(slot),
                _ => None,
            },
            Def::Entry => None,
        })
        .collect();
    let same = |key: &Key| key == member || matches!(key, Key::Dynamic(_)) || matches!(member, Key::Dynamic(_));
    let writes = Effects::CLOBBERS.with(Effects::UNKNOWN).with(Effects::WRITES_OUTER);
    let clobbers = |i: u32| match &body.ops[i as usize] {
        Op::Store { key, .. } | Op::Delete { key, .. } => same(key),
        Op::Call { .. } => effects(i).is_none_or(|e| e.any(writes)),
        Op::Await { .. } | Op::Yield { .. } => true,
        Op::StoreOuter { slot, .. } => slots.contains(slot),
        op => named.is_some() && op.defines() == named,
    };
    let predecessors = predecessors(body);
    let after: Vec<Vec<bool>> = tests.iter().map(|p| reachable(body, [p.block])).collect();
    let before: Vec<Vec<bool>> = reads.iter().map(|p| reaching_to(&predecessors, p.block)).collect();
    body.blocks.iter().enumerate().any(|(b, block)| {
        block.ops.clone().any(|i| {
            let follows = tests.iter().zip(&after).any(|(p, after)| (p.block as usize == b && i > p.at) || after[b]);
            let precedes = reads.iter().zip(&before).any(|(p, before)| (p.block as usize == b && i < p.at) || before[b]);
            follows && precedes && clobbers(i)
        })
    })
}

/// A place in a body: before op `at` of `block`, or at its terminator when `at` is the end of the
/// block's ops.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Point {
    block: BlockId,
    at: u32,
}

/// Per block, the place of the code inside `span`: its first op there, or its last when `last`,
/// the terminator counting as the last.
fn points(body: &FlowBody, span: Span, last: bool) -> Vec<Point> {
    let mut out = Vec::new();
    for (b, block) in body.blocks.iter().enumerate() {
        let mut inside = block.ops.clone().filter(|&i| span.contains(body.spans[i as usize]));
        let terminator = span.contains(block.span).then_some(block.ops.end);
        let at = if last { terminator.or_else(|| inside.next_back()) } else { inside.next().or(terminator) };
        out.extend(at.map(|at| Point { block: b as BlockId, at }));
    }
    out
}

pub fn implicit_throw(op: &Op) -> bool {
    observe::may_throw(op, ThrowMode::Structural)
}

/// The blocks control can enter from `block`: its successors, and where a throw inside it lands.
fn next(body: &FlowBody, block: BlockId) -> impl Iterator<Item = BlockId> + use<> {
    let b = &body.blocks[block as usize];
    let handler = b.unwind.filter(|_| matches!(b.term, Term::Throw(_)) || b.ops.clone().any(|at| implicit_throw(&body.ops[at as usize])));
    body.successors(block).chain(handler)
}

/// Per block, whether a path of at least one edge from one of `from` enters it.
fn reachable(body: &FlowBody, from: impl IntoIterator<Item = BlockId>) -> Vec<bool> {
    let mut seen = vec![false; body.blocks.len()];
    let mut stack: Vec<BlockId> = from.into_iter().flat_map(|b| next(body, b)).collect();
    while let Some(block) = stack.pop() {
        if !std::mem::replace(&mut seen[block as usize], true) {
            stack.extend(next(body, block));
        }
    }
    seen
}

fn predecessors(body: &FlowBody) -> Vec<Vec<BlockId>> {
    let mut out = vec![Vec::new(); body.blocks.len()];
    for from in 0..body.blocks.len() as BlockId {
        for to in next(body, from) {
            out[to as usize].push(from);
        }
    }
    out
}

/// Per block, whether a path of at least one edge from it enters `to`.
fn reaching_to(predecessors: &[Vec<BlockId>], to: BlockId) -> Vec<bool> {
    let mut seen = vec![false; predecessors.len()];
    let mut stack = predecessors[to as usize].clone();
    while let Some(block) = stack.pop() {
        if !std::mem::replace(&mut seen[block as usize], true) {
            stack.extend(&predecessors[block as usize]);
        }
    }
    seen
}

/// Whether a path from the entry reaches one of `b` without passing one of `a`. A throw before `a`
/// in its block still leaves through the block's unwind edge.
fn bypassed(body: &FlowBody, a: &[Point], b: &[Point]) -> bool {
    let first = |points: &[Point], block: BlockId| points.iter().filter(|p| p.block == block).map(|p| p.at).min();
    let mut seen = vec![false; body.blocks.len()];
    let mut stack = vec![0];
    while let Some(block) = stack.pop() {
        if std::mem::replace(&mut seen[block as usize], true) {
            continue;
        }
        let stop = first(a, block);
        if first(b, block).is_some_and(|at| stop.is_none_or(|stop| at < stop)) {
            return true;
        }
        match stop {
            None => stack.extend(next(body, block)),
            Some(stop) if stop > body.blocks[block as usize].ops.start => stack.extend(body.blocks[block as usize].unwind),
            Some(_) => {}
        }
    }
    false
}

/// The writes of `local` that reach `point`, given those that reach each block's start.
fn writes_at(body: &FlowBody, entering: &[BTreeSet<Def>], local: Local, point: Point) -> BTreeSet<Def> {
    let block = &body.blocks[point.block as usize];
    match (block.ops.start..point.at).rev().find(|&i| body.ops[i as usize].defines() == Some(local)) {
        Some(last) => BTreeSet::from([Def::Op(last)]),
        None => entering[point.block as usize].clone(),
    }
}

pub(super) fn definitions(body: &FlowBody, local: Local, block: BlockId, at: u32) -> Vec<Def> {
    let entering = reaching(body, local);
    if entering[block as usize].is_empty() {
        return Vec::new();
    }
    writes_at(body, &entering, local, Point { block, at }).into_iter().collect()
}

/// Branches every path to the use must take in the same direction.
pub(super) fn guard_edges(body: &FlowBody, block: BlockId) -> impl Iterator<Item = (BlockId, bool)> {
    let mut before = reaching_to(&predecessors(body), block);
    before[block as usize] = true;
    let use_at = Point { block, at: body.blocks[block as usize].ops.start };
    body.order.iter().filter_map(move |&(id, _)| {
        let branch = &body.blocks[id as usize];
        let Term::Branch { then, otherwise, .. } = branch.term else { return None };
        let holds = before[then as usize];
        let test = Point { block: id, at: branch.ops.end };
        (holds != before[otherwise as usize] && !bypassed(body, &[test], &[use_at])).then_some((id, holds))
    })
}

pub(super) fn between(
    body: &FlowBody,
    (start, from): (BlockId, u32),
    (end, to): (BlockId, u32),
) -> impl Fn(BlockId, u32, Option<BlockId>) -> bool {
    let after = reachable(body, [start]);
    let before = reaching_to(&predecessors(body), end);
    move |id, at, handler| {
        let follows = (id == start && at > from) || after[id as usize];
        follows
            && match handler {
                Some(next) => next == end || before[next as usize],
                None => (id == end && at < to) || before[id as usize],
            }
    }
}

/// A handler sees the last completed write before each operation that can throw.
fn reaching(body: &FlowBody, local: Local) -> Vec<BTreeSet<Def>> {
    let mut entering: Vec<BTreeSet<Def>> = vec![BTreeSet::new(); body.blocks.len()];
    if entering.is_empty() {
        return entering;
    }
    entering[0].insert(Def::Entry);
    let mut work: Vec<BlockId> = vec![0];
    while let Some(b) = work.pop() {
        let block = &body.blocks[b as usize];
        let mut normal = entering[b as usize].clone();
        let mut thrown = BTreeSet::new();
        for (i, op) in body.block_ops(b) {
            if block.unwind.is_some() && implicit_throw(op) {
                thrown.extend(normal.iter().copied());
            }
            if op.defines() == Some(local) {
                normal.clear();
                normal.insert(Def::Op(i));
            }
        }
        if matches!(block.term, Term::Throw(_)) {
            thrown.extend(normal.iter().copied());
        }
        let edges = body.successors(b).map(|to| (to, &normal)).chain(block.unwind.map(|to| (to, &thrown)));
        for (to, defs) in edges {
            let into = &mut entering[to as usize];
            let before = into.len();
            into.extend(defs.iter().copied());
            if into.len() != before {
                work.push(to);
            }
        }
    }
    entering
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{Arg, Block, Const, LocalInfo, Test, TyTag};

    const ENDED: u32 = 0;
    const OTHER: u32 = 1;

    fn span(start: u32, end: u32) -> Span {
        Span { start, end, line: 0, column: 0 }
    }

    /// A block: its ops with their spans, its terminator with its span, and its unwind edge.
    type Written = (Vec<(Op, Span)>, Term, Span, Option<BlockId>);

    /// A body of `locals` locals, the first named, from its blocks.
    fn body(locals: u32, blocks: Vec<Written>) -> FlowBody {
        let mut body = FlowBody::default();
        for local in 0..locals {
            let name = (local == 0).then_some(0);
            body.locals.push(LocalInfo { name, span: span(0, 0), tag: TyTag::Unknown, captured: false });
        }
        for (ops, term, at, unwind) in blocks {
            let start = body.ops.len() as u32;
            for (op, at) in ops {
                body.ops.push(op);
                body.spans.push(at);
            }
            body.blocks.push(Block { ops: start..body.ops.len() as u32, term, unwind, span: at });
        }
        body
    }

    fn constant(to: Local) -> Op {
        Op::Const { to, value: Const::Number(1.0) }
    }

    fn call(to: Local, args: &[Local]) -> Op {
        let args = args.iter().map(|&value| Arg { value, spread: false }).collect();
        Op::Call { to, callee: CalleeRef::Member { key: OTHER }, this: None, args, new: false }
    }

    fn branch(on: Local, then: BlockId, otherwise: BlockId) -> Term {
        Term::Branch { on, test: Test::Truthy, then, otherwise }
    }

    /// `try { throw e } catch {}` and on past the end.
    fn caught() -> FlowBody {
        body(
            2,
            vec![
                (vec![], Term::Throw(0), span(10, 20), Some(1)),
                (vec![(Op::Catch { to: 1 }, span(21, 30))], Term::Goto(2), span(21, 30), None),
                (vec![], Term::Return(None), span(40, 40), None),
            ],
        )
    }

    #[test]
    fn a_caught_throw_falls_off_the_end() {
        assert_eq!(can_complete(&caught(), 0), Exits { falls_off: true, returns: false, throws: false });
    }

    /// `try { f() } finally { g() }`: the normal copy of the `finally` falls off, the copy a throw
    /// enters throws again.
    #[test]
    fn a_finally_runs_on_each_way_out_and_rethrows() {
        let body = body(
            3,
            vec![
                (vec![(call(1, &[]), span(6, 9))], Term::Goto(1), span(6, 9), Some(2)),
                (vec![(call(2, &[]), span(22, 25))], Term::Return(None), span(30, 30), None),
                (vec![(Op::Catch { to: 1 }, span(12, 28)), (call(2, &[]), span(22, 25))], Term::Throw(1), span(12, 28), None),
            ],
        );
        assert_eq!(can_complete(&body, 0), Exits { falls_off: true, returns: false, throws: true });
        assert_eq!(can_complete(&body, 1), Exits { falls_off: true, returns: false, throws: true });
    }

    /// `try { throw e } finally { return 1 }`: the `return` in the `finally` drops the error.
    #[test]
    fn a_return_in_a_finally_swallows_the_throw() {
        let body = body(
            3,
            vec![
                (vec![], Term::Throw(0), span(6, 14), Some(2)),
                (vec![(constant(2), span(35, 36))], Term::Return(Some(2)), span(28, 37), None),
                (vec![(Op::Catch { to: 1 }, span(17, 39)), (constant(2), span(35, 36))], Term::Return(Some(2)), span(28, 37), None),
            ],
        );
        assert_eq!(can_complete(&body, 0), Exits { falls_off: false, returns: true, throws: false });
    }

    #[test]
    fn code_after_a_return_is_unreachable_but_a_handler_a_throw_enters_is_not() {
        let body = body(
            2,
            vec![
                (vec![(call(1, &[]), span(0, 3))], Term::Return(Some(1)), span(0, 10), Some(3)),
                (vec![(constant(1), span(11, 15))], Term::Goto(2), span(11, 15), None),
                (vec![], Term::Return(None), span(20, 20), None),
                (vec![(Op::Catch { to: 1 }, span(5, 9))], Term::Return(None), span(20, 20), None),
            ],
        );
        assert_eq!(unreachable_blocks(&body), [1, 2]);
        assert!(unreachable_blocks(&caught()).is_empty());
    }

    /// `x; if (c) { a } else { b }; d`, with `d` looping back to the test when `looped`.
    fn diamond(looped: bool) -> FlowBody {
        let tail = if looped { branch(0, 0, 4) } else { Term::Return(None) };
        body(
            1,
            vec![
                (vec![(constant(0), span(0, 1))], branch(0, 1, 2), span(2, 3), None),
                (vec![(constant(0), span(10, 11))], Term::Goto(3), span(10, 11), None),
                (vec![(constant(0), span(20, 21))], Term::Goto(3), span(20, 21), None),
                (vec![(constant(0), span(30, 31))], tail, span(40, 40), None),
                (vec![], Term::Return(None), span(40, 40), None),
            ],
        )
    }

    #[test]
    fn a_dominating_place_always_runs_first_and_a_branch_sometimes() {
        let body = diamond(false);
        assert_eq!(order(&body, span(0, 1), span(30, 31)), Order::Always);
        assert_eq!(order(&body, span(0, 1), span(2, 3)), Order::Always);
        assert_eq!(order(&body, span(10, 11), span(30, 31)), Order::Sometimes);
        assert_eq!(order(&body, span(10, 11), span(20, 21)), Order::Never);
        assert_eq!(order(&body, span(30, 31), span(10, 11)), Order::Never);
        assert_eq!(order(&diamond(true), span(30, 31), span(10, 11)), Order::Sometimes);
    }

    #[test]
    fn a_throw_before_a_place_bypasses_it_through_the_handler() {
        let body = body(
            2,
            vec![
                (vec![(call(1, &[]), span(0, 3)), (constant(1), span(5, 6))], Term::Goto(1), span(5, 6), Some(1)),
                (vec![(constant(1), span(10, 11))], Term::Return(None), span(20, 20), None),
            ],
        );
        assert_eq!(order(&body, span(5, 6), span(10, 11)), Order::Sometimes);
        assert_eq!(order(&body, span(0, 3), span(10, 11)), Order::Always);
    }

    /// `f(() => a); const g = () => b; o.k = g; (() => c)()`.
    #[test]
    fn a_callback_runs_with_the_body_only_when_its_caller_invokes_it_now() {
        let body = body(
            6,
            vec![(
                vec![
                    (Op::Closure { to: 1, function: 1 }, span(2, 10)),
                    (call(2, &[1]), span(0, 11)),
                    (Op::Closure { to: 3, function: 2 }, span(23, 31)),
                    (Op::Store { base: 0, key: Key::Static(OTHER), from: 3 }, span(33, 40)),
                    (Op::Closure { to: 4, function: 3 }, span(43, 51)),
                    (Op::Call { to: 5, callee: CalleeRef::Value(4), this: None, args: Vec::new(), new: false }, span(42, 54)),
                ],
                Term::Return(None),
                span(60, 60),
                None,
            )],
        );
        assert!(!runs_later(&body, span(8, 9), |_, _| Some(Invoked { now: true, ..Invoked::default() })));
        assert!(runs_later(&body, span(8, 9), |_, _| Some(Invoked { later: true, ..Invoked::default() })));
        assert!(runs_later(&body, span(8, 9), |_, _| None));
        assert!(runs_later(&body, span(29, 30), |_, _| None));
        assert!(!runs_later(&body, span(49, 50), |_, _| None));
        assert!(!runs_later(&body, span(33, 40), |_, _| None));
    }

    #[test]
    fn the_writes_of_both_branches_reach_the_join_and_a_later_write_kills_them() {
        let body = body(
            2,
            vec![
                (vec![(constant(0), span(0, 5))], branch(1, 1, 2), span(6, 7), None),
                (vec![(constant(0), span(10, 15))], Term::Goto(2), span(10, 15), None),
                (
                    vec![(call(1, &[0]), span(20, 25)), (constant(0), span(26, 30)), (call(1, &[0]), span(31, 35))],
                    Term::Return(None),
                    span(40, 40),
                    None,
                ),
            ],
        );
        assert_eq!(reaching_writes(&body, 0, span(20, 25)), [Def::Op(0), Def::Op(1)]);
        assert_eq!(reaching_writes(&body, 0, span(31, 35)), [Def::Op(3)]);
        assert_eq!(reaching_writes(&body, 0, span(6, 7)), [Def::Op(0)]);
    }

    /// `try { x = 1; f(); x = 2 } catch { use(x) }` for a parameter `x`.
    #[test]
    fn a_handler_sees_only_the_write_reaching_the_throwing_call() {
        let body = body(
            3,
            vec![
                (
                    vec![(constant(0), span(6, 11)), (call(1, &[]), span(13, 16)), (constant(0), span(18, 23))],
                    Term::Goto(2),
                    span(18, 23),
                    Some(1),
                ),
                (vec![(Op::Catch { to: 2 }, span(26, 40)), (call(1, &[0]), span(34, 40))], Term::Goto(2), span(26, 40), None),
                (vec![], Term::Return(None), span(50, 50), None),
            ],
        );
        assert_eq!(reaching_writes(&body, 0, span(34, 40)), [Def::Op(0)]);
        assert_eq!(reaching_writes(&body, 0, span(50, 50)), [Def::Op(0), Def::Op(2)]);
    }

    /// `if (this.ended) { <between>; this.ended } else { <other> }`, `this` being local 0.
    fn narrowed(between: Vec<Op>, other: Vec<Op>) -> FlowBody {
        let load = |to| Op::Load { to, base: 0, key: Key::Static(ENDED) };
        let between = between.into_iter().map(|op| (op, span(20, 31)));
        body(
            4,
            vec![
                (vec![(load(1), span(4, 14))], branch(1, 1, 2), span(4, 14), None),
                (between.chain([(load(3), span(33, 43))]).collect(), Term::Return(None), span(60, 60), None),
                (other.into_iter().map(|op| (op, span(50, 55))).collect(), Term::Return(None), span(60, 60), None),
            ],
        )
    }

    fn clobbered(body: &FlowBody, effects: Option<Effects>) -> bool {
        clobbered_between(body, span(4, 14), span(33, 43), &Key::Static(ENDED), |_| effects)
    }

    #[test]
    fn a_call_between_the_test_and_the_read_clobbers_the_member_unless_it_writes_nothing() {
        let body = narrowed(vec![call(2, &[])], Vec::new());
        assert!(clobbered(&body, None));
        assert!(clobbered(&body, Some(Effects::WRITES_ELEM)));
        assert!(!clobbered(&body, Some(Effects::NONE)));
        assert!(!clobbered(&body, Some(Effects::IO.with(Effects::THROWS))));
    }

    #[test]
    fn only_a_write_of_the_same_member_or_a_suspension_clobbers_it() {
        let store = |key| Op::Store { base: 2, key, from: 2 };
        assert!(clobbered(&narrowed(vec![store(Key::Static(ENDED))], Vec::new()), None));
        assert!(clobbered(&narrowed(vec![store(Key::Dynamic(2))], Vec::new()), None));
        assert!(!clobbered(&narrowed(vec![store(Key::Static(OTHER))], Vec::new()), None));
        assert!(clobbered(&narrowed(vec![Op::Await { to: 2, of: 2 }], Vec::new()), None));
        assert!(clobbered(&narrowed(vec![Op::Copy { to: 0, from: 2 }], Vec::new()), None));
        assert!(!clobbered(&narrowed(vec![constant(2)], Vec::new()), None));
    }

    #[test]
    fn a_call_on_a_branch_that_never_reaches_the_read_does_not_clobber_it() {
        assert!(!clobbered(&narrowed(Vec::new(), vec![call(2, &[])]), None));
        assert!(!clobbered(&narrowed(Vec::new(), Vec::new()), None));
    }

    /// `if (state.ended) { <between>; state.ended }` where `state` is module state.
    #[test]
    fn a_write_to_the_slot_the_object_was_loaded_from_clobbers_the_read() {
        let slot = Slot::Module(OTHER);
        let load = |to, base| Op::Load { to, base, key: Key::Static(ENDED) };
        let outer = |to| Op::LoadOuter { to, slot: slot.clone() };
        let build = |between: Op| {
            body(
                6,
                vec![
                    (vec![(outer(1), span(4, 9)), (load(2, 1), span(4, 15))], branch(2, 1, 2), span(4, 15), None),
                    (
                        vec![(between, span(20, 30)), (outer(4), span(33, 38)), (load(5, 4), span(33, 44))],
                        Term::Return(None),
                        span(60, 60),
                        None,
                    ),
                    (vec![], Term::Return(None), span(60, 60), None),
                ],
            )
        };
        let read = |body: &FlowBody| clobbered_between(body, span(4, 15), span(33, 44), &Key::Static(ENDED), |_| Some(Effects::NONE));
        assert!(read(&build(Op::StoreOuter { slot: slot.clone(), from: 3 })));
        assert!(!read(&build(Op::StoreOuter { slot: Slot::Module(ENDED), from: 3 })));
    }
}
