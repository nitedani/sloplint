//! The Engine 1 rules a body's shape decides: loops whose step, condition or body cannot do what a
//! loop is for, a value overwritten before any read, a function that recurses before it can return,
//! and a sort comparator that cannot order.

use super::ValueDomain;
use crate::flow::interp::Cx;
use crate::flow::numeric::NONE;
use crate::model::{BinOp, BlockId, CalleeRef, Cmp, Const, FlowBody, FlowKind, Key, Local, Op, Term, Test, UnOp};

pub(super) fn check(d: &mut ValueDomain, cx: &Cx) {
    let reachable = reachable(cx.body);
    for found in loops(cx.body) {
        single_iteration(d, cx, &found, &reachable);
        if reachable[found.back as usize] {
            let region = region(cx.body, &found);
            direction(d, cx, &found, &region);
            unmodified(d, cx, &found, &region);
            index_skip(d, cx, &found, &region);
        }
    }
    dead_overwrites(d, cx, &reachable);
    recursion(d, cx);
}

fn reachable(body: &FlowBody) -> Vec<bool> {
    let mut seen = vec![false; body.blocks.len()];
    for (block, _) in &body.order {
        seen[*block as usize] = true;
    }
    seen
}

/// A `while`, `for`, `for…of` or `for…in` loop, as the lowering emits it: the block before it and the
/// end of its body (or its update) both jump to the head with the loop statement's span, and the
/// head tests and enters the body right after it.
struct Loop {
    head: BlockId,
    /// The jump into the loop.
    entry: BlockId,
    /// The jump back to the head that ends a pass.
    back: BlockId,
}

fn loops(body: &FlowBody) -> Vec<Loop> {
    let mut found = Vec::new();
    for (h, head) in body.blocks.iter().enumerate() {
        let h = h as BlockId;
        let enters_body = match head.term {
            Term::Branch { then, .. } => then == h + 1,
            Term::Goto(to) => to == h + 1,
            _ => false,
        };
        if !enters_body {
            continue;
        }
        let into: Vec<BlockId> =
            (0..body.blocks.len() as BlockId).filter(|b| matches!(body.blocks[*b as usize].term, Term::Goto(t) if t == h)).collect();
        let Some(entry) = into.iter().copied().filter(|e| *e < h).max() else { continue };
        let span = body.blocks[entry as usize].span;
        let back = into.iter().copied().find(|b| *b > h && body.blocks[*b as usize].span == span);
        if let Some(back) = back
            && span.contains(head.span)
        {
            found.push(Loop { head: h, entry, back });
        }
    }
    found
}

/// The blocks of one pass: reachable from the body's start without the head, and reaching the back
/// jump. A throw inside a `try` reaches its `catch`.
fn region(body: &FlowBody, found: &Loop) -> Vec<bool> {
    let next = |b: BlockId| body.successors(b).chain(body.blocks[b as usize].unwind);
    let mut forward = vec![false; body.blocks.len()];
    let mut stack = vec![found.head + 1];
    while let Some(b) = stack.pop() {
        if b == found.head || std::mem::replace(&mut forward[b as usize], true) {
            continue;
        }
        stack.extend(next(b));
    }
    let mut preds: Vec<Vec<BlockId>> = vec![Vec::new(); body.blocks.len()];
    for b in 0..body.blocks.len() as BlockId {
        for s in next(b) {
            preds[s as usize].push(b);
        }
    }
    let mut backward = vec![false; body.blocks.len()];
    let mut stack = vec![found.back];
    while let Some(b) = stack.pop() {
        if b == found.head || std::mem::replace(&mut backward[b as usize], true) {
            continue;
        }
        stack.extend(preds[b as usize].iter().copied());
    }
    forward.iter().zip(&backward).map(|(f, b)| *f && *b).collect()
}

fn single_iteration(d: &mut ValueDomain, cx: &Cx, found: &Loop, reachable: &[bool]) {
    let body = cx.body;
    let head = &body.blocks[found.head as usize];
    if !reachable[found.head as usize] || !reachable[found.head as usize + 1] || matches!(head.term, Term::Branch { test: Test::More, .. })
    {
        return;
    }
    // Only the jump into the loop reaches its head: no pass ends, no `continue` runs.
    let again =
        (0..body.blocks.len() as BlockId).any(|b| b != found.entry && reachable[b as usize] && body.successors(b).any(|s| s == found.head));
    if again {
        return;
    }
    let span = body.blocks[found.entry as usize].span;
    let message = format!("`{}` returns, throws or breaks on every path through its body: it never runs a second pass", d.snippet(span));
    d.add(cx, FlowKind::SingleIterationLoop, span, message, &[(found.head | super::ON_BLOCK, "the loop's test")], None);
}

/// The local a step op writes and by how much: `i++`, `i -= 2`.
fn step(cx: &Cx, block: BlockId) -> Option<(Local, f64, u32)> {
    let body = cx.body;
    let ops = body.blocks[block as usize].ops.clone();
    for at in ops.clone() {
        let Op::Copy { to: counter, from } = body.ops[at as usize] else { continue };
        let Some(Op::Binary { op, a, b, .. }) = cx.defs[from as usize].map(|d| &body.ops[d as usize]) else { continue };
        if *a != counter || !matches!(op, BinOp::Add | BinOp::Sub) {
            continue;
        }
        let amount = constant(cx, *b)?;
        let signed = if *op == BinOp::Add { amount } else { -amount };
        return Some((counter, signed, at));
    }
    None
}

/// A number the local holds on every path, through `const` and unary minus.
fn constant(cx: &Cx, local: Local) -> Option<f64> {
    match cx.defs[local as usize].map(|d| &cx.body.ops[d as usize]) {
        Some(Op::Const { value: Const::Number(n), .. }) => Some(*n),
        Some(Op::Unary { op: UnOp::Neg, a, .. }) => constant(cx, *a).map(|n| -n),
        Some(Op::Copy { from, .. }) => constant(cx, *from),
        _ => None,
    }
}

/// Ops of the loop's blocks that write `local`, other than `except`.
fn writes(cx: &Cx, region: &[bool], local: Local, except: u32) -> bool {
    region
        .iter()
        .enumerate()
        .filter(|(_, r)| **r)
        .any(|(b, _)| cx.body.blocks[b].ops.clone().any(|at| at != except && cx.body.ops[at as usize].defines() == Some(local)))
}

fn direction(d: &mut ValueDomain, cx: &Cx, found: &Loop, region: &[bool]) {
    let Term::Branch { on, test: Test::Compare(cmp, other), .. } = cx.body.blocks[found.head as usize].term else { return };
    let Some((counter, amount, at)) = step(cx, found.back) else { return };
    if amount == 0.0 {
        return;
    }
    let up = match (counter == on, counter == other) {
        (true, _) => matches!(cmp, Cmp::Lt | Cmp::Le),
        (_, true) => matches!(cmp, Cmp::Gt | Cmp::Ge),
        _ => return,
    };
    let bound = if counter == on { other } else { on };
    if (amount > 0.0) == up || writes(cx, region, counter, at) || writes(cx, region, bound, NONE) {
        return;
    }
    let test = cx.body.blocks[found.head as usize].span;
    let message = format!(
        "`{}` moves the counter away from the only bound of `{}`: the loop never ends, or never runs",
        d.snippet(cx.body.spans[at as usize]),
        d.snippet(test)
    );
    d.add(
        cx,
        FlowKind::InvalidLoopDirection,
        test,
        message,
        &[(found.head | super::ON_BLOCK, "the bound"), (at, "the step goes the other way")],
        None,
    );
}

/// The named locals a condition computed inside the head block reads; `None` when it reads memory,
/// calls or awaits, which something else may change.
fn condition_locals(cx: &Cx, head: BlockId, local: Local, out: &mut Vec<Local>) -> Option<()> {
    let body = cx.body;
    if body.locals[local as usize].name.is_some() {
        if body.locals[local as usize].captured {
            return None;
        }
        out.push(local);
        return Some(());
    }
    let def = cx.defs[local as usize]?;
    if !body.blocks[head as usize].ops.contains(&def) {
        return None;
    }
    match &body.ops[def as usize] {
        Op::Const { .. } => Some(()),
        Op::Copy { from, .. } | Op::Unary { a: from, .. } => condition_locals(cx, head, *from, out),
        Op::Binary { a, b, .. } => {
            condition_locals(cx, head, *a, out)?;
            condition_locals(cx, head, *b, out)
        }
        _ => None,
    }
}

fn unmodified(d: &mut ValueDomain, cx: &Cx, found: &Loop, region: &[bool]) {
    let body = cx.body;
    let Term::Branch { on, ref test, otherwise, .. } = body.blocks[found.head as usize].term else { return };
    if matches!(test, Test::More | Test::Call(_)) {
        return;
    }
    let mut read = Vec::new();
    if condition_locals(cx, found.head, on, &mut read).is_none() {
        return;
    }
    if let Test::Eq { other, .. } | Test::Compare(_, other) | Test::In { key: other } | Test::InstanceOf(other) = test
        && condition_locals(cx, found.head, *other, &mut read).is_none()
    {
        return;
    }
    // No pass reaches the back jump through blocks this sees: nothing to judge.
    if read.is_empty() || !region[found.back as usize] {
        return;
    }
    for (b, inside) in region.iter().enumerate() {
        if !inside {
            continue;
        }
        let block = &body.blocks[b];
        let calls = block.ops.clone().any(|at| matches!(body.ops[at as usize], Op::Call { .. } | Op::Await { .. } | Op::Yield { .. }));
        let leaves = matches!(block.term, Term::Return(_) | Term::Throw(_))
            || body.successors(b as BlockId).any(|s| s != found.head && !region[s as usize] && s != otherwise);
        let exits_to_otherwise = body.successors(b as BlockId).any(|s| s == otherwise);
        if calls || leaves || exits_to_otherwise || block.unwind.is_some() {
            return;
        }
    }
    if read.iter().any(|l| writes(cx, region, *l, NONE)) {
        return;
    }
    let span = body.blocks[found.head as usize].span;
    let names: Vec<String> = read.iter().map(|l| format!("`{}`", d.name(cx, *l))).collect();
    let message = format!(
        "nothing in the loop changes {} that `{}` reads, and nothing leaves it: once it holds, it holds forever",
        names.join(", "),
        d.snippet(span)
    );
    d.add(cx, FlowKind::UnmodifiedLoopCondition, span, message, &[(found.head | super::ON_BLOCK, "the condition")], None);
}

fn index_skip(d: &mut ValueDomain, cx: &Cx, found: &Loop, region: &[bool]) {
    let body = cx.body;
    let Term::Branch { on: index, test: Test::Compare(Cmp::Lt | Cmp::Le, bound), .. } = body.blocks[found.head as usize].term else {
        return;
    };
    let Some(Op::Load { base: list, key: Key::Static(length), .. }) = cx.defs[bound as usize].map(|d| &body.ops[d as usize]) else {
        return;
    };
    if cx.atom(*length) != "length" || body.locals[*list as usize].name.is_none() {
        return;
    }
    let Some((counter, amount, _)) = step(cx, found.back) else { return };
    if counter != index || amount != 1.0 {
        return;
    }
    for (b, inside) in region.iter().enumerate() {
        if !inside || b as BlockId == found.back {
            continue;
        }
        for at in body.blocks[b].ops.clone() {
            let Op::Call { this: Some(receiver), args, .. } = &body.ops[at as usize] else { continue };
            if *receiver != *list || !matches!(super::named(cx, at), super::Named::Method("splice", _)) {
                continue;
            }
            let removes = args.first().is_some_and(|a| a.value == index)
                && args.get(1).is_some_and(|n| constant(cx, n.value).is_some_and(|n| n != 0.0));
            if removes && goes_round(cx, region, found, b as BlockId, at, index) {
                let span = body.spans[at as usize];
                let message = format!(
                    "`{}` shifts the next element into `{}`, and the loop's step then skips it",
                    d.snippet(span),
                    d.name(cx, index)
                );
                d.add(
                    cx,
                    FlowKind::LoopMutationIndexSkip,
                    span,
                    message,
                    &[(at, "an element is removed"), (found.head | super::ON_BLOCK, "the index goes on")],
                    None,
                );
                return;
            }
        }
    }
}

/// A path from the op at `at` reaches the loop's step without writing `index` or leaving the loop.
fn goes_round(cx: &Cx, region: &[bool], found: &Loop, block: BlockId, at: u32, index: Local) -> bool {
    let body = cx.body;
    if body.blocks[block as usize].ops.clone().filter(|o| *o > at).any(|o| body.ops[o as usize].defines() == Some(index)) {
        return false;
    }
    let mut seen = vec![false; body.blocks.len()];
    let mut stack: Vec<BlockId> = body.successors(block).collect();
    while let Some(b) = stack.pop() {
        if b == found.back {
            return true;
        }
        if !region[b as usize] || std::mem::replace(&mut seen[b as usize], true) {
            continue;
        }
        if body.blocks[b as usize].ops.clone().any(|o| body.ops[o as usize].defines() == Some(index)) {
            continue;
        }
        stack.extend(body.successors(b));
    }
    false
}

/// `let x = compute(); x = other()`: the first value is replaced on every path before a read.
fn dead_overwrites(d: &mut ValueDomain, cx: &Cx, reachable: &[bool]) {
    let body = cx.body;
    for (block, _) in &body.order {
        for at in body.blocks[*block as usize].ops.clone() {
            let Op::Copy { to: var, from } = body.ops[at as usize] else { continue };
            let info = &body.locals[var as usize];
            if info.name.is_none() || info.captured || var == body.this() {
                continue;
            }
            let computed = cx.defs[from as usize].is_some_and(|def| matches!(body.ops[def as usize], Op::Call { .. } | Op::Await { .. }));
            if !computed {
                continue;
            }
            if let Some(overwrite) = overwritten(body, *block, at, var, reachable) {
                let span = body.spans[at as usize];
                let name = d.name(cx, var);
                let message = format!(
                    "the value `{}` gives `{name}` is replaced on every path before anything reads it",
                    d.snippet(body.spans[cx.defs[from as usize].unwrap_or(at) as usize])
                );
                d.add(
                    cx,
                    FlowKind::DeadOverwriteBeforeRead,
                    span,
                    message,
                    &[(at, "assigned here"), (overwrite, "replaced here, unread")],
                    None,
                );
            }
        }
    }
}

/// The op that replaces `var` on every path from after `at` before a read of it, if one does. A path
/// that returns first reads it as far as this rule knows; a throw that leaves the function does not.
fn overwritten(body: &FlowBody, block: BlockId, at: u32, var: Local, reachable: &[bool]) -> Option<u32> {
    let mut first = None;
    let mut seen = vec![false; body.blocks.len()];
    let mut work: Vec<(BlockId, u32)> = vec![(block, at + 1)];
    while let Some((b, start)) = work.pop() {
        let current = &body.blocks[b as usize];
        let mut replaced = false;
        for o in start..current.ops.end {
            let op = &body.ops[o as usize];
            if op.uses().contains(&var) {
                return None;
            }
            let may_throw = matches!(op, Op::Call { .. } | Op::Await { .. } | Op::Load { .. } | Op::Iterate { .. } | Op::Yield { .. });
            if may_throw
                && let Some(handler) = current.unwind
                && !std::mem::replace(&mut seen[handler as usize], true)
            {
                work.push((handler, body.blocks[handler as usize].ops.start));
            }
            if op.defines() == Some(var) {
                first = Some(first.map_or(o, |f: u32| f.min(o)));
                replaced = true;
                break;
            }
        }
        if replaced {
            continue;
        }
        match current.term {
            Term::Return(_) => return None,
            Term::Branch { on, .. } if on == var => return None,
            Term::Throw(v) if v == var => return None,
            Term::Throw(_) => {
                if let Some(handler) = current.unwind
                    && !std::mem::replace(&mut seen[handler as usize], true)
                {
                    work.push((handler, body.blocks[handler as usize].ops.start));
                }
            }
            _ => {}
        }
        if let Term::Branch {
            test: Test::Eq { other, .. } | Test::Compare(_, other) | Test::In { key: other } | Test::InstanceOf(other),
            ..
        } = current.term
            && other == var
        {
            return None;
        }
        for s in body.successors(b) {
            if reachable[s as usize] && !std::mem::replace(&mut seen[s as usize], true) {
                work.push((s, body.blocks[s as usize].ops.start));
            }
        }
    }
    first
}

/// A function that calls itself before any path can return.
fn recursion(d: &mut ValueDomain, cx: &Cx) {
    let body = cx.body;
    if cx.function.is_async || body.ops.iter().any(|op| matches!(op, Op::Yield { .. } | Op::Await { .. })) {
        return;
    }
    let targets = &cx.program.calls.targets[cx.id];
    let this = body.this();
    let self_call = |at: u32| match &body.ops[at as usize] {
        Op::Call { callee: CalleeRef::Site(site), this: receiver, .. } => {
            targets.get(*site as usize).copied().flatten() == Some(cx.id) && receiver.is_none_or(|r| r == this)
        }
        _ => false,
    };
    let mut seen = vec![false; body.blocks.len()];
    let mut stack = vec![0];
    let mut first: Option<u32> = None;
    while let Some(b) = stack.pop() {
        if std::mem::replace(&mut seen[b as usize], true) {
            continue;
        }
        let block = &body.blocks[b as usize];
        if let Some(at) = block.ops.clone().find(|at| self_call(*at)) {
            first = Some(first.map_or(at, |f| f.min(at)));
            continue;
        }
        if matches!(block.term, Term::Return(_) | Term::Throw(_) | Term::Unreachable) {
            return;
        }
        stack.extend(body.successors(b));
    }
    let Some(at) = first else { return };
    let span = body.spans[at as usize];
    let message = format!(
        "`{}` runs on every path from the start of the function, before anything returns: the recursion never ends",
        d.snippet(span)
    );
    d.add(cx, FlowKind::UnconditionalRecursion, span, message, &[(at, "calls itself here, unconditionally")], None);
}

/// `xs.sort(compare)` where `compare` cannot order: it returns a boolean, never goes below or
/// above zero, or ignores one of the two elements.
pub(super) fn comparator(d: &mut ValueDomain, cx: &Cx, at: u32, argument: Option<Local>) {
    let Some(argument) = argument else { return };
    let Some(Op::Closure { function, .. }) = cx.defs[argument as usize].map(|def| &cx.body.ops[def as usize]) else { return };
    let Some(Some(compare)) = cx.facts.flows.get(*function) else { return };
    if compare.opaque || compare.params < 2 {
        return;
    }
    let uses = |local: Local| {
        compare.ops.iter().any(|op| op.uses().contains(&local))
            || compare.blocks.iter().any(|b| match b.term {
                Term::Branch { on, ref test, .. } => {
                    on == local || matches!(test, Test::Eq { other, .. } | Test::Compare(_, other) if *other == local)
                }
                Term::Return(Some(v)) | Term::Throw(v) => v == local,
                _ => false,
            })
    };
    let defs = |local: Local| -> Vec<&Op> { compare.ops.iter().filter(|op| op.defines() == Some(local)).collect() };
    let mut returns: Vec<Local> = Vec::new();
    for (block, _) in &compare.order {
        if let Term::Return(Some(v)) = compare.blocks[*block as usize].term {
            returns.push(v);
        }
    }
    let boolean = |op: &Op| match op {
        Op::Binary { op, .. } => {
            matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::StrictEq | BinOp::NotEq | BinOp::StrictNotEq)
        }
        Op::Unary { op: UnOp::Not, .. } | Op::Const { value: Const::Bool(_), .. } => true,
        _ => false,
    };
    let numbers = |v: Local| -> Option<Vec<f64>> {
        let mut out = Vec::new();
        for op in defs(v) {
            match op {
                Op::Const { value: Const::Number(n), .. } => out.push(*n),
                Op::Copy { from, .. } => match defs(*from).as_slice() {
                    [Op::Const { value: Const::Number(n), .. }] => out.push(*n),
                    [Op::Unary { op: UnOp::Neg, a, .. }] => match defs(*a).as_slice() {
                        [Op::Const { value: Const::Number(n), .. }] => out.push(-*n),
                        _ => return None,
                    },
                    _ => return None,
                },
                _ => return None,
            }
        }
        (!out.is_empty()).then_some(out)
    };
    let fault = if !uses(0) || !uses(1) {
        Some("ignores one of the two elements it compares")
    } else if !returns.is_empty() && returns.iter().all(|v| defs(*v).iter().all(|op| boolean(op)) && !defs(*v).is_empty()) {
        Some("returns a boolean, which `sort` reads as `0` or `1`, never as \"comes first\"")
    } else {
        let all: Option<Vec<f64>> = returns.iter().map(|v| numbers(*v)).collect::<Option<Vec<_>>>().map(|v| v.concat());
        match all {
            Some(values) if !values.is_empty() && values.iter().all(|n| *n >= 0.0) && values.iter().any(|n| *n > 0.0) => {
                Some("never returns a negative number, so no element ever comes first")
            }
            Some(values) if !values.is_empty() && values.iter().all(|n| *n <= 0.0) && values.iter().any(|n| *n < 0.0) => {
                Some("never returns a positive number, so no element ever comes second")
            }
            _ => None,
        }
    };
    let Some(fault) = fault else { return };
    let span = cx.body.spans[at as usize];
    let message = format!("the comparator of `{}` {fault}: the order depends on the engine", d.snippet(span));
    let def = cx.defs[argument as usize].unwrap_or(at);
    d.add(cx, FlowKind::BrokenSortComparator, span, message, &[(def, "the comparator"), (at, "sorts with it")], None);
}
