//! Prove that a call only computes its answer. An array callback can call
//! helpers, read a getter or run another callback. Follow the same chain
//! for short circuits, ignored results and exception handlers.

use super::interp::{Cx, Target, resolve};
use super::platform::{self, Of, Row};
use super::protocol::{def_op, method, root};
use crate::front::oracle;
use crate::model::{
    AllocKind, Arg, BinOp, Const, Effects, FlowBody, FunctionId, Local, MutationKind, Op, Piece, Program, Slot, Trust, TyTag, TypeEvidence,
    UnOp,
};
use crate::program::places::{Body, Place, Root, Selector};
use std::collections::BTreeSet;

pub(super) enum Origin {
    Closure(FunctionId),
    Boolean,
    Regex { stateful: bool },
}

/// A callback or a captured regular expression may come from an alias,
/// a module initializer or a re-export. Multiple definitions are ambiguous.
pub(super) fn origin(program: &Program, mut owner: Body, mut local: Local) -> Option<Origin> {
    let mut seen = BTreeSet::new();
    while seen.insert((owner, local)) {
        let body = owner.flow(program)?;
        let file = owner.file(program);
        let facts = &program.files[file];
        let op = unique_definition(body, local)?;
        match op {
            Op::Copy { from, .. } | Op::Assert { from, .. } => local = *from,
            Op::Closure { function, .. } => return Some(Origin::Closure(program.functions_of(file).start + function)),
            Op::Alloc { kind: AllocKind::Regex(index), .. } => {
                let flags = &facts.regexes[*index as usize].flags;
                // A literal allocated in this invocation starts at index zero.
                return Some(Origin::Regex { stateful: flags.contains(['g', 'y']) && seen.iter().any(|(b, _)| *b != owner) });
            }
            Op::LoadOuter { slot, .. } => match Place::binding(program, file, slot, None)? {
                Place(Root::Global, Selector::Field(name)) if &*name == "Boolean" => return Some(Origin::Boolean),
                Place(Root::Closure(id, _), Selector::Captured(cell)) => {
                    if facts.flows.iter().flatten().flat_map(|b| &b.ops).any(|op| matches!(op,Op::StoreOuter{slot:other,..} if other==slot))
                    {
                        return None;
                    }
                    owner = Body::Function(id);
                    local = cell;
                }
                Place(Root::Module(target), Selector::Field(name)) => {
                    owner = Body::Module(target);
                    let module = &program.files[target];
                    if module
                        .flows
                        .iter()
                        .flatten()
                        .flat_map(|b| &b.ops)
                        .any(|op| matches!(op,Op::StoreOuter{slot:Slot::Module(atom),..} if module.atoms[*atom as usize]==*name))
                    {
                        return None;
                    }
                    let mut writes = owner.flow(program)?.ops.iter().filter_map(|op| match op {
                        Op::StoreOuter { slot: Slot::Module(atom), from } if module.atoms[*atom as usize] == *name => Some(*from),
                        _ => None,
                    });
                    local = writes.next()?;
                    if writes.next().is_some() {
                        return None;
                    }
                }
                _ => return None,
            },
            _ => return None,
        }
    }
    None
}

fn unique_definition(body: &FlowBody, local: Local) -> Option<&Op> {
    let mut defs = body.ops.iter().filter(|op| op.defines() == Some(local));
    let def = defs.next()?;
    defs.next().is_none().then_some(def)
}

fn typed<'a>(cx: &Cx<'a>, at: u32) -> Option<&'a TypeEvidence> {
    let span = cx.body.spans[at as usize];
    cx.facts.oracle_types.get(&(span.start, span.end))
}

fn tag(cx: &Cx, local: Local) -> TyTag {
    let local = root(cx, local);
    match def_op(cx, local) {
        Some(Op::Const { value, .. }) => {
            return match value {
                Const::Undefined => TyTag::Undefined,
                Const::Null => TyTag::Null,
                Const::Number(_) => TyTag::Number,
                Const::String(_) => TyTag::String,
                Const::Bool(_) => TyTag::Bool,
                Const::BigInt(_) => TyTag::BigInt,
            };
        }
        Some(Op::Unary { op: UnOp::Plus, .. }) => return TyTag::Number,
        Some(Op::Unary { op: UnOp::Not, .. }) => return TyTag::Bool,
        Some(Op::Unary { op: UnOp::TypeOf, .. } | Op::Concat { .. }) => return TyTag::String,
        _ => {}
    }
    let info = &cx.body.locals[local as usize];
    let span = info.span;
    cx.defs[local as usize]
        .and_then(|at| typed(cx, at))
        .or_else(|| cx.facts.oracle_types.get(&(span.start, span.end)))
        .map_or(info.tag, |ty| ty.tag)
}

/// Use the type at this read, after any guard. A non-null assertion
/// changes the static answer without testing the underlying value.
fn nullable(cx: &Cx, at: u32, local: Local) -> bool {
    let value = root(cx, local);
    let span = cx.body.spans[at as usize];
    let decl = cx.body.locals[value as usize].span;
    let receiver = cx.facts.oracle_types.range((span.start, span.start)..(span.start, span.end)).next();
    let asserted = matches!(cx.defs[local as usize].map(|d| &cx.body.ops[d as usize]), Some(Op::Assert { .. }));
    let narrowed = receiver.filter(|_| !asserted).map(|(_, ty)| ty);
    narrowed
        .or_else(|| cx.defs[value as usize].and_then(|d| typed(cx, d)))
        .or_else(|| cx.facts.oracle_types.get(&(decl.start, decl.end)))
        .is_some_and(|ty| ty.nullable() || ty.is_any || ty.is_unknown)
}

/// Coercion can run user valueOf or Symbol.toPrimitive. BigInt also
/// introduces synchronous exceptions for mixed arithmetic and division.
fn scalar(tag: TyTag) -> bool {
    matches!(tag, TyTag::Bool | TyTag::Number | TyTag::String | TyTag::Undefined | TyTag::Null)
}

fn safe_binary(op: BinOp, a: TyTag, b: TyTag) -> bool {
    match op {
        BinOp::StrictEq | BinOp::StrictNotEq => true,
        BinOp::In | BinOp::InstanceOf => false,
        BinOp::Eq | BinOp::NotEq if [a, b].iter().any(|t| matches!(t, TyTag::Undefined | TyTag::Null)) => true,
        BinOp::Eq | BinOp::NotEq | BinOp::Gt | BinOp::Ge | BinOp::Lt | BinOp::Le => [a, b].iter().all(|&t| scalar(t) || t == TyTag::BigInt),
        _ => scalar(a) && scalar(b),
    }
}

/// Spreading into a fresh literal updates its contents. It does not replace
/// the allocation, even though the flow operation also defines its target.
fn fresh_literal(cx: &Cx, local: Local) -> bool {
    let mut defs = cx.body.ops.iter().filter(|op| op.defines() == Some(local));
    matches!(defs.next(), Some(Op::Alloc { kind: AllocKind::Array | AllocKind::Object, .. }))
        && defs.all(|op| matches!(op, Op::Spread { .. }))
}

/// Check every callee including getters and synchronous callback arguments.
/// A summary can say 'unknown' for a receiver whose type only the checker
/// recovered. In that case the call still needs a concrete platform contract.
pub(crate) fn reads_only(program: &Program, id: FunctionId) -> bool {
    // A caller can use the same helper twice. Only a back edge to an
    // unfinished call makes termination an outstanding obligation.
    let mut work = vec![(id, false)];
    let mut active = BTreeSet::new();
    let mut done = BTreeSet::new();
    while let Some((id, finish)) = work.pop() {
        if finish {
            active.remove(&id);
            done.insert(id);
            continue;
        }
        if done.contains(&id) {
            continue;
        }
        if !active.insert(id) {
            return false;
        }
        let mut pending = Vec::new();
        let Some(cx) = Cx::new(program, &program.summaries, id) else { return false };
        let summary = &program.summaries[id];
        if cx.function.is_async
            || cx.body.opaque
            || summary.trust != Trust::Exact
            || summary.throws.may()
            || !summary.effects.without(Effects::UNKNOWN).is_pure()
            || summary.params.iter().chain([&summary.this]).any(|p| p.mutates.kind != MutationKind::None)
        {
            return false;
        }
        for &(block, head) in &cx.body.order {
            if head {
                return false;
            }
            for (at, op) in cx.body.block_ops(block) {
                match op {
                    Op::Unary { op: UnOp::Plus | UnOp::Neg | UnOp::BitNot, a, .. } if !scalar(tag(&cx, *a)) => return false,
                    Op::Binary { op, a, b, .. } if !safe_binary(*op, tag(&cx, *a), tag(&cx, *b)) => return false,
                    Op::Load { base, .. } => {
                        if nullable(&cx, at, *base) {
                            return false;
                        }
                        let Some(ty) = typed(&cx, at) else {
                            return false;
                        };
                        if ty.is_any || ty.is_unknown {
                            return false;
                        }
                        for &getter in &ty.callee_candidates {
                            let Some(id) = oracle::implementation(program, getter) else { return false };
                            pending.push(id);
                        }
                    }
                    Op::Call { .. } if !read_call(&cx, at, &mut pending) => return false,
                    Op::Concat { parts, .. } if parts.iter().any(|part| matches!(part,Piece::Hole(v) if !scalar(tag(&cx,*v)))) => {
                        return false;
                    }
                    Op::Spread { from, shallow, .. } if *shallow || tag(&cx, *from) != TyTag::Array => return false,
                    Op::Delete { .. } | Op::StoreOuter { .. } | Op::Yield { .. } | Op::Await { .. } | Op::Iterate { .. } => return false,
                    Op::Store { base, .. } if !fresh_literal(&cx, *base) => return false,
                    _ => {}
                }
            }
        }
        work.push((id, true));
        work.extend(pending.into_iter().map(|callee| (callee, false)));
    }
    true
}

/// Trust the intrinsic only when the declaration is from the TypeScript
/// library. A user method with an identical name can do arbitrary work.
pub(crate) fn intrinsic(cx: &Cx, at: u32) -> Option<&'static Row> {
    if !typed(cx, at)?.bundled {
        return None;
    }
    if let Some((receiver, name)) = method(cx, at) {
        if nullable(cx, at, receiver) {
            return None;
        }
        let tag = tag(cx, receiver);
        if let Some(row) = platform::method(tag, name).filter(|row| row.of == Of::Method(tag)) {
            return Some(row);
        }
    }
    match resolve(cx, at) {
        Target::Platform(row) => Some(row),
        _ => None,
    }
}

/// A callback that can throw also gives the surrounding catch a purpose.
/// Require a body for each callback the operation can actually invoke.
pub(crate) fn harmless(cx: &Cx, at: u32) -> bool {
    let mut pending = Vec::new();
    read_call(cx, at, &mut pending) && pending.into_iter().all(|id| reads_only(cx.program, id))
}

fn read_call(cx: &Cx, at: u32, pending: &mut Vec<FunctionId>) -> bool {
    let program = cx.program;
    let Op::Call { args, this, .. } = &cx.body.ops[at as usize] else { return false };
    if let Target::Function { id, summary } = resolve(cx, at) {
        if id >= program.calls.functions.len() {
            return summary.effects.is_pure()
                && !summary.throws.may()
                && summary
                    .params
                    .iter()
                    .chain([&summary.this])
                    .all(|p| p.mutates.kind == MutationKind::None && !p.invoked.now && !p.invoked.later);
        }
        pending.push(id);
        return true;
    }
    let Some(row) = intrinsic(cx, at) else {
        return false;
    };
    if row.of == Of::Method(TyTag::Regex) && row.member == "test" {
        return this
            .is_some_and(|receiver| matches!(origin(program, Body::Function(cx.id), receiver), Some(Origin::Regex { stateful: false })));
    }
    if !row.effects.is_pure()
        || row.receiver != MutationKind::None
        || row.writes_arg.is_some()
        || row.throws
        || row.later != 0
        || row.contract.is_some()
    {
        return false;
    }
    if !valid_arguments(cx, at, row, args) {
        return false;
    }
    for (i, arg) in args.iter().enumerate() {
        if arg.spread {
            return false;
        }
        if row.now.checked_shr(i as u32).unwrap_or(0) & 1 == 1 {
            if i == 1 && row.of == Of::Method(TyTag::String) && tag(cx, arg.value) == TyTag::String {
                continue;
            }
            match origin(program, Body::Function(cx.id), arg.value) {
                Some(Origin::Boolean) => {}
                Some(Origin::Closure(id)) => pending.push(id),
                _ => return false,
            }
        }
    }
    true
}

/// Some built-ins throw only for particular arguments. A call in a try
/// block may exist solely to check such a precondition.
pub(crate) fn valid_arguments(cx: &Cx, at: u32, row: &Row, args: &[Arg]) -> bool {
    match row.of {
        Of::Method(TyTag::String) if matches!(row.member, "replace" | "replaceAll" | "split" | "match" | "matchAll") => {
            let Some(pattern) = args.first() else {
                return row.member == "split";
            };
            let global_required = matches!(row.member, "replaceAll" | "matchAll");
            match def_op(cx, pattern.value) {
                Some(Op::Const { value: Const::String(_), .. }) => !matches!(row.member, "match" | "matchAll"),
                Some(Op::Alloc { kind: AllocKind::Regex(i), .. }) => !global_required || cx.facts.regexes[*i as usize].flags.contains('g'),
                _ => false,
            }
        }
        Of::Method(TyTag::Array) if matches!(row.member, "reduce" | "reduceRight") => args.len() >= 2,
        Of::Method(TyTag::Array) if row.member == "with" => {
            let Some((receiver, _)) = method(cx, at) else { return false };
            let Some(&size) = cx.body.array_lengths.get(&receiver) else { return false };
            let Some(Op::Const { value: Const::Number(n), .. }) = args.first().and_then(|a| def_op(cx, a.value)) else {
                return false;
            };
            n.trunc() >= -(size as f64) && n.trunc() < size as f64
        }
        _ => true,
    }
}
