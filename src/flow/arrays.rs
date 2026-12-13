//! Two observations change when an intermediate array disappears. A short
//! circuit skips calls after a match. Flattening early reads each result
//! before later callbacks could mutate it. Check both against linked bodies.

use super::interp::Cx;
use super::observation::{Origin, origin, reads_only};
use super::protocol::{def_op, root};
use crate::model::{ArrayPass, ArrayUse, BinOp, Const, FileId, FlowBody, FunctionId, Key, Local, Op, Program, Term, TyTag};
use crate::program::places::Body;
use std::collections::BTreeSet;

pub fn equivalent(program: &Program, file: FileId, pass: &ArrayPass) -> bool {
    let facts = &program.files[file];
    let native = |key| facts.oracle_types.get(&key).is_some_and(|ty| ty.bundled && ty.tag == TyTag::Array);
    if !native(pass.call) || !facts.oracle_types.get(&pass.receiver).is_some_and(|ty| ty.tag == TyTag::Array) {
        return false;
    }
    if pass.usage == ArrayUse::FlatMap && !native((pass.span.start, pass.span.end)) {
        return false;
    }
    let body = pass.owner.map_or(Body::Module(file), |index| Body::Function(program.functions_of(file).start + index));
    let Some(flow) = body.flow(program).filter(|b| !b.opaque) else { return false };
    let Some((receiver, callback)) = flow.ops.iter().zip(&flow.spans).find_map(|(op, span)| match op {
        Op::Call { this: Some(receiver), args, .. } if (span.start, span.end) == pass.call => Some((*receiver, args.first()?.value)),
        _ => None,
    }) else {
        return false;
    };
    if replaced_method(flow, receiver, &facts.atoms, pass.usage) {
        return false;
    }
    match origin(program, body, callback) {
        Some(Origin::Boolean) => true,
        Some(Origin::Closure(id)) => {
            if pass.usage == ArrayUse::Find && !dense(flow, receiver) && !skips_hole(program, id) {
                return false;
            }
            reads_only(program, id)
        }
        _ => false,
    }
}

/// TypeScript still resolves an assigned method to its declaration in lib.d.ts.
/// Follow its receiver through aliases before trusting that declaration.
fn replaced_method(body: &FlowBody, receiver: Local, atoms: &[String], usage: ArrayUse) -> bool {
    let names = match usage {
        ArrayUse::FlatMap => ["map", "flatMap"],
        ArrayUse::Find => ["filter", "find"],
        _ => ["filter", "some"],
    };
    let mut aliases = BTreeSet::from([receiver]);
    let mut edges = Vec::new();
    let mut written = Vec::new();
    for op in &body.ops {
        match op {
            Op::Copy { from, to } | Op::Assert { from, to, .. } => edges.push((*from, *to)),
            Op::Store { base, key, .. } | Op::Delete { base, key, .. } => match key {
                Key::Static(atom) if names.contains(&atoms[*atom as usize].as_str()) => written.push(*base),
                Key::Dynamic(_) => written.push(*base),
                _ => {}
            },
            _ => {}
        }
    }
    if written.is_empty() {
        return false;
    }
    loop {
        let n = aliases.len();
        for &(from, to) in &edges {
            if aliases.contains(&from) || aliases.contains(&to) {
                aliases.extend([from, to]);
            }
        }
        if aliases.len() == n {
            return written.iter().any(|base| aliases.contains(base));
        }
    }
}

/// Filter skips absent indices. Find visits them with undefined. A direct
/// literal has no intervening alias and its retained index writes prove density.
fn dense(body: &FlowBody, receiver: Local) -> bool {
    let Some(&len) = body.array_lengths.get(&receiver) else { return false };
    body.ops.iter().filter(|op| matches!(op,Op::Store{base,key:Key::Index(_),..} if *base==receiver)).count() == len
}

fn skips_hole(program: &Program, id: FunctionId) -> bool {
    let Some(cx) = Cx::new(program, &program.summaries, id) else { return false };
    if cx.body.params == 0 {
        return false;
    }
    let constant = |v| matches!(def_op(&cx, v), Some(Op::Const { value: Const::Number(_) | Const::String(_) | Const::Bool(_), .. }));
    // Do not infer this from a parameter's declared type. The value in a
    // missing slot is undefined even for a TypeScript number[].
    cx.body.ops.iter().all(|op| matches!(op, Op::Const { .. } | Op::Binary { .. } | Op::Copy { .. } | Op::Assert { .. }))
        && cx.body.order.iter().all(|&(block, _)| match cx.body.blocks[block as usize].term {
            Term::Return(Some(v)) if root(&cx, v) == 0 => true,
            Term::Return(Some(v)) => match def_op(&cx, v) {
                Some(Op::Binary { op: BinOp::Gt | BinOp::Ge | BinOp::Lt | BinOp::Le | BinOp::StrictEq | BinOp::Eq, a, b, .. }) => {
                    (root(&cx, *a) == 0 && constant(*b)) || (root(&cx, *b) == 0 && constant(*a))
                }
                Some(Op::Const { value: Const::Bool(false) | Const::Undefined | Const::Null, .. }) => true,
                _ => false,
            },
            _ => true,
        })
}
