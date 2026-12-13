//! Recheck a narrowed condition against the location and writes visible to the flow interpreter.

use crate::finding::Span;
use crate::flow::interp::{Cx, Target, resolve};
use crate::flow::query::clobbered_between;
use crate::model::{Effects, FileId, Key, Local, Op, Program, Slot, Term};
use oxc_ast::AstKind;
use oxc_ast::ast::{Expression, IdentifierReference, MethodDefinitionKind};
use oxc_semantic::{NodeId, Semantic};
use oxc_span::GetSpan;

const NARROWED: &[&str] = &["alwaysTruthy", "alwaysFalsy", "never", "comparisonBetweenLiteralTypes", "noOverlapBooleanExpression"];

pub fn blind_spot(program: &Program, file: FileId, semantic: &Semantic, node: NodeId, id: &str) -> bool {
    let narrowed = NARROWED.contains(&id);
    let variable = |r: &IdentifierReference| {
        let scoping = semantic.scoping();
        let Some(symbol) = r.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else {
            return portable(r);
        };
        let mutable = narrowed && scoping.get_resolved_references(symbol).any(|r| r.is_write());
        let declaration = semantic.nodes().kind(scoping.symbol_declaration(symbol)).span();
        let Some(cx) = context(program, file, r.span) else { return mutable };
        let Some(local) = cx.body.locals.iter().position(|l| l.span.start == declaration.start && l.span.end == declaration.end) else {
            return mutable;
        };
        if let Some(version) = unchecked_cast(&cx, local as Local, r.span.start)
            && !cx.body.blocks.iter().any(|b| {
                use crate::model::Test;
                version <= b.span.start
                    && b.span.end <= r.span.start
                    && matches!(b.term,Term::Branch{on,test:Test::Truthy|Test::Null|Test::Nullish,..} if on==local as Local)
            })
        {
            return true;
        }
        if !mutable {
            return false;
        }
        let last_test = cx
            .body
            .blocks
            .iter()
            .filter_map(|b| match b.term {
                Term::Branch { on, .. } if on == local as Local && b.span.end <= r.span.start => Some(b.span.end),
                _ => None,
            })
            .max();
        let from = last_test.unwrap_or(declaration.end);
        if last_test.is_some()
            && scoping.get_resolved_references(symbol).any(|reference| {
                let at = semantic.nodes().kind(reference.node_id()).span();
                reference.is_write() && from <= at.start && at.end <= r.span.start
            })
        {
            return true;
        }
        cx.body.locals[local].captured
            && cx.body.spans.iter().enumerate().any(|(i, at)| {
                from <= at.start
                    && at.end <= r.span.start
                    && match cx.body.ops[i] {
                        Op::Await { .. } | Op::Yield { .. } => true,
                        Op::Call { .. } => effects(&cx, i as u32).is_none_or(|e| e.any(Effects::WRITES_SLOT.with(Effects::UNKNOWN))),
                        _ => false,
                    }
            })
    };
    let member =
        |object: &Expression, read| on_portable_global(semantic, object) || narrowed && unstable_member(program, file, semantic, read);
    let subject = |e: &Expression| {
        let mut e = e.get_inner_expression();
        if let Expression::UnaryExpression(unary) = e {
            e = unary.argument.get_inner_expression();
        }
        match e {
            Expression::Identifier(r) => variable(r),
            _ => object_of(e).is_some_and(|object| member(object, e.span())),
        }
    };
    let read = semantic.nodes().kind(node);
    let object = match read {
        AstKind::BinaryExpression(binary) => return subject(&binary.left) || subject(&binary.right),
        AstKind::UnaryExpression(unary) => return subject(&unary.argument),
        AstKind::CallExpression(call) if call.optional => return subject(&call.callee),
        AstKind::IdentifierReference(reference) => return variable(reference),
        AstKind::StaticMemberExpression(m) => &m.object,
        AstKind::ComputedMemberExpression(m) => &m.object,
        AstKind::PrivateFieldExpression(m) => &m.object,
        _ => return false,
    };
    if id == "neverOptionalChain" { subject(object) } else { member(object, read.span()) }
}

/// Checking the runtime representation of an untyped input is useful even if a
/// cast has promised a narrower type. A later assignment replaces that input.
fn unchecked_cast(cx: &Cx, local: Local, before: u32) -> Option<u32> {
    let write = cx
        .body
        .ops
        .iter()
        .zip(&cx.body.spans)
        .filter(|(op, span)| op.defines() == Some(local) && span.end <= before)
        .max_by_key(|(_, span)| span.end);
    let (Op::Copy { from, .. }, assignment) = write? else { return None };
    let at = cx.defs[*from as usize]?;
    let Op::Assert { from, claim: crate::model::Claim::As(_), .. } = cx.body.ops[at as usize] else { return None };
    let span = if from < cx.body.this() && !cx.body.ops.iter().any(|op| op.defines() == Some(from)) {
        cx.body.locals[from as usize].span
    } else if let Some(input) = cx.defs[from as usize] {
        cx.body.spans[input as usize]
    } else {
        return None;
    };
    cx.facts.oracle_types.get(&(span.start, span.end)).is_some_and(|ty| ty.is_any || ty.is_unknown).then_some(assignment.end)
}

fn context(program: &Program, file: FileId, read: oxc_span::Span) -> Option<Cx<'_>> {
    let span = Span { start: read.start, end: read.end, line: 0, column: 0 };
    let id = program.function_at(&program.files[file].path, span)?;
    Cx::new(program, &program.summaries, id)
}

fn effects(cx: &Cx, at: u32) -> Option<Effects> {
    match resolve(cx, at) {
        Target::Function { summary, .. } => Some(summary.effects),
        Target::Platform(row) => Some(row.effects),
        Target::Unknown => None,
    }
}

/// A receiver is a binding or slot followed by a path of stable keys.
#[derive(PartialEq)]
enum Root {
    Local(Local),
    Outer(Slot),
}

fn location(cx: &Cx, mut base: Local) -> (Root, Vec<Key>) {
    let mut path = vec![];
    while cx.body.locals[base as usize].name.is_none() {
        let Some(at) = cx.defs[base as usize] else { break };
        match &cx.body.ops[at as usize] {
            Op::LoadOuter { slot, .. } => return (Root::Outer(slot.clone()), path),
            Op::Load { base: receiver, key, .. } => {
                path.push(key.clone());
                base = *receiver;
            }
            _ => break,
        }
    }
    (Root::Local(base), path)
}

/// On unchecked input, "object" still includes null and "defined" still
/// includes false. A repeat of the same test needs no such exception.
fn distinct_checks(cx: &Cx, earlier: Local, read: Local) -> bool {
    use crate::model::{BinOp, Const, Test, UnOp};
    let checked_against = |value: Local| {
        cx.body.ops.iter().find_map(|op| {
            let Op::Binary { op: BinOp::StrictEq | BinOp::StrictNotEq, a, b, .. } = *op else { return None };
            let other = if a == value {
                b
            } else if b == value {
                a
            } else {
                return None;
            };
            match &cx.body.ops[cx.defs[other as usize]? as usize] {
                Op::Const { value, .. } => Some(value),
                _ => None,
            }
        })
    };
    let current = checked_against(read);
    let branch = |value: Local| {
        cx.body.blocks.iter().find_map(|block| match &block.term {
            Term::Branch { on, test, .. } if *on == value => Some(test),
            _ => None,
        })
    };
    let null_check = matches!(current, Some(Const::Null)) || matches!(branch(read), Some(Test::Null));
    let truth_check = matches!(current, Some(Const::Bool(_)))
        || matches!(branch(read), Some(Test::Truthy))
        || cx.body.ops.iter().any(|op| matches!(op, Op::Unary{op:UnOp::Not,a,..} if *a==read));
    if null_check || truth_check {
        if matches!(checked_against(earlier), Some(Const::Undefined)) || matches!(branch(earlier), Some(Test::Undefined)) {
            return true;
        }
        let object = |a| cx.atom(a) == "object";
        if null_check {
            return matches!(branch(earlier),Some(Test::TypeOf(a)) if object(*a))
                || cx.body.ops.iter().any(|op| {
                    matches!(op, Op::Unary{to,op:UnOp::TypeOf,a} if *a==earlier &&
                matches!(checked_against(*to),Some(Const::String(s)) if object(*s)))
                });
        }
    }
    false
}

fn unstable_member(program: &Program, file: FileId, semantic: &Semantic, read: oxc_span::Span) -> bool {
    let Some(cx) = context(program, file, read) else { return true };
    let body = cx.body;
    let Some((at, base, key, read_value)) = body.ops.iter().enumerate().find_map(|(i, op)| match op {
        Op::Load { base, key, to } if body.spans[i].start == read.start && body.spans[i].end == read.end => Some((i, *base, key, *to)),
        _ => None,
    }) else {
        return true;
    };
    let receiver = location(&cx, base);
    let checks = body.ops.iter().enumerate().filter_map(|(i, op)| match op {
        Op::Load { to, base, key: earlier }
            if body.spans[i].end <= read.start
                && earlier == key
                && location(&cx, *base) == receiver
                && body.blocks.iter().any(|b| {
                    matches!(b.term,Term::Branch {on,..} if on == *to)
                        || b.span.contains(body.spans[i]) && matches!(b.term, Term::Branch { .. })
                }) =>
        {
            Some((body.spans[i], *to))
        }
        _ => None,
    });
    let Some((first, _)) = checks.clone().max_by_key(|(span, _)| span.end) else {
        return true;
    };
    if let Root::Local(local) = receiver.0
        && let Some(version) = unchecked_cast(&cx, local, read.start)
        && checks.filter(|(span, _)| span.start >= version).all(|(_, prior)| distinct_checks(&cx, prior, read_value))
    {
        return true;
    }
    let last = body.spans[at];
    if clobbered_between(body, first, last, key, |at| effects(&cx, at)) {
        return true;
    }
    // A computed key, any parent of a nested member, and a setter can change the location too.
    body.ops.iter().enumerate().any(|(i,op)| {
        let span = body.spans[i];
        if span.start < first.end || span.end > read.start { return false; }
        if let Some(to) = op.defines() {
            return key == &Key::Dynamic(to) || receiver.0 == Root::Local(to) || receiver.1.contains(&Key::Dynamic(to));
        }
        match op {
            Op::Store { key: written,.. } | Op::Delete { key: written,.. } => {
                receiver.1.contains(written) || matches!(written, Key::Static(k) if semantic.nodes().iter().any(|n| {
                    matches!(n.kind(), AstKind::MethodDefinition(m) if m.kind == MethodDefinitionKind::Set && m.key.static_name().as_ref().and_then(|n| n.as_str()) == Some(cx.atom(*k)))
                }))
            }
            Op::StoreOuter { slot,.. } => receiver.0 == Root::Outer(slot.clone()),
            _ => false,
        }
    })
}

/// Host objects differ across runtimes. ECMAScript intrinsics are present in every selected realm.
fn portable(r: &IdentifierReference) -> bool {
    !matches!(
        r.name.as_str(),
        "undefined"
            | "NaN"
            | "Infinity"
            | "Object"
            | "Array"
            | "String"
            | "Boolean"
            | "Number"
            | "Math"
            | "JSON"
            | "Date"
            | "RegExp"
            | "Function"
            | "Error"
            | "Promise"
            | "Map"
            | "Set"
            | "Symbol"
    )
}

fn object_of<'e, 'a>(e: &'e Expression<'a>) -> Option<&'e Expression<'a>> {
    match e {
        Expression::ChainExpression(chain) => chain.expression.as_member_expression().map(|m| m.object()),
        e => e.as_member_expression().map(|m| m.object()),
    }
}

fn on_portable_global(semantic: &Semantic, e: &Expression) -> bool {
    let mut e = e.get_inner_expression();
    while let Some(object) = object_of(e) {
        e = object.get_inner_expression();
    }
    matches!(e, Expression::Identifier(r) if portable(r) && r.reference_id.get().is_none_or(|id| semantic.scoping().get_reference(id).symbol_id().is_none()))
}
