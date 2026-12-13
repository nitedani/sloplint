//! Where an `unnecessary-condition` verdict is the type checker's blind spot rather than the code's.
//!
//! TypeScript keeps a property's or a reassigned variable's narrowing across the calls, awaits and
//! callbacks that may change it (`if (this.ended) return` after `this.send()`), and its lib declares
//! globals that some runtimes lack (`navigator.clipboard`, `globalThis.localStorage`).

use crate::finding::Span;
use crate::flow::interp::{Cx, Target, resolve};
use crate::flow::query::clobbered_between;
use crate::model::{FileId, Key, Program};
use oxc_ast::AstKind;
use oxc_ast::ast::{Expression, IdentifierReference, MemberExpression};
use oxc_semantic::{NodeId, Semantic};

/// The verdicts TypeScript reaches by narrowing.
const NARROWED: &[&str] = &["alwaysTruthy", "alwaysFalsy", "never", "comparisonBetweenLiteralTypes", "noOverlapBooleanExpression"];

/// The narrowed verdicts whose guarded code never runs. The others on a property read are mostly a
/// deliberate last case of a union or a check of data a cast vouches for: those stay distrusted.
const DEAD: &[&str] = &["alwaysFalsy", "never"];

/// Whether the verdict `id` about the condition at `node` of `file` rests on narrowing that a call,
/// a write or a suspension may have undone, or on a global some runtime may lack.
pub fn blind_spot(program: &Program, file: FileId, semantic: &Semantic, node: NodeId, id: &str) -> bool {
    let narrowed = NARROWED.contains(&id);
    let undone = |m: (&str, oxc_span::Span)| !DEAD.contains(&id) || undone(program, file, semantic, m);
    let misjudged = |e: &Expression| {
        let e = e.get_inner_expression();
        on_global(semantic, e)
            || narrowed
                && (member_object(e).is_some() && member(e).is_none_or(undone)
                    || matches!(e, Expression::Identifier(r) if reassigned(semantic, r)))
    };
    let read = match semantic.nodes().kind(node) {
        AstKind::BinaryExpression(binary) => return misjudged(&binary.left) || misjudged(&binary.right),
        AstKind::UnaryExpression(unary) => return misjudged(&unary.argument),
        AstKind::CallExpression(call) if call.optional => return misjudged(&call.callee),
        AstKind::IdentifierReference(reference) => return global(semantic, reference) || narrowed && reassigned(semantic, reference),
        AstKind::StaticMemberExpression(member) => {
            Read::Static(member.object.get_inner_expression(), member.property.name.as_str(), member.span)
        }
        AstKind::ComputedMemberExpression(member) => Read::Other(&member.object),
        AstKind::PrivateFieldExpression(member) => Read::Other(&member.object),
        _ => return false,
    };
    let object = match read {
        Read::Static(object, _, _) | Read::Other(object) => object,
    };
    // `a?.b` is reported at the whole read; its subject is `a`.
    if id == "neverOptionalChain" {
        return misjudged(object);
    }
    on_global(semantic, object)
        || narrowed
            && match read {
                Read::Static(_, name, span) => undone((name, span)),
                Read::Other(_) => true,
            }
}

/// The member read a verdict is about.
enum Read<'e, 'a> {
    /// `object.name`, at its span.
    Static(&'e Expression<'a>, &'e str, oxc_span::Span),
    /// A computed or private read, whose key the flow body does not name: always distrusted.
    Other(&'e Expression<'a>),
}

/// A static property read `object.name`, through `?.` too: its name and span.
fn member<'e>(e: &'e Expression) -> Option<(&'e str, oxc_span::Span)> {
    let e = match e {
        Expression::ChainExpression(chain) => chain.expression.as_member_expression()?,
        e => e.as_member_expression()?,
    };
    match e {
        MemberExpression::StaticMemberExpression(m) => Some((m.property.name.as_str(), m.span)),
        _ => None,
    }
}

/// Whether, in the function around the read of `name` at `read`, a call, a write or a suspension
/// may change that property between the first earlier test of the same read and this one. Without
/// such a test, or a lowered body to ask, the narrowing is distrusted.
fn undone(program: &Program, file: FileId, semantic: &Semantic, (name, read): (&str, oxc_span::Span)) -> bool {
    let facts = &program.files[file];
    let text = &semantic.source_text()[read.start as usize..read.end as usize];
    let Some((index, function)) = facts
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| f.span.start <= read.start && read.end <= f.span.end)
        .min_by_key(|(_, f)| f.span.end - f.span.start)
    else {
        return true;
    };
    let test = semantic.nodes().iter().find_map(|n| match n.kind() {
        AstKind::StaticMemberExpression(m)
            if function.span.start <= m.span.start
                && m.span.end <= read.start
                && &semantic.source_text()[m.span.start as usize..m.span.end as usize] == text =>
        {
            Some(m.span)
        }
        _ => None,
    });
    let Some(test) = test else { return true };
    let Some(key) = facts.atoms.iter().position(|a| a == name) else { return true };
    let first = program.calls.functions.partition_point(|(f, _)| *f < file);
    let Some(cx) = Cx::new(program, &program.summaries, first + index) else { return true };
    let span = |s: oxc_span::Span| Span { start: s.start, end: s.end, line: 0, column: 0 };
    clobbered_between(cx.body, span(test), span(read), &Key::Static(key as u32), |at| match resolve(&cx, at) {
        Target::Function { summary, .. } => Some(summary.effects),
        Target::Platform(row) => Some(row.effects),
        Target::Unknown => None,
    })
}

/// A variable written after its declaration, by an assignment or an update.
fn reassigned(semantic: &Semantic, reference: &IdentifierReference) -> bool {
    let scoping = semantic.scoping();
    let symbol = reference.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id());
    symbol.is_some_and(|symbol| scoping.get_resolved_references(symbol).any(|r| r.is_write()))
}

/// A name nothing in the file declares, such as `window` or `navigator`; `undefined` is a value.
fn global(semantic: &Semantic, reference: &IdentifierReference) -> bool {
    let scoping = semantic.scoping();
    let unresolved = reference.reference_id.get().is_none_or(|r| scoping.get_reference(r).symbol_id().is_none());
    unresolved && !matches!(reference.name.as_str(), "undefined" | "NaN" | "Infinity")
}

/// The object of a property read, through `?.` too.
fn member_object<'e, 'a>(e: &'e Expression<'a>) -> Option<&'e Expression<'a>> {
    match e {
        Expression::ChainExpression(chain) => chain.expression.as_member_expression().map(|m| m.object()),
        e => e.as_member_expression().map(|m| m.object()),
    }
}

/// A name or property chain that starts at a global.
fn on_global(semantic: &Semantic, e: &Expression) -> bool {
    let mut e = e.get_inner_expression();
    while let Some(object) = member_object(e) {
        e = object.get_inner_expression();
    }
    matches!(e, Expression::Identifier(r) if global(semantic, r))
}
