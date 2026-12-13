//! `items.filter(f).length > 0`, `items.map(f).flat()`: an array built only to count matches or to
//! be flattened. `some` stops at the first match, so it replaces `filter` only when the callback does
//! nothing but compute its answer. `filter-first` reports `items.filter(f)[0]`; `rewrites` covers it.

use super::Cx;
use crate::finding::{Finding, RuleId};
use crate::flow::arrays;
use crate::front::fingerprint;
use crate::model::{ArrayPass, ArrayUse as Pass, FileFacts, FileKind, Program};
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, BinaryExpression, BinaryOperator, CallExpression, ComputedMemberExpression, Expression, UnaryOperator};
use oxc_semantic::{NodeId, Semantic};
use oxc_span::{GetSpan, Span};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "redundant-array-pass",
    summary: "`.filter(f).length` compared with 0, or `.map(f).flat()`: an array built only to count matches or to be flattened",
    help: "use `.some(f)`, which stops at the first match, or `.flatMap(f)`, which skips the intermediate array",
    profile: None,
    priority: Priority::P4,
    category: Category::Readability,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(check),
    rewitness: None,
};

/// An expression that reads one thing from the array a `filter` or `map` call builds.
struct Hit {
    pass: Pass,
    call: Span,
    receiver: Span,
    /// The `filter` or `map` property name.
    method: Span,
}

fn check(program: &Program, out: &mut Vec<Finding>) {
    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind == FileKind::Generated {
            continue;
        }
        for pass in facts.rewrites.values() {
            if pass.usage == Pass::Find || !arrays::equivalent(program, file, pass) {
                continue;
            }
            let message = match pass.usage {
                Pass::FlatMap => "Use `flatMap` to skip the intermediate array",
                _ => "Use `some` to stop at the first match",
            };
            out.push(Finding {
                rule: RuleId::of(&RULE),
                path: facts.path.clone(),
                span: pass.span,
                anchor: pass.anchor.clone(),
                content: pass.content,
                measure: 1,
                message: message.to_string(),
                witness: Vec::new(),
                evidence: Default::default(),
                trace: Vec::new(),
            });
        }
    }
}

/// Keep potential edits in the source cache. The checker verifies the first
/// index and the linked pass proves safety before either rule can report.
pub fn candidates(cx: &Cx) -> BTreeMap<(u32, u32), ArrayPass> {
    let text = cx.text();
    let mut found = BTreeMap::new();
    for node in cx.nodes() {
        let Some(hit) = hit(cx, node.id()) else { continue };
        let (not, name) = match hit.pass {
            Pass::Find => ("", "find"),
            Pass::Some => ("", "some"),
            Pass::NoneOf => ("!", "some"),
            Pass::FlatMap => ("", "flatMap"),
        };
        let piece = |from: u32, to: u32| &text[from as usize..to as usize];
        let span = node.kind().span();
        found.insert(
            (span.start, span.end),
            ArrayPass {
                usage: hit.pass,
                span: cx.span(span.start, span.end),
                owner: cx.index().owner(node.id()),
                receiver: (hit.receiver.start, hit.receiver.end),
                call: (hit.call.start, hit.call.end),
                replacement: format!("{not}{}{name}{}", piece(hit.call.start, hit.method.start), piece(hit.method.end, hit.call.end)),
                anchor: fingerprint::anchor(cx.semantic, node.id()),
                content: fingerprint::content(cx.semantic, node.id()),
            },
        );
    }
    found
}

/// Per span of `text`, the text of `file`, its replacement from `candidates`, when the file still
/// parses with it.
pub fn rewrites(file: &FileFacts, text: &str, spans: &[(u32, u32)]) -> Vec<Option<String>> {
    spans
        .iter()
        .map(|&(start, end)| {
            let replaced = &file.rewrites.get(&(start, end))?.replacement;
            let edited = format!("{}{replaced}{}", &text[..start as usize], &text[end as usize..]);
            super::super::parse(&Allocator::default(), &file.path, &edited).diagnostics.is_empty().then(|| replaced.clone())
        })
        .collect()
}

fn hit(cx: &Cx, node: NodeId) -> Option<Hit> {
    let (pass, inner, outer) = match cx.semantic.nodes().kind(node) {
        AstKind::ComputedMemberExpression(m) => (Pass::Find, first_index(m)?, m.span),
        AstKind::CallExpression(c) => {
            let (pass, inner) = call_reads(cx, c)?;
            (pass, inner, c.span)
        }
        AstKind::BinaryExpression(b) => (compared(b)?, length_of(&b.left)?, b.span),
        AstKind::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => (Pass::NoneOf, length_of(&u.argument)?, u.span),
        _ => return None,
    };
    let Expression::StaticMemberExpression(callee) = &inner.callee else { return None };
    let wanted = if pass == Pass::FlatMap { "map" } else { "filter" };
    let plain = !inner.optional && !callee.optional && inner.type_arguments.is_none() && !optional_chain(&callee.object);
    if callee.property.name != wanted
        || !plain
        || !(1..=2).contains(&inner.arguments.len())
        || inner.arguments.iter().any(|a| a.as_expression().is_none())
    {
        return None;
    }
    read_as_value(cx.semantic, node, outer).then_some(Hit {
        pass,
        call: inner.span,
        method: callee.property.span,
        receiver: callee.object.span(),
    })
}

/// Only the TypeScript check can establish a named constant's value.
/// Never discard an expression that might perform work while computing zero.
fn index_candidate(e: &Expression) -> bool {
    matches!(e, Expression::Identifier(_) | Expression::StringLiteral(_)) || matches!(e, Expression::NumericLiteral(n) if n.value == 0.)
}

/// `x.filter(f)[0]`.
fn first_index<'b, 'a>(m: &'b ComputedMemberExpression<'a>) -> Option<&'b CallExpression<'a>> {
    let zero = index_candidate(&m.expression);
    match &m.object {
        Expression::CallExpression(c) if zero && !m.optional => Some(c),
        _ => None,
    }
}

/// `x.filter(f).at(0)`, `Boolean(x.filter(f).length)`, `x.map(f).flat()` and `.flat(1)`.
fn call_reads<'b, 'a>(cx: &Cx, c: &'b CallExpression<'a>) -> Option<(Pass, &'b CallExpression<'a>)> {
    if c.optional {
        return None;
    }
    if matches!(&c.callee, Expression::Identifier(id) if id.name == "Boolean" && cx.index().is_global(id)) {
        let [argument] = c.arguments.as_slice() else { return None };
        return Some((Pass::Some, length_of(argument.as_expression()?)?));
    }
    let Expression::StaticMemberExpression(m) = &c.callee else { return None };
    let Expression::CallExpression(inner) = &m.object else { return None };
    let only = |value: f64| matches!(c.arguments.as_slice(), [Argument::NumericLiteral(n)] if n.value == value);
    match m.property.name.as_str() {
        "at" if !m.optional && matches!(c.arguments.as_slice(), [arg] if arg.as_expression().is_some_and(index_candidate)) => {
            Some((Pass::Find, inner))
        }
        "flat" if (c.arguments.is_empty() || only(1.0)) && !m.optional => Some((Pass::FlatMap, inner)),
        _ => None,
    }
}

/// `x.filter(f).length`.
fn length_of<'b, 'a>(e: &'b Expression<'a>) -> Option<&'b CallExpression<'a>> {
    match e {
        Expression::StaticMemberExpression(m) if m.property.name == "length" && !m.optional => match &m.object {
            Expression::CallExpression(c) => Some(c),
            _ => None,
        },
        _ => None,
    }
}

/// `> 0`, `!== 0`, `!= 0` and `>= 1` ask for some match; `=== 0`, `== 0` and `< 1` for none.
fn compared(b: &BinaryExpression) -> Option<Pass> {
    let Expression::NumericLiteral(n) = &b.right else { return None };
    match (b.operator, n.value) {
        (BinaryOperator::GreaterThan | BinaryOperator::StrictInequality | BinaryOperator::Inequality, 0.0) => Some(Pass::Some),
        (BinaryOperator::GreaterEqualThan, 1.0) => Some(Pass::Some),
        (BinaryOperator::StrictEquality | BinaryOperator::Equality, 0.0) | (BinaryOperator::LessThan, 1.0) => Some(Pass::NoneOf),
        _ => None,
    }
}

/// `a?.b.filter(f)`: a short circuit turns `.some(f)` into `undefined` where the comparison gave `false`.
fn optional_chain(e: &Expression) -> bool {
    match e {
        Expression::ChainExpression(_) => true,
        Expression::StaticMemberExpression(m) => m.optional || optional_chain(&m.object),
        Expression::ComputedMemberExpression(m) => m.optional || optional_chain(&m.object),
        Expression::CallExpression(c) => c.optional || optional_chain(&c.callee),
        _ => false,
    }
}

/// The expression's value is read: not written to, deleted, or called with the array as `this`.
fn read_as_value(semantic: &Semantic, node: NodeId, outer: Span) -> bool {
    let nodes = semantic.nodes();
    let parent = nodes.ancestor_ids(node).find(|id| !matches!(nodes.kind(*id), AstKind::ParenthesizedExpression(_)));
    match parent.map(|id| nodes.kind(id)) {
        Some(AstKind::AssignmentExpression(a)) => !a.left.span().contains_inclusive(outer),
        Some(AstKind::ForInStatement(f)) => !f.left.span().contains_inclusive(outer),
        Some(AstKind::ForOfStatement(f)) => !f.left.span().contains_inclusive(outer),
        Some(AstKind::UnaryExpression(u)) => u.operator != UnaryOperator::Delete,
        Some(AstKind::CallExpression(c)) => c.callee.get_inner_expression().span() != outer,
        Some(
            AstKind::UpdateExpression(_)
            | AstKind::TaggedTemplateExpression(_)
            | AstKind::ArrayAssignmentTarget(_)
            | AstKind::ObjectAssignmentTarget(_)
            | AstKind::AssignmentTargetWithDefault(_),
        ) => false,
        _ => true,
    }
}
