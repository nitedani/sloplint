//! `items.filter(f).length > 0`, `items.map(f).flat()`: an array built only to count matches or to
//! be flattened. `some` stops at the first match, so it replaces `filter` only when the callback does
//! nothing but compute its answer. `filter-first` reports `items.filter(f)[0]`; `rewrites` covers it.

use super::{Cx, callee_chain};
use crate::finding::Finding;
use crate::model::RepoPath;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, AssignmentTarget, BinaryExpression, BinaryOperator, CallExpression, ComputedMemberExpression, Expression,
    IdentifierReference, SimpleAssignmentTarget, UnaryOperator,
};
use oxc_semantic::{NodeId, Semantic, SemanticBuilder};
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
    run: Run::Local(check),
    rewitness: None,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Pass {
    Find,
    Some,
    NoneOf,
    FlatMap,
}

/// An expression that reads one thing from the array a `filter` or `map` call builds.
struct Hit {
    pass: Pass,
    call: Span,
    /// The `filter` or `map` property name.
    method: Span,
}

/// Methods a callback may call without changing anything: they read their receiver and arguments.
const PURE_METHODS: &[&str] = &[
    "includes",
    "startsWith",
    "endsWith",
    "indexOf",
    "lastIndexOf",
    "test",
    "has",
    "get",
    "some",
    "every",
    "find",
    "findIndex",
    "toLowerCase",
    "toUpperCase",
    "toLocaleLowerCase",
    "trim",
    "trimStart",
    "trimEnd",
    "match",
    "localeCompare",
    "isArray",
    "isInteger",
    "isFinite",
    "isNaN",
    "hasOwn",
    "hasOwnProperty",
    "keys",
    "values",
    "entries",
    "charAt",
    "charCodeAt",
    "slice",
    "at",
    "getTime",
    "valueOf",
    "toString",
];
const PURE_FUNCTIONS: &[&str] = &["Boolean", "String", "Number", "isNaN", "isFinite", "parseInt", "parseFloat"];
/// Receivers whose `filter` is not `Array.prototype.filter`.
const FOREIGN_ROOTS: &[&str] = &["$", "jQuery", "cy", "_"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        let Some(hit) = hit(cx.semantic, node.id()).filter(|h| h.pass != Pass::Find) else { continue };
        let message = match hit.pass {
            Pass::FlatMap => "`.map(…).flat()` builds an array only to flatten it; `.flatMap(…)` does both in one pass",
            _ => "`.filter(…).length` compared with 0 keeps every match to count them; `.some(…)` stops at the first",
        };
        out.push(cx.finding(&RULE, node.id(), message.to_string()));
    }
}

/// Per span of `text`, the file at `path`, its replacement when the span is an expression this rule
/// or `filter-first` reports and the callback only computes its answer: `find`, `some`, `!…some` or
/// `flatMap` with the receiver and arguments as written, in a file that still parses.
pub fn rewrites(path: &RepoPath, text: &str, spans: &[(u32, u32)]) -> Vec<Option<String>> {
    let allocator = Allocator::default();
    let parsed = super::super::parse(&allocator, path, text);
    if !parsed.diagnostics.is_empty() {
        return vec![None; spans.len()];
    }
    let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
    let mut found: BTreeMap<(u32, u32), String> = BTreeMap::new();
    for node in semantic.nodes().iter() {
        let span = node.kind().span();
        if !spans.contains(&(span.start, span.end)) {
            continue;
        }
        let Some(hit) = hit(&semantic, node.id()) else { continue };
        let (not, name) = match hit.pass {
            Pass::Find => ("", "find"),
            Pass::Some => ("", "some"),
            Pass::NoneOf => ("!", "some"),
            Pass::FlatMap => ("", "flatMap"),
        };
        let piece = |from: u32, to: u32| &text[from as usize..to as usize];
        let replaced = format!("{not}{}{name}{}", piece(hit.call.start, hit.method.start), piece(hit.method.end, hit.call.end));
        let edited = format!("{}{replaced}{}", piece(0, span.start), &text[span.end as usize..]);
        if super::super::parse(&Allocator::default(), path, &edited).diagnostics.is_empty() {
            found.insert((span.start, span.end), replaced);
        }
    }
    spans.iter().map(|s| found.get(s).cloned()).collect()
}

fn hit(semantic: &Semantic, node: NodeId) -> Option<Hit> {
    let (pass, inner, outer) = match semantic.nodes().kind(node) {
        AstKind::ComputedMemberExpression(m) => (Pass::Find, first_index(m)?, m.span),
        AstKind::CallExpression(c) => {
            let (pass, inner) = call_reads(c)?;
            (pass, inner, c.span)
        }
        AstKind::BinaryExpression(b) => (compared(b)?, length_of(&b.left)?, b.span),
        AstKind::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => (Pass::NoneOf, length_of(&u.argument)?, u.span),
        _ => return None,
    };
    let Expression::StaticMemberExpression(callee) = &inner.callee else { return None };
    let wanted = if pass == Pass::FlatMap { "map" } else { "filter" };
    let plain = !inner.optional && !callee.optional && inner.type_arguments.is_none() && !optional_chain(&callee.object);
    let foreign = callee_chain(&callee.object).first().is_some_and(|root| FOREIGN_ROOTS.contains(root));
    if callee.property.name != wanted || !plain || foreign {
        return None;
    }
    let callback = match (pass, inner.arguments.as_slice()) {
        (Pass::FlatMap, [callback] | [callback, _]) => callback.as_expression()?,
        (_, [callback]) => callback.as_expression()?,
        _ => return None,
    };
    if pass != Pass::FlatMap && !answers_only(semantic, callback) {
        return None;
    }
    read_as_value(semantic, node, outer).then_some(Hit { pass, call: inner.span, method: callee.property.span })
}

/// `x.filter(f)[0]`.
fn first_index<'b, 'a>(m: &'b ComputedMemberExpression<'a>) -> Option<&'b CallExpression<'a>> {
    let zero = matches!(&m.expression, Expression::NumericLiteral(n) if n.value == 0.0);
    match &m.object {
        Expression::CallExpression(c) if zero && !m.optional => Some(c),
        _ => None,
    }
}

/// `x.filter(f).at(0)`, `Boolean(x.filter(f).length)`, `x.map(f).flat()` and `.flat(1)`.
fn call_reads<'b, 'a>(c: &'b CallExpression<'a>) -> Option<(Pass, &'b CallExpression<'a>)> {
    if c.optional {
        return None;
    }
    if matches!(&c.callee, Expression::Identifier(id) if id.name == "Boolean") {
        let [argument] = c.arguments.as_slice() else { return None };
        return Some((Pass::Some, length_of(argument.as_expression()?)?));
    }
    let Expression::StaticMemberExpression(m) = &c.callee else { return None };
    let Expression::CallExpression(inner) = &m.object else { return None };
    let only = |value: f64| matches!(c.arguments.as_slice(), [Argument::NumericLiteral(n)] if n.value == value);
    match m.property.name.as_str() {
        "at" if only(0.0) && !m.optional => Some((Pass::Find, inner)),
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

/// `Boolean`, or a synchronous function literal that only computes its answer: no write outside
/// itself, no `await`, `yield`, `throw`, `new` or `delete`, and only calls that read.
fn answers_only(semantic: &Semantic, callback: &Expression) -> bool {
    let span = match callback.get_inner_expression() {
        Expression::Identifier(id) => return id.name == "Boolean",
        Expression::ArrowFunctionExpression(f) if !f.r#async => f.span,
        Expression::FunctionExpression(f) if !f.r#async && !f.generator => f.span,
        _ => return false,
    };
    let scoping = semantic.scoping();
    let local = |id: &IdentifierReference| {
        let symbol = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id());
        symbol.is_some_and(|s| span.contains_inclusive(scoping.symbol_span(s)))
    };
    !semantic.nodes().iter().filter(|n| span.contains_inclusive(n.kind().span())).any(|n| match n.kind() {
        AstKind::AwaitExpression(_)
        | AstKind::YieldExpression(_)
        | AstKind::ThrowStatement(_)
        | AstKind::TaggedTemplateExpression(_)
        | AstKind::ImportExpression(_)
        | AstKind::NewExpression(_) => true,
        AstKind::UnaryExpression(u) => u.operator == UnaryOperator::Delete,
        AstKind::AssignmentExpression(a) => !matches!(&a.left, AssignmentTarget::AssignmentTargetIdentifier(id) if local(id)),
        AstKind::UpdateExpression(u) => !matches!(&u.argument, SimpleAssignmentTarget::AssignmentTargetIdentifier(id) if local(id)),
        AstKind::CallExpression(c) => !reads_only(c),
        _ => false,
    })
}

fn reads_only(c: &CallExpression) -> bool {
    match c.callee.get_inner_expression() {
        Expression::Identifier(id) => PURE_FUNCTIONS.contains(&id.name.as_str()),
        Expression::StaticMemberExpression(m) => PURE_METHODS.contains(&m.property.name.as_str()),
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
