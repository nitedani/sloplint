//! A test that asserts without running anything it could catch breaking: it checks literals it
//! built itself, `typeof x === 'function'`, or `expect(x).toBeDefined()`.

use super::{Cx, assertion, callee_chain, is_test_call, root_name};
use crate::finding::Finding;
use crate::model::FileKind;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, CallExpression, Expression};
use oxc_semantic::NodeId;
use oxc_span::{GetSpan, Span};
use oxc_syntax::operator::UnaryOperator;

pub static RULE: Rule = Rule {
    id: "trivial-test",
    summary: "A test that asserts but calls nothing it imports or shares: it checks values it built itself",
    help: "call the code the test is about, or delete the test",
    profile: None,
    priority: Priority::P3,
    category: Category::Tests,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

/// The language's own objects: calling them tests the runtime, not the repository.
const BUILTINS: &[&str] = &[
    "Array",
    "BigInt",
    "Boolean",
    "Date",
    "Error",
    "JSON",
    "Map",
    "Math",
    "Number",
    "Object",
    "Promise",
    "Reflect",
    "RegExp",
    "Set",
    "String",
    "Symbol",
    "console",
    "decodeURIComponent",
    "encodeURIComponent",
    "isNaN",
    "parseFloat",
    "parseInt",
    "structuredClone",
];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind != FileKind::Test {
        return;
    }
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        if !is_test_call(call) {
            continue;
        }
        let Some(body) = call.arguments.iter().rev().find_map(|a| match a {
            Argument::FunctionExpression(f) => Some(f.span),
            Argument::ArrowFunctionExpression(f) => Some(f.span),
            _ => None,
        }) else {
            continue;
        };
        let (mut asserts, mut runs_code) = (false, false);
        for inner in cx.nodes().filter(|n| within(n.kind().span(), body)) {
            match inner.kind() {
                AstKind::CallExpression(c) if is_assertion(c) => asserts = true,
                AstKind::CallExpression(c) => {
                    runs_code |= reaches_code(cx, &c.callee, body)
                        || c.arguments
                            .iter()
                            .filter_map(Argument::as_expression)
                            .any(|a| root_identifier(a).is_some_and(|id| outer(cx, id, body)));
                }
                kind if kind.as_member_expression_kind().is_some() => runs_code |= reads_shared_data(cx, inner.id(), body),
                AstKind::NewExpression(n) => runs_code |= reaches_code(cx, &n.callee, body),
                AstKind::ImportExpression(_) | AstKind::TaggedTemplateExpression(_) => runs_code = true,
                _ => {}
            }
        }
        if asserts && !runs_code {
            let title = title(call).map_or_else(String::new, |t| format!("`{t}` "));
            let message = format!("the test {title}asserts without running any code it could catch breaking");
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}

fn within(span: Span, outer: Span) -> bool {
    outer.start <= span.start && span.end <= outer.end
}

/// `expect(…)` and its matchers, `assert(…)`, `assert.equal(…)`.
fn is_assertion(call: &CallExpression) -> bool {
    let chain = callee_chain(&call.callee);
    assertion(call).is_some() || chain.first().is_some_and(|first| *first == "expect" || first.starts_with("assert"))
}

/// A callee that leads into the repository or the environment: an import, a helper declared
/// outside the test, a fixture the runner passes in, a global such as `fetch`. Locals the test
/// built and the language's own objects do not count.
fn reaches_code(cx: &Cx, callee: &Expression, body: Span) -> bool {
    let Some(root) = root_name(callee) else { return true };
    let Some(id) = root_identifier(callee) else { return true };
    let scoping = cx.semantic.scoping();
    match id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) {
        None => !BUILTINS.contains(&root),
        Some(symbol) => {
            let declaration: NodeId = scoping.symbol_declaration(symbol);
            !within(scoping.symbol_span(symbol), body) || matches!(cx.semantic.nodes().kind(declaration), AstKind::FormalParameter(_))
        }
    }
}

/// `profiles.hooks['ui.view']`: a read of what an import or a shared value holds, which the module
/// built when it loaded. A callee is a call's business, and `typeof x.f` checks nothing it built.
fn reads_shared_data(cx: &Cx, member: NodeId, body: Span) -> bool {
    let nodes = cx.semantic.nodes();
    let (_, parent) = cx.parent(member);
    let span = nodes.kind(member).span();
    let as_callee = matches!(parent, AstKind::CallExpression(c) if c.callee.span() == span);
    let in_typeof = matches!(parent, AstKind::UnaryExpression(u) if u.operator == UnaryOperator::Typeof);
    let object = match nodes.kind(member) {
        AstKind::StaticMemberExpression(m) => &m.object,
        AstKind::ComputedMemberExpression(m) => &m.object,
        _ => return false,
    };
    !as_callee && !in_typeof && root_identifier(object).is_some_and(|id| outer(cx, id, body))
}

/// Whether `id` names what code outside the test built: an import, or a value a call returned
/// outside the test's body. A literal the file spells out is the test's own data.
fn outer(cx: &Cx, id: &oxc_ast::ast::IdentifierReference, body: Span) -> bool {
    let scoping = cx.semantic.scoping();
    let Some(symbol) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return false };
    if within(scoping.symbol_span(symbol), body) {
        return false;
    }
    match cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)) {
        AstKind::ImportSpecifier(_) | AstKind::ImportDefaultSpecifier(_) | AstKind::ImportNamespaceSpecifier(_) => true,
        AstKind::VariableDeclarator(d) => d.init.as_ref().is_some_and(|init| {
            matches!(
                init.get_inner_expression(),
                Expression::CallExpression(_) | Expression::NewExpression(_) | Expression::AwaitExpression(_)
            )
        }),
        _ => false,
    }
}

fn root_identifier<'b, 'a>(e: &'b Expression<'a>) -> Option<&'b oxc_ast::ast::IdentifierReference<'a>> {
    match e.get_inner_expression() {
        Expression::Identifier(id) => Some(id),
        Expression::StaticMemberExpression(m) => root_identifier(&m.object),
        Expression::ComputedMemberExpression(m) => root_identifier(&m.object),
        Expression::CallExpression(c) => root_identifier(&c.callee),
        _ => None,
    }
}

fn title<'a>(call: &CallExpression<'a>) -> Option<&'a str> {
    match call.arguments.first()?.as_expression()?.get_inner_expression() {
        Expression::StringLiteral(s) => s.value.as_str(),
        _ => None,
    }
}
