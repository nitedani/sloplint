use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "mirrored-expectation",
    summary: "A test whose expected value is computed the same way as the actual one: `expect(f(x)).toEqual(f(x))`, or `const expected = f(x)` checked against `f(x)`",
    help: "write the expected value out, or derive it independently",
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
use super::assertion;
use crate::front::fingerprint;
use oxc_ast::ast::{Argument, Expression};

/// Structural matchers: `toBe` on two calls checks identity or determinism, which is a real test.
const EQUALITY: &[&str] = &["toEqual", "toStrictEqual"];
/// Words in a test title that say it checks determinism: computing twice is the point there.
const DETERMINISM: &[&str] = &["determin", "stable", "same", "idempot", "consistent", "pure", "repeat"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if !cx.is_test() {
        return;
    }
    let scoping = cx.semantic.scoping();
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Some(a) = assertion(call).filter(|a| EQUALITY.contains(&a.matcher) && !a.negated) else { continue };
        let (Some(actual), Some(mut expected)) = (
            a.subject.map(Expression::get_inner_expression),
            a.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression),
        ) else {
            continue;
        };
        if let Expression::Identifier(id) = expected
            && let Some(symbol) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id())
            && let AstKind::VariableDeclarator(d) = cx.semantic.nodes().kind(scoping.symbol_declaration(symbol))
            && let Some(init) = &d.init
        {
            expected = init.get_inner_expression();
        }
        let (Expression::CallExpression(_), Expression::CallExpression(_)) = (actual, expected) else { continue };
        if fingerprint::content(cx.semantic, actual.node_id()) != fingerprint::content(cx.semantic, expected.node_id()) {
            continue;
        }
        let title = cx.ancestors(node.id()).find_map(|(_, k)| match k {
            AstKind::CallExpression(c) if super::is_test_call(c) => {
                c.arguments.first().map(|t| oxc_span::GetSpan::span(t).source_text(cx.text()).to_lowercase())
            }
            _ => None,
        });
        if title.is_some_and(|t| DETERMINISM.iter().any(|w| t.contains(w))) {
            continue;
        }
        out.push(cx.finding(&RULE, node.id(), "the expected value is computed by the same call as the actual one".to_string()));
    }
}
