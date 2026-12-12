use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{CallExpression, Expression};
use oxc_syntax::operator::BinaryOperator;
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "wall-clock-assertion",
    summary: "An assertion on elapsed wall-clock time, `Date.now()` or `performance.now()`, which flakes under load",
    help: "assert the order or the outcome, or control time with fake timers",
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

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let mut flagged = BTreeSet::new();
    for node in cx.nodes() {
        let clock = match node.kind() {
            AstKind::CallExpression(call) => is_clock(call),
            AstKind::BinaryExpression(e) if e.operator == BinaryOperator::Subtraction => {
                [&e.left, &e.right].into_iter().any(|operand| from_clock(cx, operand))
            }
            _ => false,
        };
        if !clock {
            continue;
        }
        let expect = cx
            .ancestors(node.id())
            .find(|(_, kind)| matches!(kind, AstKind::CallExpression(c) if super::callee_chain(&c.callee).first() == Some(&"expect")));
        if let Some((id, _)) = expect
            && flagged.insert(id.index())
        {
            out.push(cx.finding(&RULE, id, "this assertion measures wall-clock time".to_string()));
        }
    }
}

fn is_clock(call: &CallExpression) -> bool {
    matches!(&call.callee, Expression::StaticMemberExpression(m)
        if m.property.name == "now" && (m.object.is_specific_id("Date") || m.object.is_specific_id("performance")))
}

/// A binding initialized from a clock read: `const start = Date.now()`.
fn from_clock(cx: &Cx, operand: &Expression) -> bool {
    let Expression::Identifier(id) = operand.get_inner_expression() else { return false };
    let scoping = cx.semantic.scoping();
    let Some(symbol) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return false };
    match cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)) {
        AstKind::VariableDeclarator(d) => {
            matches!(d.init.as_ref().map(|e| e.get_inner_expression()), Some(Expression::CallExpression(c)) if is_clock(c))
        }
        _ => false,
    }
}
