use super::{Cx, callee_chain, is_test_call};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run, lexicon};
use oxc_ast::ast::{Argument, Expression};
use oxc_ast::{AstKind, AstType};
use oxc_semantic::NodeId;
use oxc_span::{GetSpan, Span};

pub static RULE: Rule = Rule {
    id: "time-in-test",
    summary: "A test that waits on real time: `setTimeout`, `sleep`, `delay`, `waitForTimeout`",
    help: "wait for the condition itself (a promise, an event, a locator), or use fake timers",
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
    if !cx.is_test() {
        return;
    }
    let faked: Vec<Span> = cx
        .nodes()
        .filter(|n| matches!(n.kind(), AstKind::CallExpression(c) if super::callee_name(&c.callee).is_some_and(|f| lexicon::FAKE_TIMERS.contains(&f))))
        .map(|n| scope(cx, n.id()))
        .collect();
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Some(name) = super::callee_name(&call.callee) else { continue };
        let Some(delay) = lexicon::waits(name).map(|i| call.arguments.get(i)) else { continue };
        if delay.is_none_or(is_zero) {
            continue;
        }
        if !faked.iter().any(|s| s.contains_inclusive(call.span)) {
            out.push(cx.finding(&RULE, node.id(), format!("this test waits on real time with `{name}`")));
        }
    }
}

fn is_zero(argument: &Argument) -> bool {
    matches!(argument.as_expression().map(|e| e.get_inner_expression()), Some(Expression::NumericLiteral(n)) if n.value == 0.0)
}

/// What a fake-timer call covers: its `describe` or test block, else the whole file.
fn scope(cx: &Cx, call: NodeId) -> Span {
    let block = cx.ancestors(call).find_map(|(id, kind)| match kind {
        AstKind::CallExpression(c) if is_test_call(c) || callee_chain(&c.callee).contains(&"describe") => {
            cx.within(call, c.span).then_some(id)
        }
        _ => None,
    });
    block.map_or(Span::new(0, cx.text().len() as u32), |id| cx.semantic.nodes().kind(id).span())
}
