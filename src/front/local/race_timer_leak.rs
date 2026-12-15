use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "race-timer-leak",
    summary: "`Promise.race([work, new Promise((_, reject) => setTimeout(reject, ms))])` whose timer is never cleared: it keeps the process alive and fires after the race is decided",
    help: "keep the timer handle and `clearTimeout` it once the race settles, or use `AbortSignal.timeout(ms)`",
    profile: None,
    priority: Priority::P2,
    category: Category::Async,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};
use oxc_ast::ast::Expression;
use oxc_span::GetSpan;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(race) = node.kind() else { continue };
        let Expression::StaticMemberExpression(callee) = race.callee.get_inner_expression() else { continue };
        if callee.property.name != "race" || super::root_name(&callee.object) != Some("Promise") {
            continue;
        }
        let function = cx.enclosing_function(node.id());
        let scope = function.map_or_else(|| cx.semantic.nodes().program().span, |f| cx.semantic.nodes().kind(f).span());
        if scope.source_text(cx.text()).contains("clearTimeout") {
            continue;
        }
        for timer in cx.in_span(race.span) {
            let AstKind::CallExpression(call) = timer.kind() else { continue };
            let starts_timer = matches!(call.callee.get_inner_expression(), Expression::Identifier(id) if id.name == "setTimeout");
            if !starts_timer {
                continue;
            }
            if !matches!(cx.parent(timer.id()).1, AstKind::VariableDeclarator(_) | AstKind::AssignmentExpression(_)) {
                out.push(cx.finding(&RULE, timer.id(), "this timer outlives the race: nothing clears it".to_string()));
            }
        }
    }
}
