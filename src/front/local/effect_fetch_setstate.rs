use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, Expression};
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "effect-fetch-setstate",
    summary: "A `useEffect` that fetches through a promise chain or async function and ends in a state setter",
    help: "use the framework's data loading or a query library; an effect fetch races and never cancels",
    profile: None,
    priority: Priority::P2,
    category: Category::Lifecycle,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        if super::callee_name(&call.callee) != Some("useEffect") {
            continue;
        }
        let Some(effect) =
            call.arguments.first().filter(|a| matches!(a, Argument::ArrowFunctionExpression(_) | Argument::FunctionExpression(_)))
        else {
            continue;
        };
        let span = effect.span();
        let fetches = cx.nodes().filter(|n| cx.within(n.id(), span)).any(|n| match n.kind() {
            AstKind::CallExpression(c) if super::callee_name(&c.callee) == Some("then") => sets_state(cx, c.span),
            AstKind::ArrowFunctionExpression(f) if f.r#async => sets_state(cx, f.span),
            AstKind::Function(f) if f.r#async => sets_state(cx, f.span),
            _ => false,
        });
        if fetches {
            out.push(cx.finding(&RULE, node.id(), "this effect loads data and stores it with a state setter".to_string()));
        }
    }
}

fn sets_state(cx: &Cx, span: oxc_span::Span) -> bool {
    cx.nodes().any(|n| {
        matches!(n.kind(), AstKind::CallExpression(c) if span.contains_inclusive(c.span) && matches!(&c.callee, Expression::Identifier(id) if is_setter(&id.name)))
    })
}

fn is_setter(name: &str) -> bool {
    name.strip_prefix("set").and_then(|rest| rest.chars().next()).is_some_and(char::is_uppercase)
}
