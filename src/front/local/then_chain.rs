use super::Cx;
use crate::finding::Finding;
use crate::model::FileKind;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{CallExpression, ChainElement, Expression};
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "then-chain",
    summary: "A promise chain, or an unawaited `.then(…)` inside an async function",
    help: "`await` the promise inside an `async` function, with `try`/`catch` for its failure",
    profile: None,
    priority: Priority::P3,
    category: Category::Async,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind != FileKind::Source {
        return;
    }
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Some((method, receiver)) = link(call) else { continue };
        let mut parents =
            cx.ancestors(node.id()).filter(|(_, kind)| !matches!(kind, AstKind::ParenthesizedExpression(_) | AstKind::ChainExpression(_)));
        let Some((_, parent)) = parents.next() else { continue };
        if let AstKind::StaticMemberExpression(m) = parent
            && is_link(&m.property.name)
            && matches!(parents.next(), Some((_, AstKind::CallExpression(_))))
        {
            continue;
        }
        let previous = receiver.get_inner_expression();
        let previous_call = match previous {
            Expression::CallExpression(c) => Some(c.as_ref()),
            Expression::ChainExpression(c) => match &c.expression {
                ChainElement::CallExpression(c) => Some(c.as_ref()),
                _ => None,
            },
            _ => None,
        };
        let chained = previous_call.and_then(link).is_some();
        let single_then = method == "then"
            && call.arguments.len() == 1
            && !matches!(parent, AstKind::AwaitExpression(_))
            && cx.enclosing_function(node.id()).is_some_and(|id| match cx.semantic.nodes().kind(id) {
                AstKind::Function(f) => f.r#async,
                AstKind::ArrowFunctionExpression(f) => f.r#async,
                _ => false,
            });
        if chained || single_then {
            out.push(cx.finding(&RULE, node.id(), format!("this `.{method}` chain could be an `await`")));
        }
    }
}

fn link<'b, 'a>(call: &'b CallExpression<'a>) -> Option<(&'a str, &'b Expression<'a>)> {
    let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return None };
    is_link(&m.property.name).then_some((m.property.name.as_str(), &m.object))
}

fn is_link(name: &str) -> bool {
    matches!(name, "then" | "catch" | "finally")
}
