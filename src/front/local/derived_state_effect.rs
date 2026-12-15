use super::Cx;
use crate::finding::Finding;
use crate::front::react::Hooks;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "derived-state-effect",
    summary: "A `useEffect` that only computes a value from props or state and stores it with a state setter: an extra render with stale state in between",
    help: "compute the value during render, with `useMemo` if it is expensive",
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
use oxc_ast::ast::{Argument, ArrowFunctionBody, Expression, Statement};
use oxc_span::GetSpan;

/// Names whose use makes an effect synchronize with something outside React.
const OUTSIDE: &[&str] = &[
    "window",
    "document",
    "location",
    "matchMedia",
    "localStorage",
    "sessionStorage",
    "navigator",
    "fetch",
    "Date",
    "Math",
    "setTimeout",
    "setInterval",
    "current",
];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let hooks = Hooks::new(cx);
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        if hooks.name(cx, &call.callee) != Some("useEffect") || call.arguments.len() < 2 {
            continue;
        }
        let body = match call.arguments[0].as_expression().map(Expression::get_inner_expression) {
            Some(Expression::ArrowFunctionExpression(f)) if !f.r#async => &f.body,
            _ => continue,
        };
        let expression = match body {
            ArrowFunctionBody::FunctionBody(b) => {
                let Some((Statement::ExpressionStatement(last), before)) = b.statements.split_last() else { continue };
                if !before.iter().all(|s| matches!(s, Statement::VariableDeclaration(_))) {
                    continue;
                }
                &last.expression
            }
            _ => body.as_expression().expect("a concise arrow has an expression body"),
        };
        let Expression::CallExpression(set) = expression.get_inner_expression() else { continue };
        let setter = matches!(set.callee.get_inner_expression(), Expression::Identifier(id) if id.name.starts_with("set") && id.name[3..].starts_with(char::is_uppercase));
        let text = body.span().source_text(cx.text());
        let outside = OUTSIDE.iter().any(|w| super::has_phrase(text, w)) || text.contains("await");
        let updater = set.arguments.first().and_then(|a| a.as_expression()).is_some_and(|e| {
            matches!(e.get_inner_expression(), Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
        });
        // `setHydrated(true)` once after mount marks that the page now runs in a browser: nothing it derives from.
        let mount_flag =
            is_empty_array(&call.arguments[1]) && set.arguments.first().and_then(|a| a.as_expression()).is_some_and(is_literal);
        if setter && set.arguments.len() == 1 && !outside && !updater && !mount_flag {
            out.push(cx.finding(&RULE, node.id(), "this effect only derives state from other state".to_string()));
        }
    }
}

fn is_empty_array(argument: &Argument) -> bool {
    matches!(argument.as_expression().map(Expression::get_inner_expression), Some(Expression::ArrayExpression(a)) if a.elements.is_empty())
}

fn is_literal(e: &Expression) -> bool {
    matches!(
        e.get_inner_expression(),
        Expression::BooleanLiteral(_) | Expression::NumericLiteral(_) | Expression::StringLiteral(_) | Expression::NullLiteral(_)
    )
}
