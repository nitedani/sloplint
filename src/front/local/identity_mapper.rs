use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "identity-mapper",
    summary: "A callback that changes nothing: `.map(x => x)`, `.filter(() => true)`, `.then(x => x)`",
    help: "drop the call",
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
use oxc_ast::ast::{ArrowFunctionBody, Expression, Statement};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { continue };
        let method = m.property.name.as_str();
        let Some(Expression::ArrowFunctionExpression(f)) =
            call.arguments.first().and_then(|a| a.as_expression()).map(Expression::get_inner_expression)
        else {
            continue;
        };
        if call.arguments.len() != 1 {
            continue;
        }
        let returned = match &f.body {
            ArrowFunctionBody::FunctionBody(b) => match b.statements.as_slice() {
                [Statement::ReturnStatement(r)] => r.argument.as_ref(),
                _ => None,
            },
            body => body.as_expression(),
        };
        let Some(returned) = returned.map(Expression::get_inner_expression) else { continue };
        let param = f.params.items.first().and_then(|p| p.pattern.get_binding_identifier()).map(|id| id.name.as_str());
        let identity = f.params.items.len() == 1 && matches!(returned, Expression::Identifier(id) if Some(id.name.as_str()) == param);
        let noop = match method {
            "map" | "then" => identity,
            "filter" => matches!(returned, Expression::BooleanLiteral(b) if b.value),
            _ => false,
        };
        if noop && !f.r#async {
            out.push(cx.finding(&RULE, node.id(), format!("this `.{method}` returns what it was given")));
        }
    }
}
