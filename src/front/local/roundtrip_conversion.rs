use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "roundtrip-conversion",
    summary: "A conversion applied to its own result: `String(String(x))`, `Boolean(!!x)`, `Array.from([...x])`, `[...Array.from(x)]`, `Object.entries(Object.fromEntries(x))`",
    help: "convert once",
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
use oxc_ast::ast::{Argument, ArrayExpressionElement, CallExpression, Expression, UnaryOperator};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        let (outer, inner): (&str, Option<String>) = match node.kind() {
            AstKind::CallExpression(call) => {
                let Some(outer) = name(call) else { continue };
                let argument = call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression);
                let inner = match argument {
                    Some(Expression::CallExpression(c)) => name(c).map(String::from),
                    Some(Expression::UnaryExpression(u)) if u.operator == UnaryOperator::LogicalNot => {
                        matches!(u.argument.get_inner_expression(), Expression::UnaryExpression(i) if i.operator == UnaryOperator::LogicalNot).then(|| "!!".to_string())
                    }
                    Some(Expression::ArrayExpression(a)) if matches!(a.elements.as_slice(), [ArrayExpressionElement::SpreadElement(_)]) => Some("[...]".to_string()),
                    _ => None,
                };
                (outer, inner)
            }
            AstKind::ArrayExpression(a) => match a.elements.as_slice() {
                [ArrayExpressionElement::SpreadElement(s)] => match s.argument.get_inner_expression() {
                    Expression::CallExpression(c) if name(c) == Some("Array.from") => ("[...]", Some("Array.from".to_string())),
                    _ => continue,
                },
                _ => continue,
            },
            _ => continue,
        };
        let Some(inner) = inner else { continue };
        let roundtrip = match outer {
            "String" | "Number" => inner == outer,
            "Boolean" => inner == "Boolean" || inner == "!!",
            "Array.from" => inner == "[...]" || inner == "Array.from",
            "[...]" => inner == "Array.from",
            "Object.entries" => inner == "Object.fromEntries",
            _ => false,
        };
        if roundtrip {
            out.push(cx.finding(&RULE, node.id(), format!("`{outer}` of `{inner}` converts twice")));
        }
    }
}

fn name<'a>(call: &CallExpression<'a>) -> Option<&'static str> {
    match call.callee.get_inner_expression() {
        Expression::Identifier(id) => ["String", "Number", "Boolean"].into_iter().find(|n| id.name == *n),
        Expression::StaticMemberExpression(m) => match (m.object.get_inner_expression(), m.property.name.as_str()) {
            (Expression::Identifier(o), "from") if o.name == "Array" => Some("Array.from"),
            (Expression::Identifier(o), "entries") if o.name == "Object" => Some("Object.entries"),
            (Expression::Identifier(o), "fromEntries") if o.name == "Object" => Some("Object.fromEntries"),
            _ => None,
        },
        _ => None,
    }
}
