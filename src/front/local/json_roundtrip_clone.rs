use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "json-roundtrip-clone",
    summary: "`JSON.parse(JSON.stringify(x))`, which drops `undefined`, functions and class instances and turns dates into strings",
    help: "use `structuredClone(x)`, or build the copy you need",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};
use oxc_ast::ast::{Argument, CallExpression, Expression};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind != crate::model::FileKind::Source {
        return;
    }
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let inner = call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression);
        if is_json(call, "parse") && matches!(inner, Some(Expression::CallExpression(c)) if is_json(c, "stringify")) {
            out.push(cx.finding(&RULE, node.id(), "a deep copy through JSON loses what JSON cannot hold".to_string()));
        }
    }
}

fn is_json(call: &CallExpression, method: &str) -> bool {
    matches!(call.callee.get_inner_expression(), Expression::StaticMemberExpression(m)
        if m.property.name == method && matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name == "JSON"))
}
