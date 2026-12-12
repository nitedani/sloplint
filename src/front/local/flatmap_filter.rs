use super::Cx;
use crate::finding::{Finding, Level};
use crate::rules::{Category, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, ArrowFunctionBody, Expression, Statement};

pub static RULE: Rule = Rule {
    id: "flatmap-filter",
    summary: "`flatMap` returning `[]` to filter, or `Object.fromEntries(x.flatMap(..))`",
    help: "write a plain `for` loop that skips with `continue`, or `filter` then `map`",
    default: [Level::Error; 2],
    priority: Priority::P3,
    category: Category::Readability,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let message = match &call.callee {
            Expression::StaticMemberExpression(m) if m.property.name == "flatMap" => {
                call.arguments.first().is_some_and(filters).then(|| "this `flatMap` returns `[]` to drop items".to_string())
            }
            Expression::StaticMemberExpression(m)
                if m.property.name == "fromEntries"
                    && m.object.is_specific_id("Object")
                    && call.arguments.first().is_some_and(is_flat_map) =>
            {
                Some("`Object.fromEntries` over a `flatMap` builds an object in one cryptic expression".to_string())
            }
            _ => None,
        };
        if let Some(message) = message {
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}

fn is_flat_map(argument: &Argument) -> bool {
    let Some(Expression::CallExpression(call)) = argument.as_expression().map(|e| e.get_inner_expression()) else { return false };
    matches!(&call.callee, Expression::StaticMemberExpression(m) if m.property.name == "flatMap")
}

/// A callback that returns `cond ? [] : [..]` or `cond ? [..] : []`.
fn filters(argument: &Argument) -> bool {
    let returned: Vec<&Expression> = match argument {
        Argument::ArrowFunctionExpression(f) => match &f.body {
            ArrowFunctionBody::FunctionBody(body) => returns(&body.statements),
            body => body.as_expression().into_iter().collect(),
        },
        Argument::FunctionExpression(f) => f.body.as_ref().map_or_else(Vec::new, |b| returns(&b.statements)),
        _ => Vec::new(),
    };
    returned.into_iter().any(|e| match e.get_inner_expression() {
        Expression::ConditionalExpression(c) => is_empty_array(&c.consequent) || is_empty_array(&c.alternate),
        _ => false,
    })
}

fn returns<'b, 'a>(statements: &'b [Statement<'a>]) -> Vec<&'b Expression<'a>> {
    statements
        .iter()
        .filter_map(|s| match s {
            Statement::ReturnStatement(r) => r.argument.as_ref(),
            _ => None,
        })
        .collect()
}

fn is_empty_array(e: &Expression) -> bool {
    matches!(e.get_inner_expression(), Expression::ArrayExpression(a) if a.elements.is_empty())
}
