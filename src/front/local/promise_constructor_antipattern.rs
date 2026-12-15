use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Argument, ArrowFunctionBody, Expression, FormalParameters, Statement};
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "promise-constructor-antipattern",
    summary: "`new Promise(async …)`, whose throws reject nothing, or a `new Promise` that only forwards another promise",
    help: "write an `async` function and `await` inside it, or return the promise you already have",
    profile: None,
    priority: Priority::P1,
    category: Category::Async,
    lane: Lane::Local,
    shadows: &["misused-promise"],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let scoping = cx.semantic.scoping();
    for node in cx.of_kind(AstType::NewExpression) {
        let AstKind::NewExpression(new) = node.kind() else { continue };
        let Expression::Identifier(callee) = &new.callee else { continue };
        let global = callee.reference_id.get().is_none_or(|r| scoping.get_reference(r).symbol_id().is_none());
        if callee.name != "Promise" || !global {
            continue;
        }
        let message = match new.arguments.first().and_then(Argument::as_expression) {
            Some(Expression::ArrowFunctionExpression(f)) if f.r#async => "an `async` executor: what it throws rejects no promise",
            Some(Expression::FunctionExpression(f)) if f.r#async => "an `async` executor: what it throws rejects no promise",
            Some(Expression::ArrowFunctionExpression(f)) if forwards(&f.params, only_expression(&f.body)) => {
                "this promise only settles as the one inside it does"
            }
            Some(Expression::FunctionExpression(f))
                if forwards(&f.params, f.body.as_ref().and_then(|b| single_expression(&b.statements))) =>
            {
                "this promise only settles as the one inside it does"
            }
            _ => continue,
        };
        out.push(cx.finding(&RULE, node.id(), message.to_string()));
    }
}

fn only_expression<'b, 'a>(body: &'b ArrowFunctionBody<'a>) -> Option<&'b Expression<'a>> {
    match body {
        ArrowFunctionBody::FunctionBody(b) => single_expression(&b.statements),
        expression => expression.as_expression(),
    }
}

fn single_expression<'b, 'a>(statements: &'b [Statement<'a>]) -> Option<&'b Expression<'a>> {
    match statements {
        [Statement::ExpressionStatement(s)] => Some(&s.expression),
        _ => None,
    }
}

/// `p.then(resolve, reject)` or `p.then(resolve).catch(reject)`, with the executor's own two parameters.
fn forwards(params: &FormalParameters, body: Option<&Expression>) -> bool {
    let names: Vec<&str> = params.items.iter().filter_map(|p| p.pattern.get_binding_identifier()).map(|id| id.name.as_str()).collect();
    let ([resolve, reject], None, Some(Expression::CallExpression(call))) =
        (names.as_slice(), &params.rest, body.map(Expression::without_parentheses))
    else {
        return false;
    };
    let Expression::StaticMemberExpression(member) = &call.callee else { return false };
    let args: Vec<Option<&str>> = call
        .arguments
        .iter()
        .map(|a| match a {
            Argument::Identifier(id) => Some(id.name.as_str()),
            _ => None,
        })
        .collect();
    match (member.property.name.as_str(), args.as_slice()) {
        ("then", [Some(a), Some(b)]) => a == resolve && b == reject,
        ("catch", [Some(b)]) if b == reject => match member.object.without_parentheses() {
            Expression::CallExpression(inner) => {
                matches!(&inner.callee, Expression::StaticMemberExpression(m) if m.property.name == "then")
                    && matches!(inner.arguments.as_slice(), [Argument::Identifier(a)] if a.name == *resolve)
            }
            _ => false,
        },
        _ => false,
    }
}
