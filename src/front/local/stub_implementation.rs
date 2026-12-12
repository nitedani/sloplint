use super::{Cx, function_statements, is_function};
use crate::finding::Finding;
use crate::model::FileKind;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Argument, Expression, Statement};
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "stub-implementation",
    summary: "A production function that only throws `not implemented`, or an empty body or bare `return` marked `TODO`, `stub` or `placeholder`",
    help: "implement it, or remove it and the callers that expect it to work",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const STUB_MESSAGES: &[&str] = &["not implemented", "not yet implemented", "unimplemented", "implement me", "todo", "stub"];
const STUB_MARKS: &[&str] = &["todo", "fixme", "stub", "placeholder", "implement"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind != FileKind::Source {
        return;
    }
    for node in cx.nodes() {
        let kind = node.kind();
        if !is_function(&kind) {
            continue;
        }
        let Some(statements) = function_statements(&kind) else { continue };
        let span = kind.span();
        let stub = match statements {
            [Statement::ThrowStatement(t)] => message(&t.argument).is_some_and(|m| {
                let m = m.to_lowercase();
                STUB_MESSAGES.iter().any(|s| m.starts_with(s) || m.contains(&format!(" {s}")) || m.contains(&format!("{s}:")))
            }),
            [] | [Statement::ReturnStatement(_)] => {
                let empty = statements
                    .first()
                    .is_none_or(|s| matches!(s, Statement::ReturnStatement(r) if r.argument.as_ref().is_none_or(placeholder)));
                empty
                    && cx.comments().any(|(c, body)| {
                        let body = body.to_lowercase();
                        span.contains_inclusive(c.span) && STUB_MARKS.iter().any(|m| super::has_phrase(&body, m))
                    })
            }
            _ => false,
        };
        if stub {
            let name = cx.function_name(node.id()).unwrap_or("this function");
            out.push(cx.finding(&RULE, node.id(), format!("`{name}` is a stub: callers get no real behavior")));
        }
    }
}

/// The message of `new Error('…')`.
fn message<'a>(thrown: &Expression<'a>) -> Option<&'a str> {
    let Expression::NewExpression(new) = thrown.get_inner_expression() else { return None };
    match new.arguments.first().and_then(Argument::as_expression)?.get_inner_expression() {
        Expression::StringLiteral(s) => s.value.as_str(),
        Expression::TemplateLiteral(t) => t.quasis.first().map(|q| q.value.raw.as_str()),
        _ => None,
    }
}

/// `null`, `undefined`, `[]`, `{}`, `''`: a value standing in for a result.
fn placeholder(e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::NullLiteral(_) => true,
        Expression::Identifier(id) => id.name == "undefined",
        Expression::ArrayExpression(a) => a.elements.is_empty(),
        Expression::ObjectExpression(o) => o.properties.is_empty(),
        Expression::StringLiteral(s) => s.value.as_str() == Some(""),
        _ => false,
    }
}
