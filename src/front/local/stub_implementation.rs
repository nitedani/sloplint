use super::{Cx, function_statements, is_function};
use crate::finding::Finding;
use crate::model::FileKind;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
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
/// Name endings of classes that exist to do nothing in another's place.
const STAND_INS: &[&str] = &["Stub", "Noop", "NullObject"];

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
            _ if in_stand_in_class(cx, node.id()) => false,
            [Statement::ThrowStatement(t)] => unfinished(&t.argument),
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

/// A class meant to stand in with no behavior: `RoomParticipantStub`, `LoggerNoop`, `CacheNullObject`.
fn in_stand_in_class(cx: &Cx, node: oxc_semantic::NodeId) -> bool {
    cx.ancestors(node).any(
        |(_, kind)| matches!(kind, AstKind::Class(c) if c.id.as_ref().is_some_and(|id| STAND_INS.iter().any(|s| id.name.ends_with(s)))),
    )
}

/// `new Error('not implemented')`, or an error class named for missing work; a domain error such
/// as `ProtocolViolationError('… on a stub')` refuses a request on purpose.
fn unfinished(thrown: &Expression) -> bool {
    let Expression::NewExpression(new) = thrown.get_inner_expression() else { return false };
    let Expression::Identifier(class) = new.callee.get_inner_expression() else { return false };
    let says = |text: &str| {
        let text = text.to_lowercase();
        STUB_MESSAGES.iter().any(|s| text.starts_with(s) || text.contains(&format!(" {s}")) || text.contains(&format!("{s}:")))
    };
    if class.name != "Error" {
        return says(&super::words(&class.name).join(" "));
    }
    let message = match new.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression) {
        Some(Expression::StringLiteral(s)) => s.value.as_str(),
        Some(Expression::TemplateLiteral(t)) => t.quasis.first().map(|q| q.value.raw.as_str()),
        _ => None,
    };
    message.is_some_and(says)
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
