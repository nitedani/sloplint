use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "vague-error-message",
    summary: "An error thrown with no message or a placeholder one: `new Error()`, `new Error('failed')`, `'something went wrong'`",
    help: "say what failed and with which input",
    profile: None,
    priority: Priority::P4,
    category: Category::Errors,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};
use crate::model::FileKind;
use oxc_ast::ast::{Argument, Expression};

const BUILT_IN: &[&str] = &["Error", "TypeError", "RangeError", "SyntaxError", "ReferenceError", "EvalError", "URIError"];

const VAGUE: &[&str] = &[
    "",
    "error",
    "failed",
    "failure",
    "invalid",
    "oops",
    "unknown error",
    "unexpected error",
    "something went wrong",
    "an error occurred",
    "an error has occurred",
];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind != FileKind::Source {
        return;
    }
    for node in cx.of_kind(AstType::NewExpression) {
        let AstKind::NewExpression(new) = node.kind() else { continue };
        let Expression::Identifier(class) = new.callee.get_inner_expression() else { continue };
        let thrown = match cx.parent(node.id()).1 {
            AstKind::ThrowStatement(_) => true,
            AstKind::CallExpression(c) => super::callee_name(&c.callee) == Some("reject"),
            _ => false,
        };
        if !class.name.ends_with("Error") || !thrown {
            continue;
        }
        // A class of its own names the failure; a bare built-in names nothing.
        let message = match new.arguments.first() {
            None if BUILT_IN.contains(&class.name.as_str()) => Some(String::new()),
            Some(Argument::StringLiteral(s)) => s.value.as_str().map(|m| m.trim().trim_end_matches(['.', '!']).to_lowercase()),
            _ => None,
        };
        if message.is_some_and(|m| VAGUE.contains(&m.as_str())) {
            out.push(cx.finding(&RULE, node.id(), format!("this `{}` says nothing about what failed", class.name)));
        }
    }
}
