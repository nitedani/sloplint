use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::Argument;

pub static RULE: Rule = Rule {
    id: "boolean-positional-args",
    summary: "A call passing two or more boolean literals, unreadable at the call site",
    help: "pass named options, or split the function per mode",
    profile: None,
    priority: Priority::P3,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        let arguments = match node.kind() {
            AstKind::CallExpression(c) => &c.arguments,
            AstKind::NewExpression(n) => &n.arguments,
            _ => continue,
        };
        let booleans = arguments.iter().filter(|a| matches!(a, Argument::BooleanLiteral(_))).count();
        if booleans >= 2 {
            out.push(cx.finding(&RULE, node.id(), format!("this call passes {booleans} bare booleans")));
        }
    }
}
