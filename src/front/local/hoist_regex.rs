use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, Expression};

pub static RULE: Rule = Rule {
    id: "hoist-regex",
    summary: "A constant regular expression built inside a function, on every call",
    help: "hoist it to a module-level `const`",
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

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.nodes() {
        let stateless = match node.kind() {
            AstKind::RegExpLiteral(r) => stateless(r.regex.flags.to_string().as_str()),
            AstKind::NewExpression(n) if n.callee.is_specific_id("RegExp") => {
                let literal = n.arguments.first().is_some_and(|a| is_constant_string(a));
                let flags = match n.arguments.get(1).and_then(Argument::as_expression) {
                    None => Some(String::new()),
                    Some(Expression::StringLiteral(s)) => s.value.as_str().map(String::from),
                    Some(_) => None,
                };
                literal && flags.is_some_and(|f| stateless(&f))
            }
            _ => false,
        };
        if stateless && cx.enclosing_function(node.id()).is_some() {
            out.push(cx.finding(&RULE, node.id(), "this regular expression is rebuilt on every call".to_string()));
        }
    }
}

/// A `g` or `y` regex carries `lastIndex` between uses, so sharing one changes behavior.
fn stateless(flags: &str) -> bool {
    !flags.contains('g') && !flags.contains('y')
}

fn is_constant_string(argument: &Argument) -> bool {
    match argument.as_expression().map(|e| e.get_inner_expression()) {
        Some(Expression::StringLiteral(_)) => true,
        Some(Expression::TemplateLiteral(t)) => t.expressions.is_empty(),
        _ => false,
    }
}
