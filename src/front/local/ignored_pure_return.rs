//! A call that only returns a new value, made as a statement: `name.trim();` changes nothing.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, ChainElement, Expression};

pub static RULE: Rule = Rule {
    id: "ignored-pure-return",
    summary: "`s.trim();`, `s.replace(a, b);`, `xs.toSorted();`, `xs.filter(f);`: a call that returns a new string or array and changes nothing, used as a statement",
    help: "assign the result (`s = s.trim()`), or use the mutating form (`sort`, `reverse`, `splice`)",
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

/// Methods no other common API shares, so any receiver is a string or an array.
const ALWAYS_PURE: &[&str] = &[
    "trim",
    "trimStart",
    "trimEnd",
    "toLowerCase",
    "toUpperCase",
    "toLocaleLowerCase",
    "toLocaleUpperCase",
    "padStart",
    "padEnd",
    "substring",
    "substr",
    "toSorted",
    "toReversed",
    "toSpliced",
    "slice",
    "concat",
];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        let AstKind::ExpressionStatement(statement) = node.kind() else { continue };
        let call = match statement.expression.get_inner_expression() {
            Expression::CallExpression(call) => call,
            Expression::ChainExpression(chain) => match &chain.expression {
                ChainElement::CallExpression(call) => call,
                _ => continue,
            },
            _ => continue,
        };
        let Expression::StaticMemberExpression(member) = call.callee.get_inner_expression() else { continue };
        let method = member.property.name.as_str();
        if !returns_new_value(method, &call.arguments) {
            continue;
        }
        let message = format!("`.{method}(…)` returns a new value and changes nothing; this statement throws the result away");
        out.push(cx.finding(&RULE, node.id(), message));
    }
}

/// Whether `receiver.method(arguments)` is a string or array method that leaves its receiver as it was.
/// Names that routers, sockets and query builders share (`replace`, `join`, `filter`) count only
/// with the arguments the string or array form takes.
fn returns_new_value(method: &str, arguments: &[Argument]) -> bool {
    let first = arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression);
    let callback = matches!(first, Some(Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_)));
    let pattern = matches!(first, Some(Expression::RegExpLiteral(_) | Expression::StringLiteral(_)));
    match method {
        m if ALWAYS_PURE.contains(&m) => true,
        "replace" | "replaceAll" => arguments.len() == 2 && pattern,
        "split" => arguments.len() <= 2 && pattern,
        "filter" | "flatMap" => callback,
        "repeat" => arguments.len() == 1,
        "with" => arguments.len() == 2,
        "flat" => arguments.len() <= 1 && !callback,
        _ => false,
    }
}
