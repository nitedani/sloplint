use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Argument, Expression};
use oxc_ast::{AstKind, AstType};
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "overlapping-cleanup",
    summary: "Two or more cleanup mechanisms (registry, `WeakMap`, abort listener, close list) for the same object in one function",
    help: "keep one owner of the object's lifetime",
    profile: None,
    priority: Priority::P2,
    category: Category::Lifecycle,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const RELEASE_WORDS: &[&str] = &["close", "cleanup", "dispose", "teardown", "abort", "release", "destroy"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    // Per function: per identifier, the mechanisms that register it.
    let mut functions: BTreeMap<usize, (oxc_semantic::NodeId, BTreeMap<&str, BTreeSet<&str>>)> = BTreeMap::new();
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Expression::StaticMemberExpression(callee) = &call.callee else { continue };
        let receiver = super::callee_chain(&callee.object).join(".").to_lowercase();
        let method = callee.property.name.as_str();
        let first = call.arguments.first().and_then(Argument::as_expression);
        let (mechanism, args): (&str, Vec<&Argument>) = match method {
            "register" if receiver.contains("registry") => ("a registry", call.arguments.iter().collect()),
            "set" if receiver.contains("weak") => ("a weak map", call.arguments.iter().collect()),
            "addEventListener" if matches!(first.map(|e| e.get_inner_expression()), Some(Expression::StringLiteral(s)) if s.value == "abort") => {
                ("an abort listener", call.arguments.iter().skip(1).collect())
            }
            "push" if call.arguments.iter().any(is_release) => ("a close list", call.arguments.iter().collect()),
            _ => continue,
        };
        let Some(function) = cx.enclosing_function(node.id()) else { continue };
        let entry = functions.entry(function.index()).or_insert((function, BTreeMap::new()));
        for name in args.into_iter().filter_map(identifier) {
            entry.1.entry(name).or_default().insert(mechanism);
        }
    }
    for (function, names) in functions.into_values() {
        if let Some((name, mechanisms)) = names.iter().find(|(_, m)| m.len() >= 2) {
            let list: Vec<&str> = mechanisms.iter().copied().collect();
            let message = format!("`{name}` is cleaned up by {}", list.join(" and "));
            out.push(cx.finding(&RULE, function, message));
        }
    }
}

fn identifier<'a>(argument: &Argument<'a>) -> Option<&'a str> {
    match argument.as_expression()?.get_inner_expression() {
        Expression::Identifier(id) => Some(id.name.as_str()),
        _ => None,
    }
}

fn is_release(argument: &Argument) -> bool {
    identifier(argument).is_some_and(|n| super::words(n).iter().any(|w| RELEASE_WORDS.contains(&w.as_str())))
}
