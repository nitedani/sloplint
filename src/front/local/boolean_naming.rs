//! A double negative: a flag named for what is not (`isNotReady`, `hasNoItems`, `notDisabled`,
//! `dontSkip`), or a negation of such a name (`!noCache`). Every reader has to flip it twice.

use super::{Cx, key_name, words};
use crate::finding::Finding;
use crate::model::FileKind;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{BindingPattern, Expression};
use oxc_syntax::operator::UnaryOperator;

pub static RULE: Rule = Rule {
    id: "boolean-naming",
    summary: "A double-negative name (`isNotReady`, `hasNoItems`, `notDisabled`, `dontSkip`) or a negated negative (`!noCache`)",
    help: "name the flag for what is true (`isReady`, `hasItems`, `enabled`) and flip the conditions that read it",
    profile: None,
    priority: Priority::P3,
    category: Category::Readability,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

/// Words that are already negative after `not`: `notDisabled`.
const NEGATIVE_STATES: &[&str] = &["disabled", "empty", "hidden", "inactive", "invalid", "missing", "unavailable"];

/// Words that are already negative after `no` or `dont`: `noSkip`, `dontSkip`.
const NEGATIVE_ACTS: &[&str] = &["block", "disable", "exclude", "hide", "ignore", "skip"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.kind == FileKind::Declaration {
        return;
    }
    let scoping = cx.semantic.scoping();
    for node in cx.nodes() {
        let declared = match node.kind() {
            AstKind::VariableDeclarator(d) => binding_name(&d.id),
            AstKind::FormalParameter(p) => binding_name(&p.pattern),
            AstKind::PropertyDefinition(p) => key_name(&p.key),
            AstKind::TSPropertySignature(p) => key_name(&p.key),
            AstKind::ObjectProperty(p) if !p.shorthand => key_name(&p.key),
            AstKind::UnaryExpression(e) if e.operator == UnaryOperator::LogicalNot => {
                let Expression::Identifier(id) = e.argument.get_inner_expression() else { continue };
                let declared = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id());
                // A double negative declared here is reported at its declaration.
                if !negated_name(&id.name) || declared.is_some_and(|s| double_negative(scoping.symbol_name(s))) {
                    continue;
                }
                let message = format!("`!{}` negates a negative; name the flag for what is true", id.name);
                out.push(cx.finding(&RULE, node.id(), message));
                continue;
            }
            _ => continue,
        };
        if let Some(name) = declared.filter(|name| double_negative(name)) {
            let message = format!("`{name}` is a double negative; name it for what is true");
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}

fn binding_name<'a>(pattern: &BindingPattern<'a>) -> Option<&'a str> {
    pattern.get_binding_identifier().map(|id| id.name.as_str())
}

/// `isNotX`, `hasNoX`, `notDisabled`, `noSkip`, `dontSkip`, `disableNoX`.
fn double_negative(name: &str) -> bool {
    match words(name).as_slice() {
        [is, not, _, ..] if is == "is" && not == "not" => true,
        [has, no, _, ..] if has == "has" && no == "no" => true,
        [disable, no, _, ..] if disable == "disable" && no == "no" => true,
        [not, state, ..] if not == "not" => NEGATIVE_STATES.contains(&state.as_str()),
        [no, act, ..] if no == "no" || no == "dont" => NEGATIVE_ACTS.contains(&act.as_str()),
        _ => false,
    }
}

/// A name that starts with a negative word of its own: `isNotX`, `hasNoX`, `notX`, `noX`.
fn negated_name(name: &str) -> bool {
    match words(name).as_slice() {
        [first, second, _, ..] if (first == "is" && second == "not") || (first == "has" && second == "no") => true,
        [first, _, ..] => first == "not" || first == "no",
        _ => false,
    }
}
