use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "redundant-state-flag",
    summary: "A boolean such as `hasError` or `isItemsEmpty` set alongside the value it describes (`error`, `items`): two states that must agree",
    help: "derive the flag from the value (`error !== undefined`, `items.length > 0`) instead of storing it",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};
use oxc_ast::ast::{AssignmentTarget, Expression, Statement};
use oxc_span::GetSpan;
use std::collections::BTreeSet;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let mut reported = BTreeSet::new();
    for node in cx.nodes() {
        let statements: &[Statement] = match node.kind() {
            AstKind::BlockStatement(b) => &b.body,
            AstKind::FunctionBody(b) => &b.statements,
            _ => continue,
        };
        let mut written: Vec<(String, &Expression)> = Vec::new();
        for statement in statements {
            let Statement::ExpressionStatement(s) = statement else { continue };
            match s.expression.get_inner_expression() {
                Expression::AssignmentExpression(e)
                    if !matches!(e.left, AssignmentTarget::ArrayAssignmentTarget(_) | AssignmentTarget::ObjectAssignmentTarget(_)) =>
                {
                    written.push((e.left.span().source_text(cx.text()).to_string(), &s.expression));
                }
                Expression::CallExpression(c) => {
                    if let Expression::Identifier(id) = c.callee.get_inner_expression()
                        && let Some(state) = id.name.strip_prefix("set").filter(|s| s.starts_with(char::is_uppercase))
                    {
                        written.push((lower_first(state), &s.expression));
                    }
                }
                _ => {}
            }
        }
        for (flag, at) in &written {
            let (prefix, name) = flag.rsplit_once('.').map_or(("", flag.as_str()), |(p, n)| (p, n));
            let Some(value) = described(name) else { continue };
            let value = if prefix.is_empty() { value } else { format!("{prefix}.{value}") };
            // In a `catch` the error itself may be `undefined`: a flag is the only reliable record there.
            let in_catch = matches!(cx.parent(node.id()).1, AstKind::CatchClause(_));
            if !in_catch && written.iter().any(|(w, _)| *w == value) && reported.insert((cx.enclosing_function(node.id()), flag.clone())) {
                let message = format!("`{flag}` is set together with `{value}`, which already says the same");
                let span = at.span();
                out.push(cx.text_finding(&RULE, span.start, span.end, flag, message));
            }
        }
    }
}

/// The value a flag describes: `hasError` → `error`, `isItemsEmpty` → `items`.
fn described(flag: &str) -> Option<String> {
    let rest = flag.strip_prefix("has").or_else(|| flag.strip_prefix("is")?.strip_suffix("Empty"))?;
    rest.starts_with(char::is_uppercase).then(|| lower_first(rest))
}

fn lower_first(name: &str) -> String {
    let mut chars = name.chars();
    chars.next().map_or_else(String::new, |c| c.to_lowercase().chain(chars).collect())
}
