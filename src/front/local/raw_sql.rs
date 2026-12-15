//! SQL spliced together from values: an untagged template or a `+` concatenation handed to a call
//! that runs or splices its string as written. A tagged template (`sql\`… ${x}\``, `$queryRaw\`…\``)
//! receives its values apart from its text and binds them as parameters, so it is never one.

use super::{Cx, callee_name};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Argument, BinaryOperator, Expression};
use oxc_ast::{AstKind, AstType};

pub static RULE: Rule = Rule {
    id: "raw-sql",
    summary: "SQL built from values by an untagged template or `+` and run as written (`$queryRawUnsafe`, `.unsafe`, `.raw`, `.query`) with no `// raw:` reason",
    help: "pass the values as parameters (a `sql` tagged template, or placeholders and a values array), or say why they cannot be in a `// raw: <why>` comment on the line above",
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

/// Calls that run or splice their string argument as SQL, unescaped, whatever it holds.
const UNESCAPED: &[&str] = &["$queryRawUnsafe", "$executeRawUnsafe", "unsafe", "raw"];
/// Calls that run their string argument as a query, when that string is SQL.
const QUERIES: &[&str] = &["query", "execute", "exec"];
/// The words a SQL statement starts with.
const STATEMENTS: &[&str] = &["select", "insert", "update", "delete", "with", "create", "alter", "drop", "truncate", "merge"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let reasons: Vec<u32> = cx
        .comments()
        .filter(|(_, body)| body.trim_start().starts_with("raw:"))
        .map(|(comment, _)| cx.span(comment.span.start, comment.span.end).line)
        .collect();
    for node in cx.of_kind(AstType::CallExpression) {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Some(name) = callee_name(&call.callee) else { continue };
        let Some(text) = call.arguments.first().and_then(Argument::as_expression).and_then(spliced) else { continue };
        let sql = text.split_whitespace().next().is_some_and(|w| STATEMENTS.contains(&w.to_ascii_lowercase().as_str()));
        if !UNESCAPED.contains(&name) && !(QUERIES.contains(&name) && sql) {
            continue;
        }
        // Placeholders bound to the values that follow: what is spliced in is the query's shape, not its values.
        if call.arguments.len() > 1 && has_placeholder(&text) {
            continue;
        }
        let line = cx.span(call.span.start, call.span.start).line;
        if !reasons.iter().any(|l| *l == line || *l + 1 == line) {
            out.push(cx.finding(&RULE, node.id(), format!("`{name}` runs SQL spliced together from values with no `// raw:` reason")));
        }
    }
}

/// The literal text of a string spliced together from values: an untagged template with `${…}`,
/// or a `+` of a string and something else.
fn spliced(e: &Expression) -> Option<String> {
    match e.get_inner_expression() {
        Expression::TemplateLiteral(t) if !t.expressions.is_empty() => Some(t.quasis.iter().map(|q| q.value.raw.as_str()).collect()),
        e @ Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            let mut parts = Vec::new();
            let mut values = false;
            pieces(e, &mut parts, &mut values);
            (values && !parts.is_empty()).then(|| parts.concat())
        }
        _ => None,
    }
}

/// The string literals of a `+` chain, in order; `values` is set when anything else takes part.
fn pieces<'a>(e: &Expression<'a>, parts: &mut Vec<&'a str>, values: &mut bool) {
    match e.get_inner_expression() {
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            pieces(&b.left, parts, values);
            pieces(&b.right, parts, values);
        }
        Expression::StringLiteral(s) => parts.extend(s.value.as_str()),
        Expression::TemplateLiteral(t) => {
            parts.extend(t.quasis.iter().map(|q| q.value.raw.as_str()));
            *values |= !t.expressions.is_empty();
        }
        other => *values |= !matches!(other, Expression::NumericLiteral(_)),
    }
}

/// `?`, `$1` or `:name`: a place a bound value goes.
fn has_placeholder(text: &str) -> bool {
    let bytes = text.as_bytes();
    bytes.iter().enumerate().any(|(i, b)| {
        let next = bytes.get(i + 1).copied().unwrap_or(b' ');
        match b {
            b'?' => true,
            b'$' => next.is_ascii_digit(),
            b':' => next.is_ascii_alphabetic() && bytes.get(i.wrapping_sub(1)).is_none_or(|p| *p != b':'),
            _ => false,
        }
    })
}

/// Whether a `// raw:` comment gives the reason on `line` or the line above it.
pub fn reasoned(program: &crate::model::Program, path: &crate::model::RepoPath, line: u32) -> bool {
    let Some(text) = program.snapshot.text(path) else { return false };
    let lines: Vec<&str> = text.lines().collect();
    [line.saturating_sub(1), line.saturating_sub(2)]
        .iter()
        .filter_map(|l| lines.get(*l as usize))
        .any(|l| l.split_once("//").or_else(|| l.split_once("/*")).is_some_and(|(_, comment)| comment.trim_start().starts_with("raw:")))
}
