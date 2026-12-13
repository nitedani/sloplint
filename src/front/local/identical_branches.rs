use super::Cx;
use crate::finding::Finding;
use crate::front::fingerprint;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{BinaryOperator, Expression, Statement, UnaryOperator};
use oxc_span::{GetSpan, Span};

pub static RULE: Rule = Rule {
    id: "identical-branches",
    summary: "Both branches of an `if`/`else` or `?:` do the same thing, or two `switch` cases repeat the same statements",
    help: "make the branches differ as intended, or drop the condition and keep one copy",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &["repeated-branch-subexpression"],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        match node.kind() {
            AstKind::IfStatement(s) => {
                let Some(otherwise) = &s.alternate else { continue };
                if matches!(otherwise, Statement::IfStatement(_)) {
                    continue;
                }
                let then = code(cx, std::slice::from_ref(&s.consequent));
                if !then.is_empty() && then == code(cx, std::slice::from_ref(otherwise)) && !narrows(cx, &s.test, s.consequent.span()) {
                    out.push(cx.finding(&RULE, node.id(), "the `if` and the `else` branch are the same".to_string()));
                }
            }
            AstKind::ConditionalExpression(e) => {
                let same =
                    fingerprint::content(cx.semantic, e.consequent.node_id()) == fingerprint::content(cx.semantic, e.alternate.node_id());
                if same && !narrows(cx, &e.test, e.consequent.span()) {
                    out.push(cx.finding(&RULE, node.id(), "both outcomes of the `?:` are the same".to_string()));
                }
            }
            AstKind::SwitchStatement(s) => {
                let mut seen: Vec<(Vec<u64>, u32)> = Vec::new();
                for case in &s.cases {
                    let body = match case.consequent.last() {
                        Some(Statement::BreakStatement(b)) if b.label.is_none() => &case.consequent[..case.consequent.len() - 1],
                        _ => &case.consequent[..],
                    };
                    if trivial(body) {
                        continue;
                    }
                    let text = code(cx, body);
                    let line = cx.span(case.span.start, case.span.end).line;
                    match seen.iter().find(|(t, _)| *t == text) {
                        Some((_, first)) => {
                            let message = format!("this case repeats the statements of the case on line {first}");
                            let subject = case.span.source_text(cx.text());
                            out.push(cx.text_finding(&RULE, case.span.start, case.span.end, subject, message));
                        }
                        None => seen.push((text, line)),
                    }
                }
            }
            _ => {}
        }
    }
}

/// A type test on a name the branch uses: `typeof m === 'string' ? Buffer.from(m) : Buffer.from(m)`
/// picks a different overload in each branch.
fn narrows(cx: &Cx, test: &Expression, branch: Span) -> bool {
    let branch = branch.source_text(cx.text());
    let mut narrowed = Vec::new();
    for node in cx.nodes().filter(|n| test.span().contains_inclusive(n.kind().span())) {
        let subject = match node.kind() {
            AstKind::UnaryExpression(u) if u.operator == UnaryOperator::Typeof => Some(&u.argument),
            AstKind::BinaryExpression(b) if matches!(b.operator, BinaryOperator::Instanceof) => Some(&b.left),
            AstKind::BinaryExpression(b) if matches!(b.operator, BinaryOperator::In) => Some(&b.right),
            AstKind::CallExpression(c) if super::callee_name(&c.callee).is_some_and(|n| n.starts_with("is")) => {
                c.arguments.first().and_then(|a| a.as_expression())
            }
            _ => None,
        };
        narrowed.extend(subject.map(|e| e.span().source_text(cx.text())));
    }
    narrowed.iter().any(|name| super::has_phrase(branch, name))
}

/// Nothing, or one statement that only leaves: a table of cases that each return a value is no copy.
fn trivial(body: &[Statement]) -> bool {
    match body {
        [] => true,
        [only] => matches!(
            only,
            Statement::ReturnStatement(_) | Statement::ThrowStatement(_) | Statement::BreakStatement(_) | Statement::ContinueStatement(_)
        ),
        _ => false,
    }
}

/// The statements' normalized hashes, a block's braces left out.
fn code(cx: &Cx, statements: &[Statement]) -> Vec<u64> {
    let mut out = Vec::new();
    for statement in statements {
        match statement {
            Statement::BlockStatement(b) => out.extend(code(cx, &b.body)),
            Statement::EmptyStatement(_) => {}
            s => out.push(fingerprint::content(cx.semantic, s.node_id())),
        }
    }
    out
}
