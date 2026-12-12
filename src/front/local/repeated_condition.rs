use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "repeated-condition",
    summary: "The same condition twice in one `if`/`else if` chain or one `&&`/`||` chain: the second test can never change the outcome",
    help: "remove the repeat, or test what was meant there",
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
use crate::front::fingerprint;
use oxc_ast::ast::{Expression, Statement};
use oxc_span::GetSpan;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        match node.kind() {
            AstKind::IfStatement(s) if !is_else_if(cx, node.id(), s.span) => {
                let mut tests = vec![&s.test];
                let mut next = &s.alternate;
                while let Some(Statement::IfStatement(inner)) = next {
                    tests.push(&inner.test);
                    next = &inner.alternate;
                }
                report_repeats(cx, &tests, "this condition is already tested earlier in the `else if` chain", out);
            }
            AstKind::LogicalExpression(e) => {
                if matches!(cx.parent(node.id()).1, AstKind::LogicalExpression(p) if p.operator == e.operator) {
                    continue;
                }
                let mut operands = Vec::new();
                flatten(&e.left, e.operator, &mut operands);
                flatten(&e.right, e.operator, &mut operands);
                let message = format!("this operand repeats an earlier one in the same `{}` chain", e.operator.as_str());
                report_repeats(cx, &operands, &message, out);
            }
            _ => {}
        }
    }
}

fn is_else_if(cx: &Cx, node: oxc_semantic::NodeId, span: oxc_span::Span) -> bool {
    matches!(cx.parent(node).1, AstKind::IfStatement(p) if p.alternate.as_ref().is_some_and(|a| a.span() == span))
}

fn flatten<'b, 'a>(e: &'b Expression<'a>, operator: oxc_syntax::operator::LogicalOperator, out: &mut Vec<&'b Expression<'a>>) {
    match e.get_inner_expression() {
        Expression::LogicalExpression(l) if l.operator == operator => {
            flatten(&l.left, operator, out);
            flatten(&l.right, operator, out);
        }
        _ => out.push(e),
    }
}

fn report_repeats(cx: &Cx, conditions: &[&Expression], message: &str, out: &mut Vec<Finding>) {
    let mut seen = Vec::new();
    for condition in conditions {
        if !pure(cx, condition.span()) {
            continue;
        }
        let hash = fingerprint::content(cx.semantic, condition.get_inner_expression().node_id());
        if seen.contains(&hash) {
            let span = condition.span();
            out.push(cx.text_finding(&RULE, span.start, span.end, span.source_text(cx.text()), message.to_string()));
        } else {
            seen.push(hash);
        }
    }
}

/// No call, assignment or `await` that could give a different result the second time.
fn pure(cx: &Cx, span: oxc_span::Span) -> bool {
    !cx.nodes().any(|n| {
        span.contains_inclusive(n.kind().span())
            && matches!(
                n.kind(),
                AstKind::CallExpression(_)
                    | AstKind::NewExpression(_)
                    | AstKind::AwaitExpression(_)
                    | AstKind::AssignmentExpression(_)
                    | AstKind::UpdateExpression(_)
                    | AstKind::YieldExpression(_)
                    | AstKind::TaggedTemplateExpression(_)
            )
    })
}
