use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::Expression;
use oxc_semantic::NodeId;
use oxc_span::GetSpan;
use oxc_syntax::operator::LogicalOperator;

pub static RULE: Rule = Rule {
    id: "nested-ternary",
    summary: "A conditional expression inside another conditional's consequent, inside `??`, or a chain of three or more in the alternates",
    help: "use `if`/`else` or a `switch`, one branch per case",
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

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        let AstKind::ConditionalExpression(inner) = node.kind() else { continue };
        let nested = match cx.parent(node.id()).1 {
            AstKind::ConditionalExpression(outer) if outer.test.span().contains_inclusive(inner.span) => false,
            // `a ? x : b ? y : z` reads as one list of cases; a third case is reported once, at the second.
            AstKind::ConditionalExpression(outer) if outer.alternate.get_inner_expression().span() == inner.span => {
                !is_alternate(cx, cx.parent(node.id()).0) && is_conditional(&inner.alternate)
            }
            AstKind::ConditionalExpression(_) => true,
            AstKind::LogicalExpression(outer) => outer.operator == LogicalOperator::Coalesce,
            _ => false,
        };
        if nested {
            let message = "this conditional is nested in another conditional".to_string();
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}

fn is_conditional(e: &Expression) -> bool {
    matches!(e.get_inner_expression(), Expression::ConditionalExpression(_))
}

/// Whether the conditional `node` is the alternate of another conditional.
fn is_alternate(cx: &Cx, node: NodeId) -> bool {
    let span = cx.semantic.nodes().kind(node).span();
    matches!(cx.parent(node).1, AstKind::ConditionalExpression(outer) if outer.alternate.get_inner_expression().span() == span)
}
