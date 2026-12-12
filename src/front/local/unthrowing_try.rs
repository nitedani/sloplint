use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "unthrowing-try",
    summary: "A `try` block with nothing in it that can throw: no call, `new`, `throw`, `await`, `import()`, iteration or computed access",
    help: "remove the `try`, or move the code that can fail into it",
    profile: None,
    priority: Priority::P4,
    category: Category::Errors,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};
fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        let AstKind::TryStatement(t) = node.kind() else { continue };
        if t.block.body.is_empty() {
            continue;
        }
        let span = t.block.span;
        let can_throw = cx.nodes().any(|n| {
            span.contains_inclusive(oxc_span::GetSpan::span(&n.kind()))
                && matches!(
                    n.kind(),
                    AstKind::CallExpression(_)
                        | AstKind::NewExpression(_)
                        | AstKind::ThrowStatement(_)
                        | AstKind::AwaitExpression(_)
                        | AstKind::ImportExpression(_)
                        | AstKind::ComputedMemberExpression(_)
                        | AstKind::TaggedTemplateExpression(_)
                        | AstKind::ForOfStatement(_)
                        | AstKind::ForInStatement(_)
                        | AstKind::YieldExpression(_)
                        | AstKind::SpreadElement(_)
                        | AstKind::ArrayPattern(_)
                        | AstKind::ObjectPattern(_)
                        | AstKind::StaticMemberExpression(_)
                        | AstKind::ChainExpression(_)
                        | AstKind::UnaryExpression(_)
                        | AstKind::BinaryExpression(_)
                )
        });
        if !can_throw {
            out.push(cx.finding(&RULE, node.id(), "nothing in this `try` can throw".to_string()));
        }
    }
}
