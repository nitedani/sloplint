use super::Cx;
use crate::finding::{Finding, Witness};
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{ChainElement, Expression, LogicalOperator};
use oxc_ast::{AstKind, AstType};
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "defensive-fallback-chain",
    summary: "`a?.b?.c?.d ?? ''` on a path the same function also reads without `?.`: a guess about what may be missing",
    help: "decide where the value can be absent, check it there once, and read it plainly after",
    profile: None,
    priority: Priority::P3,
    category: Category::Errors,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const HOPS: usize = 3;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.of_kind(AstType::LogicalExpression) {
        let AstKind::LogicalExpression(logical) = node.kind() else { continue };
        if !matches!(logical.operator, LogicalOperator::Coalesce | LogicalOperator::Or) || !is_empty(&logical.right) {
            continue;
        }
        let Expression::ChainExpression(chain) = logical.left.without_parentheses() else { continue };
        let Some(member) = chain.expression.as_member_expression() else { continue };
        let Some((root, steps, inner)) = path(member.object(), member.static_property_name().and_then(|n| n.as_str())) else { continue };
        if inner + usize::from(member.optional()) < HOPS || steps.len() < 2 {
            continue;
        }
        let home = cx.enclosing_function(node.id());
        // A plain read of the same first two steps, in the same function, says the path is there.
        let plain = cx.of_kind(AstType::StaticMemberExpression).find(|n| {
            let AstKind::StaticMemberExpression(m) = n.kind() else { return false };
            let Some((r, p, 0)) = path(&m.object, Some(m.property.name.as_str())) else { return false };
            r == root && p.len() >= 2 && p[0] == steps[0] && cx.enclosing_function(n.id()) == home && !in_chain(cx, n.id())
        });
        let Some(plain) = plain else { continue };
        let span = plain.kind().span();
        let mut finding =
            cx.finding(&RULE, node.id(), format!("`{root}.{}` is guarded with `?.` here and read plainly elsewhere", steps.join(".")));
        finding.witness.push(Witness {
            path: cx.path().clone(),
            span: cx.span(span.start, span.end),
            note: "read without `?.`".to_string(),
        });
        out.push(finding);
    }
}

/// `''`, `0`, `false`, `[]` or `{}`: a default that hides absence.
fn is_empty(e: &Expression) -> bool {
    match e.without_parentheses() {
        Expression::StringLiteral(s) => s.value.is_empty(),
        Expression::NumericLiteral(n) => n.value == 0.0,
        Expression::BooleanLiteral(b) => !b.value,
        Expression::ArrayExpression(a) => a.elements.is_empty(),
        Expression::ObjectExpression(o) => o.properties.is_empty(),
        _ => false,
    }
}

/// The root name, the property names after it, and how many steps are optional, for a chain of
/// plain property reads ending in `last`.
fn path<'a>(object: &'a Expression<'a>, last: Option<&'a str>) -> Option<(&'a str, Vec<&'a str>, usize)> {
    let mut names = vec![last?];
    let mut optional = 0;
    let mut current = object;
    loop {
        match current {
            Expression::Identifier(_) => break,
            Expression::StaticMemberExpression(m) => {
                names.push(m.property.name.as_str());
                optional += usize::from(m.optional);
                current = &m.object;
            }
            Expression::ChainExpression(c) => match &c.expression {
                ChainElement::StaticMemberExpression(m) => {
                    names.push(m.property.name.as_str());
                    optional += usize::from(m.optional);
                    current = &m.object;
                }
                _ => return None,
            },
            _ => return None,
        }
    }
    let Expression::Identifier(root) = current else { return None };
    names.reverse();
    Some((root.name.as_str(), names, optional))
}

/// Whether a member read is part of a longer chain whose outer link reads it again.
fn in_chain(cx: &Cx, node: oxc_semantic::NodeId) -> bool {
    matches!(cx.parent(node).1, AstKind::StaticMemberExpression(_) | AstKind::ChainExpression(_))
}
