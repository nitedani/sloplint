use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Expression, TSType};

pub static RULE: Rule = Rule {
    id: "double-cast",
    summary: "`as any`, `<any>x` or `as unknown as T`: a cast the compiler cannot check at all",
    help: "fix the type at its source, or narrow the value with a check",
    profile: None,
    priority: Priority::P2,
    category: Category::Types,
    lane: Lane::Local,
    shadows: &["any-type", "type-assertion", "unsafe-type-assertion"],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.nodes() {
        let Some((expression, ty)) = cast(&node.kind()) else { continue };
        let message = if matches!(ty, TSType::TSAnyKeyword(_)) {
            "this casts to `any`".to_string()
        } else if inner_cast(expression).is_some_and(|t| matches!(t, TSType::TSUnknownKeyword(_))) {
            "this casts through `unknown`".to_string()
        } else {
            continue;
        };
        out.push(cx.finding(&RULE, node.id(), message));
    }
}

/// `x as T` and `<T>x`: the value and the type.
pub fn cast<'a>(kind: &AstKind<'a>) -> Option<(&'a Expression<'a>, &'a TSType<'a>)> {
    match kind {
        AstKind::TSAsExpression(e) => Some((&e.expression, &e.type_annotation)),
        AstKind::TSTypeAssertion(e) => Some((&e.expression, &e.type_annotation)),
        _ => None,
    }
}

/// The type of a cast directly inside `expression`.
pub fn inner_cast<'a>(expression: &'a Expression<'a>) -> Option<&'a TSType<'a>> {
    match expression.without_parentheses() {
        Expression::TSAsExpression(e) => Some(&e.type_annotation),
        Expression::TSTypeAssertion(e) => Some(&e.type_annotation),
        _ => None,
    }
}
