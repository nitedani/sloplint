//! What each call passes at each position, whether its caller uses what it returns, and the
//! members a parameter destructures.

use super::local::{self, Cx};
use crate::model::{ArgShape, PatternMember};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, BindingPattern, BindingProperty, CallExpression, Expression, ObjectPattern, ObjectPropertyKind};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;
use oxc_syntax::operator::UnaryOperator;

/// What `call` passes at each position, in order.
pub fn shapes(cx: &Cx, call: &CallExpression) -> Vec<ArgShape> {
    call.arguments.iter().map(|argument| argument.as_expression().map_or(ArgShape::Other, |e| shape(cx, e))).collect()
}

fn shape(cx: &Cx, expression: &Expression) -> ArgShape {
    let expression = expression.get_inner_expression();
    let literal = || ArgShape::Literal(expression.span().source_text(cx.text()).to_string());
    match expression {
        Expression::Identifier(id) if id.name == "undefined" => ArgShape::Undefined,
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Void => ArgShape::Undefined,
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation && u.argument.is_literal() => literal(),
        Expression::TemplateLiteral(t) if t.expressions.is_empty() => literal(),
        Expression::ObjectExpression(object) => {
            let keys: Vec<Option<&str>> = object
                .properties
                .iter()
                .map(|property| match property {
                    ObjectPropertyKind::ObjectProperty(p) => local::key_name(&p.key),
                    ObjectPropertyKind::MethodProperty(m) => local::key_name(&m.key),
                    ObjectPropertyKind::SpreadProperty(_) => None,
                })
                .collect();
            ArgShape::Object { open: keys.contains(&None), keys: keys.into_iter().flatten().map(String::from).collect() }
        }
        e if e.is_literal() => literal(),
        _ => ArgShape::Other,
    }
}

/// `call` spreads an argument, so what it passes at each position is not known.
pub fn spreads(call: &CallExpression) -> bool {
    call.arguments.iter().any(|a| matches!(a, Argument::SpreadElement(_)))
}

/// The call at `node` throws away what it returns: `f()`, `await f()` or `void f()` as a statement.
pub fn discarded(cx: &Cx, node: NodeId) -> bool {
    let mut current = node;
    loop {
        let (parent, kind) = cx.parent(current);
        match kind {
            AstKind::AwaitExpression(_) | AstKind::ChainExpression(_) | AstKind::TSAsExpression(_) | AstKind::TSNonNullExpression(_) => {
                current = parent;
            }
            AstKind::UnaryExpression(u) => return u.operator == UnaryOperator::Void,
            AstKind::ExpressionStatement(_) => return true,
            _ => return false,
        }
    }
}

/// The members an object pattern destructures; empty for any other pattern.
pub fn members(cx: &Cx, pattern: &BindingPattern) -> Vec<PatternMember> {
    let Some(object) = object_pattern(pattern) else { return Vec::new() };
    let member = |property: &BindingProperty| {
        let name = local::key_name(&property.key)?.to_string();
        let defaulted = matches!(property.value, BindingPattern::AssignmentPattern(_));
        Some(PatternMember { name, defaulted, span: cx.span(property.span.start, property.span.end) })
    };
    object.properties.iter().filter_map(member).collect()
}

/// An object pattern with a rest member.
pub fn open(pattern: &BindingPattern) -> bool {
    object_pattern(pattern).is_some_and(|object| object.rest.is_some())
}

fn object_pattern<'p, 'a>(pattern: &'p BindingPattern<'a>) -> Option<&'p ObjectPattern<'a>> {
    match pattern {
        BindingPattern::ObjectPattern(object) => Some(object),
        BindingPattern::AssignmentPattern(assignment) => object_pattern(&assignment.left),
        _ => None,
    }
}
