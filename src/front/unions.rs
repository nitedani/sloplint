//! String-literal union types, and the tests of a value against one string literal.

use super::fingerprint;
use super::local::Cx;
use crate::model::{Function, LiteralTest, UnionDecl};
use oxc_ast::AstKind;
use oxc_ast::ast::{Expression, TSLiteral, TSType};
use oxc_span::{GetSpan, Span};
use oxc_syntax::operator::UnaryOperator;
use std::collections::BTreeMap;

/// A union of two literals is a flag with names; three or more is a set of states.
const MIN_MEMBERS: usize = 3;

/// Type aliases of three or more members that are all string literals.
pub fn unions(cx: &Cx) -> Vec<UnionDecl> {
    let mut out = Vec::new();
    for node in cx.nodes() {
        let AstKind::TSTypeAliasDeclaration(alias) = node.kind() else { continue };
        let TSType::TSUnionType(union) = &alias.type_annotation else { continue };
        let members: Option<Vec<String>> = union.types.iter().map(literal_type).collect();
        let Some(members) = members.filter(|m| m.len() >= MIN_MEMBERS) else { continue };
        out.push(UnionDecl {
            name: alias.id.name.to_string(),
            members,
            span: cx.span(alias.span.start, alias.span.end),
            anchor: fingerprint::anchor(cx.semantic, node.id()),
        });
    }
    out
}

/// `x.status === 'done'`, `x != 'done'`, `case 'done'` and `['done', 'failed'].includes(x)`, in source order.
pub fn literal_tests(cx: &Cx, functions: &[Function]) -> Vec<LiteralTest> {
    let by_start: BTreeMap<u32, usize> = functions.iter().enumerate().map(|(i, f)| (f.span.start, i)).collect();
    let mut out = Vec::new();
    for node in cx.nodes() {
        let mut push = |tested: &Expression, literal: &str, span: Span| {
            if is_typeof(tested) {
                return;
            }
            let function = cx.enclosing_function(node.id()).map(|f| cx.semantic.nodes().kind(f).span().start);
            out.push(LiteralTest {
                function: function.and_then(|start| by_start.get(&start).copied()),
                tested: tested_text(cx, tested),
                literal: literal.to_string(),
                span: cx.span(span.start, span.end),
            });
        };
        match node.kind() {
            AstKind::BinaryExpression(e) if e.operator.is_equality() => match (string_value(&e.left), string_value(&e.right)) {
                (None, Some(literal)) => push(&e.left, literal, e.span),
                (Some(literal), None) => push(&e.right, literal, e.span),
                _ => {}
            },
            AstKind::SwitchCase(case) => {
                if let (Some(literal), AstKind::SwitchStatement(switch)) =
                    (case.test.as_ref().and_then(string_value), cx.parent(node.id()).1)
                {
                    push(&switch.discriminant, literal, case.span);
                }
            }
            AstKind::CallExpression(call) => {
                let Some(member) =
                    call.callee.get_member_expr().filter(|m| m.static_property_name().is_some_and(|name| name == "includes"))
                else {
                    continue;
                };
                let (Expression::ArrayExpression(array), Some(tested)) =
                    (member.object().get_inner_expression(), call.arguments.first().and_then(|a| a.as_expression()))
                else {
                    continue;
                };
                for literal in array.elements.iter().filter_map(|e| e.as_expression().and_then(string_value)) {
                    push(tested, literal, call.span);
                }
            }
            _ => {}
        }
    }
    out
}

fn literal_type(t: &TSType) -> Option<String> {
    let TSType::TSLiteralType(literal) = t else { return None };
    let TSLiteral::StringLiteral(s) = &literal.literal else { return None };
    s.value.as_str().map(String::from)
}

/// The text of a string literal, or of a template without substitutions.
fn string_value<'a>(e: &Expression<'a>) -> Option<&'a str> {
    match e.get_inner_expression() {
        Expression::StringLiteral(s) => s.value.as_str(),
        Expression::TemplateLiteral(t) if t.expressions.is_empty() => t.quasis.first()?.value.cooked.as_ref()?.as_str(),
        _ => None,
    }
}

fn is_typeof(e: &Expression) -> bool {
    matches!(e.get_inner_expression(), Expression::UnaryExpression(u) if u.operator == UnaryOperator::Typeof)
}

/// The tested expression as written, whitespace and optional chaining removed: `run?.status` is `run.status`.
fn tested_text(cx: &Cx, e: &Expression) -> String {
    let span = e.get_inner_expression().span();
    let text: String = cx.text()[span.start as usize..span.end as usize].chars().filter(|c| !c.is_whitespace()).collect();
    text.replace("?.", ".")
}
