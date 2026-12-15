//! A guard that quietly leaves when a value is missing: `if (!x) return`. Either the case is
//! reachable and deserves a comment, or it is an invariant and deserves an assertion.

use super::Cx;
use crate::finding::Finding;
use crate::rules::lexicon;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Expression, IfStatement, Statement, TSSignature, TSType, TSTypeName};
use oxc_ast::{AstKind, AstType};
use oxc_semantic::NodeId;
use oxc_syntax::operator::{LogicalOperator, UnaryOperator};

pub static RULE: Rule = Rule {
    id: "silent-guard",
    summary: "An unexplained return when an explicitly nullable value is missing",
    help: "assert the invariant, or say in a comment which caller reaches this case",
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

const BOUNDARY_PREFIXES: &[&str] = &["parse", "validate", "is"];

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.of_kind(AstType::IfStatement) {
        let AstKind::IfStatement(statement) = node.kind() else { continue };
        if statement.alternate.is_some() || !is_silent_exit(&statement.consequent) || !tests_presence(cx, &statement.test) {
            continue;
        }
        if commented(cx, statement) || in_boundary(cx, node.id()) || in_event_handler(cx, node.id()) {
            continue;
        }
        let message = "this guard leaves silently when the value is missing".to_string();
        out.push(cx.finding(&RULE, node.id(), message));
    }
}

fn is_silent_exit(statement: &Statement) -> bool {
    match statement {
        Statement::BlockStatement(block) => matches!(block.body.as_slice(), [only] if is_silent_exit(only)),
        Statement::ReturnStatement(r) => r.argument.as_ref().is_none_or(|a| a.get_inner_expression().is_null_or_undefined()),
        _ => false,
    }
}

/// `!x`, `x == null`, `x === undefined`, `typeof x !== 'string'`, or an `||` of them, on a value
/// annotated as nullable or optional.
fn tests_presence(cx: &Cx, test: &Expression) -> bool {
    match test.get_inner_expression() {
        Expression::LogicalExpression(e) if e.operator == LogicalOperator::Or => {
            tests_presence(cx, &e.left) && tests_presence(cx, &e.right)
        }
        Expression::UnaryExpression(e) if e.operator == UnaryOperator::LogicalNot => is_nullable(cx, &e.argument),
        Expression::BinaryExpression(e) if e.operator.is_equality() => {
            let subject = if e.right.get_inner_expression().is_null_or_undefined() {
                &e.left
            } else if e.left.get_inner_expression().is_null_or_undefined() {
                &e.right
            } else if let Some(operand) = typeof_operand(&e.left, &e.right).or_else(|| typeof_operand(&e.right, &e.left)) {
                operand
            } else {
                return false;
            };
            is_nullable(cx, subject)
        }
        _ => false,
    }
}

/// `x` in `typeof x === 'string'`.
fn typeof_operand<'b, 'a>(test: &'b Expression<'a>, other: &Expression) -> Option<&'b Expression<'a>> {
    match (test.get_inner_expression(), other.get_inner_expression()) {
        (Expression::UnaryExpression(t), Expression::StringLiteral(_)) if t.operator == UnaryOperator::Typeof => Some(&t.argument),
        _ => None,
    }
}

fn is_nullable(cx: &Cx, subject: &Expression) -> bool {
    match subject.get_inner_expression() {
        Expression::Identifier(id) => {
            let (ty, optional) = annotation(cx, id);
            (optional || ty.is_some_and(admits_missing)) && !ty.is_some_and(boolean_type)
        }
        Expression::StaticMemberExpression(m) => {
            let Expression::Identifier(id) = m.object.get_inner_expression() else { return false };
            let (ty, _) = annotation(cx, id);
            members(cx, ty).into_iter().flatten().any(|member| {
                let TSSignature::TSPropertySignature(p) = member else { return false };
                let ty = p.type_annotation.as_ref().map(|a| &a.type_annotation);
                super::key_name(&p.key) == Some(m.property.name.as_str())
                    && (p.optional || ty.is_some_and(admits_missing))
                    && !ty.is_some_and(boolean_type)
            })
        }
        _ => false,
    }
}

fn annotation<'a>(cx: &Cx<'_, 'a>, id: &oxc_ast::ast::IdentifierReference) -> (Option<&'a TSType<'a>>, bool) {
    match declaration(cx, id) {
        Some(AstKind::FormalParameter(p)) => (p.type_annotation.as_ref().map(|a| &a.type_annotation), p.optional),
        Some(AstKind::VariableDeclarator(d)) => (d.type_annotation.as_ref().map(|a| &a.type_annotation), false),
        _ => (None, false),
    }
}

fn declaration<'a>(cx: &Cx<'_, 'a>, id: &oxc_ast::ast::IdentifierReference) -> Option<AstKind<'a>> {
    let scoping = cx.semantic.scoping();
    let symbol = scoping.get_reference(id.reference_id.get()?).symbol_id()?;
    Some(cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)))
}

fn members<'a>(cx: &Cx<'_, 'a>, ty: Option<&'a TSType<'a>>) -> Option<&'a [TSSignature<'a>]> {
    match ty? {
        TSType::TSTypeLiteral(t) => Some(&t.members),
        TSType::TSTypeReference(t) => {
            let TSTypeName::IdentifierReference(id) = &t.type_name else { return None };
            match declaration(cx, id) {
                Some(AstKind::TSInterfaceDeclaration(d)) => Some(&d.body.body),
                Some(AstKind::TSTypeAliasDeclaration(d)) => match &d.type_annotation {
                    TSType::TSTypeLiteral(t) => Some(&t.members),
                    _ => None,
                },
                _ => None,
            }
        }
        _ => None,
    }
}

fn admits_missing(ty: &TSType) -> bool {
    match ty {
        TSType::TSNullKeyword(_) | TSType::TSUndefinedKeyword(_) => true,
        TSType::TSUnionType(t) => t.types.iter().any(admits_missing),
        _ => false,
    }
}

fn boolean_type(ty: &TSType) -> bool {
    match ty {
        TSType::TSBooleanKeyword(_) => true,
        TSType::TSUnionType(t) => t.types.iter().any(boolean_type) && t.types.iter().all(|ty| admits_missing(ty) || boolean_type(ty)),
        _ => false,
    }
}

fn in_event_handler(cx: &Cx, node: NodeId) -> bool {
    let Some(function) = cx.enclosing_function(node).filter(|id| cx.is_callback(*id)) else { return false };
    match cx.parent(function).1 {
        AstKind::CallExpression(call) => super::callee_name(&call.callee).is_some_and(|name| {
            lexicon::LISTENS.contains(&name) || matches!(name, "once" | "addListener" | "prependListener" | "prependOnceListener")
        }),
        AstKind::JSXExpressionContainer(_) => matches!(cx.parent(cx.parent(function).0).1, AstKind::JSXAttribute(attr)
            if matches!(&attr.name, oxc_ast::ast::JSXAttributeName::Identifier(id) if id.name.starts_with("on"))),
        _ => false,
    }
}

/// A comment inside the guard, or ending on the line just above it.
fn commented(cx: &Cx, statement: &IfStatement) -> bool {
    let text = cx.text();
    let line_start = text[..statement.span.start as usize].rfind('\n').map_or(0, |i| i + 1);
    let above = text[..line_start.saturating_sub(1)].rfind('\n').map_or(0, |i| i + 1) as u32;
    cx.semantic.comments().iter().any(|c| {
        let inside = statement.span.start <= c.span.start && c.span.end <= statement.span.end;
        let before = c.span.end <= statement.span.start
            && c.span.end >= above
            && text[c.span.end as usize..statement.span.start as usize].trim().is_empty();
        inside || before
    })
}

/// Inside a parser, a validator or a predicate, rejecting input is the job.
fn in_boundary(cx: &Cx, node: NodeId) -> bool {
    let Some(function) = cx.enclosing_function(node) else { return false };
    let named = std::iter::once(function).chain(cx.ancestors(function).filter(|(_, k)| super::is_function(k)).map(|(id, _)| id));
    named.filter_map(|f| cx.function_name(f)).take(1).any(|name| {
        BOUNDARY_PREFIXES
            .iter()
            .any(|p| name.strip_prefix(p).is_some_and(|rest| rest.chars().next().is_none_or(|c| c.is_uppercase() || c == '_')))
    })
}
