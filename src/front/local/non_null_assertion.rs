use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{ComputedMemberExpression, Expression, IdentifierReference, Statement, TSType, TSTypeName};
use oxc_ast::{AstKind, AstType};
use oxc_semantic::{NodeId, SymbolId};
use oxc_span::{ContentEq, GetSpan};
use oxc_syntax::operator::{BinaryOperator, LogicalOperator, UnaryOperator};

pub static RULE: Rule = Rule {
    id: "non-null-assertion",
    summary: "A non-null assertion `x!`: the compiler takes the author's word that it is present",
    help: "assert it with a message, or type it as present at its source",
    profile: None,
    priority: Priority::P4,
    category: Category::Types,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    for node in cx.of_kind(AstType::TSNonNullExpression) {
        let AstKind::TSNonNullExpression(assertion) = node.kind() else { continue };
        if let Expression::ComputedMemberExpression(index) = assertion.expression.get_inner_expression()
            && (regex_match(cx, &index.object) || split_first(index) || checked_index(cx, node.id(), index))
        {
            continue;
        }
        let message = match absent_when(&assertion.expression) {
            Some(when) => format!("`!` asserts this is present without checking, and it is absent {when}"),
            None => "`!` asserts this is present without checking".to_string(),
        };
        out.push(cx.finding(&RULE, node.id(), message));
    }
}

/// When the platform gives `null` or `undefined` for the asserted expression: the source the
/// assertion overrides.
fn absent_when(expression: &Expression) -> Option<&'static str> {
    match expression.get_inner_expression() {
        Expression::ComputedMemberExpression(index) => match index.object.get_inner_expression() {
            Expression::StaticMemberExpression(m)
                if m.property.name == "argv"
                    && matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name == "process") =>
            {
                Some("when the command line does not pass that argument")
            }
            _ => None,
        },
        Expression::CallExpression(call) => match call.callee.get_inner_expression() {
            Expression::StaticMemberExpression(m) => match m.property.name.as_str() {
                "find" | "findLast" => Some("when no element matches"),
                "pop" | "shift" | "at" => Some("when the array is empty"),
                "exec" | "match" | "querySelector" | "getElementById" | "closest" => Some("when nothing matches"),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

fn regex_match(cx: &Cx, object: &Expression) -> bool {
    let Expression::Identifier(id) = object.get_inner_expression() else { return false };
    let Some(symbol) = symbol(cx, id) else { return false };
    let scoping = cx.semantic.scoping();
    match cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)) {
        AstKind::FormalParameter(p) => p.type_annotation.as_ref().is_some_and(|a| match_array(&a.type_annotation)),
        AstKind::VariableDeclarator(d) => {
            d.type_annotation.as_ref().is_some_and(|a| match_array(&a.type_annotation))
                || (!scoping.get_resolved_references(symbol).any(|r| r.is_write())
                    && matches!(d.init.as_ref().map(Expression::get_inner_expression), Some(Expression::CallExpression(c))
                    if matches!(c.callee.get_inner_expression(), Expression::StaticMemberExpression(m) if match m.property.name.as_str() {
                        "exec" => is_regex(cx, &m.object),
                        "match" => c.arguments.first().and_then(|a| a.as_expression()).is_some_and(|e| is_regex(cx, e)),
                        _ => false,
                    })))
        }
        _ => false,
    }
}

fn is_regex(cx: &Cx, expression: &Expression) -> bool {
    let is_constructor = |e: &Expression| matches!(e.get_inner_expression(), Expression::Identifier(id) if id.name == "RegExp");
    match expression.get_inner_expression() {
        Expression::RegExpLiteral(_) => true,
        Expression::NewExpression(n) => is_constructor(&n.callee),
        Expression::Identifier(id) => {
            let scoping = cx.semantic.scoping();
            let Some(symbol) = symbol(cx, id) else { return false };
            let annotated = |ty: &TSType| matches!(ty, TSType::TSTypeReference(r) if matches!(&r.type_name, TSTypeName::IdentifierReference(id) if id.name == "RegExp"));
            match cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)) {
                AstKind::FormalParameter(p) => p.type_annotation.as_ref().is_some_and(|a| annotated(&a.type_annotation)),
                AstKind::VariableDeclarator(d) => {
                    d.type_annotation.as_ref().is_some_and(|a| annotated(&a.type_annotation))
                        || d.init.as_ref().is_some_and(|e| match e.get_inner_expression() {
                            Expression::RegExpLiteral(_) => true,
                            Expression::NewExpression(n) => is_constructor(&n.callee),
                            _ => false,
                        })
                }
                _ => false,
            }
        }
        _ => false,
    }
}

fn match_array(ty: &TSType) -> bool {
    match ty {
        TSType::TSTypeReference(r) => matches!(&r.type_name, TSTypeName::IdentifierReference(id)
            if matches!(id.name.as_str(), "RegExpExecArray" | "RegExpMatchArray")),
        TSType::TSUnionType(t) => t.types.iter().any(match_array),
        _ => false,
    }
}

fn symbol(cx: &Cx, id: &IdentifierReference) -> Option<SymbolId> {
    cx.semantic.scoping().get_reference(id.reference_id.get()?).symbol_id()
}

fn split_first(index: &ComputedMemberExpression) -> bool {
    matches!(index.expression.get_inner_expression(), Expression::NumericLiteral(n) if n.value == 0.0)
        && matches!(index.object.get_inner_expression(), Expression::CallExpression(c)
            if matches!(c.callee.get_inner_expression(), Expression::StaticMemberExpression(m) if m.property.name == "split"))
}

fn checked_index(cx: &Cx, assertion: NodeId, index: &ComputedMemberExpression) -> bool {
    let span = cx.semantic.nodes().kind(assertion).span();
    cx.ancestors(assertion).take_while(|(_, kind)| !super::is_function(kind)).any(|(_, kind)| match kind {
        AstKind::IfStatement(s) => {
            if s.consequent.span().contains_inclusive(span) {
                checks_index(cx, &s.test, index, true)
            } else {
                s.alternate.as_ref().is_some_and(|a| a.span().contains_inclusive(span) && checks_index(cx, &s.test, index, false))
            }
        }
        AstKind::ForStatement(f) => {
            f.body.span().contains_inclusive(span) && f.test.as_ref().is_some_and(|t| checks_index(cx, t, index, true))
        }
        AstKind::WhileStatement(w) => w.body.span().contains_inclusive(span) && checks_index(cx, &w.test, index, true),
        AstKind::ConditionalExpression(c) => {
            (c.consequent.span().contains_inclusive(span) && checks_index(cx, &c.test, index, true))
                || (c.alternate.span().contains_inclusive(span) && checks_index(cx, &c.test, index, false))
        }
        AstKind::BlockStatement(b) => checked_before(cx, &b.body, span, index),
        AstKind::FunctionBody(b) => checked_before(cx, &b.statements, span, index),
        _ => false,
    })
}

/// An earlier statement that leaves when the index is missing, or asserts it is present.
fn checked_before(cx: &Cx, statements: &[Statement], span: oxc_span::Span, index: &ComputedMemberExpression) -> bool {
    statements.iter().take_while(|s| s.span().end <= span.start).any(|s| match s {
        Statement::IfStatement(s) if exits(&s.consequent) => checks_index(cx, &s.test, index, false),
        Statement::ExpressionStatement(s) => matches!(s.expression.get_inner_expression(), Expression::CallExpression(c)
            if matches!(super::root_name(&c.callee), Some("assert" | "assertUsage" | "invariant"))
                && matches!(super::callee_name(&c.callee), Some("assert" | "ok" | "assertUsage" | "invariant"))
                && c.arguments.first().and_then(|a| a.as_expression()).is_some_and(|e| checks_index(cx, e, index, true))),
        _ => false,
    })
}

fn exits(statement: &Statement) -> bool {
    match statement {
        Statement::ReturnStatement(_) | Statement::ThrowStatement(_) | Statement::ContinueStatement(_) | Statement::BreakStatement(_) => {
            true
        }
        Statement::BlockStatement(b) => b.body.last().is_some_and(exits),
        _ => false,
    }
}

fn checks_index(cx: &Cx, test: &Expression, index: &ComputedMemberExpression, yes: bool) -> bool {
    let test = test.get_inner_expression();
    match test {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => return checks_index(cx, &u.argument, index, !yes),
        Expression::LogicalExpression(e) if e.operator == if yes { LogicalOperator::And } else { LogicalOperator::Or } => {
            return checks_index(cx, &e.left, index, yes) || checks_index(cx, &e.right, index, yes);
        }
        Expression::ComputedMemberExpression(at) => return yes && index.content_eq(at),
        _ => {}
    }
    let Expression::BinaryExpression(e) = test else { return false };
    let object = index.object.get_inner_expression();
    let property = index.expression.get_inner_expression();
    let length = |e: &Expression| {
        matches!(e, Expression::StaticMemberExpression(m)
        if m.property.name == "length" && m.object.get_inner_expression().content_eq(object))
    };
    [(&e.left, &e.right, e.operator), (&e.right, &e.left, e.operator.compare_inverse_operator().unwrap_or(e.operator))].into_iter().any(
        |(left, right, op)| {
            let (left, right) = (left.get_inner_expression(), right.get_inner_expression());
            if left.content_eq(property) && length(right) {
                return matches!((op, yes), (BinaryOperator::LessThan, true) | (BinaryOperator::GreaterEqualThan, false));
            }
            if let Expression::ComputedMemberExpression(at) = left
                && index.content_eq(at)
                && right.is_null_or_undefined()
            {
                return matches!(
                    (op, yes),
                    (BinaryOperator::Inequality | BinaryOperator::StrictInequality, true)
                        | (BinaryOperator::Equality | BinaryOperator::StrictEquality, false)
                );
            }
            if length(left)
                && let (Expression::NumericLiteral(bound), Expression::NumericLiteral(at)) = (right, property)
            {
                return match (op, yes) {
                    (BinaryOperator::GreaterThan, true) | (BinaryOperator::LessEqualThan, false) => at.value <= bound.value,
                    (BinaryOperator::GreaterEqualThan, true) | (BinaryOperator::LessThan, false) => at.value < bound.value,
                    (BinaryOperator::Equality | BinaryOperator::StrictEquality, true)
                    | (BinaryOperator::Inequality | BinaryOperator::StrictInequality, false) => at.value < bound.value,
                    _ => false,
                };
            }
            if left.content_eq(property) && matches!(right, Expression::NumericLiteral(n) if n.value == 0.0) {
                return matches!((op, yes), (BinaryOperator::GreaterEqualThan, true) | (BinaryOperator::LessThan, false))
                    && is_find_index(cx, property, object);
            }
            if left.content_eq(property)
                && matches!(right, Expression::UnaryExpression(u)
                    if u.operator == UnaryOperator::UnaryNegation && matches!(u.argument.get_inner_expression(), Expression::NumericLiteral(n) if n.value == 1.0))
            {
                return matches!(
                    (op, yes),
                    (BinaryOperator::Inequality | BinaryOperator::StrictInequality, true)
                        | (BinaryOperator::Equality | BinaryOperator::StrictEquality, false)
                ) && is_find_index(cx, property, object);
            }
            false
        },
    )
}

fn is_find_index(cx: &Cx, index: &Expression, array: &Expression) -> bool {
    let Expression::Identifier(id) = index else { return false };
    let Some(symbol) = symbol(cx, id) else { return false };
    let scoping = cx.semantic.scoping();
    if scoping.get_resolved_references(symbol).any(|r| r.is_write()) {
        return false;
    }
    matches!(cx.semantic.nodes().kind(scoping.symbol_declaration(symbol)), AstKind::VariableDeclarator(d)
        if matches!(d.init.as_ref().map(Expression::get_inner_expression), Some(Expression::CallExpression(c))
            if matches!(c.callee.get_inner_expression(), Expression::StaticMemberExpression(m)
                if matches!(m.property.name.as_str(), "findIndex" | "indexOf" | "findLastIndex" | "lastIndexOf")
                    && m.object.get_inner_expression().content_eq(array))))
}
