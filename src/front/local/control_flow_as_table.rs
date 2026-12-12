//! An `if`/`else if` chain or `switch` that only maps one value to constants: a table written as
//! control flow.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{AssignmentOperator, BinaryOperator, Expression, IfStatement, Statement, UnaryOperator};
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "control-flow-as-table",
    summary: "An `if`/`else if` chain or `switch` of six or more branches that each compare one value with a literal and return, or assign, a constant: a lookup table written as control flow",
    help: "write the pairs as a `Record` or `Map` and look the value up: `const LABELS: Record<Status, string> = { … }; return LABELS[status]`",
    profile: None,
    priority: Priority::P3,
    category: Category::Readability,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

const MIN_BRANCHES: usize = 6;

/// What every branch of a table does with its constant.
#[derive(PartialEq)]
enum Outcome<'a> {
    Return,
    Assign(&'a str),
    /// A `throw` for the value no row matches; fits either table.
    Throw,
}

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        let rows = match node.kind() {
            AstKind::IfStatement(s) if !is_else_if(cx, node.id(), s.span) => if_rows(cx, s),
            AstKind::SwitchStatement(s) => {
                let mut outcomes = Vec::new();
                let mut rows = 0;
                for case in &s.cases {
                    match &case.test {
                        Some(test) if is_label(test) => rows += 1,
                        Some(_) => {
                            rows = 0;
                            break;
                        }
                        None => {}
                    }
                    let body = match case.consequent.as_slice() {
                        [first, Statement::BreakStatement(b)] if b.label.is_none() => std::slice::from_ref(first),
                        body => body,
                    };
                    match body {
                        [] => {}
                        [only] => outcomes.push(outcome(cx, only)),
                        _ => outcomes.push(None),
                    }
                }
                consistent(&outcomes).then_some(rows)
            }
            _ => continue,
        };
        let Some(rows) = rows.filter(|r| *r >= MIN_BRANCHES) else { continue };
        let message = format!("{rows} branches that only map one value to constants: write them as a lookup table");
        out.push(cx.finding(&RULE, node.id(), message));
    }
}

/// The number of rows of an `else if` chain that compares one subject with literals.
fn if_rows(cx: &Cx, s: &IfStatement) -> Option<usize> {
    let mut subject = None;
    let mut outcomes = Vec::new();
    let mut rows = 0;
    let mut next = Some(s);
    while let Some(branch) = next {
        let compared = compared(cx, &branch.test)?;
        if *subject.get_or_insert(compared) != compared {
            return None;
        }
        rows += 1;
        outcomes.push(only(&branch.consequent).and_then(|s| outcome(cx, s)));
        next = match &branch.alternate {
            Some(Statement::IfStatement(inner)) => Some(inner),
            Some(otherwise) => {
                outcomes.push(only(otherwise).and_then(|s| outcome(cx, s)));
                None
            }
            None => None,
        };
    }
    consistent(&outcomes).then_some(rows)
}

fn is_else_if(cx: &Cx, node: oxc_semantic::NodeId, span: oxc_span::Span) -> bool {
    matches!(cx.parent(node).1, AstKind::IfStatement(p) if p.alternate.as_ref().is_some_and(|a| a.span() == span))
}

/// The text of `x` in `x === 'a'` or `'a' === x`.
fn compared<'a>(cx: &Cx<'_, 'a>, test: &Expression<'a>) -> Option<&'a str> {
    let Expression::BinaryExpression(b) = test.get_inner_expression() else { return None };
    if !matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) {
        return None;
    }
    let subject = if is_constant(&b.right) && !is_constant(&b.left) {
        &b.left
    } else if is_constant(&b.left) && !is_constant(&b.right) {
        &b.right
    } else if is_label(&b.right) && !is_label(&b.left) {
        &b.left
    } else {
        return None;
    };
    Some(subject.span().source_text(cx.text()))
}

/// The one statement of a branch, a block of one statement included.
fn only<'b, 'a>(statement: &'b Statement<'a>) -> Option<&'b Statement<'a>> {
    match statement {
        Statement::BlockStatement(b) => match b.body.as_slice() {
            [only] => Some(only),
            _ => None,
        },
        s => Some(s),
    }
}

fn outcome<'a>(cx: &Cx<'_, 'a>, statement: &Statement<'a>) -> Option<Outcome<'a>> {
    match statement {
        Statement::ReturnStatement(r) if r.argument.as_ref().is_some_and(is_constant) => Some(Outcome::Return),
        Statement::ThrowStatement(_) => Some(Outcome::Throw),
        Statement::ExpressionStatement(e) => match e.expression.get_inner_expression() {
            Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Assign && is_constant(&a.right) => {
                Some(Outcome::Assign(a.left.span().source_text(cx.text())))
            }
            _ => None,
        },
        _ => None,
    }
}

/// Every branch has an outcome, all of one kind, and at least one is not a `throw`.
fn consistent(outcomes: &[Option<Outcome>]) -> bool {
    let mut kind = None;
    for o in outcomes {
        match o {
            None => return false,
            Some(Outcome::Throw) => {}
            Some(o) => match kind {
                None => kind = Some(o),
                Some(k) if k != o => return false,
                Some(_) => {}
            },
        }
    }
    kind.is_some()
}

fn is_constant(e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::StringLiteral(_) | Expression::NumericLiteral(_) | Expression::BooleanLiteral(_) | Expression::NullLiteral(_) => true,
        Expression::TemplateLiteral(t) => t.expressions.is_empty(),
        Expression::UnaryExpression(u) => u.operator == UnaryOperator::UnaryNegation && matches!(u.argument, Expression::NumericLiteral(_)),
        Expression::Identifier(id) => id.name == "undefined",
        _ => false,
    }
}

/// A literal, or an enum member such as `Status.Done`.
fn is_label(e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::StaticMemberExpression(m) => matches!(m.object, Expression::Identifier(_)),
        e => is_constant(e),
    }
}
