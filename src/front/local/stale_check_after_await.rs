use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{BinaryOperator, Expression, UnaryOperator, VariableDeclarationKind};
use oxc_ast::{AstKind, AstType};
use oxc_span::{GetSpan, Span};

pub static RULE: Rule = Rule {
    id: "stale-check-after-await",
    summary: "Shared state (`this.x`, `ref.current`, a module `let`) checked before an `await` and changed or used after it without a second check",
    help: "set the state before the `await` so other calls see it, or check it again after the `await`",
    profile: None,
    priority: Priority::P1,
    category: Category::Async,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    // A test runs its steps one after another, so no other call interleaves at its `await`s.
    if cx.is_test() {
        return;
    }
    'checks: for node in cx.of_kind(AstType::IfStatement) {
        let AstKind::IfStatement(s) = node.kind() else { continue };
        let Some(subject) = checked(&s.test).filter(|e| shared(cx, e)) else { continue };
        let text = subject.span().source_text(cx.text());
        let function = cx.enclosing_function(node.id());
        let body = s.consequent.span();
        let inside = || cx.in_span(body).filter(|n| cx.enclosing_function(n.id()) == function);
        let Some(suspension) = inside().find(|n| matches!(n.kind(), AstKind::AwaitExpression(_))).map(|n| n.span()) else {
            continue;
        };
        let mut recheck = None;
        let mut used: Option<Span> = None;
        for n in inside() {
            let span = n.span();
            if span.end <= suspension.start && assigns(cx, n.kind(), text) {
                continue 'checks;
            }
            if span.start < suspension.end {
                continue;
            }
            if rechecks(cx, n.kind(), text) && recheck.is_none_or(|start| span.start < start) {
                recheck = Some(span.start);
            }
            if uses(cx, n.kind(), text) && used.is_none_or(|first| span.start < first.start) {
                used = Some(span);
            }
        }
        if let Some(used) = used.filter(|u| recheck.is_none_or(|r| u.start < r)) {
            let line = cx.span(used.start, used.end).line;
            let message =
                format!("`{text}` is checked before an `await` and relied on again on line {line}; another call may change it meanwhile");
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}

/// What a condition tests the presence of: `x` in `if (x)`, `if (!x)`, `if (x == null)`.
fn checked<'b, 'a>(test: &'b Expression<'a>) -> Option<&'b Expression<'a>> {
    match test.get_inner_expression() {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => checked(&u.argument),
        Expression::BinaryExpression(b)
            if matches!(
                b.operator,
                BinaryOperator::Equality | BinaryOperator::Inequality | BinaryOperator::StrictEquality | BinaryOperator::StrictInequality
            ) =>
        {
            if is_nothing(&b.right) {
                checked(&b.left)
            } else if is_nothing(&b.left) {
                checked(&b.right)
            } else {
                None
            }
        }
        e @ (Expression::StaticMemberExpression(_) | Expression::Identifier(_)) => Some(e),
        _ => None,
    }
}

fn is_nothing(e: &Expression) -> bool {
    matches!(e.get_inner_expression(), Expression::NullLiteral(_))
        || matches!(e.get_inner_expression(), Expression::Identifier(id) if id.name == "undefined")
}

/// State another call can change while this one waits: `this.x`, `ref.current`, a module `let`
/// or a member of a module-level object.
fn shared(cx: &Cx, e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::StaticMemberExpression(m) => {
            m.property.name == "current"
                || matches!(m.object.get_inner_expression(), Expression::ThisExpression(_))
                || module_level(cx, &m.object, false)
        }
        e => module_level(cx, e, true),
    }
}

fn module_level(cx: &Cx, e: &Expression, reassignable: bool) -> bool {
    let Expression::Identifier(id) = e.get_inner_expression() else { return false };
    let scoping = cx.semantic.scoping();
    let Some(symbol) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { return false };
    if scoping.symbol_scope_id(symbol) != scoping.root_scope_id() {
        return false;
    }
    let declaration = cx.semantic.nodes().parent_kind(scoping.symbol_declaration(symbol));
    match declaration {
        AstKind::VariableDeclaration(d) => !reassignable || d.kind != VariableDeclarationKind::Const,
        _ => false,
    }
}

/// `text = v`, unless `v` clears it: resetting to `null` after use is cleanup.
fn assigns(cx: &Cx, kind: AstKind, text: &str) -> bool {
    match kind {
        AstKind::AssignmentExpression(e) => e.left.span().source_text(cx.text()) == text && !is_nothing(&e.right),
        _ => false,
    }
}

fn uses(cx: &Cx, kind: AstKind, text: &str) -> bool {
    match kind {
        AstKind::StaticMemberExpression(m) => !m.optional && m.object.span().source_text(cx.text()) == text,
        AstKind::CallExpression(c) => !c.optional && c.callee.span().source_text(cx.text()) == text,
        kind => assigns(cx, kind, text),
    }
}

fn rechecks(cx: &Cx, kind: AstKind, text: &str) -> bool {
    let test: Span = match kind {
        AstKind::IfStatement(s) => s.test.span(),
        AstKind::ConditionalExpression(e) => e.test.span(),
        AstKind::LogicalExpression(e) => e.left.span(),
        _ => return false,
    };
    test.source_text(cx.text()).contains(text)
}
