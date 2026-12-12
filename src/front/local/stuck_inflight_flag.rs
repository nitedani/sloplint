use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;

pub static RULE: Rule = Rule {
    id: "stuck-inflight-flag",
    summary: "An in-flight guard (`if (busy) return; busy = true; await …; busy = false`) whose reset is not in `finally`: one rejection locks it for good",
    help: "reset the flag in a `finally` block",
    profile: None,
    priority: Priority::P2,
    category: Category::Async,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};
use super::function_statements;
use oxc_ast::ast::{Expression, Statement};
use oxc_span::GetSpan;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        let kind = node.kind();
        let Some(statements) = function_statements(&kind) else { continue };
        let function = Some(node.id());
        for (i, statement) in statements.iter().enumerate() {
            let Statement::IfStatement(guard) = statement else { continue };
            let Some(flag) = flag_of(&guard.test).map(|e| e.span().source_text(cx.text())) else { continue };
            if !matches!(&guard.consequent, Statement::ReturnStatement(_))
                && !matches!(&guard.consequent, Statement::BlockStatement(b) if matches!(b.body.last(), Some(Statement::ReturnStatement(_))))
            {
                continue;
            }
            let Some(set) = statements[i + 1..].iter().find(|s| sets(cx, s, flag, true)) else { continue };
            let in_function =
                |n: &oxc_semantic::AstNode| cx.enclosing_function(n.id()) == function && n.kind().span().start > set.span().end;
            let waits = cx.nodes().any(|n| in_function(n) && matches!(n.kind(), AstKind::AwaitExpression(_)));
            let resets: Vec<oxc_semantic::NodeId> = cx
                .nodes()
                .filter(|n| {
                    in_function(n) && matches!(n.kind(), AstKind::ExpressionStatement(s) if is_assignment(cx, &s.expression, flag, false))
                })
                .map(|n| n.id())
                .collect();
            let protected = resets.iter().any(|r| {
                cx.ancestors(*r).any(|(_, k)| matches!(k, AstKind::CatchClause(_)) || matches!(k, AstKind::TryStatement(t) if t.finalizer.as_ref().is_some_and(|f| f.span.contains_inclusive(cx.semantic.nodes().kind(*r).span()))))
            });
            if waits && !resets.is_empty() && !protected {
                let span = set.span();
                let message = format!("`{flag}` stays `true` if anything after this throws: it is reset outside `finally`");
                out.push(cx.text_finding(&RULE, span.start, span.end, flag, message));
            }
        }
    }
}

/// `busy` in `if (busy)`, `this.loading` in `if (this.loading)`.
fn flag_of<'b, 'a>(test: &'b Expression<'a>) -> Option<&'b Expression<'a>> {
    match test.get_inner_expression() {
        e @ (Expression::Identifier(_) | Expression::StaticMemberExpression(_)) => Some(e),
        _ => None,
    }
}

fn sets(cx: &Cx, statement: &Statement, flag: &str, value: bool) -> bool {
    matches!(statement, Statement::ExpressionStatement(s) if is_assignment(cx, &s.expression, flag, value))
}

fn is_assignment(cx: &Cx, e: &Expression, flag: &str, value: bool) -> bool {
    matches!(e.get_inner_expression(), Expression::AssignmentExpression(a)
        if a.left.span().source_text(cx.text()) == flag && matches!(a.right.get_inner_expression(), Expression::BooleanLiteral(b) if b.value == value))
}
