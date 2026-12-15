use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::ast::{Declaration, Statement};
use oxc_ast::{AstKind, AstType};
use oxc_semantic::NodeId;
use oxc_span::{GetSpan, Span};

pub static RULE: Rule = Rule {
    id: "else-after-exit",
    summary: "An `else` after an `if` branch that always returns, throws, breaks or continues",
    help: "drop the `else` and write its statements after the `if`",
    profile: None,
    priority: Priority::P4,
    category: Category::Readability,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.of_kind(AstType::IfStatement) {
        let AstKind::IfStatement(s) = node.kind() else { continue };
        let Some(Statement::BlockStatement(otherwise)) = &s.alternate else { continue };
        if otherwise.body.len() < 2 || !exits(&s.consequent) || otherwise.body.last().is_some_and(exits) {
            continue;
        }
        if !earlier_branches_exit(cx, node.id(), s.span) {
            continue;
        }
        let in_finally = cx.ancestors(node.id()).any(
            |(_, kind)| matches!(kind, AstKind::TryStatement(t) if t.finalizer.as_ref().is_some_and(|f| f.span.contains_inclusive(s.span))),
        );
        // Lifting the `else` body would put its declarations next to the `if`'s siblings.
        let siblings = cx.sibling_statements(node.id()).unwrap_or_default();
        let collides = declared(&otherwise.body).any(|name| declared(siblings).any(|n| n == name));
        if !in_finally && !collides {
            out.push(cx.finding(&RULE, node.id(), "the `if` branch always leaves, so the `else` only adds a level".to_string()));
        }
    }
}

/// In an `else if` chain, whether every branch before this `if` leaves too; otherwise the `else` can't be lifted out.
fn earlier_branches_exit(cx: &Cx, node: NodeId, mut span: Span) -> bool {
    for (_, kind) in cx.ancestors(node).filter(|(id, _)| *id != node) {
        let AstKind::IfStatement(parent) = kind else { break };
        if parent.alternate.as_ref().is_none_or(|a| a.span() != span) {
            break;
        }
        if !exits(&parent.consequent) {
            return false;
        }
        span = parent.span;
    }
    true
}

/// Whether every path through `statement` leaves the enclosing block; a labeled jump aside.
fn exits(statement: &Statement) -> bool {
    match statement {
        Statement::ReturnStatement(_) | Statement::ThrowStatement(_) => true,
        Statement::BreakStatement(b) => b.label.is_none(),
        Statement::ContinueStatement(c) => c.label.is_none(),
        Statement::BlockStatement(b) => b.body.last().is_some_and(exits),
        Statement::IfStatement(i) => i.alternate.as_ref().is_some_and(|a| exits(&i.consequent) && exits(a)),
        _ => false,
    }
}

fn declared<'b>(statements: &'b [Statement<'_>]) -> impl Iterator<Item = &'b str> {
    statements.iter().flat_map(|s| -> Vec<&'b str> {
        match s.as_declaration() {
            Some(Declaration::VariableDeclaration(v)) => {
                v.declarations.iter().flat_map(|d| d.id.get_binding_identifiers()).map(|id| id.name.as_str()).collect()
            }
            Some(Declaration::FunctionDeclaration(f)) => f.id.iter().map(|id| id.name.as_str()).collect(),
            Some(Declaration::ClassDeclaration(c)) => c.id.iter().map(|id| id.name.as_str()).collect(),
            _ => Vec::new(),
        }
    })
}
