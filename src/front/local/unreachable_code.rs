use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Declaration, Statement, VariableDeclarationKind};
use oxc_span::GetSpan;

pub static RULE: Rule = Rule {
    id: "unreachable-code",
    summary: "Statements after a `return`, `throw`, `break` or `continue` that always leaves the block: they never run",
    help: "delete them, or move them before the exit they are meant to precede",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    for node in cx.nodes() {
        let statements: &[Statement] = match node.kind() {
            AstKind::BlockStatement(b) => &b.body,
            AstKind::FunctionBody(b) => &b.statements,
            AstKind::SwitchCase(c) => &c.consequent,
            _ => continue,
        };
        let Some(exit) = statements.iter().position(always_exits) else { continue };
        let Some(dead) = statements[exit + 1..].iter().find(|s| runs(s)) else { continue };
        let span = dead.span();
        let message = "this never runs: the statement before it always leaves".to_string();
        out.push(cx.text_finding(&RULE, span.start, span.end, span.source_text(cx.text()), message));
    }
}

/// Every path through `statement` leaves the enclosing block.
fn always_exits(statement: &Statement) -> bool {
    match statement {
        Statement::ReturnStatement(_) | Statement::ThrowStatement(_) => true,
        Statement::BreakStatement(b) => b.label.is_none(),
        Statement::ContinueStatement(c) => c.label.is_none(),
        Statement::BlockStatement(b) => b.body.iter().any(always_exits),
        Statement::IfStatement(i) => i.alternate.as_ref().is_some_and(|a| always_exits(&i.consequent) && always_exits(a)),
        _ => false,
    }
}

/// A statement that would execute: hoisted functions, types, `var` names and a `break` closing a
/// `case` after its `return` do not.
fn runs(statement: &Statement) -> bool {
    match statement {
        Statement::EmptyStatement(_) | Statement::FunctionDeclaration(_) | Statement::BreakStatement(_) => false,
        Statement::VariableDeclaration(v) => v.kind != VariableDeclarationKind::Var || v.declarations.iter().any(|d| d.init.is_some()),
        s => !matches!(
            s.as_declaration(),
            Some(
                Declaration::TSTypeAliasDeclaration(_)
                    | Declaration::TSInterfaceDeclaration(_)
                    | Declaration::TSNamespaceDeclaration(_)
                    | Declaration::TSExternalModuleDeclaration(_)
                    | Declaration::TSGlobalDeclaration(_)
            )
        ),
    }
}
