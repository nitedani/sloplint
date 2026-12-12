use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, CallExpression, Expression, Statement, VariableDeclarator};
use oxc_semantic::SymbolId;
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "sequential-await",
    summary: "Two consecutive `await`s in one block where the second needs nothing from the first",
    help: "start both and `await Promise.all([..])`",
    profile: None,
    priority: Priority::P3,
    category: Category::Async,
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
    for node in cx.nodes() {
        let statements = match node.kind() {
            AstKind::BlockStatement(b) => &b.body,
            AstKind::FunctionBody(b) => &b.statements,
            _ => continue,
        };
        for pair in statements.windows(2) {
            let (Some((first, first_call)), Some((second, second_call))) = (awaited(&pair[0]), awaited(&pair[1])) else { continue };
            let written: BTreeSet<SymbolId> = first.id.get_binding_identifiers().iter().filter_map(|b| b.symbol_id.get()).collect();
            let reads_first =
                written.iter().any(|s| cx.semantic.scoping().get_resolved_references(*s).any(|r| cx.within(r.node_id(), second.span)));
            let shared = arguments(first_call).intersection(&arguments(second_call)).next().is_some();
            let same_receiver = receiver(first_call).is_some() && receiver(first_call) == receiver(second_call);
            if !reads_first && !shared && !same_receiver {
                let message = "this `await` waits for the one above although it needs nothing from it".to_string();
                out.push(cx.finding(&RULE, second.node_id.get(), message));
            }
        }
    }
}

/// `const x = await f(..)`: the declarator and the awaited call.
fn awaited<'b, 'a>(statement: &'b Statement<'a>) -> Option<(&'b VariableDeclarator<'a>, &'b CallExpression<'a>)> {
    let Statement::VariableDeclaration(v) = statement else { return None };
    let [declarator] = v.declarations.as_slice() else { return None };
    let Expression::AwaitExpression(a) = declarator.init.as_ref()?.get_inner_expression() else { return None };
    let Expression::CallExpression(call) = a.argument.get_inner_expression() else { return None };
    Some((declarator, call))
}

fn arguments<'a>(call: &CallExpression<'a>) -> BTreeSet<&'a str> {
    call.arguments.iter().filter_map(Argument::as_expression).filter_map(|e| super::root_name(e)).collect()
}

/// The object a method is called on: `db` in `db.users.find()`.
fn receiver<'a>(call: &CallExpression<'a>) -> Option<&'a str> {
    match &call.callee {
        Expression::Identifier(_) => None,
        callee => super::root_name(callee),
    }
}
