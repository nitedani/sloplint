use super::Cx;
use super::mixed_positional_options::own_params;
use crate::finding::{Finding, Witness};
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Argument, Expression, Statement, UnaryOperator, VariableDeclarationKind};
use oxc_semantic::SymbolId;
use oxc_span::{GetSpan, Span};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "zombie-branch",
    summary: "A branch that can never run: its condition is a private `const` set to `true` or `false`, or a parameter every caller passes the same literal",
    help: "delete the dead branch and the flag that keeps it",
    profile: None,
    priority: Priority::P2,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &["unnecessary-condition"],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

/// Calls that must all pass the same literal before a parameter counts as constant.
const CALLS: usize = 3;

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    // Each flag with its fixed value and where that is set.
    let mut flags: BTreeMap<SymbolId, (bool, Span, &str)> = BTreeMap::new();
    for node in cx.nodes() {
        match node.kind() {
            AstKind::VariableDeclarator(d) if matches!(cx.parent(node.id()).1, AstKind::VariableDeclaration(v) if v.kind == VariableDeclarationKind::Const) =>
            {
                let (Some(Expression::BooleanLiteral(value)), Some(id)) = (&d.init, d.id.get_binding_identifier()) else { continue };
                let top_level = matches!(cx.ancestors(node.id()).nth(1), Some((_, AstKind::Program(_))));
                if let Some(symbol) = id.symbol_id.get().filter(|s| top_level && !cx.is_exported(*s)) {
                    flags.insert(symbol, (value.value, d.span, "it is a constant"));
                }
            }
            _ => {
                let Some(params) = own_params(&node.kind()) else { continue };
                let Some(calls) = cx.function_symbol(node.id()).and_then(|s| cx.only_calls(s)) else { continue };
                for (index, param) in params.items.iter().enumerate() {
                    let values: Vec<Option<bool>> = calls
                        .iter()
                        .map(|call| match call.arguments.get(index) {
                            Some(Argument::BooleanLiteral(b)) => Some(b.value),
                            _ => None,
                        })
                        .collect();
                    let Some(symbol) = param.pattern.get_binding_identifier().and_then(|id| id.symbol_id.get()) else { continue };
                    if values.len() >= CALLS && values.iter().all(|v| v.is_some() && *v == values[0]) {
                        flags.insert(symbol, (values[0].unwrap_or_default(), param.span, "every call passes this literal"));
                    }
                }
            }
        }
    }
    let scoping = cx.semantic.scoping();
    let nodes = cx.semantic.nodes();
    for (symbol, (value, set, why)) in flags {
        for reference in scoping.get_resolved_references(symbol).filter(|r| r.is_read()) {
            let mut id = reference.node_id();
            let mut taken = value;
            if let (parent, AstKind::UnaryExpression(u)) = cx.parent(id)
                && u.operator == UnaryOperator::LogicalNot
            {
                id = parent;
                taken = !taken;
            }
            let span = nodes.kind(id).span();
            let (branch, AstKind::IfStatement(s)) = cx.parent(id) else { continue };
            if s.test.without_parentheses().span() != span {
                continue;
            }
            let dead = if taken { s.alternate.as_ref() } else { Some(&s.consequent) };
            if !dead.is_some_and(has_work) {
                continue;
            }
            let name = scoping.symbol_name(symbol);
            let arm = if taken { "`else`" } else { "`if`" };
            let mut finding = cx.finding(&RULE, branch, format!("the {arm} branch never runs: `{name}` is always {value}"));
            finding.witness.push(Witness { path: cx.path().clone(), span: cx.span(set.start, set.end), note: why.to_string() });
            out.push(finding);
        }
    }
}

fn has_work(statement: &Statement) -> bool {
    match statement {
        Statement::BlockStatement(b) => !b.body.is_empty(),
        Statement::EmptyStatement(_) => false,
        _ => true,
    }
}
