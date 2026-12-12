//! A shell command built from values, run through `child_process`: a value holding `;`, `$(…)` or
//! a quote runs commands of its own.

use super::Cx;
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, BinaryOperator, BindingPattern, Expression, ImportDeclarationSpecifier, ObjectPropertyKind, VariableDeclarator,
};
use oxc_semantic::SymbolId;
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "command-injection",
    summary: "`exec(`git log ${ref}`)`, `execSync('rm ' + path)`, or `spawn(cmd, { shell: true })` with a built command: a value in it can run commands of its own",
    help: "run the program with an argument array: `execFile('git', ['log', ref])` or `spawn('rm', [path])`",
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

/// `child_process` functions that run a command line through a shell.
const SHELL: &[&str] = &["exec", "execSync"];
/// `child_process` functions that do so only with `shell: true`.
const SHELL_OPTION: &[&str] = &["spawn", "spawnSync", "execFile", "execFileSync"];

/// What a local name holds: the `child_process` module, or one of its functions by name.
#[derive(Clone, Copy)]
enum Binding<'a> {
    Module,
    Function(&'a str),
}

fn check<'a>(cx: &Cx<'_, 'a>, out: &mut Vec<Finding>) {
    if cx.is_test() {
        return;
    }
    let bindings = child_process_bindings(cx);
    if bindings.is_empty() {
        return;
    }
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Some(function) = resolve(cx, &bindings, &call.callee) else { continue };
        let Some(command) = call.arguments.first().and_then(Argument::as_expression) else { continue };
        if !is_built(command) {
            continue;
        }
        let shell = SHELL.contains(&function) || (SHELL_OPTION.contains(&function) && call.arguments.iter().any(shell_true));
        if shell {
            let message =
                format!("`{function}` runs this built command line through a shell; pass the values as an argument array instead");
            out.push(cx.finding(&RULE, node.id(), message));
        }
    }
}

/// Local names bound to `child_process` or its functions: imports, `require`, and `promisify(exec)`.
fn child_process_bindings<'a>(cx: &Cx<'_, 'a>) -> BTreeMap<SymbolId, Binding<'a>> {
    let mut bindings = BTreeMap::new();
    for node in cx.nodes() {
        match node.kind() {
            AstKind::ImportDeclaration(d) if d.source.value.as_str().is_some_and(is_module) => {
                for specifier in d.specifiers.iter().flatten() {
                    let (local, binding) = match specifier {
                        ImportDeclarationSpecifier::ImportSpecifier(s) => (&s.local, Binding::Function(s.imported.name().as_str())),
                        ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => (&s.local, Binding::Module),
                        ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => (&s.local, Binding::Module),
                    };
                    bindings.extend(local.symbol_id.get().map(|id| (id, binding)));
                }
            }
            AstKind::VariableDeclarator(d) => declare(cx, d, &mut bindings),
            _ => {}
        }
    }
    bindings
}

fn declare<'a>(cx: &Cx<'_, 'a>, d: &VariableDeclarator<'a>, bindings: &mut BTreeMap<SymbolId, Binding<'a>>) {
    let Some(Expression::CallExpression(init)) = d.init.as_ref().map(Expression::get_inner_expression) else { return };
    let first = init.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression);
    let required = super::callee_name(&init.callee) == Some("require")
        && matches!(first, Some(Expression::StringLiteral(s)) if s.value.as_str().is_some_and(is_module));
    if required {
        match &d.id {
            BindingPattern::BindingIdentifier(id) => bindings.extend(id.symbol_id.get().map(|s| (s, Binding::Module))),
            BindingPattern::ObjectPattern(p) => {
                for property in &p.properties {
                    let (Some(name), Some(local)) = (super::key_name(&property.key), property.value.get_binding_identifier()) else {
                        continue;
                    };
                    bindings.extend(local.symbol_id.get().map(|s| (s, Binding::Function(name))));
                }
            }
            _ => {}
        }
    } else if super::callee_name(&init.callee) == Some("promisify")
        && let Some(wrapped) = first.and_then(|f| resolve(cx, bindings, f))
        && let Some(local) = d.id.get_binding_identifier().and_then(|id| id.symbol_id.get())
    {
        bindings.insert(local, Binding::Function(wrapped));
    }
}

fn is_module(source: &str) -> bool {
    matches!(source, "child_process" | "node:child_process")
}

/// The `child_process` function `e` names: `exec`, `cp.exec`, or a local bound to one.
fn resolve<'a>(cx: &Cx<'_, 'a>, bindings: &BTreeMap<SymbolId, Binding<'a>>, e: &Expression<'a>) -> Option<&'a str> {
    let symbol = |name: &Expression| match name.get_inner_expression() {
        Expression::Identifier(id) => {
            id.reference_id.get().and_then(|r| cx.semantic.scoping().get_reference(r).symbol_id()).and_then(|s| bindings.get(&s).copied())
        }
        _ => None,
    };
    match e.get_inner_expression() {
        Expression::StaticMemberExpression(m) if matches!(symbol(&m.object), Some(Binding::Module)) => Some(m.property.name.as_str()),
        e => match symbol(e) {
            Some(Binding::Function(name)) => Some(name),
            _ => None,
        },
    }
}

/// A template with substitutions, or a `+` concatenation with a part that is not a literal.
fn is_built(e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::TemplateLiteral(t) => !t.expressions.is_empty(),
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => !is_literal(&b.left) || !is_literal(&b.right),
        _ => false,
    }
}

fn is_literal(e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::StringLiteral(_) | Expression::NumericLiteral(_) => true,
        Expression::TemplateLiteral(t) => t.expressions.is_empty(),
        Expression::BinaryExpression(b) => b.operator == BinaryOperator::Addition && is_literal(&b.left) && is_literal(&b.right),
        _ => false,
    }
}

/// An options object `{ shell: true }` or `{ shell: '/bin/sh' }`.
fn shell_true(argument: &Argument) -> bool {
    let Some(Expression::ObjectExpression(o)) = argument.as_expression().map(Expression::get_inner_expression) else { return false };
    o.properties.iter().any(|p| match p {
        ObjectPropertyKind::ObjectProperty(p) => {
            super::key_name(&p.key) == Some("shell") && !matches!(p.value.get_inner_expression(), Expression::BooleanLiteral(b) if !b.value)
        }
        _ => false,
    })
}
