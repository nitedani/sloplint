//! Code kept for an old form: named or commented `legacy`/`compat`/`shim`, an export kept under a
//! second name, `@deprecated` before 0.1.0, or one function accepting two argument orders.

use super::{Cx, words};
use crate::finding::Finding;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{BindingPattern, Declaration, Expression, ModuleExportName, TSType};
use oxc_semantic::SymbolId;
use oxc_span::GetSpan;
use oxc_syntax::operator::UnaryOperator;
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "compat-shim",
    summary: "Compatibility code for an old form: a `legacy`/`compat`/`shim` name or comment, an export alias, `@deprecated` before 0.1.0, or two argument orders",
    help: "remove the old form and document the migration; unreleased code carries no shims",
    profile: None,
    priority: Priority::P2,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let stem = cx.path().file_name().split('.').next().unwrap_or("");
    if let Some(word) = compat_word(&identifier_words(stem)) {
        out.push(Finding::at_file(&RULE, cx.path(), format!("this file is named for compatibility (`{word}`)")));
    }
    for node in cx.nodes() {
        let name = match node.kind() {
            AstKind::Function(f) => f.id.as_ref().map(|id| id.name.as_str()),
            AstKind::Class(c) => c.id.as_ref().map(|id| id.name.as_str()),
            AstKind::VariableDeclarator(d) => d.id.get_binding_identifier().map(|id| id.name.as_str()),
            AstKind::MethodDefinition(m) => super::key_name(&m.key),
            AstKind::TSInterfaceDeclaration(d) => Some(d.id.name.as_str()),
            AstKind::TSTypeAliasDeclaration(d) => Some(d.id.name.as_str()),
            _ => None,
        };
        if let Some(word) = name.and_then(|n| compat_word(&identifier_words(n))) {
            out.push(cx.finding(&RULE, node.id(), format!("`{}` is named for compatibility (`{word}`)", name.unwrap_or_default())));
        }
        if super::is_function(&node.kind()) && accepts_two_orders(cx, node.id()) {
            out.push(cx.finding(&RULE, node.id(), "this function accepts its arguments in two orders".to_string()));
        }
    }
    for (comment, body) in cx.prose() {
        let lower: Vec<String> = body.split(|c: char| !c.is_alphanumeric() && c != '_').map(str::to_lowercase).collect();
        let message = if !negated_or_past_compat(&lower)
            && let Some(word) = compat_word(&lower)
        {
            format!("this comment keeps code for compatibility (`{word}`)")
        } else if comment.is_jsdoc() && body.contains("@deprecated") && !cx.released() {
            "`@deprecated` in a package that has not reached 0.1.0: remove the old form instead".to_string()
        } else {
            continue;
        };
        out.push(cx.comment_finding(&RULE, comment, message));
    }
    aliases(cx, out);
}

fn negated_or_past_compat(words: &[String]) -> bool {
    let clean: Vec<&str> = words.iter().map(String::as_str).filter(|w| !w.is_empty()).collect();
    clean.windows(2).any(|w| {
        matches!(
            w,
            ["used", "to"] | ["no", "longer"] | ["not", "a"] | ["not", "for"] | ["without", "a"] | ["without", "any"] | ["instead", "of"]
        )
    }) || clean.iter().any(|w| matches!(*w, "replaced" | "replaces" | "removed"))
}

fn identifier_words(name: &str) -> Vec<String> {
    name.split(|c: char| !c.is_alphanumeric() && c != '_')
        .flat_map(|part| if part.contains('_') { vec![part.to_lowercase()] } else { words(part) })
        .collect()
}

/// `legacy`, `compat`, `shim`, or `backward(s)` followed by `compat…`.
fn compat_word(words: &[String]) -> Option<String> {
    words.iter().enumerate().find_map(|(i, w)| match w.as_str() {
        "legacy" | "compat" | "shim" | "shims" => Some(w.clone()),
        "backward" | "backwards" => words.get(i + 1).filter(|n| n.starts_with("compat")).map(|n| format!("{w} {n}")),
        _ => None,
    })
}

/// `export const old = current` and `export { current as old }` beside `current`'s own export; one
/// constant defined as another aside.
fn aliases(cx: &Cx, out: &mut Vec<Finding>) {
    let scoping = cx.semantic.scoping();
    let mut exported: BTreeMap<SymbolId, usize> = BTreeMap::new();
    let mut aliased = Vec::new();
    for statement in &cx.semantic.nodes().program().body {
        match statement {
            oxc_ast::ast::Statement::ExportDeclaration(d) => match &d.declaration {
                Declaration::VariableDeclaration(v) => {
                    for declarator in &v.declarations {
                        let BindingPattern::BindingIdentifier(id) = &declarator.id else { continue };
                        exported.extend(id.symbol_id.get().map(|s| (s, 1)));
                        if let Some(Expression::Identifier(target)) = declarator.init.as_ref().map(|e| e.get_inner_expression())
                            && !constant_alias(&id.name, &target.name)
                            && let Some(symbol) = target.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id())
                        {
                            aliased.push((symbol, declarator.node_id.get()));
                        }
                    }
                }
                declaration => {
                    let ids = match declaration {
                        Declaration::FunctionDeclaration(f) => f.id.as_ref(),
                        Declaration::ClassDeclaration(c) => c.id.as_ref(),
                        _ => None,
                    };
                    exported.extend(ids.and_then(|id| id.symbol_id.get()).map(|s| (s, 1)));
                }
            },
            oxc_ast::ast::Statement::ExportNamedDeclaration(d) => {
                for specifier in &d.specifiers {
                    let ModuleExportName::IdentifierReference(local) = &specifier.local else { continue };
                    let Some(symbol) = local.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { continue };
                    let count = exported.entry(symbol).or_default();
                    *count += 1;
                    if *count > 1 {
                        aliased.push((symbol, specifier.node_id.get()));
                    }
                }
            }
            _ => {}
        }
    }
    for (symbol, node) in aliased {
        if exported.contains_key(&symbol) {
            let name = scoping.symbol_name(symbol);
            out.push(cx.finding(&RULE, node, format!("this exports `{name}` a second time under another name")));
        }
    }
}

/// `export const WINDOW = MAX_FRAMES`: one constant defined as another, not an old name kept.
fn constant_alias(alias: &str, target: &str) -> bool {
    let constant = |name: &str| {
        let words = words(name);
        name.bytes().all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
            && name.bytes().any(|b| b.is_ascii_uppercase())
            && !words.iter().any(|w| matches!(w.as_str(), "legacy" | "compat" | "shim" | "deprecated" | "old"))
    };
    constant(alias) && constant(target)
}

/// Two parameters typed as unions, one of them tested with `typeof … === 'function'`.
fn accepts_two_orders(cx: &Cx, function: oxc_semantic::NodeId) -> bool {
    let params = match cx.semantic.nodes().kind(function) {
        AstKind::Function(f) if f.body.is_some() => &f.params,
        AstKind::ArrowFunctionExpression(f) => &f.params,
        _ => return false,
    };
    let unions: Vec<SymbolId> = params
        .items
        .iter()
        .filter(|p| p.type_annotation.as_ref().is_some_and(|t| matches!(t.type_annotation, TSType::TSUnionType(_))))
        .filter_map(|p| p.pattern.get_binding_identifier()?.symbol_id.get())
        .collect();
    if unions.len() < 2 {
        return false;
    }
    let span = cx.semantic.nodes().kind(function).span();
    cx.nodes().any(|n| {
        let AstKind::BinaryExpression(e) = n.kind() else { return false };
        if !e.operator.is_equality() || !span.contains_inclusive(e.span) {
            return false;
        }
        let tested =
            [(&e.left, &e.right), (&e.right, &e.left)].into_iter().find_map(|(t, other)| match (t.get_inner_expression(), other) {
                (Expression::UnaryExpression(u), Expression::StringLiteral(s))
                    if u.operator == UnaryOperator::Typeof && s.value == "function" =>
                {
                    match u.argument.get_inner_expression() {
                        Expression::Identifier(id) => {
                            id.reference_id.get().and_then(|r| cx.semantic.scoping().get_reference(r).symbol_id())
                        }
                        _ => None,
                    }
                }
                _ => None,
            });
        tested.is_some_and(|s| unions.contains(&s))
    })
}
