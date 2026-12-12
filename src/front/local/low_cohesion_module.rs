use super::Cx;
use crate::finding::{Finding, Witness};
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{Declaration, ExportDefaultDeclarationKind, Statement};
use oxc_semantic::SymbolId;
use oxc_span::{GetSpan, Span};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "low-cohesion-module",
    summary: "A file of more than 200 lines that holds three or more groups of exported code that never use each other",
    help: "split the file along those groups, one module per responsibility",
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

const FILE_LINES: usize = 200;
const GROUPS: usize = 3;
const GROUP_DECLARATIONS: usize = 2;
const GROUP_LINES: usize = 30;

/// One top-level statement: what it declares, whether it exports a value, and its size.
struct Part {
    span: Span,
    names: Vec<String>,
    declares: bool,
    exported: bool,
    lines: usize,
}

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    if cx.is_test() || cx.semantic.source_type().is_typescript_definition() || code_lines(cx.text()) <= FILE_LINES {
        return;
    }
    let program = cx.semantic.nodes().program();
    let mut parts: Vec<Part> = Vec::new();
    let mut owner: BTreeMap<SymbolId, usize> = BTreeMap::new();
    let mut exported_names: Vec<String> = Vec::new();
    for statement in &program.body {
        let (declaration, exported) = match statement {
            Statement::ExportNamedDeclaration(e) => {
                exported_names.extend(e.specifiers.iter().map(|s| s.local.name().to_string()));
                continue;
            }
            Statement::ExportDeclaration(e) => (Some(&e.declaration), true),
            Statement::ExportDefaultDeclaration(e) => {
                let span = match &e.declaration {
                    ExportDefaultDeclarationKind::FunctionDeclaration(f) => f.span,
                    ExportDefaultDeclarationKind::ClassDeclaration(c) => c.span,
                    _ => e.span,
                };
                parts.push(Part {
                    span,
                    names: Vec::new(),
                    declares: true,
                    exported: true,
                    lines: code_lines(span.source_text(cx.text())),
                });
                continue;
            }
            other => (other.as_declaration(), false),
        };
        let symbols: Vec<(SymbolId, String)> = match declaration {
            Some(Declaration::VariableDeclaration(v)) if !v.declare => v
                .declarations
                .iter()
                .flat_map(|d| d.id.get_binding_identifiers())
                .filter_map(|id| Some((id.symbol_id.get()?, id.name.to_string())))
                .collect(),
            Some(Declaration::FunctionDeclaration(f)) if !f.declare => {
                f.id.iter().filter_map(|id| Some((id.symbol_id.get()?, id.name.to_string()))).collect()
            }
            Some(Declaration::ClassDeclaration(c)) if !c.declare => {
                c.id.iter().filter_map(|id| Some((id.symbol_id.get()?, id.name.to_string()))).collect()
            }
            Some(_) => continue,
            None if matches!(statement, Statement::ImportDeclaration(_) | Statement::ExportAllDeclaration(_)) => continue,
            None => Vec::new(),
        };
        let index = parts.len();
        owner.extend(symbols.iter().map(|(s, _)| (*s, index)));
        let span = statement.span();
        let declares = !symbols.is_empty();
        let names = symbols.into_iter().map(|(_, name)| name).collect();
        parts.push(Part { span, names, declares, exported, lines: code_lines(span.source_text(cx.text())) });
    }
    for part in &mut parts {
        part.exported |= part.names.iter().any(|n| exported_names.contains(n));
    }
    // Union the statements that reference each other's declarations.
    let mut group: Vec<usize> = (0..parts.len()).collect();
    fn root(group: &mut [usize], i: usize) -> usize {
        let mut i = i;
        while group[i] != i {
            group[i] = group[group[i]];
            i = group[i];
        }
        i
    }
    let scoping = cx.semantic.scoping();
    for node in cx.nodes() {
        let AstKind::IdentifierReference(reference) = node.kind() else { continue };
        let Some(symbol) = reference.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) else { continue };
        let (Some(target), Some(from)) = (owner.get(&symbol), parts.iter().position(|p| p.span.contains_inclusive(reference.span))) else {
            continue;
        };
        let (a, b) = (root(&mut group, *target), root(&mut group, from));
        group[a] = b;
    }
    let mut groups: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for i in 0..parts.len() {
        let r = root(&mut group, i);
        groups.entry(r).or_default().push(i);
    }
    let separate: Vec<&Vec<usize>> = groups
        .values()
        .filter(|members| {
            members.iter().filter(|i| parts[**i].declares).count() >= GROUP_DECLARATIONS
                && members.iter().map(|i| parts[*i].lines).sum::<usize>() >= GROUP_LINES
                && members.iter().any(|i| parts[*i].exported)
        })
        .collect();
    if separate.len() < GROUPS {
        return;
    }
    let message = format!("this file holds {} groups of exported code that never use each other", separate.len());
    let mut finding = cx.text_finding(&RULE, 0, 0, cx.path().as_str(), message);
    for members in separate {
        let names: Vec<&str> = members.iter().flat_map(|i| &parts[*i].names).map(String::as_str).take(4).collect();
        let lines: usize = members.iter().map(|i| parts[*i].lines).sum();
        let first = parts[members[0]].span;
        let note = format!("a group of {lines} lines: `{}`", names.join("`, `"));
        finding.witness.push(Witness { path: cx.path().clone(), span: cx.span(first.start, first.end), note });
    }
    out.push(finding);
}

/// Lines with code on them, blank and comment-only lines aside.
fn code_lines(text: &str) -> usize {
    text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with("//") && !l.starts_with("/*") && !l.starts_with('*')).count()
}
