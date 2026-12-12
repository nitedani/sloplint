use super::Cx;
use crate::finding::{Finding, Witness};
use crate::model::FileFacts;
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{Declaration, ExportDefaultDeclarationKind, Expression, Statement, VariableDeclarationKind};
use oxc_semantic::{SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, Span};
use std::collections::{BTreeMap, BTreeSet};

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
    callable: bool,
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
                    names: vec!["default".to_string()],
                    declares: true,
                    exported: true,
                    callable: matches!(&e.declaration, ExportDefaultDeclarationKind::FunctionDeclaration(_)),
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
        let callable = matches!(declaration, Some(Declaration::FunctionDeclaration(_)))
            || matches!(declaration, Some(Declaration::VariableDeclaration(v)) if v.declarations.iter().any(|d|
                matches!(d.init.as_ref().map(Expression::get_inner_expression), Some(Expression::FunctionExpression(_) | Expression::ArrowFunctionExpression(_)))));
        parts.push(Part { span, names, declares, exported, callable, lines: code_lines(span.source_text(cx.text())) });
    }
    for part in &mut parts {
        part.exported |= part.declares && part.names.iter().any(|n| exported_names.contains(n));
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
        let names: Vec<_> = members
            .iter()
            .map(|&i| &parts[i])
            .filter(|p| p.exported || p.callable)
            .flat_map(|p| &p.names)
            .map(String::as_str)
            .take(5)
            .collect();
        let size = members.iter().filter(|&&i| parts[i].declares).count();
        let lines: usize = members.iter().map(|i| parts[*i].lines).sum();
        let first = parts[members[0]].span;
        let note = format!("{size} declarations, {lines} lines: `{}`", names.join("`, `"));
        finding.witness.push(Witness { path: cx.path().clone(), span: cx.span(first.start, first.end), note });
    }
    out.push(finding);
}

/// Lines with code on them, blank and comment-only lines aside.
fn code_lines(text: &str) -> usize {
    text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with("//") && !l.starts_with("/*") && !l.starts_with('*')).count()
}

pub struct ModuleReferences {
    pub state_users: Vec<Vec<usize>>,
    pub module_calls: Vec<usize>,
}

/// Recover symbol references that FileFacts doesn't retain.
pub fn module_references(file: &FileFacts, text: &str) -> ModuleReferences {
    let allocator = Allocator::default();
    let parsed = super::super::parse(&allocator, &file.path, text);
    let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
    let scoping = semantic.scoping();
    let nodes = semantic.nodes();
    let by_span: BTreeMap<_, _> = file.functions.iter().enumerate().map(|(i, f)| ((f.span.start, f.span.end), i)).collect();
    let index = |span: Span| by_span.get(&(span.start, span.end)).copied();
    let mut references = ModuleReferences { state_users: Vec::new(), module_calls: vec![0; file.functions.len()] };
    for symbol in scoping.symbol_ids().filter(|&s| scoping.symbol_scope_id(s) == scoping.root_scope_id()) {
        let declaration = nodes.kind(scoping.symbol_declaration(symbol));
        let callable = match declaration {
            AstKind::Function(f) => index(f.span),
            AstKind::VariableDeclarator(d) => d.init.as_ref().and_then(|e| index(e.get_inner_expression().span())),
            _ => None,
        };
        let refs = scoping.get_resolved_references(symbol);
        if let Some(i) = callable {
            references.module_calls[i] = refs.filter(|r| {
                let id = r.node_id();
                matches!(nodes.parent_kind(id), AstKind::CallExpression(c) if c.callee.get_inner_expression().span() == nodes.kind(id).span())
                    && !nodes.ancestor_ids(id).any(|a| super::is_function(&nodes.kind(a)))
            }).count();
        } else if let AstKind::VariableDeclarator(d) = declaration {
            let state = matches!(nodes.parent_kind(scoping.symbol_declaration(symbol)), AstKind::VariableDeclaration(v) if v.kind != VariableDeclarationKind::Const)
                || d.init.as_ref().is_some_and(|e| {
                    matches!(
                        e.get_inner_expression(),
                        Expression::ArrayExpression(_) | Expression::ObjectExpression(_) | Expression::NewExpression(_)
                    )
                });
            if state {
                let users: BTreeSet<_> = refs
                    .filter(|r| r.is_value())
                    .filter_map(|r| {
                        nodes
                            .ancestor_ids(r.node_id())
                            .filter_map(|a| index(nodes.kind(a).span()))
                            .find(|&i| file.functions[i].top_level || !file.functions[i].exported_as.is_empty())
                    })
                    .collect();
                references.state_users.push(users.into_iter().collect());
            }
        }
    }
    references
}

/// Code lines and the subset occupied by literal data.
pub fn module_lines(file: &FileFacts, text: &str) -> (usize, usize) {
    let allocator = Allocator::default();
    let parsed = super::super::parse(&allocator, &file.path, text);
    let code = parsed.program.comments.iter().fold((0, String::with_capacity(text.len())), |(start, mut code), c| {
        code.push_str(&text[start..c.span.start as usize]);
        code.extend(c.span.source_text(text).bytes().map(|b| if b == b'\n' { '\n' } else { ' ' }));
        (c.span.end as usize, code)
    });
    let (end, mut code) = code;
    code.push_str(&text[end..]);
    let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
    let mut literal_ranges = Vec::new();
    for node in semantic.nodes().iter() {
        let span = match node.kind() {
            AstKind::ArrayExpression(a) if a.elements.iter().all(|e| e.as_expression().is_some_and(literal)) => a.span,
            AstKind::ObjectExpression(o) if o.properties.iter().all(literal_property) => o.span,
            _ => continue,
        };
        if literal_ranges.last().is_none_or(|outer: &Span| !outer.contains_inclusive(span)) {
            literal_ranges.push(span);
        }
    }
    let mut offset = 0;
    let mut lines = 0;
    let mut literals = 0;
    for line in code.split_inclusive('\n') {
        let start = offset + line.len() - line.trim_start().len();
        let end = offset + line.trim_end().len();
        offset += line.len();
        if start >= end {
            continue;
        }
        lines += 1;
        let index = literal_ranges.partition_point(|range| range.end as usize <= start);
        if literal_ranges.get(index).is_some_and(|range| range.start as usize <= start && end <= range.end as usize) {
            literals += 1;
        }
    }
    (lines, literals)
}

fn literal_property(property: &oxc_ast::ast::ObjectPropertyKind) -> bool {
    matches!(property, oxc_ast::ast::ObjectPropertyKind::ObjectProperty(p) if p.key.static_name().is_some() && literal(&p.value))
}

fn literal(expression: &Expression) -> bool {
    match expression.get_inner_expression() {
        Expression::ArrayExpression(a) => a.elements.iter().all(|e| e.as_expression().is_some_and(literal)),
        Expression::ObjectExpression(o) => o.properties.iter().all(literal_property),
        Expression::TemplateLiteral(t) => t.expressions.is_empty(),
        Expression::UnaryExpression(u) => u.operator.is_arithmetic() && literal(&u.argument),
        e => e.is_literal(),
    }
}
