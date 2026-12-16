//! Rule-agnostic facts read from one file's syntax: what it imports and uses, and what it exports.

use super::fingerprint;
use super::local::Cx;
use crate::model::{Export, ExportSource, FileFacts, FileId, Glob, Import, ImportKind, Mention, NameUse, Program, RepoPath, Uses};
use crate::workspace;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, BindingIdentifier, BindingPattern, CallExpression, Class, Declaration, ExportDefaultDeclarationKind, Expression,
    ImportDeclarationSpecifier, ImportOrExportKind, ModuleDeclaration, ModuleExportName, Statement, StringLiteral, TSModuleReference,
};
use oxc_semantic::{NodeId, Semantic, SymbolId};
use oxc_span::GetSpan;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub struct ModuleFacts {
    pub bindings: ImportBindings,
    pub imports: Vec<Import>,
    pub exports: Vec<Export>,
    pub stars: Vec<usize>,
    pub globs: Vec<Glob>,
    pub open_imports: Vec<Option<String>>,
}

/// Vike's pointer imports: `'import:./Layout.tsx:default'` names an export the framework loads.
const POINTER_PREFIX: &str = "import:";

/// An import binding: which import it came from and the name it takes there (`*` for a namespace).
pub type ImportBindings = BTreeMap<SymbolId, (usize, String)>;

pub fn module(cx: &Cx) -> ModuleFacts {
    let mut facts = ModuleFacts::default();
    let mut bindings = ImportBindings::new();
    for node in cx.nodes() {
        match node.kind() {
            AstKind::ImportDeclaration(d) => {
                let type_only = d.import_kind == ImportOrExportKind::Type;
                let index = facts.imports.len();
                let uses = match &d.specifiers {
                    None => Uses::Nothing,
                    Some(specifiers) if specifiers.is_empty() => Uses::Nothing,
                    Some(specifiers) => declaration_uses(cx, specifiers, type_only, index, &mut bindings),
                };
                facts.imports.push(import(cx, node.id(), &d.source, ImportKind::Static, type_only, uses));
            }
            AstKind::ExportFromDeclaration(d) => {
                let type_only = d.export_kind == ImportOrExportKind::Type;
                let index = facts.imports.len();
                facts.imports.push(import(cx, node.id(), &d.source, ImportKind::ReExport, type_only, Uses::Nothing));
                for s in &d.specifiers {
                    let source = ExportSource::Reexport { import: index, name: s.local.name().to_string() };
                    let type_only = type_only || s.export_kind == ImportOrExportKind::Type;
                    facts.exports.push(export(cx, node.id(), s.exported.name().as_str(), type_only, s.exported.span(), source));
                }
            }
            AstKind::ExportAllDeclaration(d) => {
                let type_only = d.export_kind == ImportOrExportKind::Type;
                let index = facts.imports.len();
                facts.imports.push(import(cx, node.id(), &d.source, ImportKind::ReExport, type_only, Uses::Nothing));
                match &d.exported {
                    Some(name) => {
                        let source = ExportSource::Namespace { import: index };
                        facts.exports.push(export(cx, node.id(), name.name().as_str(), type_only, name.span(), source));
                    }
                    None => facts.stars.push(index),
                }
            }
            AstKind::ImportExpression(e) => match string_value(&e.source) {
                Some(source) => {
                    let kind = if is_mock_argument(cx, node.id()) { ImportKind::Mock } else { ImportKind::Dynamic };
                    let uses = if kind == ImportKind::Mock { Uses::Nothing } else { destructured_uses(cx, node.id()) };
                    facts.imports.push(import(cx, node.id(), source, kind, false, uses));
                }
                None => facts.open_imports.push(static_dir(&e.source)),
            },
            AstKind::TSImportEqualsDeclaration(d) => {
                if let TSModuleReference::ExternalModuleReference(r) = &d.module_reference {
                    let type_only = d.import_kind == ImportOrExportKind::Type;
                    let uses = Uses::All { type_only };
                    facts.imports.push(import(cx, node.id(), &r.expression, ImportKind::Require, type_only, uses));
                }
            }
            AstKind::CallExpression(call) => call_facts(cx, node.id(), call, &mut facts),
            AstKind::StringLiteral(literal) => {
                if let Some(pointer) = literal.value.as_str().and_then(|v| v.strip_prefix(POINTER_PREFIX))
                    && let Some((specifier, name)) = pointer.rsplit_once(':')
                {
                    let span = cx.span(literal.span.start, literal.span.end);
                    let uses = Uses::Names(vec![NameUse { name: name.to_string(), value: true, span }]);
                    let anchor = fingerprint::anchor(cx.semantic, node.id());
                    let kind = ImportKind::Dynamic;
                    facts.imports.push(Import { specifier: specifier.to_string(), span, anchor, kind, type_only: false, uses });
                }
            }
            _ => {}
        }
    }
    exports(cx, &bindings, &mut facts.exports);
    facts.bindings = bindings;
    facts
}

fn call_facts(cx: &Cx, id: NodeId, call: &CallExpression, facts: &mut ModuleFacts) {
    let first = call.arguments.first();
    if is_global_call(cx, call, "require") {
        match first.and_then(Argument::as_expression).and_then(string_value) {
            Some(source) => {
                let uses = destructured_uses(cx, id);
                facts.imports.push(import(cx, id, source, ImportKind::Require, false, uses));
            }
            None => facts.open_imports.extend(first.and_then(Argument::as_expression).map(static_dir)),
        }
        return;
    }
    let Expression::StaticMemberExpression(callee) = &call.callee else { return };
    let method = callee.property.name.as_str();
    match &callee.object {
        Expression::Identifier(object) if is_mock(object.name.as_str(), method) => {
            if let Some(source) = first.and_then(Argument::as_expression).and_then(string_value) {
                facts.imports.push(import(cx, id, source, ImportKind::Mock, false, Uses::Nothing));
            }
        }
        Expression::ImportMeta(_) if method == "glob" => {
            if is_raw_glob(call.arguments.get(1).and_then(Argument::as_expression)) {
                return;
            }
            let patterns: Vec<&Expression> = match first.and_then(Argument::as_expression) {
                Some(Expression::ArrayExpression(a)) => a.elements.iter().filter_map(|e| e.as_expression()).collect(),
                Some(e) => vec![e],
                None => Vec::new(),
            };
            for literal in patterns.into_iter().filter_map(string_value) {
                let Some(pattern) = literal.value.as_str().filter(|p| !p.starts_with('!')) else { continue };
                let span = cx.span(literal.span.start, literal.span.end);
                facts.globs.push(Glob { pattern: pattern.to_string(), span });
            }
        }
        _ => {}
    }
}

/// Vite `import.meta.glob(..., { query: '?raw' })` / `{ as: 'raw' }` reads source text as strings,
/// not module imports.
fn is_raw_glob(options: Option<&Expression>) -> bool {
    let Some(Expression::ObjectExpression(o)) = options.map(Expression::get_inner_expression) else {
        return false;
    };
    o.properties.iter().any(|p| {
        let oxc_ast::ast::ObjectPropertyKind::ObjectProperty(prop) = p else { return false };
        let Some(key) = super::local::key_name(&prop.key) else { return false };
        let Some(val) = string_value(&prop.value).and_then(|s| s.value.as_str()) else { return false };
        (key == "query" && val.contains("raw")) || (key == "as" && val == "raw")
    })
}

fn is_mock(object: &str, method: &str) -> bool {
    matches!(object, "vi" | "jest") && matches!(method, "mock" | "doMock" | "unstable_mockModule")
}

fn is_mock_argument(cx: &Cx, import: NodeId) -> bool {
    let AstKind::CallExpression(call) = cx.parent(import).1 else { return false };
    let Expression::StaticMemberExpression(callee) = &call.callee else { return false };
    matches!(&callee.object, Expression::Identifier(o) if is_mock(o.name.as_str(), callee.property.name.as_str()))
}

fn import(cx: &Cx, node: NodeId, source: &StringLiteral, kind: ImportKind, type_only: bool, uses: Uses) -> Import {
    Import {
        specifier: source.value.as_str().unwrap_or_default().to_string(),
        span: cx.span(source.span.start, source.span.end),
        anchor: fingerprint::anchor(cx.semantic, node),
        kind,
        type_only,
        uses,
    }
}

fn export(cx: &Cx, node: NodeId, name: &str, type_only: bool, span: oxc_span::Span, source: ExportSource) -> Export {
    Export {
        name: name.to_string(),
        type_only,
        span: cx.span(span.start, span.end),
        anchor: fingerprint::anchor(cx.semantic, node),
        content: fingerprint::content(cx.semantic, node),
        source,
        decorators: Vec::new(),
    }
}

fn string_value<'a, 'b>(e: &'b Expression<'a>) -> Option<&'b StringLiteral<'a>> {
    match e.get_inner_expression() {
        Expression::StringLiteral(s) => Some(s),
        _ => None,
    }
}

/// String literals that look like a relative path to a module: no spaces, no URL scheme, and a
/// `/` or a module extension.
pub fn path_literals(cx: &Cx) -> Vec<String> {
    let mut out = Vec::new();
    for node in cx.nodes() {
        let AstKind::StringLiteral(literal) = node.kind() else { continue };
        let Some(value) = literal.value.as_str() else { continue };
        let module = workspace::is_source(&RepoPath::new(value));
        if !value.contains(char::is_whitespace) && !value.contains("://") && (value.contains('/') || module) {
            out.push(value.to_string());
        }
    }
    out
}

/// The directory a computed specifier's leading text names: `./plugins/` in `` `./plugins/${x}` ``.
fn static_dir(e: &Expression) -> Option<String> {
    let Expression::TemplateLiteral(t) = e.get_inner_expression() else { return None };
    let head = t.quasis.first()?.value.raw.as_str();
    head.rfind('/').map(|i| head[..=i].to_string())
}

/// The names one `import` declaration reads from its target, and its bindings for later exports.
fn declaration_uses(
    cx: &Cx,
    specifiers: &[ImportDeclarationSpecifier],
    type_only: bool,
    index: usize,
    bindings: &mut ImportBindings,
) -> Uses {
    let mut names = Vec::new();
    let mut escapes: Option<bool> = None;
    for specifier in specifiers {
        let (local, imported, inline_type) = match specifier {
            ImportDeclarationSpecifier::ImportSpecifier(s) => {
                (&s.local, s.imported.name().to_string(), s.import_kind == ImportOrExportKind::Type)
            }
            ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => (&s.local, "default".to_string(), false),
            ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => {
                bindings.extend(s.local.symbol_id.get().map(|sym| (sym, (index, "*".to_string()))));
                match namespace_members(cx, &s.local) {
                    Ok(members) => names.extend(members.into_iter().map(|mut m| {
                        m.value &= !type_only;
                        m
                    })),
                    Err(value) => escapes = Some(escapes.unwrap_or(false) || value),
                }
                continue;
            }
        };
        bindings.extend(local.symbol_id.get().map(|sym| (sym, (index, imported.clone()))));
        let value = !type_only && !inline_type && reads_as_value(cx, local);
        names.push(NameUse { name: imported, value, span: cx.span(specifier.span().start, specifier.span().end) });
    }
    match escapes {
        Some(value) => Uses::All { type_only: type_only || !(value || names.iter().any(|n| n.value)) },
        None => Uses::Names(names),
    }
}

/// References to a binding, apart from `export { binding }`, which only passes it on.
fn uses_of<'c>(cx: &'c Cx, binding: &BindingIdentifier) -> impl Iterator<Item = &'c oxc_semantic::Reference> + 'c {
    let scoping = cx.semantic.scoping();
    let symbol = binding.symbol_id.get();
    symbol
        .into_iter()
        .flat_map(move |s| scoping.get_resolved_references(s))
        .filter(|r| !matches!(cx.parent(r.node_id()).1, AstKind::ExportSpecifier(_)))
}

fn reads_as_value(cx: &Cx, binding: &BindingIdentifier) -> bool {
    uses_of(cx, binding).any(is_value_read)
}

/// A reference that reads or writes the value, not only its type: `typeof x` in a type is a type.
pub fn is_value_read(reference: &oxc_semantic::Reference) -> bool {
    reference.flags().is_value() && !reference.flags().is_value_as_type()
}

/// `ns.a` and `ns.T` name members; any other use of the namespace escapes with every export.
fn namespace_members(cx: &Cx, binding: &BindingIdentifier) -> Result<Vec<NameUse>, bool> {
    let mut members = Vec::new();
    let mut escaped = None;
    for reference in uses_of(cx, binding) {
        let value = is_value_read(reference);
        let span = cx.semantic.nodes().kind(reference.node_id()).span();
        let member = match cx.parent(reference.node_id()).1 {
            AstKind::StaticMemberExpression(m) if m.object.span() == span => Some(m.property.name.to_string()),
            AstKind::TSQualifiedName(q) if q.left.span() == span => Some(q.right.name.to_string()),
            _ => None,
        };
        match member {
            Some(name) => members.push(NameUse { name, value, span: cx.span(span.start, span.end) }),
            None => escaped = Some(escaped.unwrap_or(false) || value),
        }
    }
    escaped.map_or(Ok(members), Err)
}

/// `const { a, b } = await import('x')` and `const { a } = require('x')` read `a` and `b`;
/// `require('x').a` reads `a`; anything else reads every export.
fn destructured_uses(cx: &Cx, call: NodeId) -> Uses {
    let (mut id, mut parent) = cx.parent(call);
    if let AstKind::AwaitExpression(_) = parent {
        (id, parent) = cx.parent(id);
    }
    let all = Uses::All { type_only: false };
    let names = match parent {
        AstKind::VariableDeclarator(d) => match &d.id {
            BindingPattern::ObjectPattern(pattern) if pattern.rest.is_none() => pattern
                .properties
                .iter()
                .map(|p| p.key.static_name().and_then(|n| n.as_str().map(String::from)).ok_or(()))
                .collect::<Result<Vec<_>, _>>(),
            _ => Err(()),
        },
        AstKind::StaticMemberExpression(m) => Ok(vec![m.property.name.to_string()]),
        _ => Err(()),
    };
    let Ok(names) = names else { return all };
    let span = cx.semantic.nodes().kind(id).span();
    Uses::Names(names.into_iter().map(|name| NameUse { name, value: true, span: cx.span(span.start, span.end) }).collect())
}

/// Exports declared in this file's top-level statements.
fn exports(cx: &Cx, bindings: &ImportBindings, out: &mut Vec<Export>) {
    let nodes = cx.semantic.nodes();
    for statement in &nodes.program().body {
        let Some(module) = statement.as_module_declaration() else { continue };
        let node = module.node_id();
        match module {
            ModuleDeclaration::ExportDeclaration(d) => declaration_exports(cx, node, &d.declaration, out),
            ModuleDeclaration::ExportDefaultDeclaration(d) => {
                let (type_only, used_locally, decorators, reexport) = match &d.declaration {
                    ExportDefaultDeclarationKind::FunctionDeclaration(f) => (false, is_read(cx, f.id.as_ref()), Vec::new(), None),
                    ExportDefaultDeclarationKind::ClassDeclaration(c) => (false, is_read(cx, c.id.as_ref()), decorators(c), None),
                    ExportDefaultDeclarationKind::TSInterfaceDeclaration(_) => (true, false, Vec::new(), None),
                    expression => {
                        let imported = expression.as_expression().and_then(|e| match e.get_inner_expression() {
                            Expression::Identifier(id) => bindings.get(&cx.index().symbol(id)?),
                            _ => None,
                        });
                        (false, false, Vec::new(), imported)
                    }
                };
                let source = match reexport {
                    Some((import, name)) if name == "*" => ExportSource::Namespace { import: *import },
                    Some((import, name)) => ExportSource::Reexport { import: *import, name: name.clone() },
                    None => ExportSource::Local { used_locally },
                };
                let mut e = export(cx, node, "default", type_only, d.span, source);
                e.decorators = decorators;
                out.push(e);
            }
            ModuleDeclaration::ExportNamedDeclaration(d) => {
                for s in &d.specifiers {
                    let symbol = match &s.local {
                        ModuleExportName::IdentifierReference(r) => cx.index().symbol(r),
                        _ => None,
                    };
                    let flags = symbol.map(|s| cx.semantic.scoping().symbol_flags(s));
                    let type_only = d.export_kind == ImportOrExportKind::Type
                        || s.export_kind == ImportOrExportKind::Type
                        || flags.is_some_and(|f| f.is_type() && !f.is_value());
                    let source = match symbol.and_then(|s| bindings.get(&s)) {
                        Some((import, name)) if name == "*" => ExportSource::Namespace { import: *import },
                        Some((import, name)) => ExportSource::Reexport { import: *import, name: name.clone() },
                        None => ExportSource::Local { used_locally: symbol.is_some_and(|s| symbol_is_read(cx, s)) },
                    };
                    out.push(export(cx, node, s.exported.name().as_str(), type_only, s.exported.span(), source));
                }
            }
            _ => {}
        }
    }
}

fn declaration_exports(cx: &Cx, node: NodeId, declaration: &Declaration, out: &mut Vec<Export>) {
    let mut local = |id: &BindingIdentifier, type_only: bool, decorators: Vec<String>| {
        let source = ExportSource::Local { used_locally: is_read(cx, Some(id)) };
        let mut e = export(cx, node, id.name.as_str(), type_only, id.span, source);
        e.decorators = decorators;
        out.push(e);
    };
    match declaration {
        Declaration::VariableDeclaration(v) => {
            for declarator in &v.declarations {
                for id in declarator.id.get_binding_identifiers() {
                    local(id, false, Vec::new());
                }
            }
        }
        Declaration::FunctionDeclaration(f) => f.id.iter().for_each(|id| local(id, false, Vec::new())),
        Declaration::ClassDeclaration(c) => c.id.iter().for_each(|id| local(id, false, decorators(c))),
        Declaration::TSTypeAliasDeclaration(t) => local(&t.id, true, Vec::new()),
        Declaration::TSInterfaceDeclaration(t) => local(&t.id, true, Vec::new()),
        Declaration::TSEnumDeclaration(t) => local(&t.id, false, Vec::new()),
        Declaration::TSNamespaceDeclaration(n) => local(&n.id, false, Vec::new()),
        _ => {}
    }
}

fn decorators(class: &Class) -> Vec<String> {
    class
        .decorators
        .iter()
        .filter_map(|d| match d.expression.get_inner_expression() {
            Expression::Identifier(id) => Some(id.name.to_string()),
            Expression::CallExpression(c) => match &c.callee {
                Expression::Identifier(id) => Some(id.name.to_string()),
                _ => None,
            },
            _ => None,
        })
        .collect()
}

fn is_read(cx: &Cx, id: Option<&BindingIdentifier>) -> bool {
    id.and_then(|id| id.symbol_id.get()).is_some_and(|s| symbol_is_read(cx, s))
}

/// Whether a symbol is referenced anywhere other than in `export { … }`.
fn symbol_is_read(cx: &Cx, symbol: SymbolId) -> bool {
    cx.semantic.scoping().get_resolved_references(symbol).any(|r| !matches!(cx.parent(r.node_id()).1, AstKind::ExportSpecifier(_)))
}

/// A type used in a live export's signature is part of that export's interface.
pub fn exposed_types(program: &Program, file: FileId, facts: &FileFacts) -> BTreeSet<usize> {
    let referenced = |index: &usize| program.referrers.contains_key(&(file, *index));
    let mut exposed = BTreeSet::new();
    loop {
        let before = exposed.len();
        for (index, exposers) in facts.type_exposers.iter().enumerate() {
            if !referenced(&index) && exposers.iter().any(|e| referenced(e) || exposed.contains(e)) {
                exposed.insert(index);
            }
        }
        if exposed.len() == before {
            return exposed;
        }
    }
}

/// Per export, in the order of `exports`: for a type-only export the module uses itself, the
/// exports whose declaration names it as a type outside any body or initializer.
pub fn type_exposers(cx: &Cx, exports: &[Export]) -> Vec<Vec<usize>> {
    let exported_type = |e: &Export| e.type_only && matches!(e.source, ExportSource::Local { used_locally: true });
    if !exports.iter().any(exported_type) {
        return Vec::new();
    }
    let scoping = cx.semantic.scoping();
    let mut by_span = BTreeMap::new();
    let mut defaults = BTreeMap::new();
    for node in cx.nodes() {
        let span = node.kind().span();
        match node.kind() {
            AstKind::BindingIdentifier(b) => by_span.extend(b.symbol_id.get().map(|s| ((span.start, span.end), s))),
            AstKind::ExportSpecifier(s) => {
                if let ModuleExportName::IdentifierReference(local) = &s.local
                    && let Some(symbol) = cx.index().symbol(local)
                {
                    let span = s.exported.span();
                    by_span.insert((span.start, span.end), symbol);
                }
            }
            AstKind::ExportDefaultDeclaration(d) => {
                let (symbol, declaration) = match &d.declaration {
                    ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                        (f.id.as_ref().and_then(|id| id.symbol_id.get()), f.node_id.get())
                    }
                    ExportDefaultDeclarationKind::ClassDeclaration(c) => (c.id.as_ref().and_then(|id| id.symbol_id.get()), c.node_id.get()),
                    ExportDefaultDeclarationKind::TSInterfaceDeclaration(i) => (i.id.symbol_id.get(), i.node_id.get()),
                    e => match e.as_expression().map(Expression::get_inner_expression) {
                        Some(Expression::Identifier(id)) => (cx.index().symbol(id), node.id()),
                        _ => (None, node.id()),
                    },
                };
                by_span.extend(symbol.map(|s| ((span.start, span.end), s)));
                defaults.insert((span.start, span.end), declaration);
            }
            _ => {}
        }
    }
    let span = |export: &Export| (export.span.start, export.span.end);
    let mut declared: BTreeMap<NodeId, Vec<usize>> = BTreeMap::new();
    for (index, export) in exports.iter().enumerate() {
        let declaration =
            by_span.get(&span(export)).map(|s| scoping.symbol_declaration(*s)).or_else(|| defaults.get(&span(export)).copied());
        if let Some(d) = declaration {
            declared.entry(d).or_default().push(index);
        }
    }
    exports
        .iter()
        .map(|export| {
            let Some(symbol) = by_span.get(&span(export)).filter(|_| exported_type(export)) else { return Vec::new() };
            let mut exposers: BTreeSet<usize> = BTreeSet::new();
            for reference in scoping.get_resolved_references(*symbol).filter(|r| r.flags().is_type()) {
                let signature = signature_of(cx.semantic, reference.node_id());
                exposers.extend(signature.filter_map(|id| declared.get(&id)).flatten());
            }
            exposers.into_iter().collect()
        })
        .collect()
}

/// The ancestors of a type reference up to the first body or initializer that holds it.
fn signature_of<'s>(semantic: &'s Semantic, reference: NodeId) -> impl Iterator<Item = NodeId> + 's {
    let nodes = semantic.nodes();
    let span = nodes.kind(reference).span();
    nodes.ancestor_ids(reference).take_while(move |id| match nodes.kind(*id) {
        AstKind::FunctionBody(_) | AstKind::StaticBlock(_) => false,
        AstKind::ArrowFunctionExpression(f) => !f.body.span().contains_inclusive(span),
        AstKind::VariableDeclarator(d) => {
            !d.init.as_ref().is_some_and(|e| e.span().contains_inclusive(span) && !e.get_inner_expression().is_function())
        }
        AstKind::PropertyDefinition(d) => {
            !d.value.as_ref().is_some_and(|e| e.span().contains_inclusive(span) && !e.get_inner_expression().is_function())
        }
        _ => true,
    })
}

/// A `describe`, `it` or `test` call at the top level, as test files have.
pub fn has_module_level_tests(semantic: &Semantic) -> bool {
    semantic.nodes().program().body.iter().any(|statement| {
        let Statement::ExpressionStatement(s) = statement else { return false };
        let Expression::CallExpression(call) = s.expression.get_inner_expression() else { return false };
        matches!(callee_root(&call.callee), Some("describe" | "it" | "test"))
    })
}

/// A file of `declare global` or `declare module` augmentations and types, with no runtime code:
/// TypeScript loads it through `include`, so no import reaches it.
pub fn is_ambient(semantic: &Semantic) -> bool {
    let body = &semantic.nodes().program().body;
    let augments = |s: &Statement| matches!(s, Statement::TSGlobalDeclaration(_) | Statement::TSExternalModuleDeclaration(_));
    let ambient = |s: &Statement| match s {
        Statement::TSTypeAliasDeclaration(_) | Statement::TSInterfaceDeclaration(_) => true,
        Statement::ImportDeclaration(d) => d.import_kind == ImportOrExportKind::Type,
        Statement::ExportDeclaration(d) => d.declaration.is_type() || d.declaration.declare(),
        Statement::ExportNamedDeclaration(d) => d.specifiers.is_empty(),
        Statement::VariableDeclaration(d) => d.declare,
        Statement::FunctionDeclaration(f) => f.declare,
        Statement::ClassDeclaration(c) => c.declare,
        Statement::TSNamespaceDeclaration(n) => n.declare,
        Statement::TSEnumDeclaration(e) => e.declare,
        s => augments(s),
    };
    body.iter().any(augments) && body.iter().all(ambient)
}

/// The identifier a call chain starts from: `describe` in `describe.each(rows)(…)`.
fn callee_root<'a>(callee: &'a Expression<'a>) -> Option<&'a str> {
    match callee {
        Expression::Identifier(id) => Some(id.name.as_str()),
        Expression::StaticMemberExpression(m) => callee_root(&m.object),
        Expression::CallExpression(c) => callee_root(&c.callee),
        _ => None,
    }
}

/// A call of `name` that no declaration in the file shadows.
fn is_global_call(cx: &Cx, call: &CallExpression, name: &str) -> bool {
    let Expression::Identifier(id) = &call.callee else { return false };
    id.name == name && cx.index().is_global(id)
}

/// Every `process.env.KEY` and `import.meta.env.KEY` read.
pub fn env_reads(cx: &Cx) -> Vec<Mention> {
    let mut out = Vec::new();
    for node in cx.nodes() {
        if let AstKind::StaticMemberExpression(m) = node.kind()
            && super::local::is_env(&m.object)
        {
            out.push(Mention { name: m.property.name.to_string(), span: cx.span(m.span.start, m.span.end) });
        }
    }
    out
}

/// Identifiers comments name in backticks, written in camelCase, snake_case or PascalCase so they
/// are code and not a word: `` `loadConfig` ``, `` `MAX_SIZE` ``.
pub fn comment_refs(cx: &Cx) -> Vec<Mention> {
    let mut out = Vec::new();
    for (comment, body) in cx.comments() {
        // Each piece between two backticks, by the offset of its opening backtick in the file.
        let mut at = comment.content_span().start as usize;
        let mut pieces = body.split('`').peekable();
        let mut quoted = false;
        while let Some(piece) = pieces.next() {
            let closed = pieces.peek().is_some();
            let identifier = piece.len() >= 4
                && piece.chars().next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
                && piece.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
            let compound = piece.contains('_') || piece.chars().skip(1).any(|c| c.is_ascii_uppercase());
            if quoted && closed && identifier && compound {
                let open = at - 1;
                out.push(Mention { name: piece.to_string(), span: cx.span(open as u32, (open + piece.len() + 2) as u32) });
            }
            at += piece.len() + 1;
            quoted = !quoted;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::front::FilePolicy;
    use crate::model::{FileKind, JsxRuntime, RepoPath};
    use crate::snapshot::Snapshot;

    #[test]
    fn a_name_quoted_twice_in_one_comment_has_a_span_per_quote() {
        let text = "// `loadConfig` reads; `loadConfig` again, and `MAX_SIZE`, not an unclosed `brokenName\nexport const x = 1\n";
        let snapshot = Snapshot::from_texts(&[("src/a.ts", text)]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let file = FilePolicy { kind: FileKind::Source, jsx: JsxRuntime::Unknown, released: false, bin: false, policy: &policy };
        let facts = crate::front::facts(&RepoPath::new("src/a.ts"), text, &file).unwrap();
        let refs: Vec<(&str, u32, u32)> = facts.comment_refs.iter().map(|m| (m.name.as_str(), m.span.start, m.span.end)).collect();
        assert_eq!(refs, [("loadConfig", 3, 15), ("loadConfig", 23, 35), ("MAX_SIZE", 47, 57)]);
    }
}
