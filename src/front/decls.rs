//! A module's top-level declarations: the names each binds, what it references, value or type and
//! at load or later, and what evaluating it at load does.

use super::extract::{ModuleFacts, is_value_read};
use super::local::Cx;
use crate::model::{DeclKind, DeclRef, ExportSource, Function, ImportKind, Init, RefTarget, TopDecl, TypeDecl, TypeKind};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    ArrayExpressionElement, Class, ClassElement, Declaration, ExportDefaultDeclarationKind, Expression, ModuleExportName,
    ObjectPropertyKind, PropertyKey, Statement, TSModuleReference, UnaryOperator, VariableDeclarationKind,
};
use oxc_semantic::NodeId;
use oxc_span::GetSpan;
use std::collections::BTreeMap;

/// Each top-level statement but imports and export lists, as one declaration, in source order.
pub fn decls(cx: &Cx, module: &ModuleFacts, functions: &[Function], types: &[TypeDecl]) -> Vec<TopDecl> {
    let body = &cx.semantic.nodes().program().body;
    let mut decls = Vec::new();
    // Per top-level statement: its start, its end and its declaration.
    let mut statements: Vec<(u32, u32, Option<usize>)> = Vec::with_capacity(body.len());
    for statement in body {
        let span = statement.span();
        let decl = declaration(statement).map(|(names, kind, init)| {
            let span = cx.span(span.start, span.end);
            let function = match kind {
                DeclKind::Function | DeclKind::Const | DeclKind::Let => functions
                    .iter()
                    .position(|f| f.parent.is_none() && span.contains(f.span) && (kind == DeclKind::Function || f.top_level)),
                _ => None,
            };
            let type_decl = match kind {
                DeclKind::Class | DeclKind::Type => {
                    types.iter().position(|t| span.contains(t.span) && names.contains(&t.name) && (kind == DeclKind::Class) == is_class(t))
                }
                _ => None,
            };
            decls.push(TopDecl { names, kind, span, exports: Vec::new(), function, type_decl, init, refs: Vec::new() });
            decls.len() - 1
        });
        statements.push((span.start, span.end, decl));
    }
    let around = |offset: u32| -> Option<usize> {
        let i = statements.partition_point(|(start, _, _)| *start <= offset).checked_sub(1)?;
        let (_, end, decl) = statements[i];
        decl.filter(|_| offset < end)
    };
    let scoping = cx.semantic.scoping();
    let nodes = cx.semantic.nodes();
    let decl_of = |symbol| around(nodes.kind(scoping.symbol_declaration(symbol)).span().start);

    // `export { a as b }`: the exported name's position, and the declaration of `a`.
    let mut listed: BTreeMap<u32, usize> = BTreeMap::new();
    for statement in body {
        let Statement::ExportNamedDeclaration(d) = statement else { continue };
        for specifier in &d.specifiers {
            let ModuleExportName::IdentifierReference(local) = &specifier.local else { continue };
            let symbol = local.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id());
            if let Some(decl) = symbol.and_then(decl_of) {
                listed.insert(specifier.exported.span().start, decl);
            }
        }
    }
    for (index, export) in module.exports.iter().enumerate() {
        if let ExportSource::Local { .. } = export.source
            && let Some(decl) = listed.get(&export.span.start).copied().or_else(|| around(export.span.start))
        {
            decls[decl].exports.push(index);
        }
    }

    let root = scoping.root_scope_id();
    for symbol in scoping.symbol_ids().filter(|s| scoping.symbol_scope_id(*s) == root) {
        let target = match module.bindings.get(&symbol) {
            Some((import, name)) => RefTarget::Import { import: *import, name: name.clone() },
            None => match decl_of(symbol) {
                Some(decl) => RefTarget::Local(decl),
                None => continue,
            },
        };
        let mut found: BTreeMap<usize, (bool, bool)> = BTreeMap::new();
        for reference in scoping.get_resolved_references(symbol) {
            let node = reference.node_id();
            if matches!(cx.parent(node).1, AstKind::ExportSpecifier(_)) {
                continue;
            }
            let (top, deferred) = place(cx, node);
            let Some(user) = around(top) else { continue };
            if target == RefTarget::Local(user) {
                continue;
            }
            let value = is_value_read(reference);
            let seen = found.entry(user).or_default();
            seen.0 |= value;
            seen.1 |= value && !deferred;
        }
        for (user, (value, at_load)) in found {
            decls[user].refs.push(DeclRef { target: target.clone(), value, at_load });
        }
    }
    // `require('./x')` loads the whole module wherever it is written.
    for (index, import) in module.imports.iter().enumerate().filter(|(_, i)| i.kind == ImportKind::Require) {
        let Some(user) = around(import.span.start) else { continue };
        let value = !import.type_only;
        let at_load = value && !deferred_at(functions, import.span.start);
        decls[user].refs.push(DeclRef { target: RefTarget::Import { import: index, name: "*".to_string() }, value, at_load });
    }
    for decl in &mut decls {
        decl.refs.sort_by(|a, b| a.target.cmp(&b.target));
        decl.refs.dedup_by(|b, a| {
            let same = a.target == b.target;
            if same {
                a.value |= b.value;
                a.at_load |= b.at_load;
            }
            same
        });
    }
    decls
}

fn is_class(t: &TypeDecl) -> bool {
    matches!(t.kind, TypeKind::Class { .. })
}

/// The names a top-level statement binds, its kind and what evaluating it does; `None` for an
/// import or an export list, which the module's imports and exports record.
fn declaration(statement: &Statement) -> Option<(Vec<String>, DeclKind, Init)> {
    let named = |id: Option<&oxc_ast::ast::BindingIdentifier>| vec![id.map_or_else(|| "default".to_string(), |id| id.name.to_string())];
    match statement {
        Statement::ImportDeclaration(_)
        | Statement::ExportAllDeclaration(_)
        | Statement::ExportNamedDeclaration(_)
        | Statement::ExportFromDeclaration(_)
        | Statement::EmptyStatement(_) => None,
        Statement::ExportDeclaration(d) => Some(declared(&d.declaration)),
        Statement::ExportDefaultDeclaration(d) => Some(match &d.declaration {
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => (named(f.id.as_ref()), DeclKind::Function, Init::Inert),
            ExportDefaultDeclarationKind::ClassDeclaration(c) => (named(c.id.as_ref()), DeclKind::Class, class_init(c)),
            ExportDefaultDeclarationKind::TSInterfaceDeclaration(i) => (named(Some(&i.id)), DeclKind::Type, Init::Inert),
            other => (named(None), DeclKind::Const, other.as_expression().map_or(Init::Effect, init)),
        }),
        Statement::TSExportAssignment(a) => Some((Vec::new(), DeclKind::Statement, init(&a.expression))),
        Statement::TSNamespaceExportDeclaration(_) => Some((Vec::new(), DeclKind::Statement, Init::Inert)),
        other => Some(match other.as_declaration() {
            Some(d) => declared(d),
            None => (Vec::new(), DeclKind::Statement, Init::Effect),
        }),
    }
}

fn declared(declaration: &Declaration) -> (Vec<String>, DeclKind, Init) {
    let name = |id: &oxc_ast::ast::BindingIdentifier| vec![id.name.to_string()];
    match declaration {
        Declaration::VariableDeclaration(v) => {
            let names = v.declarations.iter().flat_map(|d| d.id.get_binding_identifiers()).map(|id| id.name.to_string()).collect();
            let kind = match v.kind {
                VariableDeclarationKind::Var | VariableDeclarationKind::Let => DeclKind::Let,
                _ => DeclKind::Const,
            };
            // Destructuring reads properties, and a getter may run.
            let inert = v.declare || v.declarations.iter().all(|d| d.id.is_binding_identifier() && d.init.as_ref().is_none_or(is_inert));
            (names, kind, if inert { Init::Inert } else { Init::Effect })
        }
        Declaration::FunctionDeclaration(f) => (f.id.iter().map(|id| id.name.to_string()).collect(), DeclKind::Function, Init::Inert),
        Declaration::ClassDeclaration(c) => (c.id.iter().map(|id| id.name.to_string()).collect(), DeclKind::Class, class_init(c)),
        Declaration::TSTypeAliasDeclaration(t) => (name(&t.id), DeclKind::Type, Init::Inert),
        Declaration::TSInterfaceDeclaration(t) => (name(&t.id), DeclKind::Type, Init::Inert),
        Declaration::TSEnumDeclaration(e) => {
            let inert = e.declare || e.body.members.iter().all(|m| m.initializer.as_ref().is_none_or(is_inert));
            (name(&e.id), DeclKind::Enum, if inert { Init::Inert } else { Init::Effect })
        }
        Declaration::TSNamespaceDeclaration(n) => (name(&n.id), DeclKind::Namespace, if n.declare { Init::Inert } else { Init::Effect }),
        Declaration::TSGlobalDeclaration(_) | Declaration::TSExternalModuleDeclaration(_) => (Vec::new(), DeclKind::Namespace, Init::Inert),
        Declaration::TSImportEqualsDeclaration(i) => {
            let loads = matches!(i.module_reference, TSModuleReference::ExternalModuleReference(_)) && !i.import_kind.is_type();
            (name(&i.id), DeclKind::Const, if loads { Init::Effect } else { Init::Inert })
        }
    }
}

fn init(e: &Expression) -> Init {
    if is_inert(e) { Init::Inert } else { Init::Effect }
}

/// Evaluating it runs no code: a literal, a name, a function or class, or an object or array of those.
fn is_inert(e: &Expression) -> bool {
    match e.get_inner_expression() {
        Expression::BooleanLiteral(_)
        | Expression::NullLiteral(_)
        | Expression::NumericLiteral(_)
        | Expression::BigIntLiteral(_)
        | Expression::StringLiteral(_)
        | Expression::RegExpLiteral(_)
        | Expression::Identifier(_)
        | Expression::FunctionExpression(_)
        | Expression::ArrowFunctionExpression(_) => true,
        Expression::ClassExpression(c) => class_init(c) == Init::Inert,
        Expression::TemplateLiteral(t) => t.expressions.iter().all(is_inert),
        Expression::ArrayExpression(a) => a.elements.iter().all(|e| match e {
            ArrayExpressionElement::SpreadElement(_) => false,
            ArrayExpressionElement::Elision(_) => true,
            e => e.as_expression().is_some_and(is_inert),
        }),
        Expression::ObjectExpression(o) => o.properties.iter().all(|p| match p {
            ObjectPropertyKind::ObjectProperty(p) => key_inert(&p.key) && is_inert(&p.value),
            ObjectPropertyKind::MethodProperty(m) => key_inert(&m.key),
            ObjectPropertyKind::SpreadProperty(_) => false,
        }),
        Expression::UnaryExpression(u) => u.operator != UnaryOperator::Delete && is_inert(&u.argument),
        Expression::BinaryExpression(b) => is_inert(&b.left) && is_inert(&b.right),
        Expression::LogicalExpression(l) => is_inert(&l.left) && is_inert(&l.right),
        Expression::ConditionalExpression(c) => is_inert(&c.test) && is_inert(&c.consequent) && is_inert(&c.alternate),
        _ => false,
    }
}

/// A computed key runs its expression.
fn key_inert(key: &PropertyKey) -> bool {
    key.as_expression().is_none_or(is_inert)
}

/// A class runs code when it is defined through decorators, a computed key, a static block or a
/// static field's initializer.
fn class_init(class: &Class) -> Init {
    let element_inert = |element: &ClassElement| match element {
        ClassElement::StaticBlock(_) => false,
        ClassElement::MethodDefinition(m) => m.decorators.is_empty() && key_inert(&m.key),
        ClassElement::PropertyDefinition(p) => {
            p.decorators.is_empty() && key_inert(&p.key) && (!p.r#static || p.value.as_ref().is_none_or(is_inert))
        }
        ClassElement::AccessorProperty(p) => {
            p.decorators.is_empty() && key_inert(&p.key) && (!p.r#static || p.value.as_ref().is_none_or(is_inert))
        }
        ClassElement::TSIndexSignature(_) => true,
    };
    let inert = class.declare
        || (class.decorators.is_empty()
            && class.heritage.as_ref().is_none_or(|h| is_inert(&h.expression))
            && class.body.body.iter().all(element_inert));
    if inert { Init::Inert } else { Init::Effect }
}

/// The start of the top-level statement around `node`, and whether `node` runs only when
/// something calls a function it is in or constructs a class it is a field of.
fn place(cx: &Cx, node: NodeId) -> (u32, bool) {
    let nodes = cx.semantic.nodes();
    let span = nodes.kind(node).span();
    let mut top = node;
    let mut deferred = false;
    for id in nodes.ancestor_ids(node) {
        match nodes.kind(id) {
            AstKind::Program(_) => break,
            AstKind::Function(_) | AstKind::ArrowFunctionExpression(_) if !deferred => {
                deferred = !matches!(cx.parent(id).1, AstKind::CallExpression(_) | AstKind::NewExpression(_));
            }
            AstKind::PropertyDefinition(p) if !deferred && !p.r#static => {
                deferred = p.value.as_ref().is_some_and(|v| v.span().contains_inclusive(span));
            }
            AstKind::AccessorProperty(p) if !deferred && !p.r#static => {
                deferred = p.value.as_ref().is_some_and(|v| v.span().contains_inclusive(span));
            }
            _ => {}
        }
        top = id;
    }
    (nodes.kind(top).span().start, deferred)
}

/// Whether the code at `offset` runs only when something calls a function it is in, read from
/// the file's functions: a callback passed straight to a call runs with its caller.
fn deferred_at(functions: &[Function], offset: u32) -> bool {
    // Functions are in source order, so the last one around `offset` is the innermost.
    let mut at = functions.iter().rposition(|f| f.span.start <= offset && offset < f.span.end);
    while let Some(index) = at {
        if !functions[index].inline {
            return true;
        }
        at = functions[index].parent;
    }
    false
}
#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::model::{DeclKind, FileFacts, Init, RefTarget};
    use crate::snapshot::Snapshot;

    fn facts(text: &str) -> FileFacts {
        let snapshot = Snapshot::from_texts(&[("src/a.ts", text), ("src/b.ts", "export const b = 1\nexport type B = number\n")]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        crate::program::analyze(&snapshot, &policy).unwrap().program.files.into_iter().next().unwrap()
    }

    /// Each declaration as `names kind init`, then each reference as `target value at_load`.
    fn summary(facts: &FileFacts) -> Vec<String> {
        let mut out = Vec::new();
        for decl in &facts.decls {
            let exports: Vec<&str> = decl.exports.iter().map(|e| facts.exports[*e].name.as_str()).collect();
            out.push(format!("{} {:?} {:?} exports {}", decl.names.join(","), decl.kind, decl.init, exports.join(",")));
            for r in &decl.refs {
                let target = match &r.target {
                    RefTarget::Local(i) => format!("local {}", facts.decls[*i].names.join(",")),
                    RefTarget::Import { import, name } => format!("{} from {}", name, facts.imports[*import].specifier),
                };
                let (value, load) = (if r.value { "value" } else { "type" }, if r.at_load { " at load" } else { "" });
                out.push(format!("  {target} {value}{load}"));
            }
        }
        out
    }

    #[test]
    fn a_reference_is_a_value_or_a_type_and_read_at_load_or_later() {
        let text = "import { b, type B } from './b'\n\
            export const x: B = b\n\
            export function f() {\n  return b + x\n}\n\
            const g = [1, 2].map(() => f())\n\
            class K {\n  field = b\n  static s = x\n  method(): B {\n    return 1\n  }\n}\n\
            export { K as Renamed }\n\
            console.log(K)\n";
        assert_eq!(
            summary(&facts(text)),
            [
                "x Const Inert exports x",
                "  B from ./b type",
                "  b from ./b value at load",
                "f Function Inert exports f",
                "  local x value",
                "  b from ./b value",
                "g Const Effect exports ",
                "  local f value at load",
                "K Class Inert exports Renamed",
                "  local x value at load",
                "  B from ./b type",
                "  b from ./b value",
                " Statement Effect exports ",
                "  local K value at load",
            ]
        );
    }

    #[test]
    fn default_exports_namespaces_and_require_are_declarations() {
        let text = "import * as ns from './b'\nimport x = require('./b')\n\
            export function load() {\n  return require('./b')\n}\n\
            export default { n: 1, ns }\n\
            type T = typeof x\n\
            export enum E {\n  A = 1,\n}\n";
        let facts = facts(text);
        assert_eq!(
            summary(&facts),
            [
                "x Const Effect exports ",
                "  * from ./b value at load",
                "load Function Inert exports load",
                "  * from ./b value",
                "default Const Inert exports default",
                "  * from ./b value at load",
                "T Type Inert exports ",
                "  local x type",
                "E Enum Inert exports E",
            ]
        );
        assert_eq!(facts.decls[1].kind, DeclKind::Function);
        assert_eq!(facts.decls[2].init, Init::Inert);
    }
}
