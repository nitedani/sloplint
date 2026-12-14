//! Front-end Oxc extractor for immutable string-literal tuple catalogs and string-literal union
//! type aliases (`duplicate-literal-catalog`).

use super::local::Cx;
use crate::model::{CatalogProjectionFact, FileKind, LiteralCatalogFact, LiteralCatalogFacts, LiteralUnionAliasFact, RepoPath};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrayExpression, ArrayExpressionElement, BindingPattern, Declaration, Expression, ImportOrExportKind, ModuleExportName,
    Statement, TSLiteral, TSTupleElement, TSType, TSTypeName, TSTypeOperatorOperator, VariableDeclaration, VariableDeclarationKind,
};
use oxc_semantic::{Semantic, SymbolId};
use oxc_span::GetSpan;
use std::collections::{BTreeMap, BTreeSet};

const MIN_LITERALS: usize = 2;

const MUTATING_ARRAY_METHODS: &[&str] = &["push", "pop", "splice", "shift", "unshift", "reverse", "sort", "fill", "copyWithin"];
const REFLECTIVE_WRITE_METHODS: &[(&str, &str)] = &[
    ("Object", "assign"),
    ("Object", "defineProperty"),
    ("Object", "defineProperties"),
    ("Reflect", "set"),
    ("Reflect", "defineProperty"),
    ("Reflect", "deleteProperty"),
];

pub fn extract(cx: &Cx) -> LiteralCatalogFacts {
    if cx.kind != FileKind::Source || !is_ts_source_path(cx.path()) {
        return LiteralCatalogFacts::default();
    }

    let ast = cx.semantic.nodes().program();
    let (value_exports, type_exports) = collect_named_exports(&ast.body);

    let mut out = LiteralCatalogFacts::default();
    for stmt in &ast.body {
        match stmt {
            Statement::VariableDeclaration(var_decl) => {
                extract_catalogs(cx, var_decl, false, (var_decl.span.start, var_decl.span.end), &value_exports, &mut out.catalogs);
            }
            Statement::TSTypeAliasDeclaration(alias) => {
                let exported = type_exports.contains(alias.id.name.as_str());
                extract_type_alias(cx, alias, exported, &mut out.aliases, &mut out.projections);
            }
            Statement::ExportDeclaration(exp) => {
                let decl_span = (exp.span.start, exp.span.end);
                match &exp.declaration {
                    Declaration::VariableDeclaration(var_decl) => {
                        extract_catalogs(cx, var_decl, true, decl_span, &value_exports, &mut out.catalogs);
                    }
                    Declaration::TSTypeAliasDeclaration(alias) => {
                        extract_type_alias(cx, alias, true, &mut out.aliases, &mut out.projections);
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
    out
}

fn is_ts_source_path(path: &RepoPath) -> bool {
    let s = path.as_str();
    if s.ends_with(".d.ts") || s.ends_with(".d.mts") || s.ends_with(".d.cts") {
        return false;
    }
    [".ts", ".tsx", ".mts", ".cts"].iter().any(|ext| s.ends_with(ext))
}

fn collect_named_exports(body: &[Statement<'_>]) -> (BTreeMap<String, String>, BTreeSet<String>) {
    let mut value_exports = BTreeMap::new();
    let mut type_exports = BTreeSet::new();
    for stmt in body {
        let Statement::ExportNamedDeclaration(exp) = stmt else { continue };
        let decl_type_only = exp.export_kind == ImportOrExportKind::Type;
        for spec in &exp.specifiers {
            let Some(local) = module_export_name(&spec.local) else { continue };
            let Some(exported) = module_export_name(&spec.exported) else { continue };
            type_exports.insert(local.clone());
            if !decl_type_only && spec.export_kind != ImportOrExportKind::Type {
                value_exports.entry(local).or_insert(exported);
            }
        }
    }
    (value_exports, type_exports)
}

fn module_export_name(name: &ModuleExportName<'_>) -> Option<String> {
    match name {
        ModuleExportName::IdentifierName(id) => Some(id.name.to_string()),
        ModuleExportName::IdentifierReference(id) => Some(id.name.to_string()),
        ModuleExportName::StringLiteral(s) => s.value.as_str().map(str::to_owned),
    }
}

fn extract_catalogs(
    cx: &Cx,
    var_decl: &VariableDeclaration<'_>,
    inline_exported: bool,
    decl_span: (u32, u32),
    value_exports: &BTreeMap<String, String>,
    out: &mut Vec<LiteralCatalogFact>,
) {
    if var_decl.kind != VariableDeclarationKind::Const || var_decl.declare {
        return;
    }
    for declarator in &var_decl.declarations {
        let BindingPattern::BindingIdentifier(id) = &declarator.id else { continue };
        let Some(init) = declarator.init.as_ref() else { continue };

        let Some((literals, is_const_init)) = extract_catalog_initializer(init) else { continue };
        if literals.len() < MIN_LITERALS {
            continue;
        }

        // An explicit type annotation overrides `as const` in TypeScript: accept only an exact
        // `readonly ['a', 'b', ...]` tuple annotation matching the initializer's elements.
        let immutable_tuple = match &declarator.type_annotation {
            Some(ann) => extract_readonly_literal_tuple_type(&ann.type_annotation).is_some_and(|typed| typed == literals),
            None => is_const_init,
        };
        if !immutable_tuple {
            continue;
        }

        if is_binding_mutated(cx.semantic, id.symbol_id.get()) {
            continue;
        }

        let unique_sorted = canonical_unique(&literals);
        if unique_sorted.len() < MIN_LITERALS {
            continue;
        }

        let name = id.name.to_string();
        let exported_as = if inline_exported { Some(name.clone()) } else { value_exports.get(&name).cloned() };

        out.push(LiteralCatalogFact { name, span: cx.span(id.span.start, id.span.end), decl_span, literals, unique_sorted, exported_as });
    }
}

/// Extract decoded string literals from an array initializer, returning `(literals, has_const_assertion)`.
fn extract_catalog_initializer(expr: &Expression<'_>) -> Option<(Vec<String>, bool)> {
    match expr {
        Expression::ParenthesizedExpression(p) => extract_catalog_initializer(&p.expression),
        Expression::TSSatisfiesExpression(s) => extract_catalog_initializer(&s.expression),
        Expression::TSAsExpression(as_expr) => {
            if is_const_type(&as_expr.type_annotation) {
                let (literals, _) = extract_catalog_initializer(&as_expr.expression)?;
                Some((literals, true))
            } else {
                None
            }
        }
        Expression::TSTypeAssertion(ta) => {
            if is_const_type(&ta.type_annotation) {
                let (literals, _) = extract_catalog_initializer(&ta.expression)?;
                Some((literals, true))
            } else {
                None
            }
        }
        Expression::CallExpression(call) if is_object_freeze_call(call) => {
            let [arg] = call.arguments.as_slice() else { return None };
            let inner = arg.as_expression()?;
            extract_catalog_initializer(inner)
        }
        Expression::ArrayExpression(arr) => Some((extract_string_array_elements(arr)?, false)),
        _ => None,
    }
}

fn is_const_type(ty: &TSType<'_>) -> bool {
    matches!(ty, TSType::TSTypeReference(r) if r.type_arguments.is_none()
        && matches!(&r.type_name, TSTypeName::IdentifierReference(id) if id.name.as_str() == "const"))
}

fn is_object_freeze_call(call: &oxc_ast::ast::CallExpression<'_>) -> bool {
    matches!(
        call.callee.get_inner_expression(),
        Expression::StaticMemberExpression(m)
            if m.property.name.as_str() == "freeze"
                && matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name.as_str() == "Object")
    )
}

fn extract_string_array_elements(arr: &ArrayExpression<'_>) -> Option<Vec<String>> {
    let mut literals = Vec::with_capacity(arr.elements.len());
    for elem in &arr.elements {
        let expr = match elem {
            ArrayExpressionElement::SpreadElement(_) | ArrayExpressionElement::Elision(_) => return None,
            _ => elem.as_expression()?,
        };
        literals.push(string_literal_value(expr)?);
    }
    Some(literals)
}

fn string_literal_value(expr: &Expression<'_>) -> Option<String> {
    match expr {
        Expression::ParenthesizedExpression(p) => string_literal_value(&p.expression),
        Expression::StringLiteral(s) => s.value.as_str().map(str::to_owned),
        Expression::TemplateLiteral(t) if t.expressions.is_empty() && t.quasis.len() == 1 => {
            t.quasis[0].value.cooked.as_ref().and_then(|c| c.as_str()).map(str::to_owned)
        }
        _ => None,
    }
}

fn extract_readonly_literal_tuple_type(ty: &TSType<'_>) -> Option<Vec<String>> {
    match ty {
        TSType::TSParenthesizedType(p) => extract_readonly_literal_tuple_type(&p.type_annotation),
        TSType::TSTypeOperatorType(op) if op.operator == TSTypeOperatorOperator::Readonly => {
            let TSType::TSTupleType(tuple) = unwrap_parens_type(&op.type_annotation) else {
                return None;
            };
            let mut out = Vec::with_capacity(tuple.element_types.len());
            for elem in &tuple.element_types {
                let lit_ty = match elem {
                    TSTupleElement::TSNamedTupleMember(_) | TSTupleElement::TSOptionalType(_) | TSTupleElement::TSRestType(_) => {
                        return None;
                    }
                    other => other.as_ts_type()?,
                };
                out.push(ts_string_literal(lit_ty)?);
            }
            Some(out)
        }
        _ => None,
    }
}

fn is_binding_mutated(semantic: &Semantic<'_>, sym: Option<SymbolId>) -> bool {
    let Some(sym_id) = sym else { return false };
    let scoping = semantic.scoping();
    let nodes = semantic.nodes();
    for reference in scoping.get_resolved_references(sym_id) {
        if reference.is_write() {
            return true;
        }
        let parent_id = nodes.parent_id(reference.node_id());
        match nodes.get_node(parent_id).kind() {
            AstKind::StaticMemberExpression(mem) => {
                if MUTATING_ARRAY_METHODS.contains(&mem.property.name.as_str()) {
                    return true;
                }
                let gp = nodes.parent_id(parent_id);
                if matches!(nodes.get_node(gp).kind(), AstKind::AssignmentExpression(_) | AstKind::UnaryExpression(_)) {
                    return true;
                }
            }
            AstKind::ComputedMemberExpression(_) => {
                let gp = nodes.parent_id(parent_id);
                if matches!(nodes.get_node(gp).kind(), AstKind::AssignmentExpression(_) | AstKind::UnaryExpression(_)) {
                    return true;
                }
            }
            AstKind::CallExpression(call) if is_reflective_write_first_arg(call, reference.node_id(), nodes) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn is_reflective_write_first_arg(
    call: &oxc_ast::ast::CallExpression<'_>,
    ref_node_id: oxc_semantic::NodeId,
    nodes: &oxc_semantic::AstNodes<'_>,
) -> bool {
    let Some(Argument::Identifier(first_arg)) = call.arguments.first() else { return false };
    let ref_span = nodes.get_node(ref_node_id).span();
    if first_arg.span != ref_span {
        return false;
    }
    let Expression::StaticMemberExpression(callee) = call.callee.get_inner_expression() else { return false };
    let Expression::Identifier(obj) = callee.object.get_inner_expression() else { return false };
    REFLECTIVE_WRITE_METHODS.iter().any(|&(o, m)| obj.name.as_str() == o && callee.property.name.as_str() == m)
}

fn extract_type_alias(
    cx: &Cx,
    alias: &oxc_ast::ast::TSTypeAliasDeclaration<'_>,
    exported: bool,
    aliases: &mut Vec<LiteralUnionAliasFact>,
    projections: &mut Vec<CatalogProjectionFact>,
) {
    if alias.declare || alias.type_parameters.is_some() {
        return;
    }

    if let Some(catalog_name) = extract_catalog_projection(&alias.type_annotation) {
        projections.push(CatalogProjectionFact { name: alias.id.name.to_string(), catalog_name, exported });
        return;
    }

    let mut literals = Vec::new();
    let mut open_tail: Option<String> = None;
    let mut open_tail_leading = false;
    if !collect_union_members(cx.text(), &alias.type_annotation, &mut literals, &mut open_tail, &mut open_tail_leading) {
        return;
    }
    if literals.len() < MIN_LITERALS {
        return;
    }
    let unique_sorted = canonical_unique(&literals);
    if unique_sorted.len() < MIN_LITERALS {
        return;
    }

    let rhs_span = alias.type_annotation.span();
    let name = alias.id.name.to_string();
    aliases.push(LiteralUnionAliasFact {
        anchor: name.clone(),
        name,
        span: cx.span(alias.id.span.start, alias.id.span.end),
        rhs_span: (rhs_span.start, rhs_span.end),
        unique_sorted,
        open_tail,
        open_tail_leading,
    });
}

/// Match `(typeof catalogName)[number]` (with optional parentheses).
fn extract_catalog_projection(ty: &TSType<'_>) -> Option<String> {
    let TSType::TSIndexedAccessType(indexed) = unwrap_parens_type(ty) else { return None };
    if !matches!(unwrap_parens_type(&indexed.index_type), TSType::TSNumberKeyword(_)) {
        return None;
    }
    let TSType::TSTypeQuery(query) = unwrap_parens_type(&indexed.object_type) else { return None };
    if query.type_arguments.is_some() {
        return None;
    }
    match &query.expr_name {
        oxc_ast::ast::TSTypeQueryExprName::IdentifierReference(id) => Some(id.name.to_string()),
        _ => None,
    }
}

/// Flatten a string-literal union type, collecting decoded literals and at most one open string tail.
fn collect_union_members(
    text: &str,
    ty: &TSType<'_>,
    literals: &mut Vec<String>,
    open_tail: &mut Option<String>,
    open_tail_leading: &mut bool,
) -> bool {
    match ty {
        TSType::TSParenthesizedType(p) => collect_union_members(text, &p.type_annotation, literals, open_tail, open_tail_leading),
        TSType::TSUnionType(u) => {
            for member in &u.types {
                if !collect_union_member(text, member, literals, open_tail, open_tail_leading) {
                    return false;
                }
            }
            true
        }
        _ => false,
    }
}

fn collect_union_member(
    text: &str,
    member: &TSType<'_>,
    literals: &mut Vec<String>,
    open_tail: &mut Option<String>,
    open_tail_leading: &mut bool,
) -> bool {
    let inner = unwrap_parens_type(member);
    if let TSType::TSUnionType(nested) = inner {
        for sub in &nested.types {
            if !collect_union_member(text, sub, literals, open_tail, open_tail_leading) {
                return false;
            }
        }
        return true;
    }
    if let Some(lit) = ts_string_literal(inner) {
        literals.push(lit);
        return true;
    }
    if is_open_string_tail(inner) && open_tail.is_none() {
        let sp = member.span();
        let Some(slice) = text.get(sp.start as usize..sp.end as usize) else { return false };
        let trimmed = slice.trim();
        if trimmed.is_empty() {
            return false;
        }
        *open_tail_leading = literals.is_empty();
        // Keep parenthesization if originally written `(string & {})`, or wrap bare `string & {}`
        // so `Helper | (string & {})` parses with unambiguous precedence.
        *open_tail = Some(if trimmed.starts_with('(') && trimmed.ends_with(')') { trimmed.to_string() } else { format!("({trimmed})") });
        return true;
    }
    false
}

fn ts_string_literal(ty: &TSType<'_>) -> Option<String> {
    let TSType::TSLiteralType(lit) = unwrap_parens_type(ty) else { return None };
    match &lit.literal {
        TSLiteral::StringLiteral(s) => s.value.as_str().map(str::to_owned),
        TSLiteral::TemplateLiteral(t) if t.expressions.is_empty() && t.quasis.len() == 1 => {
            t.quasis[0].value.cooked.as_ref().and_then(|c| c.as_str()).map(str::to_owned)
        }
        _ => None,
    }
}

/// Match autocomplete-preserving open string tails:
/// `(string & {})`, `string & Record<never, never>`, `string & NonNullable<unknown>`.
fn is_open_string_tail(ty: &TSType<'_>) -> bool {
    let TSType::TSIntersectionType(inter) = unwrap_parens_type(ty) else { return false };
    if inter.types.len() != 2 {
        return false;
    }
    let a = unwrap_parens_type(&inter.types[0]);
    let b = unwrap_parens_type(&inter.types[1]);
    (matches!(a, TSType::TSStringKeyword(_)) && is_empty_constraint_type(b))
        || (matches!(b, TSType::TSStringKeyword(_)) && is_empty_constraint_type(a))
}

fn is_empty_constraint_type(ty: &TSType<'_>) -> bool {
    match unwrap_parens_type(ty) {
        TSType::TSTypeLiteral(lit) => lit.members.is_empty(),
        TSType::TSTypeReference(r) => {
            let TSTypeName::IdentifierReference(id) = &r.type_name else { return false };
            let Some(args) = &r.type_arguments else { return false };
            match id.name.as_str() {
                "Record" => {
                    args.params.len() == 2
                        && matches!(unwrap_parens_type(&args.params[0]), TSType::TSNeverKeyword(_))
                        && matches!(unwrap_parens_type(&args.params[1]), TSType::TSNeverKeyword(_))
                }
                "NonNullable" => args.params.len() == 1 && matches!(unwrap_parens_type(&args.params[0]), TSType::TSUnknownKeyword(_)),
                _ => false,
            }
        }
        _ => false,
    }
}

fn unwrap_parens_type<'a>(mut ty: &'a TSType<'a>) -> &'a TSType<'a> {
    while let TSType::TSParenthesizedType(p) = ty {
        ty = &p.type_annotation;
    }
    ty
}

fn canonical_unique(literals: &[String]) -> Vec<String> {
    let mut set = BTreeSet::new();
    for lit in literals {
        set.insert(lit.clone());
    }
    set.into_iter().collect()
}
