//! Front-end Oxc AST + semantic extractor for retried-transaction eager snapshot consolidation
//! (`retry_snapshot`).
//!
//! Extracts both eager (safe to consolidate) and lazy (unrepaired — blocks equivalence refactoring)
//! transactional collection constructors and batch-update sites, resolving namespace imports,
//! transactional cell type names, and alpha-equivalent same-file converters with zero hardcoded
//! user or repository identifier names.

use super::local::{Cx, LineIndex};
use crate::model::{FileKind, RetryBatchUpdateSite, RetryCtorSite, RetrySnapshotFacts};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    ArrowFunctionBody, ArrowFunctionExpression, Declaration, Expression, FormalParameter, ImportDeclarationSpecifier, ImportOrExportKind,
    Program as AstProgram, Statement, TSTupleElement, TSType, TSTypeName, VariableDeclarationKind,
};
use oxc_semantic::{Semantic, SymbolId};
use oxc_span::{GetSpan, Span};
use std::collections::BTreeMap;

pub fn extract(cx: &Cx) -> RetrySnapshotFacts {
    if cx.kind != FileKind::Source {
        return RetrySnapshotFacts::default();
    }
    let text = cx.text();
    if !text.contains("Iterable<") {
        return RetrySnapshotFacts::default();
    }
    extract_from_ast(cx.semantic, text)
}

/// Parse-table extraction used both by `front::extract` and by the independent symbolic
/// equivalence verifier in `src/front/rewrite/retry_snapshot.rs`.
pub(crate) fn extract_from_ast(semantic: &Semantic<'_>, source: &str) -> RetrySnapshotFacts {
    let ast = semantic.nodes().program();
    if has_hazard(semantic) {
        return RetrySnapshotFacts { constructors: Vec::new(), batch_updates: Vec::new(), lazy_sites: 0, has_hazard: true };
    }

    let lines = LineIndex::new(source);
    let ns_imports = collect_namespace_imports(ast);
    let cell_types = collect_ns_generic_types(semantic, &ns_imports);
    let converters = collect_same_file_converters(ast, source);

    let mut constructors = Vec::new();
    let mut batch_updates = Vec::new();
    let mut lazy_sites = 0usize;

    for node in semantic.nodes().iter() {
        let AstKind::ArrowFunctionExpression(arrow) = node.kind() else { continue };
        inspect_arrow(
            arrow,
            source,
            &lines,
            semantic,
            &ns_imports,
            &cell_types,
            &converters,
            &mut constructors,
            &mut batch_updates,
            &mut lazy_sites,
        );
    }

    RetrySnapshotFacts { constructors, batch_updates, lazy_sites, has_hazard: false }
}

/// Normalize whitespace and alpha-rename one identifier token to `@0` for converter body matching.
pub(crate) fn alpha_normalize_expr(raw: &str, param_name: &str) -> String {
    let replaced = replace_ident_token(raw, param_name, "@0");
    compact_ws(&replaced)
}

/// Compact all whitespace out of a source snippet.
pub(crate) fn compact_ws(raw: &str) -> String {
    raw.split_whitespace().collect()
}

/// Replace whole-word identifier occurrences of `from` with `to`.
pub(crate) fn replace_ident_token(text: &str, from: &str, to: &str) -> String {
    if from.is_empty() {
        return text.to_string();
    }
    let bytes = text.as_bytes();
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'$';
    let mut out = String::with_capacity(text.len());
    let mut last = 0usize;
    for (idx, _) in text.match_indices(from) {
        if idx < last {
            continue;
        }
        let left_ok = idx == 0 || !is_id(bytes[idx - 1]);
        let right = idx + from.len();
        let right_ok = right == bytes.len() || !is_id(bytes[right]);
        if left_ok && right_ok {
            out.push_str(&text[last..idx]);
            out.push_str(to);
            last = right;
        }
    }
    out.push_str(&text[last..]);
    out
}

/// Count whole-word identifier occurrences of `ident` in `text`.
pub(crate) fn count_ident_token(text: &str, ident: &str) -> usize {
    if ident.is_empty() {
        return 0;
    }
    let bytes = text.as_bytes();
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'$';
    let mut count = 0usize;
    let mut last = 0usize;
    for (idx, _) in text.match_indices(ident) {
        if idx < last {
            continue;
        }
        let left_ok = idx == 0 || !is_id(bytes[idx - 1]);
        let right = idx + ident.len();
        let right_ok = right == bytes.len() || !is_id(bytes[right]);
        if left_ok && right_ok {
            count += 1;
            last = right;
        }
    }
    count
}

#[inline]
fn span_contains(outer: Span, inner: Span) -> bool {
    inner.start >= outer.start && inner.end <= outer.end
}

fn has_hazard(semantic: &Semantic<'_>) -> bool {
    for node in semantic.nodes().iter() {
        match node.kind() {
            AstKind::WithStatement(_) => return true,
            AstKind::CallExpression(call) => {
                if let Expression::Identifier(id) = unwrap_parens(&call.callee)
                    && id.name.as_str() == "eval"
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    for sym_id in semantic.scoping().symbol_ids() {
        let name = semantic.scoping().symbol_name(sym_id);
        if matches!(name, "Array" | "Symbol" | "Iterable") {
            let flags = semantic.scoping().symbol_flags(sym_id);
            if !flags.is_ambient() && !flags.is_interface() && !flags.is_type_alias() {
                return true;
            }
        }
    }
    false
}

fn collect_namespace_imports(ast: &AstProgram<'_>) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for stmt in &ast.body {
        let Statement::ImportDeclaration(decl) = stmt else { continue };
        if decl.import_kind == ImportOrExportKind::Type {
            continue;
        }
        let Some(spec) = decl.source.value.as_str() else { continue };
        if !spec.starts_with("./") && !spec.starts_with("../") {
            continue;
        }
        let Some(specifiers) = decl.specifiers.as_ref() else { continue };
        for s in specifiers {
            if let ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) = s {
                out.insert(ns.local.name.to_string(), spec.to_string());
            }
        }
    }
    out
}

fn collect_ns_generic_types(semantic: &Semantic<'_>, ns_imports: &BTreeMap<String, String>) -> BTreeMap<String, String> {
    let mut found = BTreeMap::new();
    for node in semantic.nodes().iter() {
        let AstKind::TSTypeReference(tr) = node.kind() else { continue };
        if tr.type_arguments.is_some()
            && let TSTypeName::QualifiedName(q) = &tr.type_name
            && let TSTypeName::IdentifierReference(left) = &q.left
            && ns_imports.contains_key(left.name.as_str())
        {
            found.entry(left.name.to_string()).or_insert_with(|| q.right.name.to_string());
        }
    }
    found
}

#[derive(Clone, Debug)]
pub(crate) struct SameFileConverter {
    pub name: String,
    pub body_alpha: String,
}

pub(crate) fn collect_same_file_converters(ast: &AstProgram<'_>, source: &str) -> Vec<SameFileConverter> {
    let mut out = Vec::new();
    for stmt in &ast.body {
        let vd = match stmt {
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::VariableDeclaration(vd) => vd.as_ref(),
                _ => continue,
            },
            Statement::VariableDeclaration(vd) => vd.as_ref(),
            _ => continue,
        };
        for d in &vd.declarations {
            let Some(bid) = d.id.get_binding_identifier() else { continue };
            let Some(init) = d.init.as_ref() else { continue };
            let Expression::ArrowFunctionExpression(arrow) = unwrap_parens(init) else { continue };
            if arrow.params.items.len() != 1 || arrow.params.rest.is_some() {
                continue;
            }
            let param = &arrow.params.items[0];
            if classify_iterable_param(param).is_some() {
                continue;
            }
            let Some(pbid) = param.pattern.get_binding_identifier() else { continue };
            let Some(body_expr) = arrow_single_expr(arrow) else { continue };
            let body_raw = source.get(body_expr.span().start as usize..body_expr.span().end as usize).unwrap_or("");
            if !body_raw.contains("yield*") {
                continue;
            }
            out.push(SameFileConverter { name: bid.name.to_string(), body_alpha: alpha_normalize_expr(body_raw, pbid.name.as_str()) });
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn inspect_arrow(
    arrow: &ArrowFunctionExpression<'_>,
    source: &str,
    lines: &LineIndex<'_>,
    semantic: &Semantic<'_>,
    ns_imports: &BTreeMap<String, String>,
    cell_types: &BTreeMap<String, String>,
    converters: &[SameFileConverter],
    constructors: &mut Vec<RetryCtorSite>,
    batch_updates: &mut Vec<RetryBatchUpdateSite>,
    lazy_sites: &mut usize,
) {
    let Some((param_sym, _param_name, is_pair)) = find_iterable_param(arrow) else {
        return;
    };

    let arrow_span = (arrow.span.start, arrow.span.end);
    let Some(sig_prefix) = extract_arrow_sig_prefix(source, arrow) else {
        return;
    };
    let span = lines.span(arrow.span.start, arrow.span.end);

    if let ArrowFunctionBody::FunctionBody(body) = &arrow.body
        && body.statements.len() == 2
        && let Statement::VariableDeclaration(vd) = &body.statements[0]
        && vd.kind == VariableDeclarationKind::Const
        && vd.declarations.len() == 1
        && let Some(local_bid) = vd.declarations[0].id.get_binding_identifier()
        && let Some(local_sym) = local_bid.symbol_id.get()
        && let Some(prep_init) = vd.declarations[0].init.as_ref()
        && let Statement::ReturnStatement(ret) = &body.statements[1]
        && let Some(tail_expr) = ret.argument.as_ref()
    {
        let local_var = local_bid.name.to_string();
        let prep_raw = slice_span(source, prep_init.span()).trim().to_string();
        let tail_raw = slice_span(source, tail_expr.span()).trim().to_string();

        if is_suspended_gen_call(tail_expr, semantic)
            && !span_references_sym(tail_expr.span(), param_sym, semantic)
            && span_references_sym(tail_expr.span(), local_sym, semantic)
            && is_collection_from_iterable_call(prep_init, param_sym, semantic)
        {
            let tail_alpha = alpha_normalize_expr(&tail_raw, &local_var);
            let matches: Vec<&SameFileConverter> = converters.iter().filter(|c| c.body_alpha == tail_alpha).collect();
            let delegate_converter = if matches.len() == 1 { Some(matches[0].name.clone()) } else { None };
            constructors.push(RetryCtorSite {
                span,
                arrow_span,
                sig_prefix,
                local_var,
                prep_expr: prep_raw,
                tail_expr: tail_raw,
                delegate_converter,
                is_eager: true,
                is_pair,
            });
            return;
        }

        if let Some(is_sorted) = match_array_from_prep(prep_init, param_sym, semantic)
            && let Some((ns, member, ref_expr, state_param, cb_body, cb_expr)) = match_ns_update_call(tail_expr, source)
            && !span_references_sym(cb_expr.span(), param_sym, semantic)
            && span_references_sym(cb_expr.span(), local_sym, semantic)
            && let Some(import_spec) = ns_imports.get(&ns)
            && let Some(cell_type_name) = cell_types.get(&ns)
        {
            let uses = count_ident_token(&cb_body, &local_var);
            batch_updates.push(RetryBatchUpdateSite {
                span,
                arrow_span,
                sig_prefix,
                local_var,
                prep_expr: prep_raw,
                update_ns: ns,
                update_member: member,
                update_import_spec: import_spec.clone(),
                cell_type_name: cell_type_name.clone(),
                ref_expr,
                state_param,
                callback_body: cb_body,
                local_var_uses_in_body: uses,
                is_eager: true,
                is_sorted,
                is_pair,
            });
            return;
        }
    }

    if let Some(ret_expr) = arrow_single_expr(arrow) {
        if is_suspended_gen_call(ret_expr, semantic) && span_references_sym(ret_expr.span(), param_sym, semantic) {
            *lazy_sites += 1;
            return;
        }
        if let Some((ns, _member, _ref_expr, _state_param, _cb_body, cb_expr)) = match_ns_update_call(ret_expr, source)
            && ns_imports.contains_key(&ns)
            && span_references_sym(cb_expr.span(), param_sym, semantic)
        {
            *lazy_sites += 1;
        }
    }
}

fn slice_span(source: &str, span: Span) -> &str {
    source.get(span.start as usize..span.end as usize).unwrap_or("")
}

pub(crate) fn extract_arrow_sig_prefix(source: &str, arrow: &ArrowFunctionExpression<'_>) -> Option<String> {
    let start = arrow.span.start as usize;
    let body_start = arrow.body.span().start as usize;
    let header = source.get(start..body_start)?;
    let arrow_pos = header.rfind("=>")?;
    Some(header[..arrow_pos + 2].to_string())
}

fn find_iterable_param(arrow: &ArrowFunctionExpression<'_>) -> Option<(SymbolId, String, bool)> {
    for p in &arrow.params.items {
        if let Some(is_pair) = classify_iterable_param(p)
            && let Some(bid) = p.pattern.get_binding_identifier()
            && let Some(sym) = bid.symbol_id.get()
        {
            return Some((sym, bid.name.to_string(), is_pair));
        }
    }
    None
}

fn classify_iterable_param(param: &FormalParameter<'_>) -> Option<bool> {
    let ann = param.type_annotation.as_ref()?;
    classify_iterable_type(&ann.type_annotation)
}

fn classify_iterable_type(ty: &TSType<'_>) -> Option<bool> {
    match ty {
        TSType::TSParenthesizedType(p) => classify_iterable_type(&p.type_annotation),
        TSType::TSTypeOperatorType(op) => classify_iterable_type(&op.type_annotation),
        TSType::TSTypeReference(tr) => {
            let name = match &tr.type_name {
                TSTypeName::IdentifierReference(id) => id.name.as_str(),
                TSTypeName::QualifiedName(q) => q.right.name.as_str(),
                TSTypeName::ThisExpression(_) => return None,
            };
            if name != "Iterable" {
                return None;
            }
            let is_pair = tr.type_arguments.as_ref().and_then(|a| a.params.first()).is_some_and(is_pair_tuple);
            Some(is_pair)
        }
        _ => None,
    }
}

fn is_pair_tuple(ty: &TSType<'_>) -> bool {
    match ty {
        TSType::TSParenthesizedType(p) => is_pair_tuple(&p.type_annotation),
        TSType::TSTypeOperatorType(op) => is_pair_tuple(&op.type_annotation),
        TSType::TSTupleType(t) => t.element_types.iter().filter(|e| !matches!(e, TSTupleElement::TSRestType(_))).count() == 2,
        _ => false,
    }
}

fn unwrap_parens<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    while let Expression::ParenthesizedExpression(p) = expr {
        expr = &p.expression;
    }
    expr
}

fn arrow_single_expr<'a>(arrow: &'a ArrowFunctionExpression<'a>) -> Option<&'a Expression<'a>> {
    match &arrow.body {
        ArrowFunctionBody::FunctionBody(b) => {
            if b.statements.len() == 1
                && let Statement::ReturnStatement(ret) = &b.statements[0]
            {
                return ret.argument.as_ref();
            }
            None
        }
        other => other.as_expression(),
    }
}

fn is_suspended_gen_call(expr: &Expression<'_>, semantic: &Semantic<'_>) -> bool {
    let Expression::CallExpression(call) = unwrap_parens(expr) else {
        return false;
    };
    call.arguments.iter().any(|arg| {
        arg.as_expression().is_some_and(|e| {
            let Expression::FunctionExpression(f) = unwrap_parens(e) else { return false };
            f.generator && f.body.as_ref().is_some_and(|b| span_has_yield_star(b.span, semantic))
        })
    })
}

fn span_has_yield_star(span: Span, semantic: &Semantic<'_>) -> bool {
    for node in semantic.nodes().iter() {
        if let AstKind::YieldExpression(y) = node.kind()
            && y.delegate
            && span_contains(span, y.span)
        {
            return true;
        }
    }
    false
}

fn is_collection_from_iterable_call(expr: &Expression<'_>, param_sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    let Expression::CallExpression(call) = unwrap_parens(expr) else {
        return false;
    };
    let Expression::StaticMemberExpression(mem) = unwrap_parens(&call.callee) else {
        return false;
    };
    if let Expression::Identifier(obj) = unwrap_parens(&mem.object)
        && obj.name.as_str() == "Array"
        && mem.property.name.as_str() == "from"
    {
        return false;
    }
    call.arguments.len() == 1 && call.arguments[0].as_expression().is_some_and(|e| expr_is_sym(e, param_sym, semantic))
}

fn match_array_from_prep(expr: &Expression<'_>, param_sym: SymbolId, semantic: &Semantic<'_>) -> Option<bool> {
    let Expression::CallExpression(call) = unwrap_parens(expr) else {
        return None;
    };
    let Expression::StaticMemberExpression(mem) = unwrap_parens(&call.callee) else {
        return None;
    };
    if mem.property.name.as_str() == "sort" {
        if match_array_from_prep(&mem.object, param_sym, semantic) == Some(false) {
            return Some(true);
        }
        return None;
    }
    if mem.property.name.as_str() == "from"
        && let Expression::Identifier(obj) = unwrap_parens(&mem.object)
        && obj.name.as_str() == "Array"
        && call.arguments.len() == 1
        && call.arguments[0].as_expression().is_some_and(|e| expr_is_sym(e, param_sym, semantic))
    {
        return Some(false);
    }
    None
}

fn match_ns_update_call<'a>(
    expr: &'a Expression<'a>,
    source: &str,
) -> Option<(String, String, String, String, String, &'a Expression<'a>)> {
    let Expression::CallExpression(call) = unwrap_parens(expr) else {
        return None;
    };
    if call.arguments.len() != 2 {
        return None;
    }
    let Expression::StaticMemberExpression(mem) = unwrap_parens(&call.callee) else {
        return None;
    };
    let Expression::Identifier(ns) = unwrap_parens(&mem.object) else {
        return None;
    };
    let ref_arg = call.arguments[0].as_expression()?;
    let cb_arg = call.arguments[1].as_expression()?;
    let Expression::ArrowFunctionExpression(cb) = unwrap_parens(cb_arg) else {
        return None;
    };
    if cb.params.items.len() != 1 || cb.params.rest.is_some() {
        return None;
    }
    let state_param = cb.params.items[0].pattern.get_binding_identifier()?.name.to_string();
    let cb_body_expr = arrow_single_expr(cb)?;
    let ref_expr = slice_span(source, ref_arg.span()).trim().to_string();
    let cb_body = slice_span(source, cb_body_expr.span()).trim().to_string();
    Some((ns.name.to_string(), mem.property.name.to_string(), ref_expr, state_param, cb_body, cb_body_expr))
}

fn expr_is_sym(expr: &Expression<'_>, sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    let Expression::Identifier(id) = unwrap_parens(expr) else {
        return false;
    };
    id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id()) == Some(sym)
}

fn span_references_sym(span: Span, sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    for reference in semantic.scoping().get_resolved_references(sym) {
        let ref_span = semantic.nodes().kind(reference.node_id()).span();
        if span_contains(span, ref_span) {
            return true;
        }
    }
    false
}
