//! Front-end Oxc extractor for repeated constant extension-matcher regular expressions
//! (`duplicate-regexp-language`).

use super::extract::ImportBindings;
use super::local::Cx;
use crate::model::{ExtensionMatcher, FileKind, RegExpConstDecl, RegExpLanguageFacts, RegExpTestCall};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrayExpressionElement, BinaryOperator, Declaration, ExportDefaultDeclarationKind, Expression, ImportOrExportKind,
    ModuleExportName, Program as AstProgram, Statement, VariableDeclarationKind,
};
use oxc_semantic::{NodeId, Semantic, SymbolId};
use oxc_span::GetSpan;
use std::collections::{BTreeMap, BTreeSet};

const MAX_CONST_EVAL_DEPTH: usize = 8;

struct ConstPiece<T> {
    value: T,
    stmt_span: (u32, u32),
    removable_helper: bool,
    deps: BTreeSet<SymbolId>,
}

struct ConstTables {
    strings: BTreeMap<SymbolId, ConstPiece<String>>,
    arrays: BTreeMap<SymbolId, ConstPiece<Vec<String>>>,
}

pub fn extract(cx: &Cx, bindings: &ImportBindings) -> RegExpLanguageFacts {
    if cx.kind != FileKind::Source {
        return RegExpLanguageFacts::default();
    }

    let ast = cx.semantic.nodes().program();
    let exported_syms = collect_exported_symbols(ast, cx.semantic);
    let tables = collect_const_tables(ast, cx.semantic, &exported_syms);

    let mut out = RegExpLanguageFacts {
        decls: Vec::new(),
        namespace_enumerated_imports: collect_enumerated_namespaces(cx, bindings),
        has_reflection_hazard: detect_reflection_hazard(cx),
    };

    let scoping = cx.semantic.scoping();
    let nodes = cx.semantic.nodes();

    for stmt in &ast.body {
        let Statement::VariableDeclaration(var_decl) = stmt else { continue };
        if var_decl.kind != VariableDeclarationKind::Const || var_decl.declare || var_decl.declarations.len() != 1 {
            continue;
        }
        let declarator = &var_decl.declarations[0];
        let Some(bid) = declarator.id.get_binding_identifier() else { continue };
        let Some(sym) = bid.symbol_id.get() else { continue };
        if scoping.symbol_scope_id(sym) != scoping.root_scope_id() || exported_syms.contains(&sym) {
            continue;
        }
        let Some(init) = declarator.init.as_ref() else { continue };

        let mut used_helpers = BTreeSet::new();
        let Some(matcher) = extract_matcher_from_expr(init, cx.semantic, &tables, &mut used_helpers) else {
            continue;
        };

        // Every resolved reference to this binding must be a boolean `.test(singleArg)` call.
        let mut test_calls = Vec::new();
        let mut all_boolean_tests = true;
        for reference in scoping.get_resolved_references(sym) {
            if reference.is_write() || reference.is_type() {
                all_boolean_tests = false;
                break;
            }
            let ref_node = nodes.get_node(reference.node_id());
            let ref_span = ref_node.span();
            let parent = nodes.parent_node(reference.node_id());
            let AstKind::StaticMemberExpression(mem) = parent.kind() else {
                all_boolean_tests = false;
                break;
            };
            if mem.optional || mem.object.span() != ref_span || mem.property.name.as_str() != "test" {
                all_boolean_tests = false;
                break;
            }
            let grand = nodes.parent_node(parent.id());
            let AstKind::CallExpression(call) = grand.kind() else {
                all_boolean_tests = false;
                break;
            };
            if call.optional || call.callee.span() != mem.span || call.type_arguments.is_some() || call.arguments.len() != 1 {
                all_boolean_tests = false;
                break;
            }
            let Some(arg_expr) = call.arguments[0].as_expression() else {
                all_boolean_tests = false;
                break;
            };
            let arg_span = arg_expr.span();
            test_calls.push(RegExpTestCall {
                receiver_span: (ref_span.start, ref_span.end),
                call_span: (call.span.start, call.span.end),
                arg_span: (arg_span.start, arg_span.end),
                in_type_assertion: is_inside_type_assertion(cx.semantic, grand.id()),
            });
        }

        if !all_boolean_tests || test_calls.is_empty() {
            continue;
        }
        test_calls.sort_by_key(|c| c.receiver_span.0);

        let stmt_span = (var_decl.span.start, var_decl.span.end);
        let helper_stmt_spans = collect_removable_helper_spans(cx.semantic, &tables, &used_helpers, stmt_span);

        out.decls.push(RegExpConstDecl {
            name: bid.name.to_string(),
            span: cx.span(declarator.span.start, declarator.span.end),
            decl_stmt_span: stmt_span,
            helper_stmt_spans,
            matcher,
            test_calls,
        });
    }

    out
}

/// Independently evaluate an exported top-level constant regex binding from a parsed AST.
/// Used by the independent DFA verifier on the rewritten leaf utility module.
pub(crate) fn extract_exported_const_matcher(ast: &AstProgram<'_>, semantic: &Semantic<'_>, export_name: &str) -> Option<ExtensionMatcher> {
    let exported_syms = collect_exported_symbols(ast, semantic);
    let tables = collect_const_tables(ast, semantic, &exported_syms);

    let mut local_by_export: BTreeMap<String, String> = BTreeMap::new();
    for stmt in &ast.body {
        match stmt {
            Statement::ExportDeclaration(exp) => {
                if let Declaration::VariableDeclaration(var_decl) = &exp.declaration
                    && var_decl.kind == VariableDeclarationKind::Const
                    && !var_decl.declare
                {
                    for d in &var_decl.declarations {
                        if let Some(bid) = d.id.get_binding_identifier()
                            && bid.name.as_str() == export_name
                            && let Some(init) = d.init.as_ref()
                        {
                            let mut used = BTreeSet::new();
                            return extract_matcher_from_expr(init, semantic, &tables, &mut used);
                        }
                    }
                }
            }
            Statement::ExportNamedDeclaration(exp) if exp.export_kind != ImportOrExportKind::Type => {
                for spec in &exp.specifiers {
                    if spec.export_kind != ImportOrExportKind::Type
                        && let (Some(local), Some(exported)) = (module_export_name(&spec.local), module_export_name(&spec.exported))
                    {
                        local_by_export.insert(exported, local);
                    }
                }
            }
            _ => {}
        }
    }

    let local_name = local_by_export.get(export_name)?;
    for stmt in &ast.body {
        if let Statement::VariableDeclaration(var_decl) = stmt
            && var_decl.kind == VariableDeclarationKind::Const
            && !var_decl.declare
        {
            for d in &var_decl.declarations {
                if let Some(bid) = d.id.get_binding_identifier()
                    && bid.name.as_str() == local_name
                    && let Some(init) = d.init.as_ref()
                {
                    let mut used = BTreeSet::new();
                    return extract_matcher_from_expr(init, semantic, &tables, &mut used);
                }
            }
        }
    }
    None
}

fn collect_exported_symbols(ast: &AstProgram<'_>, semantic: &Semantic<'_>) -> BTreeSet<SymbolId> {
    let mut exported = BTreeSet::new();
    let scoping = semantic.scoping();
    for stmt in &ast.body {
        match stmt {
            Statement::ExportDeclaration(exp) => {
                if let Declaration::VariableDeclaration(v) = &exp.declaration {
                    for d in &v.declarations {
                        if let Some(bid) = d.id.get_binding_identifier()
                            && let Some(sym) = bid.symbol_id.get()
                        {
                            exported.insert(sym);
                        }
                    }
                }
            }
            Statement::ExportNamedDeclaration(exp) => {
                for spec in &exp.specifiers {
                    if let ModuleExportName::IdentifierReference(id) = &spec.local
                        && let Some(rid) = id.reference_id.get()
                        && let Some(sym) = scoping.get_reference(rid).symbol_id()
                    {
                        exported.insert(sym);
                    }
                }
            }
            Statement::ExportDefaultDeclaration(exp) => {
                if let ExportDefaultDeclarationKind::Identifier(id) = &exp.declaration
                    && let Some(rid) = id.reference_id.get()
                    && let Some(sym) = scoping.get_reference(rid).symbol_id()
                {
                    exported.insert(sym);
                }
            }
            _ => {}
        }
    }
    exported
}

fn collect_const_tables(ast: &AstProgram<'_>, semantic: &Semantic<'_>, exported_syms: &BTreeSet<SymbolId>) -> ConstTables {
    let mut tables = ConstTables { strings: BTreeMap::new(), arrays: BTreeMap::new() };
    let scoping = semantic.scoping();

    // Fixed-point pass over top-level `const` string/array definitions so chained local pieces resolve.
    for _ in 0..4 {
        let mut changed = false;
        for stmt in &ast.body {
            let (var_decl, stmt_span, is_exported_stmt) = match stmt {
                Statement::VariableDeclaration(v) => (v.as_ref(), (v.span.start, v.span.end), false),
                Statement::ExportDeclaration(exp) => match &exp.declaration {
                    Declaration::VariableDeclaration(v) => (v.as_ref(), (exp.span.start, exp.span.end), true),
                    _ => continue,
                },
                _ => continue,
            };
            if var_decl.kind != VariableDeclarationKind::Const || var_decl.declare {
                continue;
            }
            let single = var_decl.declarations.len() == 1;
            for d in &var_decl.declarations {
                let Some(bid) = d.id.get_binding_identifier() else { continue };
                let Some(sym) = bid.symbol_id.get() else { continue };
                if scoping.symbol_scope_id(sym) != scoping.root_scope_id() {
                    continue;
                }
                if tables.strings.contains_key(&sym) || tables.arrays.contains_key(&sym) {
                    continue;
                }
                if scoping.get_resolved_references(sym).any(|r| r.is_write()) {
                    continue;
                }
                let Some(init) = d.init.as_ref() else { continue };
                let removable_helper = single && !is_exported_stmt && !exported_syms.contains(&sym);

                let mut deps = BTreeSet::new();
                if let Some(val) = eval_const_string(init, semantic, &tables, &mut deps, 0) {
                    tables.strings.insert(sym, ConstPiece { value: val, stmt_span, removable_helper, deps });
                    changed = true;
                    continue;
                }
                let mut arr_deps = BTreeSet::new();
                if let Some(items) = eval_const_string_array(init, semantic, &tables, &mut arr_deps, 0) {
                    tables.arrays.insert(sym, ConstPiece { value: items, stmt_span, removable_helper, deps: arr_deps });
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    tables
}

fn extract_matcher_from_expr(
    expr: &Expression<'_>,
    semantic: &Semantic<'_>,
    tables: &ConstTables,
    used_helpers: &mut BTreeSet<SymbolId>,
) -> Option<ExtensionMatcher> {
    match unwrap_parens(expr) {
        Expression::RegExpLiteral(re) => {
            let pattern = re.regex.pattern.text.as_str();
            let flags = re.regex.flags.to_string();
            ExtensionMatcher::parse(pattern, &flags)
        }
        Expression::NewExpression(ne) => {
            if ne.type_arguments.is_some() || !is_global_ident(&ne.callee, "RegExp", semantic) {
                return None;
            }
            extract_matcher_from_args(&ne.arguments, semantic, tables, used_helpers)
        }
        Expression::CallExpression(ce) => {
            if ce.optional || ce.type_arguments.is_some() || !is_global_ident(&ce.callee, "RegExp", semantic) {
                return None;
            }
            extract_matcher_from_args(&ce.arguments, semantic, tables, used_helpers)
        }
        _ => None,
    }
}

fn extract_matcher_from_args(
    args: &[Argument<'_>],
    semantic: &Semantic<'_>,
    tables: &ConstTables,
    used_helpers: &mut BTreeSet<SymbolId>,
) -> Option<ExtensionMatcher> {
    if args.is_empty() || args.len() > 2 {
        return None;
    }
    let pat_expr = args[0].as_expression()?;
    let pattern = eval_const_string(pat_expr, semantic, tables, used_helpers, 0)?;
    let flags = match args.get(1) {
        Some(arg) => eval_const_string(arg.as_expression()?, semantic, tables, used_helpers, 0)?,
        None => String::new(),
    };
    ExtensionMatcher::parse(&pattern, &flags)
}

fn eval_const_string(
    expr: &Expression<'_>,
    semantic: &Semantic<'_>,
    tables: &ConstTables,
    used_helpers: &mut BTreeSet<SymbolId>,
    depth: usize,
) -> Option<String> {
    if depth > MAX_CONST_EVAL_DEPTH {
        return None;
    }
    match unwrap_const_wrapper(expr) {
        Expression::StringLiteral(s) => s.value.as_str().map(str::to_owned),
        Expression::TemplateLiteral(t) => {
            let mut out = String::new();
            for (idx, quasi) in t.quasis.iter().enumerate() {
                let cooked = quasi.value.cooked.as_ref()?.as_str()?;
                out.push_str(cooked);
                if let Some(sub) = t.expressions.get(idx) {
                    out.push_str(&eval_const_string(sub, semantic, tables, used_helpers, depth + 1)?);
                }
            }
            Some(out)
        }
        Expression::TaggedTemplateExpression(tt) => {
            let Expression::StaticMemberExpression(mem) = unwrap_parens(&tt.tag) else { return None };
            if mem.optional || mem.property.name.as_str() != "raw" || !is_global_ident(&mem.object, "String", semantic) {
                return None;
            }
            let mut out = String::new();
            for (idx, quasi) in tt.quasi.quasis.iter().enumerate() {
                out.push_str(quasi.value.raw.as_str());
                if let Some(sub) = tt.quasi.expressions.get(idx) {
                    out.push_str(&eval_const_string(sub, semantic, tables, used_helpers, depth + 1)?);
                }
            }
            Some(out)
        }
        Expression::BinaryExpression(bin) if bin.operator == BinaryOperator::Addition => {
            let left = eval_const_string(&bin.left, semantic, tables, used_helpers, depth + 1)?;
            let right = eval_const_string(&bin.right, semantic, tables, used_helpers, depth + 1)?;
            Some(format!("{left}{right}"))
        }
        Expression::Identifier(id) => {
            let rid = id.reference_id.get()?;
            let sym = semantic.scoping().get_reference(rid).symbol_id()?;
            let piece = tables.strings.get(&sym)?;
            used_helpers.insert(sym);
            used_helpers.extend(piece.deps.iter().copied());
            Some(piece.value.clone())
        }
        Expression::CallExpression(call) => {
            if call.optional || call.type_arguments.is_some() || call.arguments.len() > 1 {
                return None;
            }
            let Expression::StaticMemberExpression(mem) = unwrap_parens(&call.callee) else { return None };
            if mem.optional || mem.property.name.as_str() != "join" {
                return None;
            }
            let items = eval_const_string_array(&mem.object, semantic, tables, used_helpers, depth + 1)?;
            let sep = match call.arguments.first() {
                Some(arg) => eval_const_string(arg.as_expression()?, semantic, tables, used_helpers, depth + 1)?,
                None => ",".to_string(),
            };
            Some(items.join(&sep))
        }
        _ => None,
    }
}

fn eval_const_string_array(
    expr: &Expression<'_>,
    semantic: &Semantic<'_>,
    tables: &ConstTables,
    used_helpers: &mut BTreeSet<SymbolId>,
    depth: usize,
) -> Option<Vec<String>> {
    if depth > MAX_CONST_EVAL_DEPTH {
        return None;
    }
    match unwrap_const_wrapper(expr) {
        Expression::ArrayExpression(arr) => {
            let mut items = Vec::with_capacity(arr.elements.len());
            for elem in &arr.elements {
                let ArrayExpressionElement::SpreadElement(_) = elem else {
                    let item_expr = elem.as_expression()?;
                    items.push(eval_const_string(item_expr, semantic, tables, used_helpers, depth + 1)?);
                    continue;
                };
                return None;
            }
            Some(items)
        }
        Expression::Identifier(id) => {
            let rid = id.reference_id.get()?;
            let sym = semantic.scoping().get_reference(rid).symbol_id()?;
            let piece = tables.arrays.get(&sym)?;
            used_helpers.insert(sym);
            used_helpers.extend(piece.deps.iter().copied());
            Some(piece.value.clone())
        }
        _ => None,
    }
}

/// Find private single-declarator local string/array helper statements whose ONLY references live
/// inside the regex declaration (or inside another exclusively-used helper of the same regex).
fn collect_removable_helper_spans(
    semantic: &Semantic<'_>,
    tables: &ConstTables,
    used_helpers: &BTreeSet<SymbolId>,
    regex_stmt_span: (u32, u32),
) -> Vec<(u32, u32)> {
    if used_helpers.is_empty() {
        return Vec::new();
    }
    let scoping = semantic.scoping();
    let nodes = semantic.nodes();

    // Start with all candidate removable helpers and iteratively drop any referenced outside the set.
    let mut keep: BTreeSet<SymbolId> = used_helpers
        .iter()
        .copied()
        .filter(|sym| {
            tables.strings.get(sym).is_some_and(|p| p.removable_helper) || tables.arrays.get(sym).is_some_and(|p| p.removable_helper)
        })
        .collect();

    loop {
        let mut allowed_spans: Vec<(u32, u32)> = vec![regex_stmt_span];
        for sym in &keep {
            if let Some(p) = tables.strings.get(sym) {
                allowed_spans.push(p.stmt_span);
            } else if let Some(p) = tables.arrays.get(sym) {
                allowed_spans.push(p.stmt_span);
            }
        }
        let mut dropped = Vec::new();
        for &sym in &keep {
            let used_outside = scoping.get_resolved_references(sym).any(|r| {
                let sp = nodes.get_node(r.node_id()).span();
                !allowed_spans.iter().any(|&(s, e)| s <= sp.start && sp.end <= e)
            });
            if used_outside {
                dropped.push(sym);
            }
        }
        if dropped.is_empty() {
            break;
        }
        for sym in dropped {
            keep.remove(&sym);
        }
    }

    let mut spans: Vec<(u32, u32)> = keep
        .iter()
        .filter_map(|sym| tables.strings.get(sym).map(|p| p.stmt_span).or_else(|| tables.arrays.get(sym).map(|p| p.stmt_span)))
        .collect();
    spans.sort_unstable();
    spans.dedup();
    spans
}

fn unwrap_parens<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    while let Expression::ParenthesizedExpression(p) = expr {
        expr = &p.expression;
    }
    expr
}

fn unwrap_const_wrapper<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(a) => expr = &a.expression,
            Expression::TSSatisfiesExpression(s) => expr = &s.expression,
            _ => return expr,
        }
    }
}

fn is_global_ident(expr: &Expression<'_>, name: &str, semantic: &Semantic<'_>) -> bool {
    let Expression::Identifier(id) = unwrap_parens(expr) else { return false };
    id.name.as_str() == name && id.reference_id.get().is_some_and(|rid| semantic.scoping().get_reference(rid).symbol_id().is_none())
}

fn is_inside_type_assertion(semantic: &Semantic<'_>, mut node_id: NodeId) -> bool {
    let nodes = semantic.nodes();
    loop {
        let parent = nodes.parent_node(node_id);
        if parent.id() == node_id {
            return false;
        }
        match parent.kind() {
            AstKind::TSAsExpression(_) | AstKind::TSTypeAssertion(_) => return true,
            AstKind::Function(_) | AstKind::ArrowFunctionExpression(_) | AstKind::Program(_) => return false,
            _ => node_id = parent.id(),
        }
    }
}

fn module_export_name(name: &ModuleExportName<'_>) -> Option<String> {
    match name {
        ModuleExportName::IdentifierName(id) => Some(id.name.to_string()),
        ModuleExportName::IdentifierReference(id) => Some(id.name.to_string()),
        ModuleExportName::StringLiteral(s) => s.value.as_str().map(str::to_owned),
    }
}

/// Record import indices whose namespace binding (`import * as ns`) is enumerated, spread,
/// dynamically indexed, or otherwise escapes as a value.
fn collect_enumerated_namespaces(cx: &Cx, bindings: &ImportBindings) -> Vec<usize> {
    let mut enumerated = BTreeSet::new();
    let scoping = cx.semantic.scoping();
    let nodes = cx.semantic.nodes();
    for (&sym_id, &(import_index, ref imported_name)) in bindings {
        if imported_name != "*" {
            continue;
        }
        for reference in scoping.get_resolved_references(sym_id) {
            if reference.is_type() {
                continue;
            }
            let parent_id = nodes.parent_id(reference.node_id());
            let safe_static_read = match nodes.get_node(parent_id).kind() {
                AstKind::StaticMemberExpression(mem) => mem.object.span() == nodes.get_node(reference.node_id()).span(),
                _ => false,
            };
            if !safe_static_read {
                enumerated.insert(import_index);
                break;
            }
        }
    }
    enumerated.into_iter().collect()
}

/// Detect dynamic reflection or built-in `RegExp` prototype patching hazards in this file.
fn detect_reflection_hazard(cx: &Cx) -> bool {
    for node in cx.nodes() {
        match node.kind() {
            AstKind::WithStatement(_) => return true,
            AstKind::CallExpression(call) => {
                if let Expression::Identifier(id) = call.callee.get_inner_expression()
                    && id.name.as_str() == "eval"
                {
                    return true;
                }
            }
            AstKind::AssignmentExpression(assign) => {
                if let Some(mem) = assign.left.as_simple_assignment_target().and_then(|t| t.as_member_expression())
                    && matches!(
                        mem.object().get_inner_expression(),
                        Expression::StaticMemberExpression(inner)
                            if inner.property.name.as_str() == "prototype"
                                && matches!(inner.object.get_inner_expression(), Expression::Identifier(id) if id.name.as_str() == "RegExp")
                    )
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}
