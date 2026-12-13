//! Semantic AST rewrite synthesis for S5:CleanArchitecture (+ anti-unification + N01/N03/N08/N09).

use super::{
    FileRewriteCx, RewriteCandidate, TextReplacement, contains_ident, fresh_ident, header_insert_offset, line_indent, newline,
    statement_deletion_bounds, valid_after_edits,
};
use crate::finding::Span;
use crate::front::local::{LineIndex, key_name};
use crate::model::{FileId, MachineKind, OracleType, RepoPath, SlotDomain, StateMachine, TyTag};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentTarget, ClassElement, Declaration, Expression, FormalParameters, ImportDeclarationSpecifier,
    ImportOrExportKind, MethodDefinitionKind, ModuleExportName, ObjectPropertyKind, PropertyKey, Statement, TSAccessibility, TSSignature,
    TSType, TSTypeName, VariableDeclarationKind,
};
use oxc_semantic::{Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, Span as OxcSpan};
use oxc_syntax::operator::{AssignmentOperator, BinaryOperator, UnaryOperator};
use std::collections::{BTreeMap, BTreeSet};

/// Parse one file and build its Oxc `Semantic` table with AST nodes enabled.
fn with_nodes<R>(path: &RepoPath, text: &str, f: impl for<'a> FnOnce(&oxc_ast::ast::Program<'a>, &Semantic<'a>) -> R) -> Option<R> {
    let allocator = Allocator::default();
    let parsed = crate::front::parse(&allocator, path, text);
    if !parsed.diagnostics.is_empty() {
        return None;
    }
    let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
    Some(f(&parsed.program, &semantic))
}

fn valid_file_edits(cx: &FileRewriteCx<'_>, edits: &[TextReplacement]) -> bool {
    let raw: Vec<(u32, u32, &str)> = edits.iter().filter(|e| e.file == cx.file).map(|e| (e.start, e.end, e.text.as_str())).collect();
    if raw.is_empty() {
        return true;
    }
    valid_after_edits(cx.path, cx.text, &raw)
}

fn rep(file: FileId, start: u32, end: u32, text: impl Into<String>) -> TextReplacement {
    TextReplacement { file, start, end, text: text.into() }
}

fn quote_char(src: &str, span: OxcSpan) -> char {
    src.get(span.start as usize..span.end as usize).and_then(|s| s.chars().next()).filter(|c| matches!(c, '\'' | '"')).unwrap_or('\'')
}

fn to_pascal(raw: &str) -> String {
    let mut out = String::new();
    for part in raw.split(|c: char| !c.is_ascii_alphanumeric()) {
        if part.is_empty() {
            continue;
        }
        let all_upper = part.chars().all(|c| !c.is_ascii_lowercase());
        let mut chars = part.chars();
        if let Some(first) = chars.next() {
            out.push(first.to_ascii_uppercase());
            if all_upper {
                for c in chars {
                    out.push(c.to_ascii_lowercase());
                }
            } else {
                out.extend(chars);
            }
        }
    }
    if out.is_empty() { "Shared".to_string() } else { out }
}

fn to_camel(raw: &str) -> String {
    let p = to_pascal(raw);
    let mut chars = p.chars();
    match chars.next() {
        Some(first) => first.to_ascii_lowercase().to_string() + chars.as_str(),
        None => "shared".to_string(),
    }
}

fn oracle_to_ts(oracle: &OracleType) -> Option<String> {
    if oracle.tag == TyTag::Unknown {
        return None;
    }
    let base = match oracle.tag {
        TyTag::Bool => "boolean",
        TyTag::Number => "number",
        TyTag::BigInt => "bigint",
        TyTag::String => "string",
        TyTag::Symbol => "symbol",
        TyTag::Null => return Some("null".to_string()),
        TyTag::Undefined => return Some("undefined".to_string()),
        TyTag::Regex => "RegExp",
        TyTag::Date => "Date",
        TyTag::Error => "Error",
        TyTag::Array => "unknown[]",
        TyTag::Map => "Map<unknown, unknown>",
        TyTag::Set => "Set<unknown>",
        TyTag::Promise => "Promise<unknown>",
        TyTag::PlainObject => "Record<string, unknown>",
        _ => return None,
    };
    Some(match oracle.nullability {
        crate::model::Nullability::NonNull => base.to_string(),
        crate::model::Nullability::NullOnly => format!("{base} | null"),
        crate::model::Nullability::MaybeUndefined => format!("{base} | undefined"),
        crate::model::Nullability::Nullable => format!("{base} | null | undefined"),
    })
}

fn literal_expr_ts_type(expr: &Expression<'_>) -> Option<&'static str> {
    match expr.get_inner_expression() {
        Expression::StringLiteral(_) | Expression::TemplateLiteral(_) => Some("string"),
        Expression::NumericLiteral(_) => Some("number"),
        Expression::BooleanLiteral(_) => Some("boolean"),
        Expression::BigIntLiteral(_) => Some("bigint"),
        Expression::NullLiteral(_) => Some("null"),
        Expression::Identifier(id) if id.name == "undefined" => Some("undefined"),
        Expression::UnaryExpression(u) if matches!(u.operator, UnaryOperator::UnaryNegation | UnaryOperator::UnaryPlus) => {
            matches!(u.argument.get_inner_expression(), Expression::NumericLiteral(_)).then_some("number")
        }
        _ => None,
    }
}

// ============================================================================
// 1. Type-only import / export demotion (BreakCycle / tangle / layer-inversion / type-only-import-export-leak)
// ============================================================================

/// Demote a static value `import` or `export ... from` statement (or selected specifiers within it)
/// to `import type` / `export type` (or inline `type Foo`).
pub fn demote_import_type(
    cx: &FileRewriteCx<'_>,
    import_span: Span,
    type_only_names: &[String],
    all_type_only: bool,
    strategy: &'static str,
) -> Option<RewriteCandidate> {
    let type_set: BTreeSet<&str> = type_only_names.iter().map(String::as_str).collect();
    let nl = newline(cx.text);
    let result = with_nodes(cx.path, cx.text, |prog, _| {
        for stmt in &prog.body {
            match stmt {
                Statement::ImportDeclaration(decl) if decl.source.span.start == import_span.start => {
                    if decl.import_kind == ImportOrExportKind::Type {
                        return None;
                    }
                    let specifiers = decl.specifiers.as_ref()?;
                    if specifiers.is_empty() {
                        return None;
                    }
                    let src_text = decl.source.span.source_text(cx.text);
                    let semi = if decl.span.source_text(cx.text).trim_end().ends_with(';') { ";" } else { "" };
                    let has_default = specifiers.iter().any(|s| matches!(s, ImportDeclarationSpecifier::ImportDefaultSpecifier(_)));
                    let has_named = specifiers.iter().any(|s| matches!(s, ImportDeclarationSpecifier::ImportSpecifier(_)));
                    let replacement = if all_type_only {
                        if has_default && has_named {
                            let indent = line_indent(cx.text, decl.span.start as usize);
                            let mut def_name = String::new();
                            let mut named_parts = Vec::new();
                            for s in specifiers {
                                match s {
                                    ImportDeclarationSpecifier::ImportDefaultSpecifier(d) => def_name = d.local.name.to_string(),
                                    ImportDeclarationSpecifier::ImportSpecifier(n) => {
                                        let imp = n.imported.name();
                                        let loc = n.local.name.as_str();
                                        if imp == loc {
                                            named_parts.push(imp.to_string());
                                        } else {
                                            named_parts.push(format!("{imp} as {loc}"));
                                        }
                                    }
                                    ImportDeclarationSpecifier::ImportNamespaceSpecifier(_) => return None,
                                }
                            }
                            format!(
                                "import type {def_name} from {src_text}{semi}{nl}{indent}import type {{ {} }} from {src_text}{semi}",
                                named_parts.join(", ")
                            )
                        } else {
                            let raw = decl.span.source_text(cx.text);
                            let rest = raw.strip_prefix("import")?;
                            format!("import type{rest}")
                        }
                    } else {
                        if type_set.is_empty() {
                            return None;
                        }
                        let mut changed = false;
                        let mut default_part: Option<String> = None;
                        let mut default_is_type = false;
                        let mut named_parts = Vec::new();
                        for s in specifiers {
                            match s {
                                ImportDeclarationSpecifier::ImportDefaultSpecifier(d) => {
                                    default_part = Some(d.local.name.to_string());
                                    if type_set.contains("default") || type_set.contains(d.local.name.as_str()) {
                                        default_is_type = true;
                                        changed = true;
                                    }
                                }
                                ImportDeclarationSpecifier::ImportSpecifier(n) => {
                                    let imp = n.imported.name().as_str();
                                    let loc = n.local.name.as_str();
                                    let already_type = n.import_kind == ImportOrExportKind::Type;
                                    let make_type = already_type || type_set.contains(imp) || type_set.contains(loc);
                                    if make_type && !already_type {
                                        changed = true;
                                    }
                                    let prefix = if make_type { "type " } else { "" };
                                    if imp == loc {
                                        named_parts.push(format!("{prefix}{imp}"));
                                    } else {
                                        named_parts.push(format!("{prefix}{imp} as {loc}"));
                                    }
                                }
                                ImportDeclarationSpecifier::ImportNamespaceSpecifier(_) => return None,
                            }
                        }
                        if !changed {
                            return None;
                        }
                        let indent = line_indent(cx.text, decl.span.start as usize);
                        match (default_part, default_is_type, named_parts.is_empty()) {
                            (Some(def), true, false) => format!(
                                "import type {def} from {src_text}{semi}{nl}{indent}import {{ {} }} from {src_text}{semi}",
                                named_parts.join(", ")
                            ),
                            (Some(def), true, true) => format!("import type {def} from {src_text}{semi}"),
                            (Some(def), false, false) => format!("import {def}, {{ {} }} from {src_text}{semi}", named_parts.join(", ")),
                            (None, _, false) => format!("import {{ {} }} from {src_text}{semi}", named_parts.join(", ")),
                            _ => return None,
                        }
                    };
                    return Some((decl.span.start, decl.span.end, replacement, decl.source.value.as_str()?.to_string()));
                }
                Statement::ExportFromDeclaration(decl)
                    if decl.source.span.start == import_span.start && decl.export_kind != ImportOrExportKind::Type && all_type_only =>
                {
                    let raw = decl.span.source_text(cx.text);
                    let rest = raw.strip_prefix("export")?;
                    return Some((decl.span.start, decl.span.end, format!("export type{rest}"), decl.source.value.as_str()?.to_string()));
                }
                _ => {}
            }
        }
        None
    })??;
    let (start, end, replacement, spec) = result;
    let edits = vec![rep(cx.file, start, end, replacement)];
    if !valid_file_edits(cx, &edits) {
        return None;
    }
    Some(RewriteCandidate {
        strategy,
        step: format!("convert `{spec}` import in {} to `import type`", cx.path),
        edits,
        text: None,
        cascading: true,
    })
}

// ============================================================================
// 2. Self-import removal (`self-import`)
// ============================================================================

pub fn remove_self_import(cx: &FileRewriteCx<'_>, import_span: Span) -> Option<RewriteCandidate> {
    let edits = with_nodes(cx.path, cx.text, |prog, sem| {
        let mut decl_names: BTreeSet<String> = BTreeSet::new();
        for stmt in &prog.body {
            collect_top_level_binding_names(stmt, &mut decl_names);
        }
        for stmt in &prog.body {
            let Statement::ImportDeclaration(decl) = stmt else { continue };
            if decl.source.span.start != import_span.start {
                continue;
            }
            let (del_start, del_end) = statement_deletion_bounds(cx.text, decl.span.start as usize, decl.span.end as usize);
            let mut edits = vec![rep(cx.file, del_start as u32, del_end as u32, "")];
            if let Some(specifiers) = &decl.specifiers {
                for spec in specifiers {
                    match spec {
                        ImportDeclarationSpecifier::ImportSpecifier(s) => {
                            let imp = s.imported.name().as_str();
                            let loc = s.local.name.as_str();
                            if !decl_names.contains(imp) {
                                return None;
                            }
                            if imp != loc {
                                let sym = s.local.symbol_id.get()?;
                                for r in sem.scoping().get_resolved_references(sym) {
                                    let sp = sem.nodes().kind(r.node_id()).span();
                                    edits.push(rep(cx.file, sp.start, sp.end, imp));
                                }
                            }
                        }
                        ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) => {
                            let sym = ns.local.symbol_id.get()?;
                            for r in sem.scoping().get_resolved_references(sym) {
                                let parent = sem.nodes().parent_kind(r.node_id());
                                let AstKind::StaticMemberExpression(m) = parent else { return None };
                                if !decl_names.contains(m.property.name.as_str()) {
                                    return None;
                                }
                                edits.push(rep(cx.file, m.span.start, m.span.end, m.property.name.as_str()));
                            }
                        }
                        ImportDeclarationSpecifier::ImportDefaultSpecifier(_) => return None,
                    }
                }
            }
            return Some(edits);
        }
        None
    })??;
    if !valid_file_edits(cx, &edits) {
        return None;
    }
    Some(RewriteCandidate {
        strategy: "remove-self-import",
        step: format!("remove self-import in {} and bind directly to local declarations", cx.path),
        edits,
        text: None,
        cascading: true,
    })
}

fn collect_top_level_binding_names(stmt: &Statement<'_>, out: &mut BTreeSet<String>) {
    match stmt {
        Statement::ExportDeclaration(d) => collect_decl_names(&d.declaration, out),
        Statement::FunctionDeclaration(f) => {
            if let Some(id) = &f.id {
                out.insert(id.name.to_string());
            }
        }
        Statement::ClassDeclaration(c) => {
            if let Some(id) = &c.id {
                out.insert(id.name.to_string());
            }
        }
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(id) = d.id.get_binding_identifier() {
                    out.insert(id.name.to_string());
                }
            }
        }
        Statement::TSTypeAliasDeclaration(t) => {
            out.insert(t.id.name.to_string());
        }
        Statement::TSInterfaceDeclaration(i) => {
            out.insert(i.id.name.to_string());
        }
        Statement::TSEnumDeclaration(e) => {
            out.insert(e.id.name.to_string());
        }
        _ => {}
    }
}

fn collect_decl_names(decl: &Declaration<'_>, out: &mut BTreeSet<String>) {
    match decl {
        Declaration::FunctionDeclaration(f) => {
            if let Some(id) = &f.id {
                out.insert(id.name.to_string());
            }
        }
        Declaration::ClassDeclaration(c) => {
            if let Some(id) = &c.id {
                out.insert(id.name.to_string());
            }
        }
        Declaration::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(id) = d.id.get_binding_identifier() {
                    out.insert(id.name.to_string());
                }
            }
        }
        Declaration::TSTypeAliasDeclaration(t) => {
            out.insert(t.id.name.to_string());
        }
        Declaration::TSInterfaceDeclaration(i) => {
            out.insert(i.id.name.to_string());
        }
        Declaration::TSEnumDeclaration(e) => {
            out.insert(e.id.name.to_string());
        }
        _ => {}
    }
}

// ============================================================================
// 3. Import specifier rewrite (`layer-inversion`, `test-app-source-import`)
// ============================================================================

pub fn rewrite_import_specifier(
    cx: &FileRewriteCx<'_>,
    import_span: Span,
    new_specifier: &str,
    strategy: &'static str,
    step: String,
) -> Option<RewriteCandidate> {
    let raw = cx.text.get(import_span.start as usize..import_span.end as usize)?;
    let q = raw.chars().next().filter(|c| matches!(c, '\'' | '"'))?;
    let replacement = format!("{q}{new_specifier}{q}");
    if replacement == raw {
        return None;
    }
    let edits = vec![rep(cx.file, import_span.start, import_span.end, replacement)];
    if !valid_file_edits(cx, &edits) {
        return None;
    }
    Some(RewriteCandidate { strategy, step, edits, text: None, cascading: false })
}

// ============================================================================
// 4. Barrel retargeting (`barrel-bloat`, `tangle` barrel bypass)
// ============================================================================

/// Rewrite one `import { ... } from './barrel'` statement into direct leaf imports grouped by
/// target specifier, preserving `type` modifiers and aliases.
pub fn retarget_barrel_importer(
    cx: &FileRewriteCx<'_>,
    import_span: Span,
    targets: &BTreeMap<String, String>,
) -> Option<Vec<TextReplacement>> {
    let nl = newline(cx.text);
    let edit = with_nodes(cx.path, cx.text, |prog, _| {
        for stmt in &prog.body {
            let Statement::ImportDeclaration(decl) = stmt else { continue };
            if decl.source.span.start != import_span.start {
                continue;
            }
            let specifiers = decl.specifiers.as_ref()?;
            if specifiers.is_empty() {
                return None;
            }
            let q = quote_char(cx.text, decl.source.span);
            let semi = if decl.span.source_text(cx.text).trim_end().ends_with(';') { ";" } else { "" };
            let indent = line_indent(cx.text, decl.span.start as usize);
            let stmt_type = decl.import_kind == ImportOrExportKind::Type;
            let mut grouped: BTreeMap<String, Vec<(bool, String, String)>> = BTreeMap::new();
            for s in specifiers {
                let ImportDeclarationSpecifier::ImportSpecifier(n) = s else { return None };
                let imp = n.imported.name().to_string();
                let loc = n.local.name.to_string();
                let is_type = stmt_type || n.import_kind == ImportOrExportKind::Type;
                let dest = targets.get(&imp)?.clone();
                grouped.entry(dest).or_default().push((is_type, imp, loc));
            }
            let mut lines = Vec::new();
            for (dest, items) in grouped {
                let all_type = items.iter().all(|(t, _, _)| *t);
                let kw = if all_type { "import type" } else { "import" };
                let specs: Vec<String> = items
                    .into_iter()
                    .map(|(t, imp, loc)| {
                        let tp = if !all_type && t { "type " } else { "" };
                        if imp == loc { format!("{tp}{imp}") } else { format!("{tp}{imp} as {loc}") }
                    })
                    .collect();
                lines.push(format!("{kw} {{ {} }} from {q}{dest}{q}{semi}", specs.join(", ")));
            }
            let joined = lines.join(&format!("{nl}{indent}"));
            return Some(rep(cx.file, decl.span.start, decl.span.end, joined));
        }
        None
    })??;
    let edits = vec![edit];
    valid_file_edits(cx, &edits).then_some(edits)
}

// ============================================================================
// 5. Relocate self-contained exported declaration (`misplaced-export`, `test-only-export`, `generic-imports-specific`)
// ============================================================================

/// Move a self-contained exported declaration from `from` into `to`, removing `from`'s declaration
/// and removing `to`'s import of `export_name`.
pub fn relocate_declaration(
    from: &FileRewriteCx<'_>,
    to: &FileRewriteCx<'_>,
    decl_span: Span,
    export_name: &str,
    keep_export_in_dest: bool,
    strategy: &'static str,
    step: String,
) -> Option<RewriteCandidate> {
    if from.file == to.file {
        return None;
    }
    let from_info = with_nodes(from.path, from.text, |prog, sem| {
        let mut top_syms: BTreeSet<SymbolId> = BTreeSet::new();
        let mut target_stmt: Option<OxcSpan> = None;
        let mut target_syms: BTreeSet<SymbolId> = BTreeSet::new();
        for stmt in &prog.body {
            let sp = stmt.span();
            let is_target = sp.start <= decl_span.start && sp.end >= decl_span.end;
            let mut syms = Vec::new();
            collect_stmt_symbols(stmt, &mut syms);
            if is_target {
                target_stmt = Some(sp);
                target_syms.extend(syms);
            } else {
                top_syms.extend(syms);
            }
        }
        let stmt_span = target_stmt?;
        // Ensure declaration is self-contained: does not reference other top-level decls or imports of `from`.
        for node in sem.nodes().iter() {
            let AstKind::IdentifierReference(id) = node.kind() else { continue };
            if !stmt_span.contains_inclusive(id.span) {
                continue;
            }
            if let Some(sym) = id.reference_id.get().and_then(|r| sem.scoping().get_reference(r).symbol_id())
                && top_syms.contains(&sym)
                && !target_syms.contains(&sym)
            {
                return None;
            }
        }
        // Ensure nothing else in `from` references the moved symbol.
        for sym in &target_syms {
            for r in sem.scoping().get_resolved_references(*sym) {
                let sp = sem.nodes().kind(r.node_id()).span();
                if !stmt_span.contains_inclusive(sp) {
                    return None;
                }
            }
        }
        let raw = stmt_span.source_text(from.text).to_string();
        let (del_s, del_e) = statement_deletion_bounds(from.text, stmt_span.start as usize, stmt_span.end as usize);
        Some((del_s as u32, del_e as u32, raw))
    })??;
    let (del_start, del_end, raw_decl) = from_info;
    let moved_decl = if keep_export_in_dest { raw_decl } else { raw_decl.strip_prefix("export ").unwrap_or(&raw_decl).to_string() };

    // Remove `export_name` from `to`'s import of `from`, and insert `moved_decl` into `to`.
    let to_edits = with_nodes(to.path, to.text, |prog, _| {
        let mut import_edit: Option<TextReplacement> = None;
        for stmt in &prog.body {
            let Statement::ImportDeclaration(decl) = stmt else { continue };
            let Some(specifiers) = &decl.specifiers else { continue };
            let matches_idx = specifiers.iter().position(|s| match s {
                ImportDeclarationSpecifier::ImportSpecifier(n) => n.imported.name() == export_name && n.local.name == export_name,
                _ => false,
            });
            let Some(idx) = matches_idx else { continue };
            if specifiers.len() == 1 {
                let (ds, de) = statement_deletion_bounds(to.text, decl.span.start as usize, decl.span.end as usize);
                import_edit = Some(rep(to.file, ds as u32, de as u32, ""));
            } else {
                let rest: Vec<String> = specifiers
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| *i != idx)
                    .map(|(_, s)| s.span().source_text(to.text).to_string())
                    .collect();
                let kw = if decl.import_kind == ImportOrExportKind::Type { "import type" } else { "import" };
                let src = decl.source.span.source_text(to.text);
                let semi = if decl.span.source_text(to.text).trim_end().ends_with(';') { ";" } else { "" };
                import_edit =
                    Some(rep(to.file, decl.span.start, decl.span.end, format!("{kw} {{ {} }} from {src}{semi}", rest.join(", "))));
            }
            break;
        }
        let imp = import_edit?;
        let ins = header_insert_offset(to.text) as u32;
        if ins <= imp.end && ins >= imp.start {
            // Avoid overlapping insertion right inside the deleted import span.
            let nl = newline(to.text);
            let combined = format!("{}{moved_decl}{nl}{nl}", imp.text);
            return Some(vec![rep(to.file, imp.start, imp.end, combined)]);
        }
        let nl = newline(to.text);
        Some(vec![imp, rep(to.file, ins, ins, format!("{nl}{moved_decl}{nl}"))])
    })??;

    let mut edits = vec![rep(from.file, del_start, del_end, "")];
    edits.extend(to_edits);
    if !valid_file_edits(from, &edits) || !valid_file_edits(to, &edits) {
        return None;
    }
    Some(RewriteCandidate { strategy, step, edits, text: None, cascading: false })
}

fn collect_stmt_symbols(stmt: &Statement<'_>, out: &mut Vec<SymbolId>) {
    match stmt {
        Statement::ImportDeclaration(d) => {
            if let Some(specs) = &d.specifiers {
                for s in specs {
                    let id = match s {
                        ImportDeclarationSpecifier::ImportSpecifier(n) => &n.local,
                        ImportDeclarationSpecifier::ImportDefaultSpecifier(n) => &n.local,
                        ImportDeclarationSpecifier::ImportNamespaceSpecifier(n) => &n.local,
                    };
                    if let Some(sym) = id.symbol_id.get() {
                        out.push(sym);
                    }
                }
            }
        }
        Statement::ExportDeclaration(d) => collect_decl_symbols(&d.declaration, out),
        Statement::FunctionDeclaration(f) => {
            if let Some(sym) = f.id.as_ref().and_then(|id| id.symbol_id.get()) {
                out.push(sym);
            }
        }
        Statement::ClassDeclaration(c) => {
            if let Some(sym) = c.id.as_ref().and_then(|id| id.symbol_id.get()) {
                out.push(sym);
            }
        }
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(sym) = d.id.get_binding_identifier().and_then(|id| id.symbol_id.get()) {
                    out.push(sym);
                }
            }
        }
        Statement::TSTypeAliasDeclaration(t) => {
            if let Some(sym) = t.id.symbol_id.get() {
                out.push(sym);
            }
        }
        Statement::TSInterfaceDeclaration(i) => {
            if let Some(sym) = i.id.symbol_id.get() {
                out.push(sym);
            }
        }
        Statement::TSEnumDeclaration(e) => {
            if let Some(sym) = e.id.symbol_id.get() {
                out.push(sym);
            }
        }
        _ => {}
    }
}

fn collect_decl_symbols(decl: &Declaration<'_>, out: &mut Vec<SymbolId>) {
    match decl {
        Declaration::FunctionDeclaration(f) => {
            if let Some(sym) = f.id.as_ref().and_then(|id| id.symbol_id.get()) {
                out.push(sym);
            }
        }
        Declaration::ClassDeclaration(c) => {
            if let Some(sym) = c.id.as_ref().and_then(|id| id.symbol_id.get()) {
                out.push(sym);
            }
        }
        Declaration::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(sym) = d.id.get_binding_identifier().and_then(|id| id.symbol_id.get()) {
                    out.push(sym);
                }
            }
        }
        Declaration::TSTypeAliasDeclaration(t) => {
            if let Some(sym) = t.id.symbol_id.get() {
                out.push(sym);
            }
        }
        Declaration::TSInterfaceDeclaration(i) => {
            if let Some(sym) = i.id.symbol_id.get() {
                out.push(sym);
            }
        }
        Declaration::TSEnumDeclaration(e) => {
            if let Some(sym) = e.id.symbol_id.get() {
                out.push(sym);
            }
        }
        _ => {}
    }
}

// ============================================================================
// 6. Compat shim inlining (`compat-shim`)
// ============================================================================

/// Inline a deprecated internal export alias (`export const old = current` or `export { current as old }`)
/// across all closed importers and remove the alias.
pub fn inline_compat_alias(
    decl_file: &FileRewriteCx<'_>,
    finding_span: Span,
    importers: &[(&FileRewriteCx<'_>, Vec<Span>)],
) -> Option<RewriteCandidate> {
    let found = with_nodes(decl_file.path, decl_file.text, |prog, sem| {
        for stmt in &prog.body {
            match stmt {
                Statement::ExportDeclaration(d) => {
                    let Declaration::VariableDeclaration(v) = &d.declaration else { continue };
                    if v.declarations.len() != 1 {
                        continue;
                    }
                    let declarator = &v.declarations[0];
                    if declarator.span.start != finding_span.start {
                        continue;
                    }
                    let id = declarator.id.get_binding_identifier()?;
                    let Expression::Identifier(target) = declarator.init.as_ref()?.get_inner_expression() else {
                        return None;
                    };
                    let alias = id.name.to_string();
                    let canonical = target.name.to_string();
                    let (ds, de) = statement_deletion_bounds(decl_file.text, d.span.start as usize, d.span.end as usize);
                    let mut edits = vec![rep(decl_file.file, ds as u32, de as u32, "")];
                    if let Some(sym) = id.symbol_id.get() {
                        for r in sem.scoping().get_resolved_references(sym) {
                            let sp = sem.nodes().kind(r.node_id()).span();
                            if !d.span.contains_inclusive(sp) {
                                edits.push(rep(decl_file.file, sp.start, sp.end, canonical.clone()));
                            }
                        }
                    }
                    return Some((alias, canonical, edits));
                }
                Statement::ExportNamedDeclaration(d) => {
                    let idx = d.specifiers.iter().position(|s| s.span.start == finding_span.start);
                    let Some(idx) = idx else { continue };
                    let spec = &d.specifiers[idx];
                    let ModuleExportName::IdentifierReference(local) = &spec.local else { return None };
                    let alias = spec.exported.name().to_string();
                    let canonical = local.name.to_string();
                    if alias == canonical {
                        return None;
                    }
                    let edit = if d.specifiers.len() == 1 {
                        let (ds, de) = statement_deletion_bounds(decl_file.text, d.span.start as usize, d.span.end as usize);
                        rep(decl_file.file, ds as u32, de as u32, "")
                    } else {
                        let kept: Vec<String> = d
                            .specifiers
                            .iter()
                            .enumerate()
                            .filter(|(i, _)| *i != idx)
                            .map(|(_, s)| s.span.source_text(decl_file.text).to_string())
                            .collect();
                        let kw = if d.export_kind == ImportOrExportKind::Type { "export type" } else { "export" };
                        let semi = if d.span.source_text(decl_file.text).trim_end().ends_with(';') { ";" } else { "" };
                        rep(decl_file.file, d.span.start, d.span.end, format!("{kw} {{ {} }}{semi}", kept.join(", ")))
                    };
                    return Some((alias, canonical, vec![edit]));
                }
                _ => {}
            }
        }
        None
    })??;
    let (alias, canonical, mut edits) = found;
    if !valid_file_edits(decl_file, &edits) {
        return None;
    }
    for (imp_cx, imp_spans) in importers {
        let imp_edits = rewrite_imported_symbol_rename(imp_cx, imp_spans, &alias, &canonical)?;
        if !valid_file_edits(imp_cx, &imp_edits) {
            return None;
        }
        edits.extend(imp_edits);
    }
    Some(RewriteCandidate {
        strategy: "inline-compat-shim",
        step: format!("replace compat alias `{alias}` with `{canonical}` across callers and delete shim"),
        edits,
        text: None,
        cascading: true,
    })
}

fn rewrite_imported_symbol_rename(
    cx: &FileRewriteCx<'_>,
    import_spans: &[Span],
    old_exported: &str,
    new_exported: &str,
) -> Option<Vec<TextReplacement>> {
    with_nodes(cx.path, cx.text, |prog, sem| {
        let mut edits = Vec::new();
        for stmt in &prog.body {
            let Statement::ImportDeclaration(decl) = stmt else { continue };
            if !import_spans.iter().any(|sp| decl.span.contains_inclusive(OxcSpan::new(sp.start, sp.end))) {
                continue;
            }
            let specifiers = decl.specifiers.as_ref()?;
            let has_new_already = specifiers.iter().any(|s| match s {
                ImportDeclarationSpecifier::ImportSpecifier(n) => n.imported.name() == new_exported,
                _ => false,
            });
            let mut target_idx = None;
            let mut local_sym = None;
            let mut local_name = String::new();
            for (i, s) in specifiers.iter().enumerate() {
                if let ImportDeclarationSpecifier::ImportSpecifier(n) = s
                    && n.imported.name() == old_exported
                {
                    target_idx = Some(i);
                    local_sym = n.local.symbol_id.get();
                    local_name = n.local.name.to_string();
                }
            }
            let Some(idx) = target_idx else { continue };
            let sym = local_sym?;
            let can_rename_local = local_name == old_exported && (has_new_already || !contains_ident(cx.text, new_exported));
            let new_local = if can_rename_local { new_exported } else { local_name.as_str() };
            let mut parts = Vec::new();
            for (i, s) in specifiers.iter().enumerate() {
                if i == idx {
                    if has_new_already && can_rename_local {
                        continue;
                    }
                    let tp = matches!(s, ImportDeclarationSpecifier::ImportSpecifier(n) if n.import_kind == ImportOrExportKind::Type);
                    let prefix = if tp { "type " } else { "" };
                    if new_exported == new_local {
                        parts.push(format!("{prefix}{new_exported}"));
                    } else {
                        parts.push(format!("{prefix}{new_exported} as {new_local}"));
                    }
                } else {
                    parts.push(s.span().source_text(cx.text).to_string());
                }
            }
            let kw = if decl.import_kind == ImportOrExportKind::Type { "import type" } else { "import" };
            let src = decl.source.span.source_text(cx.text);
            let semi = if decl.span.source_text(cx.text).trim_end().ends_with(';') { ";" } else { "" };
            edits.push(rep(cx.file, decl.span.start, decl.span.end, format!("{kw} {{ {} }} from {src}{semi}", parts.join(", "))));
            if new_local != local_name {
                for r in sem.scoping().get_resolved_references(sym) {
                    let sp = sem.nodes().kind(r.node_id()).span();
                    let parent = sem.nodes().parent_kind(r.node_id());
                    let replacement = if matches!(parent, AstKind::ObjectProperty(p) if p.shorthand) {
                        format!("{local_name}: {new_local}")
                    } else {
                        new_local.to_string()
                    };
                    edits.push(rep(cx.file, sp.start, sp.end, replacement));
                }
            }
        }
        (!edits.is_empty()).then_some(edits)
    })?
}

// ============================================================================
// 7. Single-implementation interface collapse (`single-implementation-interface`)
// ============================================================================

pub fn collapse_single_impl_interface(
    iface_file: &FileRewriteCx<'_>,
    iface_span: Span,
    impl_file: &FileRewriteCx<'_>,
    impl_span: Span,
    rel_to_impl: impl Fn(FileId) -> String,
    importers: &[(&FileRewriteCx<'_>, Vec<Span>)],
) -> Option<RewriteCandidate> {
    // 1. Inspect the interface declaration and its name + local refs.
    let (iface_name, iface_stmt_span, iface_local_refs) = with_nodes(iface_file.path, iface_file.text, |prog, sem| {
        for stmt in &prog.body {
            let iface = match stmt {
                Statement::TSInterfaceDeclaration(i) if i.span.start == iface_span.start => Some(i),
                Statement::ExportDeclaration(d) => match &d.declaration {
                    Declaration::TSInterfaceDeclaration(i) if i.span.start == iface_span.start => Some(i),
                    _ => None,
                },
                _ => None,
            };
            let Some(i) = iface else { continue };
            if i.type_parameters.is_some() || !i.extends.is_empty() {
                return None;
            }
            let sym = i.id.symbol_id.get()?;
            let mut refs = Vec::new();
            for r in sem.scoping().get_resolved_references(sym) {
                let sp = sem.nodes().kind(r.node_id()).span();
                if !stmt.span().contains_inclusive(sp) {
                    refs.push((sp.start, sp.end));
                }
            }
            return Some((i.id.name.to_string(), stmt.span(), refs));
        }
        None
    })??;

    // 2. Inspect the implementing class: strip `implements I`, export class if cross-file refs need it.
    let (impl_name, impl_needs_export, impl_class_start, strip_implements) = with_nodes(impl_file.path, impl_file.text, |prog, _| {
        for stmt in &prog.body {
            let (class, exported) = match stmt {
                Statement::ClassDeclaration(c) if c.span.start == impl_span.start => (c, false),
                Statement::ExportDeclaration(d) => match &d.declaration {
                    Declaration::ClassDeclaration(c) if c.span.start == impl_span.start => (c, true),
                    _ => continue,
                },
                _ => continue,
            };
            let name = class.id.as_ref()?.name.to_string();
            let pos = class
                .implements
                .iter()
                .position(|imp| matches!(&imp.expression, TSTypeName::IdentifierReference(id) if id.name.as_str() == iface_name))?;
            let edit_span_text = if class.implements.len() == 1 {
                // Remove ` implements I`
                let first = class.implements[0].span;
                let before = &impl_file.text[..first.start as usize];
                let kw = before.rfind("implements")?;
                let start = impl_file.text[..kw].trim_end().len();
                (start as u32, first.end, String::new())
            } else {
                let kept: Vec<String> = class
                    .implements
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| *i != pos)
                    .map(|(_, imp)| imp.span.source_text(impl_file.text).to_string())
                    .collect();
                (class.implements.first()?.span.start, class.implements.last()?.span.end, kept.join(", "))
            };
            return Some((name, !exported, class.span.start, edit_span_text));
        }
        None
    })??;

    let mut edits = Vec::new();
    let (del_s, del_e) = statement_deletion_bounds(iface_file.text, iface_stmt_span.start as usize, iface_stmt_span.end as usize);
    edits.push(rep(iface_file.file, del_s as u32, del_e as u32, ""));

    // Rewrite references to `iface_name` in `iface_file` (excluding the `implements` clause if same file).
    let same_file = iface_file.file == impl_file.file;
    let mut iface_needs_impl_import = false;
    for (rs, re) in iface_local_refs {
        if same_file && rs >= strip_implements.0 && re <= strip_implements.1 {
            continue;
        }
        edits.push(rep(iface_file.file, rs, re, impl_name.clone()));
        if !same_file {
            iface_needs_impl_import = true;
        }
    }
    if iface_needs_impl_import {
        let ins = header_insert_offset(iface_file.text) as u32;
        let nl = newline(iface_file.text);
        let spec = rel_to_impl(iface_file.file);
        edits.push(rep(iface_file.file, ins, ins, format!("import type {{ {impl_name} }} from '{spec}'{nl}")));
    }

    // Apply edits on `impl_file`.
    edits.push(rep(impl_file.file, strip_implements.0, strip_implements.1, strip_implements.2));
    if impl_needs_export && (!same_file || !importers.is_empty()) {
        edits.push(rep(impl_file.file, impl_class_start, impl_class_start, "export "));
    }

    // Rewrite all importers (including `impl_file` if it imported `I` from `iface_file`!).
    for (imp_cx, imp_spans) in importers {
        if imp_cx.file == impl_file.file {
            // `impl_file` imported `I` from `iface_file`: remove `I` from that import, rewrite other refs to `Impl`.
            let rem = remove_imported_name_and_rename(
                imp_cx,
                imp_spans,
                &iface_name,
                &impl_name,
                Some((strip_implements.0, strip_implements.1)),
            )?;
            edits.extend(rem);
        } else {
            let spec = rel_to_impl(imp_cx.file);
            let re = retarget_single_import_type(imp_cx, imp_spans, &iface_name, &impl_name, &spec)?;
            edits.extend(re);
        }
    }

    // Validate every touched file parses cleanly.
    if !valid_file_edits(iface_file, &edits) || (!same_file && !valid_file_edits(impl_file, &edits)) {
        return None;
    }
    for (imp_cx, _) in importers {
        if imp_cx.file != iface_file.file && imp_cx.file != impl_file.file && !valid_file_edits(imp_cx, &edits) {
            return None;
        }
    }
    Some(RewriteCandidate {
        strategy: "collapse-single-impl-interface",
        step: format!("delete single-implementation interface `{iface_name}` and reference `{impl_name}` directly"),
        edits,
        text: None,
        cascading: false,
    })
}

fn remove_imported_name_and_rename(
    cx: &FileRewriteCx<'_>,
    import_spans: &[Span],
    old_name: &str,
    new_name: &str,
    skip_range: Option<(u32, u32)>,
) -> Option<Vec<TextReplacement>> {
    with_nodes(cx.path, cx.text, |prog, sem| {
        let mut edits = Vec::new();
        for stmt in &prog.body {
            let Statement::ImportDeclaration(decl) = stmt else { continue };
            if !import_spans.iter().any(|sp| decl.span.contains_inclusive(OxcSpan::new(sp.start, sp.end))) {
                continue;
            }
            let specifiers = decl.specifiers.as_ref()?;
            let idx = specifiers
                .iter()
                .position(|s| matches!(s, ImportDeclarationSpecifier::ImportSpecifier(n) if n.imported.name() == old_name));
            let Some(idx) = idx else { continue };
            let ImportDeclarationSpecifier::ImportSpecifier(n) = &specifiers[idx] else { continue };
            let sym = n.local.symbol_id.get()?;
            if specifiers.len() == 1 {
                let (ds, de) = statement_deletion_bounds(cx.text, decl.span.start as usize, decl.span.end as usize);
                edits.push(rep(cx.file, ds as u32, de as u32, ""));
            } else {
                let kept: Vec<String> = specifiers
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| *i != idx)
                    .map(|(_, s)| s.span().source_text(cx.text).to_string())
                    .collect();
                let kw = if decl.import_kind == ImportOrExportKind::Type { "import type" } else { "import" };
                let src = decl.source.span.source_text(cx.text);
                let semi = if decl.span.source_text(cx.text).trim_end().ends_with(';') { ";" } else { "" };
                edits.push(rep(cx.file, decl.span.start, decl.span.end, format!("{kw} {{ {} }} from {src}{semi}", kept.join(", "))));
            }
            for r in sem.scoping().get_resolved_references(sym) {
                let sp = sem.nodes().kind(r.node_id()).span();
                if skip_range.is_some_and(|(s, e)| sp.start >= s && sp.end <= e) {
                    continue;
                }
                edits.push(rep(cx.file, sp.start, sp.end, new_name));
            }
        }
        Some(edits)
    })?
}

fn retarget_single_import_type(
    cx: &FileRewriteCx<'_>,
    import_spans: &[Span],
    old_name: &str,
    new_name: &str,
    new_specifier: &str,
) -> Option<Vec<TextReplacement>> {
    let nl = newline(cx.text);
    with_nodes(cx.path, cx.text, |prog, sem| {
        let mut edits = Vec::new();
        for stmt in &prog.body {
            let Statement::ImportDeclaration(decl) = stmt else { continue };
            if !import_spans.iter().any(|sp| decl.span.contains_inclusive(OxcSpan::new(sp.start, sp.end))) {
                continue;
            }
            let specifiers = decl.specifiers.as_ref()?;
            let idx = specifiers
                .iter()
                .position(|s| matches!(s, ImportDeclarationSpecifier::ImportSpecifier(n) if n.imported.name() == old_name));
            let Some(idx) = idx else { continue };
            let ImportDeclarationSpecifier::ImportSpecifier(n) = &specifiers[idx] else { continue };
            let sym = n.local.symbol_id.get()?;
            let q = quote_char(cx.text, decl.source.span);
            let semi = if decl.span.source_text(cx.text).trim_end().ends_with(';') { ";" } else { "" };
            let indent = line_indent(cx.text, decl.span.start as usize);
            let can_rename = !contains_ident(cx.text, new_name);
            let local_target = if can_rename { new_name } else { n.local.name.as_str() };
            let new_import = if local_target == new_name {
                format!("import type {{ {new_name} }} from {q}{new_specifier}{q}{semi}")
            } else {
                format!("import type {{ {new_name} as {local_target} }} from {q}{new_specifier}{q}{semi}")
            };
            if specifiers.len() == 1 {
                edits.push(rep(cx.file, decl.span.start, decl.span.end, new_import));
            } else {
                let kept: Vec<String> = specifiers
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| *i != idx)
                    .map(|(_, s)| s.span().source_text(cx.text).to_string())
                    .collect();
                let kw = if decl.import_kind == ImportOrExportKind::Type { "import type" } else { "import" };
                let src = decl.source.span.source_text(cx.text);
                edits.push(rep(
                    cx.file,
                    decl.span.start,
                    decl.span.end,
                    format!("{kw} {{ {} }} from {src}{semi}{nl}{indent}{new_import}", kept.join(", ")),
                ));
            }
            if local_target != n.local.name.as_str() {
                for r in sem.scoping().get_resolved_references(sym) {
                    let sp = sem.nodes().kind(r.node_id()).span();
                    edits.push(rep(cx.file, sp.start, sp.end, local_target));
                }
            }
        }
        (!edits.is_empty()).then_some(edits)
    })?
}

// ============================================================================
// 8. N01: Edge top-level `node:*` import -> memoized lazy `await import('node:...')`
// ============================================================================

pub fn rewrite_edge_node_import(cx: &FileRewriteCx<'_>, import_span: Span) -> Option<RewriteCandidate> {
    let nl = newline(cx.text);
    let edits = with_nodes(cx.path, cx.text, |prog, sem| {
        let mut target_decl = None;
        for stmt in &prog.body {
            if let Statement::ImportDeclaration(d) = stmt
                && d.source.span.start == import_span.start
                && d.import_kind != ImportOrExportKind::Type
            {
                target_decl = Some(d);
                break;
            }
        }
        let decl = target_decl?;
        let specifiers = decl.specifiers.as_ref()?;
        if specifiers.is_empty() {
            return None;
        }
        let spec_str = decl.source.value.as_str()?;
        if !spec_str.starts_with("node:") {
            return None;
        }
        let q = quote_char(cx.text, decl.source.span);
        let semi = if decl.span.source_text(cx.text).trim_end().ends_with(';') { ";" } else { "" };

        // Map each enclosing async function body -> bindings it uses.
        #[derive(Clone)]
        enum BindingKind {
            Named { imported: String, local: String },
            Default { local: String },
            Namespace { local: String },
        }

        let mut by_fn: BTreeMap<(u32, u32), (usize, Vec<BindingKind>)> = BTreeMap::new();
        let mut type_only_specs: Vec<String> = Vec::new();
        let mut used_any_value = false;

        for spec in specifiers {
            let (local_id, kind) = match spec {
                ImportDeclarationSpecifier::ImportSpecifier(s) => {
                    if s.import_kind == ImportOrExportKind::Type {
                        type_only_specs.push(s.span.source_text(cx.text).to_string());
                        continue;
                    }
                    (&s.local, BindingKind::Named { imported: s.imported.name().to_string(), local: s.local.name.to_string() })
                }
                ImportDeclarationSpecifier::ImportDefaultSpecifier(d) => {
                    (&d.local, BindingKind::Default { local: d.local.name.to_string() })
                }
                ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) => {
                    (&ns.local, BindingKind::Namespace { local: ns.local.name.to_string() })
                }
            };
            let sym = local_id.symbol_id.get()?;
            let mut has_type_ref = false;
            for r in sem.scoping().get_resolved_references(sym) {
                if r.is_type() {
                    has_type_ref = true;
                    continue;
                }
                used_any_value = true;
                // Find nearest enclosing function; MUST be `async` with a block body.
                let mut enclosing: Option<(u32, u32)> = None;
                for parent_id in sem.nodes().ancestor_ids(r.node_id()) {
                    match sem.nodes().kind(parent_id) {
                        AstKind::Function(f) => {
                            if !f.r#async {
                                return None;
                            }
                            let body = f.body.as_ref()?;
                            enclosing = Some((body.span.start, body.span.end));
                            break;
                        }
                        AstKind::ArrowFunctionExpression(f) => {
                            if !f.r#async {
                                return None;
                            }
                            let ArrowFunctionBody::FunctionBody(body) = &f.body else { return None };
                            enclosing = Some((body.span.start, body.span.end));
                            break;
                        }
                        _ => {}
                    }
                }
                let (bs, be) = enclosing?;
                let entry = by_fn.entry((bs, be)).or_insert_with(|| (bs as usize + 1, Vec::new()));
                let already = entry.1.iter().any(|k| match (k, &kind) {
                    (BindingKind::Named { local: a, .. }, BindingKind::Named { local: b, .. }) => a == b,
                    (BindingKind::Default { local: a }, BindingKind::Default { local: b }) => a == b,
                    (BindingKind::Namespace { local: a }, BindingKind::Namespace { local: b }) => a == b,
                    _ => false,
                });
                if !already {
                    entry.1.push(kind.clone());
                }
            }
            if has_type_ref {
                type_only_specs.push(spec.span().source_text(cx.text).to_string());
            }
        }
        if !used_any_value || by_fn.is_empty() {
            return None;
        }

        let used_set = BTreeSet::new();
        let loader_base = format!("load{}", to_pascal(spec_str));
        let loader_name = fresh_ident(&used_set, cx.text, &loader_base);
        let loader_decl = format!(
            "const {loader_name} = (() => {{{nl}  let pending: Promise<typeof import({q}{spec_str}{q})> | undefined{semi}{nl}  return () => (pending ??= import({q}{spec_str}{q})){semi}{nl}}})(){semi}"
        );

        let mut edits = Vec::new();
        let replacement = if type_only_specs.is_empty() {
            loader_decl
        } else {
            format!("import type {{ {} }} from {q}{spec_str}{q}{semi}{nl}{loader_decl}", type_only_specs.join(", "))
        };
        edits.push(rep(cx.file, decl.span.start, decl.span.end, replacement));

        for ((bs, _), (insert_at, bindings)) in by_fn {
            let base_indent = line_indent(cx.text, bs as usize);
            let inner_indent = format!("{base_indent}  ");
            let mut stmts = Vec::new();
            let mut named = Vec::new();
            for b in bindings {
                match b {
                    BindingKind::Named { imported, local } => {
                        if imported == local {
                            named.push(imported);
                        } else {
                            named.push(format!("{imported}: {local}"));
                        }
                    }
                    BindingKind::Default { local } => {
                        stmts.push(format!("{inner_indent}const {{ default: {local} }} = await {loader_name}(){semi}"));
                    }
                    BindingKind::Namespace { local } => {
                        stmts.push(format!("{inner_indent}const {local} = await {loader_name}(){semi}"));
                    }
                }
            }
            if !named.is_empty() {
                stmts.push(format!("{inner_indent}const {{ {} }} = await {loader_name}(){semi}", named.join(", ")));
            }
            edits.push(rep(cx.file, insert_at as u32, insert_at as u32, format!("{nl}{}", stmts.join(nl))));
        }
        Some(edits)
    })??;
    if !valid_file_edits(cx, &edits) {
        return None;
    }
    Some(RewriteCandidate {
        strategy: "lazy-edge-node-import",
        step: format!("convert top-level `node:*` import in {} to a memoized lazy dynamic import helper", cx.path),
        edits,
        text: None,
        cascading: false,
    })
}

// ============================================================================
// 9. N03: `module-state` -> `getGlobalObject` migration
// ============================================================================

pub fn migrate_module_state_to_global_object(
    cx: &FileRewriteCx<'_>,
    decl_span: Span,
    helper_name: &str,
    helper_import_spec: &str,
) -> Option<RewriteCandidate> {
    let nl = newline(cx.text);
    let key = cx.path.as_str();
    let edits = with_nodes(cx.path, cx.text, |prog, sem| {
        let already_imported = prog.body.iter().any(|s| match s {
            Statement::ImportDeclaration(d) => d.specifiers.as_ref().is_some_and(|specs| {
                specs.iter().any(|sp| matches!(sp, ImportDeclarationSpecifier::ImportSpecifier(n) if n.local.name == helper_name))
            }),
            _ => false,
        });
        for stmt in &prog.body {
            let (var_decl, is_exported, stmt_span) = match stmt {
                Statement::VariableDeclaration(v) => (v, false, v.span),
                Statement::ExportDeclaration(e) => match &e.declaration {
                    Declaration::VariableDeclaration(v) => (v, true, e.span),
                    _ => continue,
                },
                _ => continue,
            };
            if var_decl.declarations.len() != 1 {
                continue;
            }
            let d = &var_decl.declarations[0];
            if d.span.start != decl_span.start {
                continue;
            }
            let id = d.id.get_binding_identifier()?;
            let init = d.init.as_ref()?;
            let init_text = init.span().source_text(cx.text);
            let semi = if stmt_span.source_text(cx.text).trim_end().ends_with(';') { ";" } else { "" };
            let mut edits = Vec::new();
            if !already_imported {
                let ins = header_insert_offset(cx.text) as u32;
                edits.push(rep(cx.file, ins, ins, format!("import {{ {helper_name} }} from '{helper_import_spec}'{semi}{nl}")));
            }
            match var_decl.kind {
                VariableDeclarationKind::Const => {
                    let type_ann = d.type_annotation.as_ref().map(|t| t.span.source_text(cx.text)).unwrap_or("");
                    let exp = if is_exported { "export " } else { "" };
                    let replacement = format!("{exp}const {}{type_ann} = {helper_name}('{key}', {init_text}){semi}", id.name);
                    edits.push(rep(cx.file, stmt_span.start, stmt_span.end, replacement));
                }
                VariableDeclarationKind::Let if !is_exported => {
                    let sym = id.symbol_id.get()?;
                    let used = BTreeSet::new();
                    let container = fresh_ident(&used, cx.text, "globalObject");
                    let field = id.name.as_str();
                    let init_prop = if let Some(ann) = &d.type_annotation {
                        let ty = ann.type_annotation.span().source_text(cx.text);
                        format!("const {container}: {{ {field}: {ty} }} = {helper_name}('{key}', {{ {field}: {init_text} }}){semi}")
                    } else {
                        format!("const {container} = {helper_name}('{key}', {{ {field}: {init_text} }}){semi}")
                    };
                    edits.push(rep(cx.file, stmt_span.start, stmt_span.end, init_prop));
                    for r in sem.scoping().get_resolved_references(sym) {
                        let sp = sem.nodes().kind(r.node_id()).span();
                        let parent = sem.nodes().parent_kind(r.node_id());
                        let replacement = if matches!(parent, AstKind::ObjectProperty(p) if p.shorthand) {
                            format!("{field}: {container}.{field}")
                        } else {
                            format!("{container}.{field}")
                        };
                        edits.push(rep(cx.file, sp.start, sp.end, replacement));
                    }
                }
                _ => return None,
            }
            return Some(edits);
        }
        None
    })??;
    if !valid_file_edits(cx, &edits) {
        return None;
    }
    Some(RewriteCandidate {
        strategy: "module-state-to-global-object",
        step: format!("migrate module state in {} to `{helper_name}('{key}', ...)`", cx.path),
        edits,
        text: None,
        cascading: false,
    })
}

// ============================================================================
// 10. Upgrade 2: AST Anti-Unification (Plotkin Least General Generalization)
// ============================================================================

/// One clone site participating in AST anti-unification.
pub struct CloneSite<'a> {
    pub cx: FileRewriteCx<'a>,
    pub span: Span,
    /// Relative specifier from this file to `sites[home_idx]`, when in a different file.
    pub import_spec_to_home: Option<String>,
}

struct Hole {
    /// Source span of the first occurrence in site 0 (for naming & replacement).
    occ_spans: Vec<OxcSpan>,
    /// Text of each site's sub-expression, len == sites.len().
    values: Vec<String>,
    /// Synthesized TS type for this hole parameter.
    ts_type: String,
    /// Parameter name assigned after anti-unification.
    param_name: String,
}

struct AntiUnifier<'src> {
    sources: Vec<&'src str>,
    facts: Vec<&'src crate::model::FileFacts>,
    /// Per-site mapping from local variable name -> canonical slot index.
    envs: Vec<BTreeMap<String, usize>>,
    next_local: usize,
    /// Deduped holes keyed by value tuple.
    holes: Vec<Hole>,
    /// All occurrences `(site0_span, hole_index)` to substitute in site 0's body.
    substs: Vec<(OxcSpan, usize)>,
}

impl<'src> AntiUnifier<'src> {
    fn slice(&self, site: usize, span: OxcSpan) -> &'src str {
        self.sources[site].get(span.start as usize..span.end as usize).unwrap_or("")
    }

    fn is_inner_local(&self, site: usize, name: &str) -> bool {
        self.envs[site].contains_key(name)
    }

    fn is_liftable(&self, site: usize, expr: &Expression<'_>) -> bool {
        match expr.get_inner_expression() {
            Expression::StringLiteral(_)
            | Expression::NumericLiteral(_)
            | Expression::BooleanLiteral(_)
            | Expression::BigIntLiteral(_)
            | Expression::NullLiteral(_) => true,
            Expression::TemplateLiteral(t) => t.expressions.is_empty(),
            Expression::UnaryExpression(u) if matches!(u.operator, UnaryOperator::UnaryNegation | UnaryOperator::UnaryPlus) => {
                matches!(u.argument.get_inner_expression(), Expression::NumericLiteral(_))
            }
            Expression::Identifier(id) => !self.is_inner_local(site, id.name.as_str()),
            Expression::StaticMemberExpression(m) => self.is_liftable(site, &m.object),
            _ => false,
        }
    }

    fn infer_hole_type(&self, exprs: &[&Expression<'_>]) -> Option<String> {
        let mut types: BTreeSet<String> = BTreeSet::new();
        for (i, expr) in exprs.iter().enumerate() {
            let sp = expr.span();
            if let Some(ty) = self.facts[i].oracle_types.get(&(sp.start, sp.end)).and_then(oracle_to_ts) {
                types.insert(ty);
            } else {
                let lit_ty = literal_expr_ts_type(expr)?;
                types.insert(lit_ty.to_string());
            }
        }
        if types.is_empty() || types.len() > 3 {
            return None;
        }
        Some(types.into_iter().collect::<Vec<_>>().join(" | "))
    }

    fn add_hole(&mut self, exprs: &[&Expression<'_>]) -> Option<()> {
        for (i, e) in exprs.iter().enumerate() {
            if !self.is_liftable(i, e) {
                return None;
            }
        }
        let values: Vec<String> = exprs.iter().enumerate().map(|(i, e)| self.slice(i, e.span()).trim().to_string()).collect();
        if let Some(idx) = self.holes.iter().position(|h| h.values == values) {
            self.holes[idx].occ_spans.push(exprs[0].span());
            self.substs.push((exprs[0].span(), idx));
            return Some(());
        }
        if self.holes.len() >= 3 {
            return None;
        }
        let ts_type = self.infer_hole_type(exprs)?;
        let idx = self.holes.len();
        self.holes.push(Hole { occ_spans: vec![exprs[0].span()], values, ts_type, param_name: String::new() });
        self.substs.push((exprs[0].span(), idx));
        Some(())
    }

    fn unify_stmts(&mut self, lists: &[&[Statement<'_>]]) -> Option<()> {
        let len = lists[0].len();
        if lists.iter().any(|l| l.len() != len) {
            return None;
        }
        for idx in 0..len {
            let stmts: Vec<&Statement<'_>> = lists.iter().map(|l| &l[idx]).collect();
            self.unify_stmt(&stmts)?;
        }
        Some(())
    }

    fn unify_stmt(&mut self, stmts: &[&Statement<'_>]) -> Option<()> {
        match stmts[0] {
            Statement::VariableDeclaration(v0) => {
                let mut decls = Vec::with_capacity(stmts.len());
                for s in stmts {
                    let Statement::VariableDeclaration(v) = s else { return None };
                    if v.kind != v0.kind || v.declarations.len() != v0.declarations.len() {
                        return None;
                    }
                    decls.push(v);
                }
                for d_idx in 0..v0.declarations.len() {
                    let inits: Vec<Option<&Expression<'_>>> = decls.iter().map(|v| v.declarations[d_idx].init.as_ref()).collect();
                    if inits.iter().all(Option::is_some) {
                        let exprs: Vec<&Expression<'_>> = inits.into_iter().flatten().collect();
                        self.unify_expr(&exprs)?;
                    } else if !inits.iter().all(Option::is_none) {
                        return None;
                    }
                    let slot = self.next_local;
                    self.next_local += 1;
                    for (site, v) in decls.iter().enumerate() {
                        let id = v.declarations[d_idx].id.get_binding_identifier()?;
                        self.envs[site].insert(id.name.to_string(), slot);
                    }
                }
                Some(())
            }
            Statement::ExpressionStatement(_) => {
                let exprs: Vec<&Expression<'_>> = stmts
                    .iter()
                    .map(|s| if let Statement::ExpressionStatement(e) = s { Some(&e.expression) } else { None })
                    .collect::<Option<_>>()?;
                self.unify_expr(&exprs)
            }
            Statement::ReturnStatement(_) => {
                let args: Vec<Option<&Expression<'_>>> = stmts
                    .iter()
                    .map(|s| if let Statement::ReturnStatement(r) = s { Some(r.argument.as_ref()) } else { None })
                    .collect::<Option<_>>()?;
                if args.iter().all(Option::is_none) {
                    Some(())
                } else if args.iter().all(Option::is_some) {
                    let exprs: Vec<&Expression<'_>> = args.into_iter().flatten().collect();
                    self.unify_expr(&exprs)
                } else {
                    None
                }
            }
            Statement::IfStatement(_) => {
                let ifs: Vec<_> =
                    stmts.iter().map(|s| if let Statement::IfStatement(i) = s { Some(i) } else { None }).collect::<Option<_>>()?;
                let tests: Vec<&Expression<'_>> = ifs.iter().map(|i| &i.test).collect();
                self.unify_expr(&tests)?;
                let cons: Vec<&Statement<'_>> = ifs.iter().map(|i| &i.consequent).collect();
                self.unify_stmt(&cons)?;
                let alts: Vec<Option<&Statement<'_>>> = ifs.iter().map(|i| i.alternate.as_ref()).collect();
                if alts.iter().all(Option::is_none) {
                    Some(())
                } else if alts.iter().all(Option::is_some) {
                    let alt_stmts: Vec<&Statement<'_>> = alts.into_iter().flatten().collect();
                    self.unify_stmt(&alt_stmts)
                } else {
                    None
                }
            }
            Statement::BlockStatement(_) => {
                let blocks: Vec<&[Statement<'_>]> = stmts
                    .iter()
                    .map(|s| if let Statement::BlockStatement(b) = s { Some(b.body.as_slice()) } else { None })
                    .collect::<Option<_>>()?;
                self.unify_stmts(&blocks)
            }
            Statement::ThrowStatement(_) => {
                let args: Vec<&Expression<'_>> = stmts
                    .iter()
                    .map(|s| if let Statement::ThrowStatement(t) = s { Some(&t.argument) } else { None })
                    .collect::<Option<_>>()?;
                self.unify_expr(&args)
            }
            Statement::ForOfStatement(_) => {
                let fors: Vec<_> =
                    stmts.iter().map(|s| if let Statement::ForOfStatement(f) = s { Some(f) } else { None }).collect::<Option<_>>()?;
                if fors.iter().any(|f| f.r#await != fors[0].r#await) {
                    return None;
                }
                let rights: Vec<&Expression<'_>> = fors.iter().map(|f| &f.right).collect();
                self.unify_expr(&rights)?;
                let slot = self.next_local;
                self.next_local += 1;
                for (site, f) in fors.iter().enumerate() {
                    let oxc_ast::ast::ForStatementLeft::VariableDeclaration(v) = &f.left else { return None };
                    let id = v.declarations.first()?.id.get_binding_identifier()?;
                    self.envs[site].insert(id.name.to_string(), slot);
                }
                let bodies: Vec<&Statement<'_>> = fors.iter().map(|f| &f.body).collect();
                self.unify_stmt(&bodies)
            }
            _ => None,
        }
    }

    fn unify_expr(&mut self, exprs: &[&Expression<'_>]) -> Option<()> {
        let inner: Vec<&Expression<'_>> = exprs.iter().map(|e| e.get_inner_expression()).collect();
        match inner[0] {
            Expression::StringLiteral(s0) => {
                if inner.iter().all(|e| matches!(e, Expression::StringLiteral(s) if s.value == s0.value)) {
                    Some(())
                } else {
                    self.add_hole(&inner)
                }
            }
            Expression::NumericLiteral(n0) => {
                if inner.iter().all(|e| matches!(e, Expression::NumericLiteral(n) if n.value.to_bits() == n0.value.to_bits())) {
                    Some(())
                } else {
                    self.add_hole(&inner)
                }
            }
            Expression::BooleanLiteral(b0) => {
                if inner.iter().all(|e| matches!(e, Expression::BooleanLiteral(b) if b.value == b0.value)) {
                    Some(())
                } else {
                    self.add_hole(&inner)
                }
            }
            Expression::NullLiteral(_) => {
                if inner.iter().all(|e| matches!(e, Expression::NullLiteral(_))) {
                    Some(())
                } else {
                    self.add_hole(&inner)
                }
            }
            Expression::BigIntLiteral(b0) => {
                if inner.iter().all(|e| matches!(e, Expression::BigIntLiteral(b) if b.raw == b0.raw)) {
                    Some(())
                } else {
                    self.add_hole(&inner)
                }
            }
            Expression::Identifier(id0) => {
                let slot0 = self.envs[0].get(id0.name.as_str()).copied();
                let all_match = inner.iter().enumerate().all(|(i, e)| match e {
                    Expression::Identifier(id) => match slot0 {
                        Some(s) => self.envs[i].get(id.name.as_str()).copied() == Some(s),
                        None => !self.envs[i].contains_key(id.name.as_str()) && id.name == id0.name,
                    },
                    _ => false,
                });
                if all_match { Some(()) } else { self.add_hole(&inner) }
            }
            Expression::BinaryExpression(b0) => {
                let mut same_op = true;
                let mut lefts = Vec::with_capacity(inner.len());
                let mut rights = Vec::with_capacity(inner.len());
                for e in &inner {
                    if let Expression::BinaryExpression(b) = e
                        && b.operator == b0.operator
                    {
                        lefts.push(&b.left);
                        rights.push(&b.right);
                    } else {
                        same_op = false;
                        break;
                    }
                }
                if same_op {
                    self.unify_expr(&lefts)?;
                    self.unify_expr(&rights)
                } else {
                    self.add_hole(&inner)
                }
            }
            Expression::LogicalExpression(l0) => {
                let mut same_op = true;
                let mut lefts = Vec::with_capacity(inner.len());
                let mut rights = Vec::with_capacity(inner.len());
                for e in &inner {
                    if let Expression::LogicalExpression(l) = e
                        && l.operator == l0.operator
                    {
                        lefts.push(&l.left);
                        rights.push(&l.right);
                    } else {
                        same_op = false;
                        break;
                    }
                }
                if same_op {
                    self.unify_expr(&lefts)?;
                    self.unify_expr(&rights)
                } else {
                    self.add_hole(&inner)
                }
            }
            Expression::UnaryExpression(u0) => {
                let mut same_op = true;
                let mut args = Vec::with_capacity(inner.len());
                for e in &inner {
                    if let Expression::UnaryExpression(u) = e
                        && u.operator == u0.operator
                    {
                        args.push(&u.argument);
                    } else {
                        same_op = false;
                        break;
                    }
                }
                if same_op { self.unify_expr(&args) } else { self.add_hole(&inner) }
            }
            Expression::AwaitExpression(_) => {
                let args: Vec<&Expression<'_>> = inner
                    .iter()
                    .map(|e| if let Expression::AwaitExpression(a) = e { Some(&a.argument) } else { None })
                    .collect::<Option<_>>()?;
                self.unify_expr(&args)
            }
            Expression::ConditionalExpression(_) => {
                let conds: Vec<_> = inner
                    .iter()
                    .map(|e| if let Expression::ConditionalExpression(c) = e { Some(c) } else { None })
                    .collect::<Option<_>>()?;
                let tests: Vec<&Expression<'_>> = conds.iter().map(|c| &c.test).collect();
                let cons: Vec<&Expression<'_>> = conds.iter().map(|c| &c.consequent).collect();
                let alts: Vec<&Expression<'_>> = conds.iter().map(|c| &c.alternate).collect();
                self.unify_expr(&tests)?;
                self.unify_expr(&cons)?;
                self.unify_expr(&alts)
            }
            Expression::StaticMemberExpression(m0) => {
                let all_same_prop = inner.iter().all(|e| matches!(e, Expression::StaticMemberExpression(m) if m.property.name == m0.property.name && m.optional == m0.optional));
                if all_same_prop {
                    let objs: Vec<&Expression<'_>> = inner
                        .iter()
                        .map(|e| if let Expression::StaticMemberExpression(m) = e { Some(&m.object) } else { None })
                        .collect::<Option<_>>()?;
                    self.unify_expr(&objs)
                } else {
                    self.add_hole(&inner)
                }
            }
            Expression::CallExpression(c0) => {
                let calls: Option<Vec<_>> = inner
                    .iter()
                    .map(|e| {
                        if let Expression::CallExpression(c) = e
                            && c.optional == c0.optional
                            && c.arguments.len() == c0.arguments.len()
                        {
                            Some(c)
                        } else {
                            None
                        }
                    })
                    .collect();
                let Some(calls) = calls else {
                    return self.add_hole(&inner);
                };
                let callees: Vec<&Expression<'_>> = calls.iter().map(|c| &c.callee).collect();
                self.unify_expr(&callees)?;
                for arg_idx in 0..c0.arguments.len() {
                    let args: Vec<&Expression<'_>> = calls.iter().map(|c| c.arguments[arg_idx].as_expression()).collect::<Option<_>>()?;
                    self.unify_expr(&args)?;
                }
                Some(())
            }
            Expression::NewExpression(n0) => {
                let news: Vec<_> = inner
                    .iter()
                    .map(|e| {
                        if let Expression::NewExpression(n) = e
                            && n.arguments.len() == n0.arguments.len()
                        {
                            Some(n)
                        } else {
                            None
                        }
                    })
                    .collect::<Option<_>>()?;
                let callees: Vec<&Expression<'_>> = news.iter().map(|n| &n.callee).collect();
                self.unify_expr(&callees)?;
                for arg_idx in 0..n0.arguments.len() {
                    let args: Vec<&Expression<'_>> = news.iter().map(|n| n.arguments[arg_idx].as_expression()).collect::<Option<_>>()?;
                    self.unify_expr(&args)?;
                }
                Some(())
            }
            Expression::ArrayExpression(a0) => {
                let arrs: Vec<_> = inner
                    .iter()
                    .map(|e| {
                        if let Expression::ArrayExpression(a) = e
                            && a.elements.len() == a0.elements.len()
                        {
                            Some(a)
                        } else {
                            None
                        }
                    })
                    .collect::<Option<_>>()?;
                for idx in 0..a0.elements.len() {
                    let elems: Vec<&Expression<'_>> = arrs.iter().map(|a| a.elements[idx].as_expression()).collect::<Option<_>>()?;
                    self.unify_expr(&elems)?;
                }
                Some(())
            }
            Expression::ObjectExpression(o0) => {
                let objs: Vec<_> = inner
                    .iter()
                    .map(|e| {
                        if let Expression::ObjectExpression(o) = e
                            && o.properties.len() == o0.properties.len()
                        {
                            Some(o)
                        } else {
                            None
                        }
                    })
                    .collect::<Option<_>>()?;
                for idx in 0..o0.properties.len() {
                    let props: Vec<_> = objs
                        .iter()
                        .map(|o| match &o.properties[idx] {
                            ObjectPropertyKind::ObjectProperty(p) if key_name(&p.key).is_some() => Some(p),
                            _ => None,
                        })
                        .collect::<Option<_>>()?;
                    let k0 = key_name(&props[0].key)?;
                    if !props.iter().all(|p| key_name(&p.key) == Some(k0)) {
                        return None;
                    }
                    let vals: Vec<&Expression<'_>> = props.iter().map(|p| &p.value).collect();
                    self.unify_expr(&vals)?;
                }
                Some(())
            }
            Expression::TemplateLiteral(t0) => {
                let tmpls: Option<Vec<_>> = inner
                    .iter()
                    .map(|e| {
                        if let Expression::TemplateLiteral(t) = e
                            && t.quasis.len() == t0.quasis.len()
                            && t.expressions.len() == t0.expressions.len()
                            && t.quasis.iter().zip(&t0.quasis).all(|(a, b)| a.value.raw == b.value.raw)
                        {
                            Some(t)
                        } else {
                            None
                        }
                    })
                    .collect();
                let Some(tmpls) = tmpls else {
                    return self.add_hole(&inner);
                };
                for idx in 0..t0.expressions.len() {
                    let parts: Vec<&Expression<'_>> = tmpls.iter().map(|t| &t.expressions[idx]).collect();
                    self.unify_expr(&parts)?;
                }
                Some(())
            }
            Expression::AssignmentExpression(a0) => {
                let assigns: Vec<_> = inner
                    .iter()
                    .map(|e| {
                        if let Expression::AssignmentExpression(a) = e
                            && a.operator == a0.operator
                        {
                            Some(a)
                        } else {
                            None
                        }
                    })
                    .collect::<Option<_>>()?;
                let left0 = match &assigns[0].left {
                    AssignmentTarget::AssignmentTargetIdentifier(id) => self.envs[0].get(id.name.as_str()).copied(),
                    _ => return None,
                };
                for (i, a) in assigns.iter().enumerate() {
                    let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left else { return None };
                    if self.envs[i].get(id.name.as_str()).copied() != left0 {
                        return None;
                    }
                }
                let rights: Vec<&Expression<'_>> = assigns.iter().map(|a| &a.right).collect();
                self.unify_expr(&rights)
            }
            _ => self.add_hole(&inner),
        }
    }
}

struct ExtractedFn<'a> {
    name: String,
    is_async: bool,
    params: &'a FormalParameters<'a>,
    return_type: Option<OxcSpan>,
    body_span: OxcSpan,
    statements: &'a [Statement<'a>],
    decl_span: OxcSpan,
}

fn find_fn_at<'a>(prog: &'a oxc_ast::ast::Program<'a>, span: Span) -> Option<ExtractedFn<'a>> {
    for stmt in &prog.body {
        let decl_span = stmt.span();
        match stmt {
            Statement::FunctionDeclaration(f)
                if f.span.start == span.start || decl_span.contains_inclusive(OxcSpan::new(span.start, span.end)) =>
            {
                if f.generator || f.type_parameters.is_some() {
                    return None;
                }
                let body = f.body.as_ref()?;
                return Some(ExtractedFn {
                    name: f.id.as_ref()?.name.to_string(),
                    is_async: f.r#async,
                    params: &f.params,
                    return_type: f.return_type.as_ref().map(|r| r.span),
                    body_span: body.span,
                    statements: &body.statements,
                    decl_span,
                });
            }
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::FunctionDeclaration(f)
                    if f.span.start == span.start || e.span.contains_inclusive(OxcSpan::new(span.start, span.end)) =>
                {
                    if f.generator || f.type_parameters.is_some() {
                        return None;
                    }
                    let body = f.body.as_ref()?;
                    return Some(ExtractedFn {
                        name: f.id.as_ref()?.name.to_string(),
                        is_async: f.r#async,
                        params: &f.params,
                        return_type: f.return_type.as_ref().map(|r| r.span),
                        body_span: body.span,
                        statements: &body.statements,
                        decl_span,
                    });
                }
                Declaration::VariableDeclaration(v) if e.span.contains_inclusive(OxcSpan::new(span.start, span.end)) => {
                    if let Some(ex) = extract_var_fn(v, span, decl_span) {
                        return Some(ex);
                    }
                }
                _ => {}
            },
            Statement::VariableDeclaration(v) if decl_span.contains_inclusive(OxcSpan::new(span.start, span.end)) => {
                if let Some(ex) = extract_var_fn(v, span, decl_span) {
                    return Some(ex);
                }
            }
            _ => {}
        }
    }
    None
}

fn extract_var_fn<'a>(v: &'a oxc_ast::ast::VariableDeclaration<'a>, span: Span, decl_span: OxcSpan) -> Option<ExtractedFn<'a>> {
    if v.declarations.len() != 1 {
        return None;
    }
    let d = &v.declarations[0];
    let name = d.id.get_binding_identifier()?.name.to_string();
    let init = d.init.as_ref()?.get_inner_expression();
    match init {
        Expression::ArrowFunctionExpression(f)
            if f.span.start == span.start
                || d.span.start == span.start
                || decl_span.contains_inclusive(OxcSpan::new(span.start, span.end)) =>
        {
            if f.type_parameters.is_some() {
                return None;
            }
            let ArrowFunctionBody::FunctionBody(body) = &f.body else { return None };
            Some(ExtractedFn {
                name,
                is_async: f.r#async,
                params: &f.params,
                return_type: f.return_type.as_ref().map(|r| r.span),
                body_span: body.span,
                statements: &body.statements,
                decl_span,
            })
        }
        Expression::FunctionExpression(f) if f.span.start == span.start || d.span.start == span.start => {
            if f.generator || f.type_parameters.is_some() {
                return None;
            }
            let body = f.body.as_ref()?;
            Some(ExtractedFn {
                name,
                is_async: f.r#async,
                params: &f.params,
                return_type: f.return_type.as_ref().map(|r| r.span),
                body_span: body.span,
                statements: &body.statements,
                decl_span,
            })
        }
        _ => None,
    }
}

/// AST Anti-Unification across 2+ clone functions in the same package:
/// lifts 1–3 differing pure sub-expressions into typed parameters of a synthesized shared helper,
/// and replaces every clone body with a call to that helper.
pub fn anti_unify_clones(home_idx: usize, sites: &[CloneSite<'_>], strategy: &'static str) -> Option<RewriteCandidate> {
    if sites.len() < 2 || home_idx >= sites.len() {
        return None;
    }
    // Reorder so site 0 is always `home_idx` for clean canonical synthesis.
    let mut order: Vec<usize> = vec![home_idx];
    for i in 0..sites.len() {
        if i != home_idx {
            order.push(i);
        }
    }
    let ordered: Vec<&CloneSite<'_>> = order.into_iter().map(|i| &sites[i]).collect();

    // Parse all sites into owned allocators.
    let allocators: Vec<Allocator> = (0..ordered.len()).map(|_| Allocator::default()).collect();
    let parsed: Vec<_> = ordered.iter().zip(&allocators).map(|(s, a)| crate::front::parse(a, s.cx.path, s.cx.text)).collect();
    if parsed.iter().any(|p| !p.diagnostics.is_empty()) {
        return None;
    }
    let fns: Vec<ExtractedFn<'_>> = parsed.iter().zip(&ordered).map(|(p, s)| find_fn_at(&p.program, s.span)).collect::<Option<_>>()?;

    let is_async = fns[0].is_async;
    let param_count = fns[0].params.items.len();
    if fns.iter().any(|f| f.is_async != is_async || f.params.items.len() != param_count || f.params.rest.is_some()) {
        return None;
    }
    if fns[0].statements.len() < 2 {
        return None;
    }

    // Build initial parameter alpha-renaming environments.
    let mut envs: Vec<BTreeMap<String, usize>> = vec![BTreeMap::new(); fns.len()];
    let mut orig_param_names: Vec<Vec<String>> = vec![Vec::new(); fns.len()];
    let mut orig_param_texts: Vec<String> = Vec::new();
    for p_idx in 0..param_count {
        for (s_idx, f) in fns.iter().enumerate() {
            let p = &f.params.items[p_idx];
            let id = p.pattern.get_binding_identifier()?;
            envs[s_idx].insert(id.name.to_string(), p_idx);
            orig_param_names[s_idx].push(id.name.to_string());
        }
        orig_param_texts.push(fns[0].params.items[p_idx].span.source_text(ordered[0].cx.text).to_string());
    }

    let mut unifier = AntiUnifier {
        sources: ordered.iter().map(|s| s.cx.text).collect(),
        facts: ordered.iter().map(|s| s.cx.facts).collect(),
        envs,
        next_local: param_count,
        holes: Vec::new(),
        substs: Vec::new(),
    };
    let stmt_slices: Vec<&[Statement<'_>]> = fns.iter().map(|f| f.statements).collect();
    unifier.unify_stmts(&stmt_slices)?;

    if unifier.holes.is_empty() || unifier.holes.len() > 3 {
        return None;
    }

    // Assign collision-free parameter names for each hole.
    let mut used_params: BTreeSet<String> = orig_param_names[0].iter().cloned().collect();
    let body0_text = fns[0].body_span.source_text(ordered[0].cx.text);
    for (idx, hole) in unifier.holes.iter_mut().enumerate() {
        let base = if idx == 0 { "variant".to_string() } else { format!("variant{}", idx + 1) };
        let name = fresh_ident(&used_params, body0_text, &base);
        used_params.insert(name.clone());
        hole.param_name = name;
    }

    // Synthesize parameterized body from site 0's body span.
    let mut helper_body = body0_text.to_string();
    let mut substs = unifier.substs;
    substs.sort_by_key(|(sp, _)| sp.start);
    if substs.windows(2).any(|w| w[0].0.end > w[1].0.start) {
        return None;
    }
    let body_base = fns[0].body_span.start as usize;
    for (sp, h_idx) in substs.into_iter().rev() {
        let rel_s = (sp.start as usize).checked_sub(body_base)?;
        let rel_e = (sp.end as usize).checked_sub(body_base)?;
        helper_body.replace_range(rel_s..rel_e, &unifier.holes[h_idx].param_name);
    }

    let home_cx = &ordered[0].cx;
    let helper_base = format!("shared{}", to_pascal(&fns[0].name));
    let helper_name = fresh_ident(&BTreeSet::new(), home_cx.text, &helper_base);
    let cross_file = ordered.iter().skip(1).any(|s| s.cx.file != home_cx.file);
    let export_kw = if cross_file { "export " } else { "" };
    let async_kw = if is_async { "async " } else { "" };
    let mut all_params = orig_param_texts;
    for hole in &unifier.holes {
        all_params.push(format!("{}: {}", hole.param_name, hole.ts_type));
    }
    let ret_ann = fns[0].return_type.map(|sp| sp.source_text(home_cx.text)).unwrap_or("");
    let nl = newline(home_cx.text);
    let helper_src = format!("{export_kw}{async_kw}function {helper_name}({}){ret_ann} {helper_body}", all_params.join(", "));

    // Emit edits for home + every clone site.
    let mut edits = Vec::new();
    let helper_ins = fns[0].decl_span.start;
    edits.push(rep(home_cx.file, helper_ins, helper_ins, format!("{helper_src}{nl}{nl}")));

    let mut imported_files: BTreeSet<FileId> = BTreeSet::new();
    for (i, (site, f)) in ordered.iter().zip(&fns).enumerate() {
        let mut call_args = orig_param_names[i].clone();
        for hole in &unifier.holes {
            call_args.push(hole.values[i].clone());
        }
        let call_expr = format!("{helper_name}({})", call_args.join(", "));
        let indent = line_indent(site.cx.text, f.decl_span.start as usize);
        let site_nl = newline(site.cx.text);
        let new_body = format!("{{{site_nl}{indent}  return {call_expr}{site_nl}{indent}}}");
        edits.push(rep(site.cx.file, f.body_span.start, f.body_span.end, new_body));

        if site.cx.file != home_cx.file && imported_files.insert(site.cx.file) {
            let spec = site.import_spec_to_home.as_deref()?;
            let ins = header_insert_offset(site.cx.text) as u32;
            edits.push(rep(site.cx.file, ins, ins, format!("import {{ {helper_name} }} from '{spec}'{site_nl}")));
        }
    }

    for site in &ordered {
        if !valid_file_edits(&site.cx, &edits) {
            return None;
        }
    }
    Some(RewriteCandidate {
        strategy,
        step: format!(
            "extract parameterized `{helper_name}` ({} lifted param{}) into {} and delegate {} clone sites",
            unifier.holes.len(),
            if unifier.holes.len() == 1 { "" } else { "s" },
            home_cx.path,
            ordered.len()
        ),
        edits,
        text: Some(helper_src),
        cascading: false,
    })
}

// ============================================================================
// 11. Call-site ritual composition (`call-site-ritual`)
// ============================================================================

pub struct RitualSite<'a> {
    pub cx: FileRewriteCx<'a>,
    pub first_call_span: Span,
    pub import_spec_to_home: Option<String>,
}

/// Compose a recurring 2-statement call ritual (`a(x); b(x)` or `const r = a(x); b(r)`) across 3+ sites
/// into one shared helper and rewrite every callsite.
pub fn compose_call_site_ritual(
    home: &FileRewriteCx<'_>,
    fn_a: &str,
    fn_b: &str,
    sites: &[RitualSite<'_>],
    home_imports_a_b: (&Option<String>, &Option<String>),
) -> Option<RewriteCandidate> {
    if sites.len() < 3 {
        return None;
    }

    #[derive(Clone, PartialEq, Eq)]
    enum Pattern {
        /// `a(x); b(x);` (both take same single argument)
        SameArg { is_async_a: bool, is_async_b: bool },
        /// `a(x); b();` (second takes 0 args)
        FirstArgOnly { is_async_a: bool, is_async_b: bool },
        /// `a(); b();` (both take 0 args)
        ZeroArgs { is_async_a: bool, is_async_b: bool },
        /// `const r = a(x); b(r);` or `const r = a(x); return b(r);`
        Piped { is_async_a: bool, is_async_b: bool, returns_b: bool },
    }

    struct MatchedSite {
        file: FileId,
        start: u32,
        end: u32,
        arg_text: Option<String>,
        arg_span: Option<OxcSpan>,
        arg_ast_type: Option<String>,
        pattern: Pattern,
        semi: &'static str,
    }

    let ast_type_of = |expr: &Expression<'_>, src: &str, sem: &Semantic<'_>| -> Option<String> {
        if let Some(lit) = literal_expr_ts_type(expr) {
            return Some(lit.to_string());
        }
        let Expression::Identifier(id) = expr.get_inner_expression() else { return None };
        let sym = id.reference_id.get().and_then(|r| sem.scoping().get_reference(r).symbol_id())?;
        let decl_node = sem.scoping().symbol_declaration(sym);
        match sem.nodes().kind(decl_node) {
            AstKind::FormalParameter(p) => Some(p.type_annotation.as_ref()?.type_annotation.span().source_text(src).to_string()),
            AstKind::VariableDeclarator(d) => Some(d.type_annotation.as_ref()?.type_annotation.span().source_text(src).to_string()),
            _ => {
                let pid = sem.nodes().parent_id(decl_node);
                match sem.nodes().kind(pid) {
                    AstKind::FormalParameter(p) => Some(p.type_annotation.as_ref()?.type_annotation.span().source_text(src).to_string()),
                    AstKind::VariableDeclarator(d) => Some(d.type_annotation.as_ref()?.type_annotation.span().source_text(src).to_string()),
                    _ => None,
                }
            }
        }
    };

    let mut matched = Vec::new();
    for site in sites {
        let m = with_nodes(site.cx.path, site.cx.text, |_, sem| {
            for node in sem.nodes().iter() {
                let stmts: &[Statement<'_>] = match node.kind() {
                    AstKind::FunctionBody(b) => &b.statements,
                    AstKind::BlockStatement(b) => &b.body,
                    _ => continue,
                };
                for pair in stmts.windows(2) {
                    let s1 = &pair[0];
                    let s2 = &pair[1];
                    if !s1.span().contains_inclusive(OxcSpan::new(site.first_call_span.start, site.first_call_span.end)) {
                        continue;
                    }
                    let semi = if s2.span().source_text(site.cx.text).trim_end().ends_with(';') { ";" } else { "" };
                    // Case 1: ExpressionStatement; ExpressionStatement
                    if let (Statement::ExpressionStatement(e1), Statement::ExpressionStatement(e2)) = (s1, s2) {
                        let (is_async_a, c1) = unwrap_await_call(&e1.expression)?;
                        let (is_async_b, c2) = unwrap_await_call(&e2.expression)?;
                        if callee_ident(c1) != Some(fn_a) || callee_ident(c2) != Some(fn_b) {
                            return None;
                        }
                        match (c1.arguments.as_slice(), c2.arguments.as_slice()) {
                            ([], []) => {
                                return Some(MatchedSite {
                                    file: site.cx.file,
                                    start: s1.span().start,
                                    end: s2.span().end,
                                    arg_text: None,
                                    arg_span: None,
                                    arg_ast_type: None,
                                    pattern: Pattern::ZeroArgs { is_async_a, is_async_b },
                                    semi,
                                });
                            }
                            ([a1], []) => {
                                let ae = a1.as_expression()?;
                                return Some(MatchedSite {
                                    file: site.cx.file,
                                    start: s1.span().start,
                                    end: s2.span().end,
                                    arg_text: Some(ae.span().source_text(site.cx.text).to_string()),
                                    arg_span: Some(ae.span()),
                                    arg_ast_type: ast_type_of(ae, site.cx.text, sem),
                                    pattern: Pattern::FirstArgOnly { is_async_a, is_async_b },
                                    semi,
                                });
                            }
                            ([a1], [a2]) => {
                                let (ae1, ae2) = (a1.as_expression()?, a2.as_expression()?);
                                let t1 = ae1.span().source_text(site.cx.text).trim();
                                let t2 = ae2.span().source_text(site.cx.text).trim();
                                if t1 == t2 && matches!(ae1.get_inner_expression(), Expression::Identifier(_)) {
                                    return Some(MatchedSite {
                                        file: site.cx.file,
                                        start: s1.span().start,
                                        end: s2.span().end,
                                        arg_text: Some(t1.to_string()),
                                        arg_span: Some(ae1.span()),
                                        arg_ast_type: ast_type_of(ae1, site.cx.text, sem),
                                        pattern: Pattern::SameArg { is_async_a, is_async_b },
                                        semi,
                                    });
                                }
                            }
                            _ => {}
                        }
                    }
                    // Case 2: `const r = a(x); b(r);` or `const r = a(x); return b(r);`
                    if let Statement::VariableDeclaration(v1) = s1
                        && v1.declarations.len() == 1
                        && let Some(id1) = v1.declarations[0].id.get_binding_identifier()
                        && let Some(init1) = &v1.declarations[0].init
                        && let Some((is_async_a, c1)) = unwrap_await_call(init1)
                        && callee_ident(c1) == Some(fn_a)
                    {
                        let (returns_b, expr2) = match s2 {
                            Statement::ExpressionStatement(e) => (false, &e.expression),
                            Statement::ReturnStatement(r) => (true, r.argument.as_ref()?),
                            _ => return None,
                        };
                        let (is_async_b, c2) = unwrap_await_call(expr2)?;
                        if callee_ident(c2) != Some(fn_b) || c2.arguments.len() != 1 || c1.arguments.len() > 1 {
                            return None;
                        }
                        let a2 = c2.arguments[0].as_expression()?.get_inner_expression();
                        let Expression::Identifier(ref_id) = a2 else { return None };
                        if ref_id.name != id1.name {
                            return None;
                        }
                        // Make sure `id1` is ONLY referenced once (in `b(r)`).
                        let sym = id1.symbol_id.get()?;
                        if sem.scoping().get_resolved_references(sym).count() != 1 {
                            return None;
                        }
                        let arg = c1.arguments.first().and_then(Argument::as_expression);
                        return Some(MatchedSite {
                            file: site.cx.file,
                            start: s1.span().start,
                            end: s2.span().end,
                            arg_text: arg.map(|a| a.span().source_text(site.cx.text).to_string()),
                            arg_span: arg.map(GetSpan::span),
                            arg_ast_type: arg.and_then(|a| ast_type_of(a, site.cx.text, sem)),
                            pattern: Pattern::Piped { is_async_a, is_async_b, returns_b },
                            semi,
                        });
                    }
                }
            }
            None
        })??;
        matched.push(m);
    }

    // All sites must share the exact same pattern.
    let pat = matched[0].pattern.clone();
    let has_arg = matched[0].arg_text.is_some();
    if matched.iter().any(|m| m.pattern != pat || m.arg_text.is_some() != has_arg) {
        return None;
    }

    // Infer parameter type if helper takes an argument (oracle first, then AST type annotation).
    let param_ty = if has_arg {
        let mut tys = BTreeSet::new();
        for (m, s) in matched.iter().zip(sites) {
            let sp = m.arg_span?;
            let ty = s.cx.facts.oracle_types.get(&(sp.start, sp.end)).and_then(oracle_to_ts).or_else(|| m.arg_ast_type.clone())?;
            tys.insert(ty);
        }
        if tys.len() != 1 {
            return None;
        }
        Some(tys.into_iter().next()?)
    } else {
        None
    };

    let helper_base = format!("{fn_a}And{}", to_pascal(fn_b));
    let helper_name = fresh_ident(&BTreeSet::new(), home.text, &helper_base);
    let cross_file = sites.iter().any(|s| s.cx.file != home.file);
    let export_kw = if cross_file { "export " } else { "" };
    let nl = newline(home.text);

    let (is_async, body) = match &pat {
        Pattern::ZeroArgs { is_async_a, is_async_b } => {
            let aw_a = if *is_async_a { "await " } else { "" };
            let aw_b = if *is_async_b { "await " } else { "" };
            (*is_async_a || *is_async_b, format!("{aw_a}{fn_a}(){nl}  {aw_b}{fn_b}()"))
        }
        Pattern::FirstArgOnly { is_async_a, is_async_b } => {
            let aw_a = if *is_async_a { "await " } else { "" };
            let aw_b = if *is_async_b { "await " } else { "" };
            (*is_async_a || *is_async_b, format!("{aw_a}{fn_a}(input){nl}  {aw_b}{fn_b}()"))
        }
        Pattern::SameArg { is_async_a, is_async_b } => {
            let aw_a = if *is_async_a { "await " } else { "" };
            let aw_b = if *is_async_b { "await " } else { "" };
            (*is_async_a || *is_async_b, format!("{aw_a}{fn_a}(input){nl}  {aw_b}{fn_b}(input)"))
        }
        Pattern::Piped { is_async_a, is_async_b, returns_b } => {
            let aw_a = if *is_async_a { "await " } else { "" };
            let aw_b = if *is_async_b { "await " } else { "" };
            let arg = if has_arg { "input" } else { "" };
            let ret = if *returns_b { "return " } else { "" };
            (*is_async_a || *is_async_b, format!("const intermediate = {aw_a}{fn_a}({arg}){nl}  {ret}{aw_b}{fn_b}(intermediate)"))
        }
    };
    let async_kw = if is_async { "async " } else { "" };
    let param_list = param_ty.map(|t| format!("input: {t}")).unwrap_or_default();
    let helper_src = format!("{export_kw}{async_kw}function {helper_name}({param_list}) {{{nl}  {body}{nl}}}");

    let mut edits = Vec::new();
    let home_ins = home.text.len() as u32;
    edits.push(rep(home.file, home_ins, home_ins, format!("{nl}{nl}{helper_src}{nl}")));

    // Add imports of fn_a / fn_b in `home` if needed and not already present.
    let header_ins = header_insert_offset(home.text) as u32;
    let mut home_imports = String::new();
    if let Some(spec) = home_imports_a_b.0
        && !contains_ident(home.text, fn_a)
    {
        home_imports.push_str(&format!("import {{ {fn_a} }} from '{spec}'{nl}"));
    }
    if let Some(spec) = home_imports_a_b.1
        && !contains_ident(home.text, fn_b)
    {
        home_imports.push_str(&format!("import {{ {fn_b} }} from '{spec}'{nl}"));
    }
    if !home_imports.is_empty() {
        edits.push(rep(home.file, header_ins, header_ins, home_imports));
    }

    let mut imported_files: BTreeSet<FileId> = BTreeSet::new();
    for (m, s) in matched.iter().zip(sites) {
        let ret_kw = if matches!(m.pattern, Pattern::Piped { returns_b: true, .. }) { "return " } else { "" };
        let aw_kw = if is_async { "await " } else { "" };
        let call = format!("{ret_kw}{aw_kw}{helper_name}({}){}", m.arg_text.as_deref().unwrap_or(""), m.semi);
        edits.push(rep(m.file, m.start, m.end, call));
        if s.cx.file != home.file && imported_files.insert(s.cx.file) {
            let spec = s.import_spec_to_home.as_deref()?;
            let ins = header_insert_offset(s.cx.text) as u32;
            let snl = newline(s.cx.text);
            edits.push(rep(s.cx.file, ins, ins, format!("import {{ {helper_name} }} from '{spec}'{snl}")));
        }
    }

    if !valid_file_edits(home, &edits) {
        return None;
    }
    for s in sites {
        if s.cx.file != home.file && !valid_file_edits(&s.cx, &edits) {
            return None;
        }
    }
    Some(RewriteCandidate {
        strategy: "compose-call-site-ritual",
        step: format!("extract composed `{helper_name}` for `{fn_a}` then `{fn_b}` and rewrite {} callsites", sites.len()),
        edits,
        text: Some(helper_src),
        cascading: false,
    })
}

fn unwrap_await_call<'a>(expr: &'a Expression<'a>) -> Option<(bool, &'a oxc_ast::ast::CallExpression<'a>)> {
    match expr.get_inner_expression() {
        Expression::AwaitExpression(a) => match a.argument.get_inner_expression() {
            Expression::CallExpression(c) => Some((true, c)),
            _ => None,
        },
        Expression::CallExpression(c) => Some((false, c)),
        _ => None,
    }
}

fn callee_ident<'a>(call: &'a oxc_ast::ast::CallExpression<'a>) -> Option<&'a str> {
    match call.callee.get_inner_expression() {
        Expression::Identifier(id) => Some(id.name.as_str()),
        _ => None,
    }
}

// ============================================================================
// 12. Near-duplicate object type factoring (`near-duplicate-type`)
// ============================================================================

struct TypeShapeInfo {
    name: String,
    is_interface: bool,
    exported: bool,
    stmt_span: OxcSpan,
    fields: Vec<(String, bool, String, String)>, // (name, optional, norm_type, raw_member_text)
}

fn inspect_object_type(cx: &FileRewriteCx<'_>, span: Span) -> Option<TypeShapeInfo> {
    with_nodes(cx.path, cx.text, |prog, _| {
        for stmt in &prog.body {
            let (decl, exported) = match stmt {
                Statement::ExportDeclaration(e) => (Some(&e.declaration), true),
                _ => (None, false),
            };
            if let Some(Declaration::TSInterfaceDeclaration(i)) = decl
                && i.span.start == span.start
            {
                return extract_interface_info(cx.text, i, exported, stmt.span());
            }
            if let Statement::TSInterfaceDeclaration(i) = stmt
                && i.span.start == span.start
            {
                return extract_interface_info(cx.text, i, false, stmt.span());
            }
            if let Some(Declaration::TSTypeAliasDeclaration(t)) = decl
                && t.span.start == span.start
            {
                return extract_alias_info(cx.text, t, exported, stmt.span());
            }
            if let Statement::TSTypeAliasDeclaration(t) = stmt
                && t.span.start == span.start
            {
                return extract_alias_info(cx.text, t, false, stmt.span());
            }
        }
        None
    })?
}

fn extract_interface_info(
    text: &str,
    i: &oxc_ast::ast::TSInterfaceDeclaration<'_>,
    exported: bool,
    stmt_span: OxcSpan,
) -> Option<TypeShapeInfo> {
    if i.type_parameters.is_some() || !i.extends.is_empty() {
        return None;
    }
    let fields = extract_ts_signatures(text, &i.body.body)?;
    Some(TypeShapeInfo { name: i.id.name.to_string(), is_interface: true, exported, stmt_span, fields })
}

fn extract_alias_info(
    text: &str,
    t: &oxc_ast::ast::TSTypeAliasDeclaration<'_>,
    exported: bool,
    stmt_span: OxcSpan,
) -> Option<TypeShapeInfo> {
    if t.type_parameters.is_some() {
        return None;
    }
    let TSType::TSTypeLiteral(lit) = &t.type_annotation else { return None };
    let fields = extract_ts_signatures(text, &lit.members)?;
    Some(TypeShapeInfo { name: t.id.name.to_string(), is_interface: false, exported, stmt_span, fields })
}

fn extract_ts_signatures(text: &str, sigs: &[TSSignature<'_>]) -> Option<Vec<(String, bool, String, String)>> {
    let mut fields = Vec::new();
    for s in sigs {
        let TSSignature::TSPropertySignature(p) = s else { return None };
        let name = key_name(&p.key)?.to_string();
        let ann = p.type_annotation.as_ref()?.type_annotation.span().source_text(text);
        let norm: String = ann.chars().filter(|c| !c.is_whitespace()).collect();
        let raw = p.span.source_text(text).trim().to_string();
        fields.push((name, p.optional, norm, raw));
    }
    Some(fields)
}

pub fn factor_near_duplicate_type(
    a: &FileRewriteCx<'_>,
    a_span: Span,
    b: &FileRewriteCx<'_>,
    b_span: Span,
    rel_a_from_b: Option<&str>,
) -> Option<RewriteCandidate> {
    let info_a = inspect_object_type(a, a_span)?;
    let info_b = inspect_object_type(b, b_span)?;
    let keys_a: BTreeSet<(&str, bool, &str)> = info_a.fields.iter().map(|(n, o, t, _)| (n.as_str(), *o, t.as_str())).collect();
    let keys_b: BTreeSet<(&str, bool, &str)> = info_b.fields.iter().map(|(n, o, t, _)| (n.as_str(), *o, t.as_str())).collect();

    let shared: Vec<&(String, bool, String, String)> =
        info_a.fields.iter().filter(|(n, o, t, _)| keys_b.contains(&(n.as_str(), *o, t.as_str()))).collect();
    if shared.len() < 3 {
        return None;
    }
    let only_a: Vec<&str> =
        info_a.fields.iter().filter(|(n, o, t, _)| !keys_b.contains(&(n.as_str(), *o, t.as_str()))).map(|f| f.3.as_str()).collect();
    let only_b: Vec<&str> =
        info_b.fields.iter().filter(|(n, o, t, _)| !keys_a.contains(&(n.as_str(), *o, t.as_str()))).map(|f| f.3.as_str()).collect();

    let nl_a = newline(a.text);
    let nl_b = newline(b.text);
    let mut edits = Vec::new();

    let step = if only_a.is_empty() && !only_b.is_empty() {
        // A is a strict subset of B -> B extends A!
        if a.file != b.file && !info_a.exported {
            edits.push(rep(a.file, info_a.stmt_span.start, info_a.stmt_span.start, "export "));
        }
        if a.file != b.file {
            let spec = rel_a_from_b?;
            if !contains_ident(b.text, &info_a.name) {
                let ins = header_insert_offset(b.text) as u32;
                edits.push(rep(b.file, ins, ins, format!("import type {{ {} }} from '{spec}'{nl_b}", info_a.name)));
            }
        }
        let exp_b = if info_b.exported { "export " } else { "" };
        let body = only_b.iter().map(|l| format!("  {l}")).collect::<Vec<_>>().join(nl_b);
        let new_b = if info_b.is_interface && info_a.is_interface {
            format!("{exp_b}interface {} extends {} {{{nl_b}{body}{nl_b}}}", info_b.name, info_a.name)
        } else {
            format!("{exp_b}type {} = {} & {{{nl_b}{body}{nl_b}}}", info_b.name, info_a.name)
        };
        edits.push(rep(b.file, info_b.stmt_span.start, info_b.stmt_span.end, new_b));
        format!("derive `{}` from `{}` via extension instead of repeating {} shared fields", info_b.name, info_a.name, shared.len())
    } else {
        // Extract shared base interface in `a`'s file and derive both A and B from it.
        let base_raw = format!("Base{}", info_a.name);
        let base_name = fresh_ident(&BTreeSet::new(), a.text, &base_raw);
        let export_base = if a.file != b.file || info_a.exported { "export " } else { "" };
        let shared_body = shared.iter().map(|f| format!("  {}", f.3)).collect::<Vec<_>>().join(nl_a);
        let base_decl = format!("{export_base}interface {base_name} {{{nl_a}{shared_body}{nl_a}}}");

        let exp_a = if info_a.exported { "export " } else { "" };
        let body_a = only_a.iter().map(|l| format!("  {l}")).collect::<Vec<_>>().join(nl_a);
        let new_a = if info_a.is_interface {
            format!("{base_decl}{nl_a}{nl_a}{exp_a}interface {} extends {base_name} {{{nl_a}{body_a}{nl_a}}}", info_a.name)
        } else {
            format!("{base_decl}{nl_a}{nl_a}{exp_a}type {} = {base_name} & {{{nl_a}{body_a}{nl_a}}}", info_a.name)
        };
        edits.push(rep(a.file, info_a.stmt_span.start, info_a.stmt_span.end, new_a));

        if a.file != b.file {
            let spec = rel_a_from_b?;
            let ins = header_insert_offset(b.text) as u32;
            edits.push(rep(b.file, ins, ins, format!("import type {{ {base_name} }} from '{spec}'{nl_b}")));
        }
        let exp_b = if info_b.exported { "export " } else { "" };
        let body_b = only_b.iter().map(|l| format!("  {l}")).collect::<Vec<_>>().join(nl_b);
        let new_b = if info_b.is_interface {
            format!("{exp_b}interface {} extends {base_name} {{{nl_b}{body_b}{nl_b}}}", info_b.name)
        } else {
            format!("{exp_b}type {} = {base_name} & {{{nl_b}{body_b}{nl_b}}}", info_b.name)
        };
        edits.push(rep(b.file, info_b.stmt_span.start, info_b.stmt_span.end, new_b));
        format!("extract shared `{base_name}` ({} fields) and derive `{}` and `{}` from it", shared.len(), info_a.name, info_b.name)
    };

    if !valid_file_edits(a, &edits) || (a.file != b.file && !valid_file_edits(b, &edits)) {
        return None;
    }
    Some(RewriteCandidate { strategy: "factor-shared-base-type", step, edits, text: None, cascading: false })
}

// ============================================================================
// 13. Optional-spread ritual helper extraction (`optional-spread-ritual`)
// ============================================================================

pub fn extract_optional_spread_helper(
    home: &FileRewriteCx<'_>,
    files: &[(&FileRewriteCx<'_>, Option<String>)],
) -> Option<RewriteCandidate> {
    let helper_name = fresh_ident(&BTreeSet::new(), home.text, "definedProp");
    let nl = newline(home.text);
    let cross_file = files.iter().any(|(cx, _)| cx.file != home.file);
    let exp = if cross_file { "export " } else { "" };
    let helper_src = format!(
        "{exp}function {helper_name}<K extends PropertyKey, V>(key: K, value: V | undefined): {{ [P in K]?: V }} {{{nl}  const out: {{ [P in K]?: V }} = {{}}{nl}  if (value !== undefined) {{{nl}    out[key] = value{nl}  }}{nl}  return out{nl}}}"
    );

    let mut edits = Vec::new();
    let mut total_rewritten = 0usize;
    let mut touched_files: Vec<&FileRewriteCx<'_>> = Vec::new();

    for (cx, rel_to_home) in files {
        let file_edits = with_nodes(cx.path, cx.text, |_, sem| {
            let mut local_edits = Vec::new();
            for node in sem.nodes().iter() {
                let AstKind::SpreadElement(spread) = node.kind() else { continue };
                let Expression::ConditionalExpression(c) = spread.argument.get_inner_expression() else { continue };
                let Expression::BinaryExpression(test) = c.test.get_inner_expression() else { continue };
                let is_undef = |e: &Expression<'_>| matches!(e.get_inner_expression(), e if e.is_undefined() || e.is_void_0());
                let checked = match (is_undef(&test.left), is_undef(&test.right)) {
                    (false, true) => &test.left,
                    (true, false) => &test.right,
                    _ => continue,
                };
                let (present, absent) = match test.operator {
                    BinaryOperator::StrictInequality => (&c.consequent, &c.alternate),
                    BinaryOperator::StrictEquality => (&c.alternate, &c.consequent),
                    _ => continue,
                };
                if !matches!(absent.get_inner_expression(), Expression::ObjectExpression(o) if o.properties.is_empty()) {
                    continue;
                }
                let Expression::ObjectExpression(obj) = present.get_inner_expression() else { continue };
                let [ObjectPropertyKind::ObjectProperty(prop)] = obj.properties.as_slice() else { continue };
                let Some(k) = key_name(&prop.key) else { continue };
                let val_text = prop.value.get_inner_expression().span().source_text(cx.text);
                let chk_text = checked.get_inner_expression().span().source_text(cx.text);
                if val_text != chk_text {
                    continue;
                }
                local_edits.push(rep(cx.file, spread.span.start, spread.span.end, format!("...{helper_name}('{k}', {val_text})")));
            }
            local_edits
        })?;
        if file_edits.is_empty() {
            continue;
        }
        total_rewritten += file_edits.len();
        edits.extend(file_edits);
        if cx.file != home.file {
            let spec = rel_to_home.as_deref()?;
            let ins = header_insert_offset(cx.text) as u32;
            let fnl = newline(cx.text);
            edits.push(rep(cx.file, ins, ins, format!("import {{ {helper_name} }} from '{spec}'{fnl}")));
        }
        touched_files.push(cx);
    }

    if total_rewritten == 0 {
        return None;
    }
    let home_end = home.text.len() as u32;
    edits.push(rep(home.file, home_end, home_end, format!("{nl}{nl}{helper_src}{nl}")));

    if !valid_file_edits(home, &edits) {
        return None;
    }
    for cx in touched_files {
        if cx.file != home.file && !valid_file_edits(cx, &edits) {
            return None;
        }
    }
    Some(RewriteCandidate {
        strategy: "extract-optional-spread-helper",
        step: format!("extract `{helper_name}` into {} and replace {total_rewritten} conditional spreads", home.path),
        edits,
        text: Some(helper_src),
        cascading: false,
    })
}

// ============================================================================
// 14. Scattered env read centralization (`scattered-env-read`)
// ============================================================================

pub fn centralize_env_read(
    home: &FileRewriteCx<'_>,
    env_key: &str,
    readers: &[(&FileRewriteCx<'_>, Option<String>)],
) -> Option<RewriteCandidate> {
    let helper_base = format!("get{}", to_pascal(env_key));
    let helper_name = fresh_ident(&BTreeSet::new(), home.text, &helper_base);
    let nl = newline(home.text);

    // Determine exact env expression (`process.env.KEY` vs `import.meta.env.KEY`) from first reader.
    let mut env_expr: Option<String> = None;
    let mut edits = Vec::new();
    let mut total_sites = 0usize;

    for (cx, rel_to_home) in readers {
        let mut reader_edits = Vec::new();
        for read in &cx.facts.env_reads {
            if read.name != env_key {
                continue;
            }
            let raw = cx.text.get(read.span.start as usize..read.span.end as usize)?;
            if env_expr.is_none() {
                env_expr = Some(raw.to_string());
            } else if env_expr.as_deref() != Some(raw) {
                return None;
            }
            reader_edits.push(rep(cx.file, read.span.start, read.span.end, format!("{helper_name}()")));
        }
        if reader_edits.is_empty() {
            continue;
        }
        total_sites += reader_edits.len();
        edits.extend(reader_edits);
        if cx.file != home.file {
            let spec = rel_to_home.as_deref()?;
            let ins = header_insert_offset(cx.text) as u32;
            let rnl = newline(cx.text);
            edits.push(rep(cx.file, ins, ins, format!("import {{ {helper_name} }} from '{spec}'{rnl}")));
        }
    }
    let expr = env_expr?;
    if total_sites == 0 {
        return None;
    }
    let helper_src = format!("export function {helper_name}() {{{nl}  return {expr}{nl}}}");
    let home_end = home.text.len() as u32;
    edits.push(rep(home.file, home_end, home_end, format!("{nl}{nl}{helper_src}{nl}")));

    if !valid_file_edits(home, &edits) {
        return None;
    }
    for (cx, _) in readers {
        if cx.file != home.file && !valid_file_edits(cx, &edits) {
            return None;
        }
    }
    Some(RewriteCandidate {
        strategy: "centralize-env-read",
        step: format!("centralize `{env_key}` read into `{helper_name}` in {} across {total_sites} sites", home.path),
        edits,
        text: Some(helper_src),
        cascading: false,
    })
}

// ============================================================================
// 15. Micro-helper & N08 single-caller trivial helper inlining
// ============================================================================

/// Inline 1–3 line single-caller pure private helpers directly into their sole callsites
/// and delete the helper declarations.
pub fn inline_micro_helpers(cx: &FileRewriteCx<'_>, call_spans: &[Span], strategy: &'static str, step: String) -> Option<RewriteCandidate> {
    if call_spans.is_empty() {
        return None;
    }
    let edits = with_nodes(cx.path, cx.text, |prog, sem| {
        // Index non-exported top-level function / arrow declarations by SymbolId.
        struct HelperDecl<'a> {
            stmt_span: OxcSpan,
            params: Vec<(String, SymbolId)>,
            ret_expr: &'a Expression<'a>,
            is_async: bool,
            fn_span: OxcSpan,
        }
        let mut helpers: BTreeMap<SymbolId, HelperDecl<'_>> = BTreeMap::new();
        for stmt in &prog.body {
            match stmt {
                Statement::FunctionDeclaration(f) if !f.generator && f.params.rest.is_none() => {
                    let Some(id) = &f.id else { continue };
                    let Some(sym) = id.symbol_id.get() else { continue };
                    let Some(body) = &f.body else { continue };
                    let Some(ret_expr) = single_return_expr(&body.statements) else { continue };
                    if let Some(params) = simple_params(&f.params) {
                        helpers.insert(sym, HelperDecl { stmt_span: stmt.span(), params, ret_expr, is_async: f.r#async, fn_span: f.span });
                    }
                }
                Statement::VariableDeclaration(v) if v.declarations.len() == 1 => {
                    let d = &v.declarations[0];
                    let Some(id) = d.id.get_binding_identifier() else { continue };
                    let Some(sym) = id.symbol_id.get() else { continue };
                    let Some(Expression::ArrowFunctionExpression(f)) = d.init.as_ref().map(|e| e.get_inner_expression()) else {
                        continue;
                    };
                    if f.params.rest.is_some() {
                        continue;
                    }
                    let ret_expr = match &f.body {
                        ArrowFunctionBody::FunctionBody(b) => single_return_expr(&b.statements),
                        other => other.as_expression(),
                    };
                    let Some(ret_expr) = ret_expr else { continue };
                    if let Some(params) = simple_params(&f.params) {
                        helpers.insert(sym, HelperDecl { stmt_span: stmt.span(), params, ret_expr, is_async: f.r#async, fn_span: f.span });
                    }
                }
                _ => {}
            }
        }

        let mut edits = Vec::new();
        let mut inlined_count = 0usize;
        let mut deleted_syms: BTreeSet<SymbolId> = BTreeSet::new();

        for node in sem.nodes().iter() {
            let AstKind::CallExpression(call) = node.kind() else { continue };
            if !call_spans.iter().any(|sp| sp.start == call.span.start && sp.end == call.span.end) {
                continue;
            }
            let Expression::Identifier(callee) = call.callee.get_inner_expression() else { continue };
            let Some(sym) = callee.reference_id.get().and_then(|r| sem.scoping().get_reference(r).symbol_id()) else {
                continue;
            };
            let Some(helper) = helpers.get(&sym) else { continue };
            if helper.is_async || deleted_syms.contains(&sym) {
                continue;
            }
            // Verify single callsite (zero other references).
            if sem.scoping().get_resolved_references(sym).count() != 1 {
                continue;
            }
            if call.arguments.len() != helper.params.len() {
                continue;
            }
            // Extract argument texts and verify purity/single-use for non-trivial args.
            let mut arg_texts = Vec::with_capacity(helper.params.len());
            let mut ok = true;
            for (arg, (_, psym)) in call.arguments.iter().zip(&helper.params) {
                let Some(expr) = arg.as_expression() else {
                    ok = false;
                    break;
                };
                let use_count = sem.scoping().get_resolved_references(*psym).count();
                let trivial = matches!(
                    expr.get_inner_expression(),
                    Expression::Identifier(_)
                        | Expression::StringLiteral(_)
                        | Expression::NumericLiteral(_)
                        | Expression::BooleanLiteral(_)
                        | Expression::NullLiteral(_)
                        | Expression::StaticMemberExpression(_)
                );
                if (!trivial && use_count > 1) || sem.scoping().get_resolved_references(*psym).any(|r| r.is_write()) {
                    ok = false;
                    break;
                }
                let raw = expr.span().source_text(cx.text);
                let wrapped = if needs_parens_in_substitution(expr) { format!("({raw})") } else { raw.to_string() };
                arg_texts.push(wrapped);
            }
            if !ok {
                continue;
            }
            // Verify helper doesn't reference itself (non-recursive).
            let ret_span = helper.ret_expr.span();
            if helper.fn_span.contains_inclusive(call.span) {
                continue;
            }
            // Perform symbol-resolved parameter substitution on `ret_expr`.
            let mut subst: Vec<(usize, usize, String)> = Vec::new();
            let base = ret_span.start as usize;
            let mut body_out = ret_span.source_text(cx.text).to_string();
            for ((pname, psym), arg_text) in helper.params.iter().zip(&arg_texts) {
                for r in sem.scoping().get_resolved_references(*psym) {
                    let sp = sem.nodes().kind(r.node_id()).span();
                    if !ret_span.contains_inclusive(sp) {
                        ok = false;
                        break;
                    }
                    let parent = sem.nodes().parent_kind(r.node_id());
                    let text = if matches!(parent, AstKind::ObjectProperty(p) if p.shorthand) {
                        format!("{pname}: {arg_text}")
                    } else {
                        arg_text.clone()
                    };
                    subst.push((sp.start as usize - base, sp.end as usize - base, text));
                }
            }
            if !ok {
                continue;
            }
            subst.sort_by_key(|(s, e, _)| (*s, *e));
            if subst.windows(2).any(|w| w[0].1 > w[1].0) {
                continue;
            }
            for (s, e, t) in subst.into_iter().rev() {
                body_out.replace_range(s..e, &t);
            }
            let parent = sem.nodes().parent_kind(node.id());
            let final_expr =
                if matches!(parent, AstKind::StaticMemberExpression(_) | AstKind::BinaryExpression(_) | AstKind::UnaryExpression(_))
                    && needs_parens_in_substitution(helper.ret_expr)
                {
                    format!("({body_out})")
                } else {
                    body_out
                };
            edits.push(rep(cx.file, call.span.start, call.span.end, final_expr));
            let (ds, de) = statement_deletion_bounds(cx.text, helper.stmt_span.start as usize, helper.stmt_span.end as usize);
            edits.push(rep(cx.file, ds as u32, de as u32, ""));
            deleted_syms.insert(sym);
            inlined_count += 1;
        }
        (inlined_count > 0).then_some(edits)
    })??;
    if !valid_file_edits(cx, &edits) {
        return None;
    }
    Some(RewriteCandidate { strategy, step, edits, text: None, cascading: false })
}

fn single_return_expr<'a>(stmts: &'a [Statement<'a>]) -> Option<&'a Expression<'a>> {
    let [Statement::ReturnStatement(r)] = stmts else { return None };
    r.argument.as_ref()
}

fn simple_params(params: &FormalParameters<'_>) -> Option<Vec<(String, SymbolId)>> {
    let mut out = Vec::with_capacity(params.items.len());
    for p in &params.items {
        if p.initializer.is_some() {
            return None;
        }
        let id = p.pattern.get_binding_identifier()?;
        out.push((id.name.to_string(), id.symbol_id.get()?));
    }
    Some(out)
}

fn needs_parens_in_substitution(expr: &Expression<'_>) -> bool {
    matches!(
        expr.get_inner_expression(),
        Expression::BinaryExpression(_)
            | Expression::LogicalExpression(_)
            | Expression::ConditionalExpression(_)
            | Expression::AssignmentExpression(_)
            | Expression::SequenceExpression(_)
            | Expression::ObjectExpression(_)
    )
}

// ============================================================================
// 16. Stateless class -> plain module functions (`stateless-class`)
// ============================================================================

pub fn flatten_stateless_class(cx: &FileRewriteCx<'_>, class_span: Span) -> Option<RewriteCandidate> {
    let nl = newline(cx.text);
    let (class_name, edits) = with_nodes(cx.path, cx.text, |prog, sem| {
        for stmt in &prog.body {
            let Statement::ClassDeclaration(class) = stmt else { continue };
            if class.span.start != class_span.start {
                continue;
            }
            let id = class.id.as_ref()?;
            let sym = id.symbol_id.get()?;
            let cname = id.name.to_string();
            let mut fn_names: BTreeMap<String, String> = BTreeMap::new();
            let mut fn_defs: Vec<String> = Vec::new();
            let mut used = BTreeSet::new();

            let mut top_names = BTreeSet::new();
            for s in &prog.body {
                if s.span() != stmt.span() {
                    collect_top_level_binding_names(s, &mut top_names);
                }
            }
            for elem in &class.body.body {
                let ClassElement::MethodDefinition(m) = elem else { return None };
                if m.kind == MethodDefinitionKind::Constructor {
                    continue;
                }
                if m.kind != MethodDefinitionKind::Method {
                    return None;
                }
                let mname = key_name(&m.key)?.to_string();
                let cand = if !top_names.contains(&mname) && !used.contains(&mname) {
                    mname.clone()
                } else {
                    fresh_ident(&used, cx.text, &format!("{}{}", to_camel(&cname), to_pascal(&mname)))
                };
                used.insert(cand.clone());
                let async_kw = if m.value.r#async { "async " } else { "" };
                let tparams = m.value.type_parameters.as_ref().map(|t| t.span.source_text(cx.text)).unwrap_or("");
                let params = m.value.params.span.source_text(cx.text);
                let ret = m.value.return_type.as_ref().map(|r| r.span.source_text(cx.text)).unwrap_or("");
                let body = m.value.body.as_ref()?.span.source_text(cx.text);
                fn_defs.push(format!("{async_kw}function {cand}{tparams}{params}{ret} {body}"));
                fn_names.insert(mname, cand);
            }
            if fn_defs.is_empty() {
                return None;
            }
            let mut edits = vec![rep(cx.file, stmt.span().start, stmt.span().end, fn_defs.join(&format!("{nl}{nl}")))];
            for r in sem.scoping().get_resolved_references(sym) {
                if r.is_type() {
                    return None;
                }
                let pid = sem.nodes().parent_id(r.node_id());
                let obj_node = match sem.nodes().kind(pid) {
                    AstKind::NewExpression(_) => pid,
                    _ => r.node_id(),
                };
                let member_id = sem.nodes().parent_id(obj_node);
                let AstKind::StaticMemberExpression(member) = sem.nodes().kind(member_id) else { return None };
                let target = fn_names.get(member.property.name.as_str())?;
                edits.push(rep(cx.file, member.span.start, member.span.end, target.clone()));
            }
            return Some((cname, edits));
        }
        None
    })??;
    if !valid_file_edits(cx, &edits) {
        return None;
    }
    Some(RewriteCandidate {
        strategy: "flatten-stateless-class",
        step: format!("replace stateless class `{class_name}` with plain module functions"),
        edits,
        text: None,
        cascading: false,
    })
}

// ============================================================================
// 17. Feature-envy method extraction (`feature-envy`)
// ============================================================================

pub fn extract_feature_envy_method(cx: &FileRewriteCx<'_>, method_span: Span, class_is_closed: bool) -> Option<RewriteCandidate> {
    let nl = newline(cx.text);
    let (method_name, edits) = with_nodes(cx.path, cx.text, |prog, sem| {
        for stmt in &prog.body {
            let class = match stmt {
                Statement::ClassDeclaration(c) => Some(c),
                Statement::ExportDeclaration(e) => match &e.declaration {
                    Declaration::ClassDeclaration(c) => Some(c),
                    _ => None,
                },
                _ => None,
            };
            let Some(class) = class else { continue };
            let Some(method_elem) =
                class.body.body.iter().find(|el| matches!(el, ClassElement::MethodDefinition(m) if m.span.start == method_span.start))
            else {
                continue;
            };
            let ClassElement::MethodDefinition(m) = method_elem else { continue };
            let is_private =
                matches!(m.accessibility, Some(TSAccessibility::Private)) || matches!(&m.key, PropertyKey::PrivateIdentifier(_));
            if !is_private && !class_is_closed {
                return None;
            }
            let mname = match &m.key {
                PropertyKey::PrivateIdentifier(p) => format!("#{}", p.name),
                other => key_name(other)?.to_string(),
            };
            let raw_name = mname.trim_start_matches('#');
            let mut top_names = BTreeSet::new();
            for s in &prog.body {
                collect_top_level_binding_names(s, &mut top_names);
            }
            let fn_name = if !top_names.contains(raw_name) { raw_name.to_string() } else { fresh_ident(&top_names, cx.text, raw_name) };

            let async_kw = if m.value.r#async { "async " } else { "" };
            let tparams = m.value.type_parameters.as_ref().map(|t| t.span.source_text(cx.text)).unwrap_or("");
            let params = m.value.params.span.source_text(cx.text);
            let ret = m.value.return_type.as_ref().map(|r| r.span.source_text(cx.text)).unwrap_or("");
            let body = m.value.body.as_ref()?.span.source_text(cx.text);
            let fn_def = format!("{async_kw}function {fn_name}{tparams}{params}{ret} {body}");

            let mut edits = Vec::new();
            let (ds, de) = statement_deletion_bounds(cx.text, m.span.start as usize, m.span.end as usize);
            edits.push(rep(cx.file, ds as u32, de as u32, ""));
            edits.push(rep(cx.file, stmt.span().end, stmt.span().end, format!("{nl}{nl}{fn_def}")));

            // Rewrite all `this.m(...)` / `this.#m(...)` calls inside class body.
            let mut found_call = false;
            for node in sem.nodes().iter() {
                let AstKind::CallExpression(call) = node.kind() else { continue };
                if !class.span.contains_inclusive(call.span) && !class_is_closed {
                    continue;
                }
                match call.callee.get_inner_expression() {
                    Expression::StaticMemberExpression(mem)
                        if mem.property.name == raw_name && matches!(mem.object.get_inner_expression(), Expression::ThisExpression(_)) =>
                    {
                        edits.push(rep(cx.file, mem.span.start, mem.span.end, fn_name.clone()));
                        found_call = true;
                    }
                    Expression::PrivateFieldExpression(pf)
                        if pf.field.name == raw_name && matches!(pf.object.get_inner_expression(), Expression::ThisExpression(_)) =>
                    {
                        edits.push(rep(cx.file, pf.span.start, pf.span.end, fn_name.clone()));
                        found_call = true;
                    }
                    _ => {}
                }
            }
            // If non-private closed class and there are non-this external member calls in the file, skip unless all resolved.
            if !is_private && !found_call {
                let class_sym = class.id.as_ref().and_then(|id| id.symbol_id.get())?;
                let mut instance_syms: BTreeSet<SymbolId> = BTreeSet::new();
                for r in sem.scoping().get_resolved_references(class_sym) {
                    let pid = sem.nodes().parent_id(r.node_id());
                    if matches!(sem.nodes().kind(pid), AstKind::NewExpression(_)) {
                        let gpid = sem.nodes().parent_id(pid);
                        if let AstKind::VariableDeclarator(vd) = sem.nodes().kind(gpid)
                            && let Some(isym) = vd.id.get_binding_identifier().and_then(|b| b.symbol_id.get())
                        {
                            instance_syms.insert(isym);
                        }
                    }
                }
                for isym in instance_syms {
                    for r in sem.scoping().get_resolved_references(isym) {
                        let pid = sem.nodes().parent_id(r.node_id());
                        if let AstKind::StaticMemberExpression(mem) = sem.nodes().kind(pid)
                            && mem.property.name == raw_name
                        {
                            edits.push(rep(cx.file, mem.span.start, mem.span.end, fn_name.clone()));
                        }
                    }
                }
            }
            return Some((mname, edits));
        }
        None
    })??;
    if !valid_file_edits(cx, &edits) {
        return None;
    }
    Some(RewriteCandidate {
        strategy: "extract-feature-envy",
        step: format!("extract stateless feature-envy method `{method_name}` into a standalone function"),
        edits,
        text: None,
        cascading: false,
    })
}

// ============================================================================
// 18. Low-cohesion class split (`low-cohesion-class`)
// ============================================================================

pub fn split_low_cohesion_class(cx: &FileRewriteCx<'_>, class_span: Span, is_exported: bool) -> Option<RewriteCandidate> {
    if is_exported {
        return None;
    }
    let nl = newline(cx.text);
    let (cname, split_name, edits) = with_nodes(cx.path, cx.text, |prog, sem| {
        for stmt in &prog.body {
            let Statement::ClassDeclaration(class) = stmt else { continue };
            if class.span.start != class_span.start || class.heritage.is_some() || !class.decorators.is_empty() {
                continue;
            }
            let id = class.id.as_ref()?;
            let sym = id.symbol_id.get()?;
            let cname = id.name.to_string();

            // Bail if class has a non-empty constructor (to avoid mis-splitting ctor init logic).
            if class.body.body.iter().any(|el| {
                matches!(el, ClassElement::MethodDefinition(m) if m.kind == MethodDefinitionKind::Constructor && m.value.body.as_ref().is_some_and(|b| !b.statements.is_empty()))
            }) {
                return None;
            }

            let mut methods: Vec<(String, OxcSpan, usize)> = Vec::new();
            let mut fields: Vec<(String, usize)> = Vec::new();
            for (idx, el) in class.body.body.iter().enumerate() {
                match el {
                    ClassElement::MethodDefinition(m) if !m.r#static && m.kind != MethodDefinitionKind::Constructor => {
                        let name = key_name(&m.key)?.to_string();
                        methods.push((name, m.value.span, idx));
                    }
                    ClassElement::PropertyDefinition(p) if !p.r#static => {
                        let name = key_name(&p.key)?.to_string();
                        fields.push((name, idx));
                    }
                    ClassElement::MethodDefinition(m) if m.kind == MethodDefinitionKind::Constructor => {}
                    _ => return None,
                }
            }
            let mut parent: BTreeMap<String, String> =
                methods.iter().map(|(n, _, _)| (n.clone(), n.clone())).chain(fields.iter().map(|(n, _)| (n.clone(), n.clone()))).collect();
            fn find(p: &BTreeMap<String, String>, mut k: String) -> String {
                while p.get(&k).is_some_and(|v| v != &k) {
                    k = p[&k].clone();
                }
                k
            }
            for (mname, mspan, _) in &methods {
                for node in sem.nodes().iter() {
                    let AstKind::StaticMemberExpression(m) = node.kind() else { continue };
                    if !mspan.contains_inclusive(m.span) || !matches!(m.object.get_inner_expression(), Expression::ThisExpression(_)) {
                        continue;
                    }
                    let prop = m.property.name.as_str();
                    if parent.contains_key(prop) {
                        let a = find(&parent, mname.clone());
                        let b = find(&parent, prop.to_string());
                        parent.insert(a, b);
                    }
                }
            }
            let mut groups: BTreeMap<String, Vec<usize>> = BTreeMap::new();
            let mut group_names: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
            for (n, _, idx) in &methods {
                let r = find(&parent, n.clone());
                groups.entry(r.clone()).or_default().push(*idx);
                group_names.entry(r).or_default().insert(n.clone());
            }
            for (n, idx) in &fields {
                let r = find(&parent, n.clone());
                groups.entry(r.clone()).or_default().push(*idx);
                group_names.entry(r).or_default().insert(n.clone());
            }
            if groups.len() < 2 {
                return None;
            }
            let mut ordered_groups: Vec<(String, Vec<usize>)> = groups.into_iter().collect();
            ordered_groups.sort_by_key(|(_, idxs)| std::cmp::Reverse(idxs.len()));
            let second_root = ordered_groups[1].0.clone();
            let second_set: BTreeSet<usize> = ordered_groups[1].1.iter().copied().collect();
            let second_members = &group_names[&second_root];

            let split_name = fresh_ident(&BTreeSet::new(), cx.text, &format!("{cname}Part"));
            let mut first_body = Vec::new();
            let mut second_body = Vec::new();
            for (idx, el) in class.body.body.iter().enumerate() {
                let raw = el.span().source_text(cx.text);
                if second_set.contains(&idx) {
                    second_body.push(format!("  {raw}"));
                } else {
                    first_body.push(format!("  {raw}"));
                }
            }
            let new_classes =
                format!("class {cname} {{{nl}{}{nl}}}{nl}{nl}class {split_name} {{{nl}{}{nl}}}", first_body.join(nl), second_body.join(nl));
            let mut edits = vec![rep(cx.file, stmt.span().start, stmt.span().end, new_classes)];

            // Rewrite local `const x = new C()` variables where both/either group is used.
            for r in sem.scoping().get_resolved_references(sym) {
                let pid = sem.nodes().parent_id(r.node_id());
                let AstKind::NewExpression(ne) = sem.nodes().kind(pid) else { return None };
                if !ne.arguments.is_empty() {
                    return None;
                }
                let gpid = sem.nodes().parent_id(pid);
                let AstKind::VariableDeclarator(vd) = sem.nodes().kind(gpid) else { return None };
                let var_id = vd.id.get_binding_identifier()?;
                let var_sym = var_id.symbol_id.get()?;
                let decl_parent = sem.nodes().parent_id(gpid);
                let decl_span = sem.nodes().kind(decl_parent).span();
                let mut uses_first = false;
                let mut uses_second = false;
                let mut second_refs = Vec::new();
                for vr in sem.scoping().get_resolved_references(var_sym) {
                    let mpid = sem.nodes().parent_id(vr.node_id());
                    let AstKind::StaticMemberExpression(mem) = sem.nodes().kind(mpid) else { return None };
                    if second_members.contains(mem.property.name.as_str()) {
                        uses_second = true;
                        second_refs.push(sem.nodes().kind(vr.node_id()).span());
                    } else {
                        uses_first = true;
                    }
                }
                if uses_second && !uses_first {
                    edits.push(rep(cx.file, ne.span.start, ne.span.end, format!("new {split_name}()")));
                } else if uses_second && uses_first {
                    let sub_var = fresh_ident(&BTreeSet::new(), cx.text, &format!("{}Part", var_id.name));
                    let indent = line_indent(cx.text, decl_span.start as usize);
                    edits.push(rep(cx.file, decl_span.end, decl_span.end, format!("{nl}{indent}const {sub_var} = new {split_name}()")));
                    for sp in second_refs {
                        edits.push(rep(cx.file, sp.start, sp.end, sub_var.clone()));
                    }
                }
            }
            return Some((cname, split_name, edits));
        }
        None
    })??;
    if !valid_file_edits(cx, &edits) {
        return None;
    }
    Some(RewriteCandidate {
        strategy: "split-low-cohesion-class",
        step: format!("split disconnected group from `{cname}` into `{split_name}`"),
        edits,
        text: None,
        cascading: false,
    })
}

// ============================================================================
// 19. Inlined-slice-complexity helper options bundling (`inlined-slice-complexity`)
// ============================================================================

pub fn bundle_slice_helper_params(cx: &FileRewriteCx<'_>, helper_spans: &[Span]) -> Option<RewriteCandidate> {
    if helper_spans.is_empty() {
        return None;
    }
    let edits = with_nodes(cx.path, cx.text, |prog, sem| {
        let mut edits = Vec::new();
        let mut bundled = 0usize;
        for stmt in &prog.body {
            let Statement::FunctionDeclaration(f) = stmt else { continue };
            if !helper_spans.iter().any(|sp| sp.start == f.span.start) {
                continue;
            }
            if f.params.items.len() < 3 || f.params.rest.is_some() {
                continue;
            }
            let Some(id) = &f.id else { continue };
            let Some(sym) = id.symbol_id.get() else { continue };
            let refs: Vec<_> = sem.scoping().get_resolved_references(sym).collect();
            if refs.len() != 1 {
                continue;
            }
            let pid = sem.nodes().parent_id(refs[0].node_id());
            let AstKind::CallExpression(call) = sem.nodes().kind(pid) else { continue };
            if call.arguments.len() != f.params.items.len() {
                continue;
            }
            let mut names = Vec::new();
            let mut types = Vec::new();
            let mut ok = true;
            for p in &f.params.items {
                if p.initializer.is_some() {
                    ok = false;
                    break;
                }
                let Some(bid) = p.pattern.get_binding_identifier() else {
                    ok = false;
                    break;
                };
                let Some(ann) = &p.type_annotation else {
                    ok = false;
                    break;
                };
                let opt = if p.optional { "?" } else { "" };
                names.push(bid.name.to_string());
                types.push(format!("{}{opt}: {}", bid.name, ann.type_annotation.span().source_text(cx.text)));
            }
            if !ok {
                continue;
            }
            let mut call_fields = Vec::new();
            for (name, arg) in names.iter().zip(&call.arguments) {
                let Some(ae) = arg.as_expression() else {
                    ok = false;
                    break;
                };
                let val = ae.span().source_text(cx.text).trim();
                if val == name {
                    call_fields.push(name.clone());
                } else {
                    call_fields.push(format!("{name}: {val}"));
                }
            }
            if !ok {
                continue;
            }
            let new_params = format!("({{ {} }}: {{ {} }})", names.join(", "), types.join("; "));
            edits.push(rep(cx.file, f.params.span.start, f.params.span.end, new_params));
            let arg_start = call.arguments.first()?.span().start;
            let arg_end = call.arguments.last()?.span().end;
            edits.push(rep(cx.file, arg_start, arg_end, format!("{{ {} }}", call_fields.join(", "))));
            bundled += 1;
        }
        (bundled > 0).then_some(edits)
    })??;
    if !valid_file_edits(cx, &edits) {
        return None;
    }
    Some(RewriteCandidate {
        strategy: "bundle-slice-helper-params",
        step: format!("bundle multi-parameter slice helper arguments into options objects in {}", cx.path),
        edits,
        text: None,
        cascading: false,
    })
}

// ============================================================================
// 20. Duplicate store factory consolidation (`duplicate-store-factory`)
// ============================================================================

pub fn consolidate_store_factory(cx: &FileRewriteCx<'_>, factory_name: &str) -> Option<RewriteCandidate> {
    let nl = newline(cx.text);
    let (hook_name, edits) = with_nodes(cx.path, cx.text, |_, sem| {
        let mut memos: Vec<(OxcSpan, String, String)> = Vec::new();
        for node in sem.nodes().iter() {
            let AstKind::CallExpression(call) = node.kind() else { continue };
            let Expression::Identifier(callee) = call.callee.get_inner_expression() else { continue };
            if callee.name != factory_name {
                continue;
            }
            let mut memo_node = None;
            for pid in sem.nodes().ancestor_ids(node.id()) {
                if let AstKind::CallExpression(mc) = sem.nodes().kind(pid)
                    && matches!(mc.callee.get_inner_expression(), Expression::Identifier(id) if id.name == "useMemo")
                {
                    memo_node = Some(mc);
                    break;
                }
            }
            let Some(mc) = memo_node else { continue };
            if mc.arguments.len() != 2 {
                continue;
            }
            let args_text = call.arguments.iter().map(|a| a.span().source_text(cx.text).trim().to_string()).collect::<Vec<_>>().join(", ");
            let deps_text = mc.arguments[1].span().source_text(cx.text).trim().to_string();
            memos.push((mc.span, args_text, deps_text));
        }
        if memos.len() < 2 {
            return None;
        }
        // Only consolidate when every memo constructs the store with the same empty/literal args & empty deps.
        let first_args = &memos[0].1;
        let first_deps = &memos[0].2;
        if first_deps != "[]" || !first_args.is_empty() || memos.iter().any(|(_, a, d)| a != first_args || d != first_deps) {
            return None;
        }
        let stem = factory_name.strip_prefix("create").unwrap_or(factory_name);
        let hook_name = fresh_ident(&BTreeSet::new(), cx.text, &format!("use{stem}"));
        let hook_src = format!("function {hook_name}() {{{nl}  return useMemo(() => {factory_name}(), []){nl}}}");
        let mut edits = Vec::new();
        for (sp, _, _) in &memos {
            edits.push(rep(cx.file, sp.start, sp.end, format!("{hook_name}()")));
        }
        let ins = cx.text.len() as u32;
        edits.push(rep(cx.file, ins, ins, format!("{nl}{nl}{hook_src}{nl}")));
        Some((hook_name, edits))
    })??;
    if !valid_file_edits(cx, &edits) {
        return None;
    }
    Some(RewriteCandidate {
        strategy: "consolidate-store-factory",
        step: format!("extract shared `{hook_name}` hook for `{factory_name}` store creation"),
        edits,
        text: None,
        cascading: false,
    })
}

// ============================================================================
// 21. Prop-drilling context bundling (`prop-drilling`)
// ============================================================================

pub struct DrillHop<'a> {
    pub cx: FileRewriteCx<'a>,
    pub fn_span: Span,
    pub param_index: usize,
    pub param_name: String,
}

/// Bundle a drilled parameter along a closed 4+ hop chain into a `ctx: { <name>: <Type> }` object,
/// rewriting head callsites, intermediate forwarders, and leaf reads.
pub fn bundle_prop_drilling(hops: &[DrillHop<'_>], head_callers: &[(&FileRewriteCx<'_>, Span)]) -> Option<RewriteCandidate> {
    if hops.len() < 4 || head_callers.is_empty() {
        return None;
    }
    let prop_name = &hops[0].param_name;
    let mut edits = Vec::new();
    let mut touched_files: BTreeMap<FileId, &FileRewriteCx<'_>> = BTreeMap::new();

    // Rewrite each function in the chain.
    for (hop_idx, hop) in hops.iter().enumerate() {
        let is_leaf = hop_idx + 1 == hops.len();
        let hop_edits = with_nodes(hop.cx.path, hop.cx.text, |_, sem| {
            let mut local = Vec::new();
            for node in sem.nodes().iter() {
                let params = match node.kind() {
                    AstKind::Function(f) if f.span.start == hop.fn_span.start => &f.params,
                    AstKind::ArrowFunctionExpression(f) if f.span.start == hop.fn_span.start => &f.params,
                    _ => continue,
                };
                if params.items.iter().any(|p| p.pattern.get_binding_identifier().is_some_and(|b| b.name == "ctx")) {
                    return None;
                }
                let p = params.items.get(hop.param_index)?;
                let bid = p.pattern.get_binding_identifier()?;
                if bid.name.as_str() != hop.param_name {
                    return None;
                }
                let sym = bid.symbol_id.get()?;
                let ty = p.type_annotation.as_ref()?.type_annotation.span().source_text(hop.cx.text);
                local.push(rep(hop.cx.file, p.span.start, p.span.end, format!("ctx: {{ {prop_name}: {ty} }}")));
                for r in sem.scoping().get_resolved_references(sym) {
                    let sp = sem.nodes().kind(r.node_id()).span();
                    let parent = sem.nodes().parent_kind(r.node_id());
                    let replacement = if is_leaf {
                        if matches!(parent, AstKind::ObjectProperty(op) if op.shorthand) {
                            format!("{prop_name}: ctx.{prop_name}")
                        } else {
                            format!("ctx.{prop_name}")
                        }
                    } else {
                        "ctx".to_string()
                    };
                    local.push(rep(hop.cx.file, sp.start, sp.end, replacement));
                }
                return Some(local);
            }
            None
        })??;
        edits.extend(hop_edits);
        touched_files.insert(hop.cx.file, &hop.cx);
    }

    // Rewrite each head callsite argument at `hops[0].param_index` to `{ <prop_name>: <arg> }`.
    let head_idx = hops[0].param_index;
    for (caller_cx, call_span) in head_callers {
        let ce = with_nodes(caller_cx.path, caller_cx.text, |_, sem| {
            for node in sem.nodes().iter() {
                let AstKind::CallExpression(call) = node.kind() else { continue };
                if call.span.start != call_span.start {
                    continue;
                }
                let arg = call.arguments.get(head_idx)?.as_expression()?;
                let raw = arg.span().source_text(caller_cx.text).trim();
                let wrapped = if raw == prop_name { format!("{{ {prop_name} }}") } else { format!("{{ {prop_name}: {raw} }}") };
                return Some(rep(caller_cx.file, arg.span().start, arg.span().end, wrapped));
            }
            None
        })??;
        edits.push(ce);
        touched_files.insert(caller_cx.file, caller_cx);
    }

    for cx in touched_files.values() {
        if !valid_file_edits(cx, &edits) {
            return None;
        }
    }
    Some(RewriteCandidate {
        strategy: "bundle-drilled-prop",
        step: format!("bundle drilled parameter `{prop_name}` into `ctx` across {} functions", hops.len()),
        edits,
        text: None,
        cascading: false,
    })
}

// ============================================================================
// 22. Upgrade 3 / N09: Class tagged-state synthesis (`MachineKind::Class`)
// ============================================================================

/// Synthesize a discriminated `private state: <TypeName>` (or `#state`) union field for a class
/// with coupled optional/boolean/nullable fields, replacing all contiguous write batches with
/// atomic state transitions and updating reads inside the class body.
pub fn class_tagged_state_rewrite(
    cx: &FileRewriteCx<'_>,
    machine: &StateMachine,
    slots: &[usize],
    type_name: &str,
    union_def: &str,
) -> Option<(Span, String)> {
    if machine.kind != MachineKind::Class || slots.len() < 2 {
        return None;
    }
    let path = cx.path;
    let source = cx.text;
    let nl = newline(source);
    let lines = LineIndex::new(source);

    with_nodes(path, source, |prog, sem| {
        if source.contains("eval(") {
            return None;
        }
        // Find the target class statement and Class node.
        let mut target_stmt_span: Option<OxcSpan> = None;
        let mut target_class: Option<&oxc_ast::ast::Class<'_>> = None;
        for stmt in &prog.body {
            match stmt {
                Statement::ClassDeclaration(c) if c.span.start == machine.span.start => {
                    target_stmt_span = Some(stmt.span());
                    target_class = Some(c);
                    break;
                }
                Statement::ExportDeclaration(e) => {
                    if let Declaration::ClassDeclaration(c) = &e.declaration
                        && c.span.start == machine.span.start
                    {
                        target_stmt_span = Some(stmt.span());
                        target_class = Some(c);
                        break;
                    }
                }
                _ => {}
            }
        }
        let class = target_class?;
        let stmt_span = target_stmt_span?;

        let final_type_name = fresh_ident(&BTreeSet::new(), source, type_name);
        let final_union_def = if final_type_name == type_name {
            union_def.to_string()
        } else {
            union_def.replacen(&format!("type {type_name} ="), &format!("type {final_type_name} ="), 1)
        };

        // Map slot names (as written in class, e.g. `#receipt` or `receipt`) -> metadata.
        struct SlotInfo {
            raw_name: String,
            clean_name: String,
            is_hash_private: bool,
            domain: SlotDomain,
            null_default: bool,
            prop_span: OxcSpan,
            init_field: Option<String>,
        }
        let mut slot_map: BTreeMap<String, SlotInfo> = BTreeMap::new();
        let mut any_hash = false;

        for &slot_idx in slots {
            let slot = &machine.slots[slot_idx];
            let prop = class.body.body.iter().find_map(|el| match el {
                ClassElement::PropertyDefinition(p) if p.span.start == slot.span.start => Some(p),
                _ => None,
            })?;
            if prop.r#static || !matches!(&prop.key, PropertyKey::StaticIdentifier(_) | PropertyKey::PrivateIdentifier(_)) {
                return None;
            }
            let is_hash = matches!(&prop.key, PropertyKey::PrivateIdentifier(_));
            any_hash |= is_hash;
            let raw_name = slot.name.clone();
            let clean_name = raw_name.trim_start_matches('#').to_string();
            let (init_field, null_default) = match &prop.value {
                None => (None, false),
                Some(expr) => {
                    let v = expr.span().source_text(source).trim();
                    if v == "null" {
                        (None, true)
                    } else if v == "undefined" {
                        (None, false)
                    } else {
                        (Some(format!("{clean_name}: {v}")), false)
                    }
                }
            };
            slot_map.insert(
                raw_name.clone(),
                SlotInfo {
                    raw_name,
                    clean_name,
                    is_hash_private: is_hash,
                    domain: slot.domain.clone(),
                    null_default,
                    prop_span: prop.span,
                    init_field,
                },
            );
        }

        // Check that no external code reads/writes these non-hash fields outside `class.span`.
        let field_clean_names: BTreeSet<&str> = slot_map.values().map(|s| s.clean_name.as_str()).collect();
        for node in sem.nodes().iter() {
            let AstKind::StaticMemberExpression(m) = node.kind() else { continue };
            if field_clean_names.contains(m.property.name.as_str()) && !class.span.contains_inclusive(m.span) {
                return None;
            }
        }

        let state_field_base = if any_hash { "#state" } else { "state" };
        let state_field = if any_hash {
            format!("#{}", fresh_ident(&BTreeSet::new(), class.span.source_text(source), "state"))
        } else {
            fresh_ident(&BTreeSet::new(), class.span.source_text(source), "state")
        };
        let state_decl_prefix = if state_field.starts_with('#') { state_field.clone() } else { format!("private {state_field}") };
        let _ = state_field_base;

        // Collect all writes (`this.x = expr` / `this.#x = expr`) and reads inside the class body.
        let mut writes: Vec<(OxcSpan, String, Option<String>)> = Vec::new();
        let mut changes: Vec<(OxcSpan, String)> = Vec::new();

        for node in sem.nodes().iter() {
            if !class.span.contains_inclusive(node.kind().span()) {
                continue;
            }
            let (member_span, raw_key) = match node.kind() {
                AstKind::StaticMemberExpression(m) if matches!(m.object.get_inner_expression(), Expression::ThisExpression(_)) => {
                    (m.span, m.property.name.to_string())
                }
                AstKind::PrivateFieldExpression(p) if matches!(p.object.get_inner_expression(), Expression::ThisExpression(_)) => {
                    (p.span, format!("#{}", p.field.name))
                }
                _ => continue,
            };
            let Some(info) = slot_map.get(&raw_key) else { continue };
            let pid = sem.nodes().parent_id(node.id());
            let is_write = match sem.nodes().kind(pid) {
                AstKind::AssignmentExpression(a) if a.left.span() == member_span => {
                    if a.operator != AssignmentOperator::Assign {
                        return None;
                    }
                    let stmt_id = sem.nodes().parent_id(pid);
                    let AstKind::ExpressionStatement(es) = sem.nodes().kind(stmt_id) else { return None };
                    if !is_pure_rhs(&a.right) {
                        return None;
                    }
                    let rhs = a.right.span().source_text(source).trim();
                    let val = (rhs != "null" && rhs != "undefined").then(|| format!("{}: {rhs}", info.clean_name));
                    writes.push((es.span, info.clean_name.clone(), val));
                    true
                }
                AstKind::UpdateExpression(_) => return None,
                AstKind::UnaryExpression(u) if u.operator == UnaryOperator::Delete => return None,
                _ => false,
            };
            if !is_write {
                let read = format!("this.{state_field}.{}", info.clean_name);
                let read = if info.domain == SlotDomain::Nullable && info.null_default { format!("({read} ?? null)") } else { read };
                changes.push((member_span, read));
            }
        }

        writes.sort_by_key(|w| w.0.start);
        if writes.is_empty() {
            return None;
        }

        // Group contiguous write statements into atomic batches.
        let mut batches: Vec<Vec<(OxcSpan, String, Option<String>)>> = Vec::new();
        for w in writes {
            if let Some(last_batch) = batches.last_mut()
                && let Some(prev) = last_batch.last()
                && source[prev.0.end as usize..w.0.start as usize].trim().is_empty()
                && !last_batch.iter().any(|x| x.1 == w.1)
            {
                last_batch.push(w);
            } else {
                batches.push(vec![w]);
            }
        }
        // Every batch must write all slots in the group for an atomic replacement.
        for batch in &batches {
            if batch.len() != slots.len() {
                return None;
            }
            let start = batch.first()?.0.start;
            let end = batch.last()?.0.end;
            let fields: Vec<String> = batch.iter().filter_map(|(_, _, v)| v.clone()).collect();
            let semi = if batch.last()?.0.source_text(source).trim_end().ends_with(';') { ";" } else { "" };
            let obj = if fields.is_empty() { "{}".to_string() } else { format!("{{ {} }}", fields.join(", ")) };
            changes.push((OxcSpan::new(start, end), format!("this.{state_field} = {obj}{semi}")));
        }

        // Replace slot property declarations: emit `private state: T = { ... }` at first slot, remove others.
        let mut prop_spans: Vec<(OxcSpan, Option<String>)> = slot_map.values().map(|s| (s.prop_span, s.init_field.clone())).collect();
        prop_spans.sort_by_key(|(sp, _)| sp.start);
        let init_fields: Vec<String> = prop_spans.iter().filter_map(|(_, f)| f.clone()).collect();
        let first_prop = prop_spans[0].0;
        let semi = if first_prop.source_text(source).trim_end().ends_with(';') { ";" } else { "" };
        let init_obj = if init_fields.is_empty() { "{}".to_string() } else { format!("{{ {} }}", init_fields.join(", ")) };
        changes.push((first_prop, format!("{state_decl_prefix}: {final_type_name} = {init_obj}{semi}")));
        for &(sp, _) in &prop_spans[1..] {
            let (ds, de) = statement_deletion_bounds(source, sp.start as usize, sp.end as usize);
            changes.push((OxcSpan::new(ds as u32, de as u32), String::new()));
        }

        // Prepend the union type definition right before the class statement.
        let indent = line_indent(source, stmt_span.start as usize);
        changes.push((OxcSpan::new(stmt_span.start, stmt_span.start), format!("{final_union_def}{nl}{nl}{indent}")));

        changes.sort_by_key(|(sp, _)| (sp.start, sp.end));
        if changes.windows(2).any(|w| w[0].0.end > w[1].0.start) {
            return None;
        }
        let combined_start = stmt_span.start;
        let combined_end = stmt_span.end;
        let mut replacement = source[combined_start as usize..combined_end as usize].to_owned();
        for (sp, val) in changes.into_iter().rev() {
            let rel_s = (sp.start - combined_start) as usize;
            let rel_e = (sp.end - combined_start) as usize;
            replacement.replace_range(rel_s..rel_e, &val);
        }
        if !valid_after_edits(path, source, &[(combined_start, combined_end, &replacement)]) {
            return None;
        }
        Some((lines.span(combined_start, combined_end), replacement))
    })?
}

// ============================================================================
// 23. Upgrade 3: Relaxed atomic store rewrite for `Module` / `Closure` machines
// ============================================================================

/// Relaxed version of `StateMachine::atomic_store` supporting `.tsx`, fresh identifier naming,
/// uninitialized `let` declarations, `undefined` resets, and pure local/member RHS expressions.
pub fn relaxed_store_rewrite(
    cx: &FileRewriteCx<'_>,
    machine: &StateMachine,
    slots: &[usize],
    type_name: &str,
    union_def: &str,
) -> Option<(Span, String)> {
    if !matches!(machine.kind, MachineKind::Module | MachineKind::Closure) {
        return None;
    }
    let path = cx.path;
    let source = cx.text;
    let lines = LineIndex::new(source);

    with_nodes(path, source, |_, sem| {
        if source.contains("eval(") {
            return None;
        }
        let nodes = sem.nodes();
        let final_ty = fresh_ident(&BTreeSet::new(), source, type_name);
        let binding = fresh_ident(&BTreeSet::new(), source, &format!("{final_ty}Value"));
        let final_def = if final_ty == type_name {
            union_def.to_string()
        } else {
            union_def.replacen(&format!("type {type_name} ="), &format!("type {final_ty} ="), 1)
        };

        let mut declarations = Vec::new();
        let mut writes = Vec::new();
        let mut changes = Vec::new();

        for &slot_idx in slots {
            let slot = &machine.slots[slot_idx];
            let (id, d) = nodes.iter().find_map(|node| match node.kind() {
                AstKind::VariableDeclarator(d) if d.span.start == slot.span.start => Some((node.id(), d)),
                _ => None,
            })?;
            let AstKind::VariableDeclaration(stmt) = nodes.parent_kind(id) else { return None };
            if stmt.kind != VariableDeclarationKind::Let
                || stmt.declarations.len() != 1
                || !matches!(
                    nodes.parent_kind(nodes.parent_id(id)),
                    AstKind::Program(_) | AstKind::FunctionBody(_) | AstKind::BlockStatement(_)
                )
            {
                return None;
            }
            let (init_val, null_default) = match &d.init {
                None => (None, false),
                Some(init) => {
                    if !is_pure_rhs(init) {
                        return None;
                    }
                    let v = init.span().source_text(source).trim();
                    if v == "null" {
                        (None, true)
                    } else if v == "undefined" {
                        (None, false)
                    } else {
                        (Some(format!("{}: {v}", slot.name)), false)
                    }
                }
            };
            declarations.push((stmt.span, slot.name.as_str(), init_val));
            let symbol = d.id.get_binding_identifier()?.symbol_id.get()?;
            for reference in sem.scoping().get_resolved_references(symbol) {
                let node = reference.node_id();
                let parent = nodes.parent_kind(node);
                if reference.is_write() {
                    let AstKind::AssignmentExpression(a) = parent else { return None };
                    let stmt_id = nodes.parent_id(nodes.parent_id(node));
                    let AstKind::ExpressionStatement(expr) = nodes.kind(stmt_id) else { return None };
                    if !matches!(nodes.parent_kind(stmt_id), AstKind::BlockStatement(_) | AstKind::FunctionBody(_) | AstKind::Program(_))
                        || a.operator != AssignmentOperator::Assign
                        || !is_pure_rhs(&a.right)
                    {
                        return None;
                    }
                    let rhs = a.right.span().source_text(source).trim();
                    let v = (rhs != "null" && rhs != "undefined").then(|| format!("{}: {rhs}", slot.name));
                    writes.push((expr.span, slot.name.as_str(), v));
                } else {
                    if matches!(
                        parent,
                        AstKind::ExportSpecifier(_) | AstKind::TSTypeQuery(_) | AstKind::AssignmentTargetPropertyIdentifier(_)
                    ) {
                        return None;
                    }
                    let span = nodes.kind(node).span();
                    let read = format!("{binding}.{}", slot.name);
                    let read = if slot.domain == SlotDomain::Nullable && null_default { format!("({read} ?? null)") } else { read };
                    let read =
                        if matches!(parent, AstKind::ObjectProperty(p) if p.shorthand) { format!("{}: {read}", slot.name) } else { read };
                    changes.push((lines.span(span.start, span.end), read));
                }
            }
        }
        declarations.sort_by_key(|s| s.0.start);
        writes.sort_by_key(|s| s.0.start);
        if writes.is_empty() || !writes.len().is_multiple_of(slots.len()) {
            return None;
        }
        for (i, batch) in std::iter::once(declarations.as_slice()).chain(writes.chunks(slots.len())).enumerate() {
            if batch.iter().map(|(_, name, _)| name).collect::<BTreeSet<_>>().len() != slots.len()
                || batch.windows(2).any(|p| !source[p[0].0.end as usize..p[1].0.start as usize].trim().is_empty())
            {
                return None;
            }
            let span = lines.span(batch.first()?.0.start, batch.last()?.0.end);
            let fields = batch.iter().filter_map(|(.., v)| v.clone()).collect::<Vec<_>>().join(", ");
            let prefix = if i == 0 { format!("{final_def}\nlet {binding}: {final_ty}") } else { binding.clone() };
            changes.push((span, format!("{prefix} = {{ {fields} }};")));
        }
        changes.sort_by_key(|(span, _)| span.start);
        if changes.windows(2).any(|p| p[0].0.end > p[1].0.start) {
            return None;
        }
        let mut combined = changes.first()?.0;
        combined.end = changes.last()?.0.end;
        let mut replacement = source[combined.start as usize..combined.end as usize].to_owned();
        for (at, value) in changes.into_iter().rev() {
            replacement.replace_range((at.start - combined.start) as usize..(at.end - combined.start) as usize, &value);
        }
        if !valid_after_edits(path, source, &[(combined.start, combined.end, &replacement)]) {
            return None;
        }
        Some((combined, replacement))
    })?
}

fn is_pure_rhs(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::StringLiteral(_)
        | Expression::NumericLiteral(_)
        | Expression::BooleanLiteral(_)
        | Expression::BigIntLiteral(_)
        | Expression::NullLiteral(_)
        | Expression::Identifier(_) => true,
        Expression::TemplateLiteral(t) => t.expressions.iter().all(is_pure_rhs),
        Expression::UnaryExpression(u) => !matches!(u.operator, UnaryOperator::Delete) && is_pure_rhs(&u.argument),
        Expression::StaticMemberExpression(m) => is_pure_rhs(&m.object),
        Expression::CallExpression(c) => {
            matches!(c.callee.get_inner_expression(), Expression::Identifier(id) if matches!(id.name.as_str(), "String" | "Number" | "Boolean"))
                && c.arguments.iter().all(|a| a.as_expression().is_some_and(is_pure_rhs))
        }
        _ => false,
    }
}
