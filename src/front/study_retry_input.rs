//! Front-end Oxc AST + semantic extractor for `exhausted-retry-input`.
//!
//! Structurally extracts transactional / retried collection constructors and batch update helpers
//! that accept an `Iterable<T>` parameter and classifies whether the iterable is eagerly
//! snapshotted BEFORE crossing the suspended / retried boundary or captured and consumed INSIDE
//! the retried callback/generator (where a one-shot generator/iterator is exhausted on retry).
//!
//! Zero repository, file-path, or user-identifier names are hardcoded. All Oxc AST inspection
//! stays in `src/front/`; `src/study/retry_input.rs` consumes only the parser-free IR below.

use crate::front::local::LineIndex;
use crate::model::{FileId, FileKind, Program, Resolution};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, CallExpression, Declaration, ExportDefaultDeclarationKind, Expression, FormalParameter, FormalParameters,
    FunctionBody, Statement, TSTupleElement, TSType, TSTypeName, VariableDeclarationKind,
};
use oxc_parser::Parser;
use oxc_semantic::{Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

// ---------------------------------------------------------------------------
// Public Parser-Free IR (consumed by `src/study/retry_input.rs`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetryInputSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RetryOpKind {
    ConstructMap,
    ConstructSet,
    RemoveKeys,
    PutEntries,
    OfferSorted,
}

impl RetryOpKind {
    pub const fn slug(self) -> &'static str {
        match self {
            Self::ConstructMap => "construct-map",
            Self::ConstructSet => "construct-set",
            Self::RemoveKeys => "remove-keys",
            Self::PutEntries => "put-entries",
            Self::OfferSorted => "offer-sorted",
        }
    }

    pub const fn order(self) -> u8 {
        match self {
            Self::ConstructMap => 0,
            Self::ConstructSet => 1,
            Self::RemoveKeys => 2,
            Self::PutEntries => 3,
            Self::OfferSorted => 4,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetryOperationIr {
    pub kind: RetryOpKind,
    pub fn_name: String,
    pub param_name: String,
    pub eager: bool,
    pub site: RetryInputSite,
    pub consume_site: RetryInputSite,
    pub boundary_site: Option<RetryInputSite>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetryInputUnitIr {
    pub package_dir: String,
    pub source_digests: Vec<(String, String)>,
    pub retry_loop_site: Option<RetryInputSite>,
    pub cell_update_site: Option<RetryInputSite>,
    pub operations: Vec<RetryOperationIr>,
    pub unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RetryInputProgramIr {
    pub units: Vec<RetryInputUnitIr>,
}

// ---------------------------------------------------------------------------
// Top-Level Program Extraction
// ---------------------------------------------------------------------------

/// Extracts all transactional / retried `Iterable<T>` collection operations grouped by package.
pub fn extract_program(program: &Program) -> RetryInputProgramIr {
    let mut pkg_files: BTreeMap<String, Vec<FileId>> = BTreeMap::new();
    for (file_id, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source || !facts.parsed || is_non_prod_path(facts.path.as_str()) {
            continue;
        }
        let pkg = program.workspace.package_of(&facts.path).map_or_else(String::new, |p| p.dir.clone());
        pkg_files.entry(pkg).or_default().push(file_id);
    }

    let mut units = Vec::new();
    for (package_dir, file_ids) in pkg_files {
        if let Some(unit) = extract_package_unit(program, &package_dir, &file_ids) {
            units.push(unit);
        }
    }

    units.sort_by(|a, b| a.package_dir.cmp(&b.package_dir));
    RetryInputProgramIr { units }
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn digest_text(text: &str) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    format!("fnv1a:{hash:016x}")
}

fn make_site(path: &str, text: &str, lines: &LineIndex<'_>, span: Span, label: impl Into<String>) -> RetryInputSite {
    let sp = lines.span(span.start, span.end);
    let raw = text.get(span.start as usize..span.end as usize).unwrap_or("");
    RetryInputSite { path: path.to_string(), line: sp.line, column: sp.column, label: label.into(), excerpt: trim_excerpt(raw, 200) }
}

fn trim_excerpt(raw: &str, max_chars: usize) -> String {
    let collapsed = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if collapsed.chars().count() <= max_chars {
        return collapsed;
    }
    let mut out: String = collapsed.chars().take(max_chars.saturating_sub(1)).collect();
    out.push('…');
    out
}

#[inline]
fn span_contains(outer: Span, inner: Span) -> bool {
    inner.start >= outer.start && inner.end <= outer.end
}

#[derive(Debug, Default)]
struct CellPrimitiveInfo {
    update_exports: BTreeSet<String>,
    make_exports: BTreeSet<String>,
    update_site: Option<RetryInputSite>,
}

#[derive(Debug, Default)]
struct PackageRuntimeEvidence {
    retry_loop_site: Option<RetryInputSite>,
    cell_modules: BTreeMap<FileId, CellPrimitiveInfo>,
    cell_update_site: Option<RetryInputSite>,
}

fn extract_package_unit(program: &Program, package_dir: &str, file_ids: &[FileId]) -> Option<RetryInputUnitIr> {
    // Fast prefilter: only parse files in packages that mention `Iterable<` or `Iterator<`.
    let has_iterable_candidate = file_ids
        .iter()
        .any(|&fid| program.snapshot.text(&program.files[fid].path).is_some_and(|t| t.contains("Iterable<") || t.contains("Iterator<")));
    if !has_iterable_candidate {
        return None;
    }

    let mut evidence = PackageRuntimeEvidence::default();

    // Pass 1: discover transactional cell primitives (`modify` -> `update`, `make`) and
    // retry-loop / journal-clear runtime back-edges across this package.
    for &fid in file_ids {
        let path = program.files[fid].path.as_str();
        let Some(text) = program.snapshot.text(&program.files[fid].path) else { continue };
        let looks_cell = text.contains("void 0") || text.contains("undefined") || text.contains("=>");
        let looks_retry = text.contains(".clear(") || text.contains("new Map");
        if !looks_cell && !looks_retry {
            continue;
        }
        let allocator = Allocator::default();
        let source_type = SourceType::from_path(path).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
        let lines = LineIndex::new(text);

        if evidence.retry_loop_site.is_none()
            && looks_retry
            && let Some(site) = detect_retry_loop_site(path, text, &lines, &semantic)
        {
            evidence.retry_loop_site = Some(site);
        }

        if let Some(cell_info) = detect_cell_module(path, text, &lines, &parsed.program, &semantic) {
            if evidence.cell_update_site.is_none() {
                evidence.cell_update_site = cell_info.update_site.clone();
            }
            evidence.cell_modules.insert(fid, cell_info);
        }
    }

    // Pass 2: extract transactional/retried `Iterable<T>` operations & abstentions.
    let mut operations = Vec::new();
    let mut unknown_reasons = BTreeSet::new();
    let mut source_digests = Vec::new();

    for &fid in file_ids {
        let path = program.files[fid].path.as_str();
        let Some(text) = program.snapshot.text(&program.files[fid].path) else { continue };
        if !text.contains("Iterable<") && !text.contains("Iterator<") {
            continue;
        }
        let allocator = Allocator::default();
        let source_type = SourceType::from_path(path).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
        let lines = LineIndex::new(text);

        if has_file_hazard(&semantic) {
            unknown_reasons.insert(format!("{path}: shadowed intrinsic or dynamic evaluation hazard"));
            continue;
        }

        let cell_imports = resolve_cell_imports(program, fid, &parsed.program, &evidence);
        let converter_names = collect_suspended_converters(&parsed.program, &semantic);

        let before_ops = operations.len();
        let before_unknown = unknown_reasons.len();
        extract_file_operations(
            path,
            text,
            &lines,
            &parsed.program,
            &semantic,
            &cell_imports,
            &converter_names,
            evidence.retry_loop_site.is_some(),
            &mut operations,
            &mut unknown_reasons,
        );

        if operations.len() > before_ops || unknown_reasons.len() > before_unknown {
            source_digests.push((path.to_string(), digest_text(text)));
        }
    }

    if operations.is_empty() && unknown_reasons.is_empty() {
        return None;
    }

    if let Some(ref site) = evidence.retry_loop_site
        && let Some(text) = program.snapshot.text(&crate::model::RepoPath::new(site.path.clone()))
        && !source_digests.iter().any(|(p, _)| p == &site.path)
    {
        source_digests.push((site.path.clone(), digest_text(text)));
    }
    if let Some(ref site) = evidence.cell_update_site
        && let Some(text) = program.snapshot.text(&crate::model::RepoPath::new(site.path.clone()))
        && !source_digests.iter().any(|(p, _)| p == &site.path)
    {
        source_digests.push((site.path.clone(), digest_text(text)));
    }

    source_digests.sort();
    operations.sort_by(|a, b| {
        a.kind
            .order()
            .cmp(&b.kind.order())
            .then_with(|| a.site.path.cmp(&b.site.path))
            .then_with(|| a.site.line.cmp(&b.site.line))
            .then_with(|| a.site.column.cmp(&b.site.column))
            .then_with(|| a.fn_name.cmp(&b.fn_name))
    });

    Some(RetryInputUnitIr {
        package_dir: package_dir.to_string(),
        source_digests,
        retry_loop_site: evidence.retry_loop_site,
        cell_update_site: evidence.cell_update_site,
        operations,
        unknown_reasons: unknown_reasons.into_iter().collect(),
    })
}

// ---------------------------------------------------------------------------
// Hazard & Runtime Evidence Detection
// ---------------------------------------------------------------------------

fn has_file_hazard(semantic: &Semantic<'_>) -> bool {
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

/// Detect a transactional retry back-edge with journal clear (`state.retry = false; state.journal.clear()`).
fn detect_retry_loop_site(path: &str, text: &str, lines: &LineIndex<'_>, semantic: &Semantic<'_>) -> Option<RetryInputSite> {
    for node in semantic.nodes().iter() {
        let span = match node.kind() {
            AstKind::Function(f) if f.body.is_some() => f.span,
            AstKind::ArrowFunctionExpression(a) => a.span,
            _ => continue,
        };
        let mut clears_journal = false;
        let mut resets_bool_prop = false;
        let mut has_new_map = false;
        let mut has_retry_branch = false;

        for inner in semantic.nodes().iter() {
            if !span_contains(span, inner.kind().span()) {
                continue;
            }
            match inner.kind() {
                AstKind::CallExpression(call) => {
                    if let Expression::StaticMemberExpression(mem) = unwrap_parens(&call.callee)
                        && mem.property.name.as_str() == "clear"
                        && call.arguments.is_empty()
                    {
                        clears_journal = true;
                    }
                }
                AstKind::AssignmentExpression(assign) => {
                    if matches!(unwrap_parens(&assign.right), Expression::BooleanLiteral(b) if !b.value)
                        && matches!(assign.left, oxc_ast::ast::AssignmentTarget::StaticMemberExpression(_))
                    {
                        resets_bool_prop = true;
                    }
                }
                AstKind::NewExpression(ne) => {
                    if let Expression::Identifier(id) = unwrap_parens(&ne.callee)
                        && id.name.as_str() == "Map"
                    {
                        has_new_map = true;
                    }
                }
                AstKind::IfStatement(ifs) => {
                    if let Expression::LogicalExpression(log) = unwrap_parens(&ifs.test)
                        && log.operator == oxc_ast::ast::LogicalOperator::Or
                        && matches!(unwrap_parens(&log.left), Expression::StaticMemberExpression(_))
                        && matches!(unwrap_parens(&log.right), Expression::UnaryExpression(u) if u.operator == oxc_ast::ast::UnaryOperator::LogicalNot)
                    {
                        has_retry_branch = true;
                    }
                }
                _ => {}
            }
        }

        if (clears_journal && resets_bool_prop) || (has_new_map && has_retry_branch) {
            return Some(make_site(
                path,
                text,
                lines,
                span,
                "transaction retry loop clears journal writes while retaining captured outer iterables",
            ));
        }
    }
    None
}

/// Detect whether a file defines transactional cell primitives (`modify`, `update`, `make`).
fn detect_cell_module(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    program: &oxc_ast::ast::Program<'_>,
    semantic: &Semantic<'_>,
) -> Option<CellPrimitiveInfo> {
    let mut modify_names: BTreeSet<String> = BTreeSet::new();
    let mut update_exports: BTreeSet<String> = BTreeSet::new();
    let mut make_exports: BTreeSet<String> = BTreeSet::new();
    let mut update_site: Option<RetryInputSite> = None;

    let mut decls: Vec<(String, Span, Span, bool)> = Vec::new();
    for stmt in &program.body {
        match stmt {
            Statement::ExportDeclaration(exp) => {
                collect_decl_spans(&exp.declaration, true, &mut decls);
            }
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let Some(bid) = d.id.get_binding_identifier()
                        && let Some(init) = d.init.as_ref()
                    {
                        decls.push((bid.name.to_string(), d.span, init.span(), false));
                    }
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = f.id.as_ref()
                    && let Some(body) = f.body.as_ref()
                {
                    decls.push((id.name.to_string(), f.span, body.span, false));
                }
            }
            _ => {}
        }
    }

    for (name, _decl_span, body_span, _exported) in &decls {
        if span_looks_like_cell_modify(*body_span, semantic) {
            modify_names.insert(name.clone());
        }
    }

    for (name, decl_span, body_span, exported) in &decls {
        if !exported {
            continue;
        }
        if span_looks_like_cell_update(*body_span, &modify_names, semantic) {
            update_exports.insert(name.clone());
            if update_site.is_none() {
                update_site = Some(make_site(
                    path,
                    text,
                    lines,
                    *decl_span,
                    format!("transactional cell update `{name}` re-invokes its callback on each retry"),
                ));
            }
        } else if span_looks_like_cell_make(*body_span, semantic) {
            make_exports.insert(name.clone());
        }
    }

    if update_exports.is_empty() && modify_names.is_empty() {
        return None;
    }
    Some(CellPrimitiveInfo { update_exports, make_exports, update_site })
}

fn collect_decl_spans(decl: &Declaration<'_>, exported: bool, out: &mut Vec<(String, Span, Span, bool)>) {
    match decl {
        Declaration::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(bid) = d.id.get_binding_identifier()
                    && let Some(init) = d.init.as_ref()
                {
                    out.push((bid.name.to_string(), d.span, init.span(), exported));
                }
            }
        }
        Declaration::FunctionDeclaration(f) => {
            if let Some(id) = f.id.as_ref()
                && let Some(body) = f.body.as_ref()
            {
                out.push((id.name.to_string(), f.span, body.span, exported));
            }
        }
        _ => {}
    }
}

fn span_looks_like_cell_modify(span: Span, semantic: &Semantic<'_>) -> bool {
    let mut has_tuple_destructure_call = false;
    let mut has_prop_write = false;
    let mut has_true_flag_write = false;
    for node in semantic.nodes().iter() {
        if !span_contains(span, node.kind().span()) {
            continue;
        }
        match node.kind() {
            AstKind::VariableDeclarator(d) => {
                if let oxc_ast::ast::BindingPattern::ArrayPattern(arr) = &d.id
                    && arr.elements.len() == 2
                    && let Some(init) = d.init.as_ref()
                    && matches!(unwrap_parens(init), Expression::CallExpression(_))
                {
                    has_tuple_destructure_call = true;
                }
            }
            AstKind::AssignmentExpression(assign) => {
                if matches!(assign.left, oxc_ast::ast::AssignmentTarget::StaticMemberExpression(_)) {
                    if matches!(unwrap_parens(&assign.right), Expression::BooleanLiteral(b) if b.value) {
                        has_true_flag_write = true;
                    } else {
                        has_prop_write = true;
                    }
                }
            }
            _ => {}
        }
    }
    has_tuple_destructure_call && has_prop_write && has_true_flag_write
}

fn span_looks_like_cell_update(span: Span, modify_names: &BTreeSet<String>, semantic: &Semantic<'_>) -> bool {
    let mut calls_modify = false;
    let mut has_void_tuple = false;
    for node in semantic.nodes().iter() {
        if !span_contains(span, node.kind().span()) {
            continue;
        }
        match node.kind() {
            AstKind::CallExpression(call) => {
                if let Expression::Identifier(id) = unwrap_parens(&call.callee)
                    && modify_names.contains(id.name.as_str())
                {
                    calls_modify = true;
                }
            }
            AstKind::ArrayExpression(arr) => {
                if arr.elements.len() == 2
                    && let Some(first) = arr.elements[0].as_expression()
                    && is_void_or_undefined(first)
                {
                    has_void_tuple = true;
                }
            }
            _ => {}
        }
    }
    calls_modify && has_void_tuple
}

fn is_void_or_undefined(expr: &Expression<'_>) -> bool {
    match unwrap_parens(expr) {
        Expression::UnaryExpression(u) => u.operator == oxc_ast::ast::UnaryOperator::Void,
        Expression::Identifier(id) => id.name.as_str() == "undefined",
        _ => false,
    }
}

fn span_looks_like_cell_make(span: Span, semantic: &Semantic<'_>) -> bool {
    for node in semantic.nodes().iter() {
        if !span_contains(span, node.kind().span()) {
            continue;
        }
        match node.kind() {
            AstKind::ObjectExpression(obj) if obj.properties.len() >= 2 => return true,
            AstKind::NewExpression(_) => return true,
            _ => {}
        }
    }
    false
}

// ---------------------------------------------------------------------------
// Per-File Cell Import Resolution & Operation Extraction
// ---------------------------------------------------------------------------

#[derive(Debug, Default)]
struct ResolvedCellImports {
    namespaces: BTreeMap<String, (BTreeSet<String>, BTreeSet<String>)>,
    direct_updates: BTreeSet<String>,
    direct_makes: BTreeSet<String>,
}

fn resolve_cell_imports(
    program: &Program,
    file_id: FileId,
    ast: &oxc_ast::ast::Program<'_>,
    evidence: &PackageRuntimeEvidence,
) -> ResolvedCellImports {
    let mut resolved = ResolvedCellImports::default();

    let mut spec_to_file: BTreeMap<&str, FileId> = BTreeMap::new();
    for (idx, imp) in program.files[file_id].imports.iter().enumerate() {
        if let Some(Resolution::File(target_path)) = program.resolutions[file_id].get(idx)
            && let Some(target_fid) = program.file(target_path)
        {
            spec_to_file.insert(imp.specifier.as_str(), target_fid);
        }
    }

    for stmt in &ast.body {
        let Statement::ImportDeclaration(decl) = stmt else { continue };
        if decl.import_kind == oxc_ast::ast::ImportOrExportKind::Type {
            continue;
        }
        let Some(spec) = decl.source.value.as_str() else { continue };
        let Some(&target_fid) = spec_to_file.get(spec) else { continue };
        let Some(cell_info) = evidence.cell_modules.get(&target_fid) else { continue };
        let Some(specifiers) = decl.specifiers.as_ref() else { continue };

        for s in specifiers {
            match s {
                oxc_ast::ast::ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) => {
                    resolved
                        .namespaces
                        .insert(ns.local.name.to_string(), (cell_info.update_exports.clone(), cell_info.make_exports.clone()));
                }
                oxc_ast::ast::ImportDeclarationSpecifier::ImportSpecifier(named) => {
                    let imported = named.imported.name().as_str();
                    if cell_info.update_exports.contains(imported) {
                        resolved.direct_updates.insert(named.local.name.to_string());
                    }
                    if cell_info.make_exports.contains(imported) {
                        resolved.direct_makes.insert(named.local.name.to_string());
                    }
                }
                _ => {}
            }
        }
    }

    if let Some(local_info) = evidence.cell_modules.get(&file_id) {
        resolved.direct_updates.extend(local_info.update_exports.iter().cloned());
        resolved.direct_makes.extend(local_info.make_exports.iter().cloned());
    }

    resolved
}

fn collect_suspended_converters(ast: &oxc_ast::ast::Program<'_>, semantic: &Semantic<'_>) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for stmt in &ast.body {
        match stmt {
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::VariableDeclaration(vd) => {
                    for d in &vd.declarations {
                        if let Some(bid) = d.id.get_binding_identifier()
                            && let Some(init) = d.init.as_ref()
                            && is_non_iterable_suspended_converter(init, semantic)
                        {
                            names.insert(bid.name.to_string());
                        }
                    }
                }
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = f.id.as_ref()
                        && !params_have_iterable(&f.params)
                        && f.body.as_ref().is_some_and(|b| span_contains_suspended_yield(b.span, semantic))
                    {
                        names.insert(id.name.to_string());
                    }
                }
                _ => {}
            },
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let Some(bid) = d.id.get_binding_identifier()
                        && let Some(init) = d.init.as_ref()
                        && is_non_iterable_suspended_converter(init, semantic)
                    {
                        names.insert(bid.name.to_string());
                    }
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = f.id.as_ref()
                    && !params_have_iterable(&f.params)
                    && f.body.as_ref().is_some_and(|b| span_contains_suspended_yield(b.span, semantic))
                {
                    names.insert(id.name.to_string());
                }
            }
            _ => {}
        }
    }
    names
}

fn is_non_iterable_suspended_converter(expr: &Expression<'_>, semantic: &Semantic<'_>) -> bool {
    match unwrap_parens(expr) {
        Expression::ArrowFunctionExpression(arrow) => {
            !params_have_iterable(&arrow.params) && span_contains_suspended_yield(arrow.body.span(), semantic)
        }
        Expression::FunctionExpression(func) => {
            !params_have_iterable(&func.params) && func.body.as_ref().is_some_and(|b| span_contains_suspended_yield(b.span, semantic))
        }
        _ => false,
    }
}

fn params_have_iterable(params: &FormalParameters<'_>) -> bool {
    params.items.iter().any(|p| classify_param_iterable(p) != ParamIterableKind::None)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ParamIterableKind {
    None,
    Iterable { is_pair: bool },
    FreshFactory,
    IteratorCursor,
}

fn classify_param_iterable(param: &FormalParameter<'_>) -> ParamIterableKind {
    let Some(ann) = param.type_annotation.as_ref() else {
        return ParamIterableKind::None;
    };
    classify_ts_type(&ann.type_annotation)
}

fn classify_ts_type(ty: &TSType<'_>) -> ParamIterableKind {
    match ty {
        TSType::TSParenthesizedType(p) => classify_ts_type(&p.type_annotation),
        TSType::TSTypeOperatorType(op) => classify_ts_type(&op.type_annotation),
        TSType::TSFunctionType(ft) => {
            if matches!(
                classify_ts_type(&ft.return_type.type_annotation),
                ParamIterableKind::Iterable { .. } | ParamIterableKind::IteratorCursor
            ) {
                ParamIterableKind::FreshFactory
            } else {
                ParamIterableKind::None
            }
        }
        TSType::TSTypeReference(tr) => {
            let name = match &tr.type_name {
                TSTypeName::IdentifierReference(id) => id.name.as_str(),
                TSTypeName::QualifiedName(q) => q.right.name.as_str(),
                TSTypeName::ThisExpression(_) => return ParamIterableKind::None,
            };
            match name {
                "Iterable" => {
                    let is_pair = tr.type_arguments.as_ref().and_then(|args| args.params.first()).is_some_and(is_pair_tuple_type);
                    ParamIterableKind::Iterable { is_pair }
                }
                "Iterator" | "AsyncIterator" | "Generator" | "AsyncGenerator" => ParamIterableKind::IteratorCursor,
                _ => ParamIterableKind::None,
            }
        }
        _ => ParamIterableKind::None,
    }
}

fn is_pair_tuple_type(ty: &TSType<'_>) -> bool {
    match ty {
        TSType::TSParenthesizedType(p) => is_pair_tuple_type(&p.type_annotation),
        TSType::TSTypeOperatorType(op) => is_pair_tuple_type(&op.type_annotation),
        TSType::TSTupleType(tup) => {
            let non_rest = tup.element_types.iter().filter(|e| !matches!(e, TSTupleElement::TSRestType(_))).count();
            non_rest == 2
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn extract_file_operations(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    ast: &oxc_ast::ast::Program<'_>,
    semantic: &Semantic<'_>,
    cell_imports: &ResolvedCellImports,
    converter_names: &BTreeSet<String>,
    has_retry_loop: bool,
    operations: &mut Vec<RetryOperationIr>,
    unknown_reasons: &mut BTreeSet<String>,
) {
    for stmt in &ast.body {
        match stmt {
            Statement::ExportDeclaration(exp) => {
                inspect_top_decl(
                    path,
                    text,
                    lines,
                    &exp.declaration,
                    semantic,
                    cell_imports,
                    converter_names,
                    has_retry_loop,
                    operations,
                    unknown_reasons,
                );
            }
            Statement::ExportDefaultDeclaration(exp) => {
                if let ExportDefaultDeclarationKind::FunctionDeclaration(f) = &exp.declaration {
                    let fn_name = f.id.as_ref().map_or_else(|| "default".to_string(), |i| i.name.to_string());
                    if let Some(body) = f.body.as_ref() {
                        analyze_callable(
                            path,
                            text,
                            lines,
                            &fn_name,
                            f.span,
                            &f.params,
                            body.span,
                            CallableBody::Block(&body.statements),
                            semantic,
                            cell_imports,
                            converter_names,
                            has_retry_loop,
                            operations,
                            unknown_reasons,
                        );
                    }
                } else if let Some(expr) = exp.declaration.as_expression() {
                    inspect_init_expr(
                        path,
                        text,
                        lines,
                        "default",
                        expr,
                        semantic,
                        cell_imports,
                        converter_names,
                        has_retry_loop,
                        operations,
                        unknown_reasons,
                    );
                }
            }
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let Some(bid) = d.id.get_binding_identifier()
                        && let Some(init) = d.init.as_ref()
                    {
                        inspect_init_expr(
                            path,
                            text,
                            lines,
                            bid.name.as_str(),
                            init,
                            semantic,
                            cell_imports,
                            converter_names,
                            has_retry_loop,
                            operations,
                            unknown_reasons,
                        );
                    }
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = f.id.as_ref()
                    && let Some(body) = f.body.as_ref()
                {
                    analyze_callable(
                        path,
                        text,
                        lines,
                        id.name.as_str(),
                        f.span,
                        &f.params,
                        body.span,
                        CallableBody::Block(&body.statements),
                        semantic,
                        cell_imports,
                        converter_names,
                        has_retry_loop,
                        operations,
                        unknown_reasons,
                    );
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn inspect_top_decl(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    decl: &Declaration<'_>,
    semantic: &Semantic<'_>,
    cell_imports: &ResolvedCellImports,
    converter_names: &BTreeSet<String>,
    has_retry_loop: bool,
    operations: &mut Vec<RetryOperationIr>,
    unknown_reasons: &mut BTreeSet<String>,
) {
    match decl {
        Declaration::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(bid) = d.id.get_binding_identifier()
                    && let Some(init) = d.init.as_ref()
                {
                    inspect_init_expr(
                        path,
                        text,
                        lines,
                        bid.name.as_str(),
                        init,
                        semantic,
                        cell_imports,
                        converter_names,
                        has_retry_loop,
                        operations,
                        unknown_reasons,
                    );
                }
            }
        }
        Declaration::FunctionDeclaration(f) => {
            if let Some(id) = f.id.as_ref()
                && let Some(body) = f.body.as_ref()
            {
                analyze_callable(
                    path,
                    text,
                    lines,
                    id.name.as_str(),
                    f.span,
                    &f.params,
                    body.span,
                    CallableBody::Block(&body.statements),
                    semantic,
                    cell_imports,
                    converter_names,
                    has_retry_loop,
                    operations,
                    unknown_reasons,
                );
            }
        }
        _ => {}
    }
}

#[derive(Clone, Copy)]
enum CallableBody<'a> {
    Block(&'a [Statement<'a>]),
    Expr(&'a Expression<'a>),
}

fn arrow_callable_body<'a>(body: &'a ArrowFunctionBody<'a>) -> Option<CallableBody<'a>> {
    match body {
        ArrowFunctionBody::FunctionBody(b) => Some(CallableBody::Block(&b.statements)),
        other => other.as_expression().map(CallableBody::Expr),
    }
}

#[allow(clippy::too_many_arguments)]
fn inspect_init_expr(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    fn_name: &str,
    expr: &Expression<'_>,
    semantic: &Semantic<'_>,
    cell_imports: &ResolvedCellImports,
    converter_names: &BTreeSet<String>,
    has_retry_loop: bool,
    operations: &mut Vec<RetryOperationIr>,
    unknown_reasons: &mut BTreeSet<String>,
) {
    match unwrap_parens(expr) {
        Expression::ArrowFunctionExpression(arrow) => {
            if let Some(body) = arrow_callable_body(&arrow.body) {
                analyze_callable(
                    path,
                    text,
                    lines,
                    fn_name,
                    arrow.span,
                    &arrow.params,
                    arrow.body.span(),
                    body,
                    semantic,
                    cell_imports,
                    converter_names,
                    has_retry_loop,
                    operations,
                    unknown_reasons,
                );
            }
        }
        Expression::FunctionExpression(func) => {
            if let Some(body) = func.body.as_ref() {
                analyze_callable(
                    path,
                    text,
                    lines,
                    fn_name,
                    func.span,
                    &func.params,
                    body.span,
                    CallableBody::Block(&body.statements),
                    semantic,
                    cell_imports,
                    converter_names,
                    has_retry_loop,
                    operations,
                    unknown_reasons,
                );
            }
        }
        Expression::CallExpression(call) => {
            for arg in &call.arguments {
                if let Some(arg_expr) = arg.as_expression() {
                    match unwrap_parens(arg_expr) {
                        Expression::ArrowFunctionExpression(arrow) => {
                            if let Some(body) = arrow_callable_body(&arrow.body) {
                                analyze_callable(
                                    path,
                                    text,
                                    lines,
                                    fn_name,
                                    arrow.span,
                                    &arrow.params,
                                    arrow.body.span(),
                                    body,
                                    semantic,
                                    cell_imports,
                                    converter_names,
                                    has_retry_loop,
                                    operations,
                                    unknown_reasons,
                                );
                            }
                        }
                        Expression::FunctionExpression(func) => {
                            if let Some(body) = func.body.as_ref() {
                                analyze_callable(
                                    path,
                                    text,
                                    lines,
                                    fn_name,
                                    func.span,
                                    &func.params,
                                    body.span,
                                    CallableBody::Block(&body.statements),
                                    semantic,
                                    cell_imports,
                                    converter_names,
                                    has_retry_loop,
                                    operations,
                                    unknown_reasons,
                                );
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_callable(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    fn_name: &str,
    fn_span: Span,
    params: &FormalParameters<'_>,
    body_span: Span,
    body: CallableBody<'_>,
    semantic: &Semantic<'_>,
    cell_imports: &ResolvedCellImports,
    converter_names: &BTreeSet<String>,
    has_retry_loop: bool,
    operations: &mut Vec<RetryOperationIr>,
    unknown_reasons: &mut BTreeSet<String>,
) {
    let mut iter_param: Option<(SymbolId, String, bool)> = None;
    for p in &params.items {
        match classify_param_iterable(p) {
            ParamIterableKind::FreshFactory => {
                if body_has_transactional_boundary(body_span, body, semantic, cell_imports, converter_names, has_retry_loop) {
                    unknown_reasons.insert(format!("{path}:{fn_name}: fresh-iterator factory () => Iterable<T> allocates per attempt"));
                }
                return;
            }
            ParamIterableKind::IteratorCursor => {
                if body_has_transactional_boundary(body_span, body, semantic, cell_imports, converter_names, has_retry_loop) {
                    unknown_reasons.insert(format!("{path}:{fn_name}: explicit Iterator cursor parameter (incremental consumption)"));
                }
                return;
            }
            ParamIterableKind::Iterable { is_pair } => {
                if let Some(bid) = p.pattern.get_binding_identifier()
                    && let Some(sym) = bid.symbol_id.get()
                {
                    iter_param = Some((sym, bid.name.to_string(), is_pair));
                    break;
                }
            }
            ParamIterableKind::None => {}
        }
    }

    let Some((param_sym, param_name, is_pair)) = iter_param else {
        return;
    };

    if calls_next_on_sym(body_span, param_sym, semantic) {
        if body_has_transactional_boundary(body_span, body, semantic, cell_imports, converter_names, has_retry_loop) {
            unknown_reasons.insert(format!("{path}:{fn_name}: explicit `.next()` incremental consumption of `{param_name}`"));
        }
        return;
    }

    let eager_snaps = match body {
        CallableBody::Block(stmts) => collect_top_level_eager_snapshots(stmts, param_sym, semantic),
        CallableBody::Expr(_) => Vec::new(),
    };

    if let Some(op) = match_suspended_constructor(
        path,
        text,
        lines,
        fn_name,
        fn_span,
        param_sym,
        &param_name,
        is_pair,
        body,
        semantic,
        cell_imports,
        converter_names,
        &eager_snaps,
    ) {
        operations.push(op);
        return;
    }

    if let Some(op) = match_transactional_batch_update(
        path,
        text,
        lines,
        fn_name,
        fn_span,
        param_sym,
        &param_name,
        is_pair,
        body,
        semantic,
        cell_imports,
        &eager_snaps,
    ) {
        operations.push(op);
    }
}

#[derive(Debug, Clone)]
struct EagerSnapshotBinding {
    sym: SymbolId,
    span: Span,
    is_sorted: bool,
}

fn collect_top_level_eager_snapshots(stmts: &[Statement<'_>], param_sym: SymbolId, semantic: &Semantic<'_>) -> Vec<EagerSnapshotBinding> {
    let mut out = Vec::new();
    for stmt in stmts {
        let Statement::VariableDeclaration(vd) = stmt else { continue };
        if !matches!(vd.kind, VariableDeclarationKind::Const | VariableDeclarationKind::Let) {
            continue;
        }
        for d in &vd.declarations {
            let Some(bid) = d.id.get_binding_identifier() else { continue };
            let Some(sym) = bid.symbol_id.get() else { continue };
            let Some(init) = d.init.as_ref() else { continue };
            if let Some(is_sorted) = classify_eager_materialization(init, param_sym, semantic) {
                out.push(EagerSnapshotBinding { sym, span: d.span, is_sorted });
            }
        }
    }
    out
}

fn classify_eager_materialization(expr: &Expression<'_>, param_sym: SymbolId, semantic: &Semantic<'_>) -> Option<bool> {
    match unwrap_parens(expr) {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(mem) = unwrap_parens(&call.callee) {
                let prop = mem.property.name.as_str();
                if prop == "sort" {
                    if classify_eager_materialization(&mem.object, param_sym, semantic).is_some() {
                        return Some(true);
                    }
                } else if matches!(prop, "slice" | "toSorted" | "concat" | "map" | "filter")
                    && let Some(sorted) = classify_eager_materialization(&mem.object, param_sym, semantic)
                {
                    return Some(sorted || prop == "toSorted");
                } else if prop == "from"
                    && let Expression::Identifier(obj) = unwrap_parens(&mem.object)
                    && obj.name.as_str() == "Array"
                    && call.arguments.first().and_then(Argument::as_expression).is_some_and(|e| expr_is_sym(e, param_sym, semantic))
                {
                    return Some(false);
                } else if call.arguments.len() == 1
                    && call.arguments[0].as_expression().is_some_and(|e| expr_is_sym(e, param_sym, semantic))
                {
                    return Some(false);
                }
            } else if call.arguments.len() == 1 && call.arguments[0].as_expression().is_some_and(|e| expr_is_sym(e, param_sym, semantic)) {
                return Some(false);
            }
            None
        }
        Expression::ArrayExpression(arr) => {
            if arr.elements.len() == 1
                && let oxc_ast::ast::ArrayExpressionElement::SpreadElement(sp) = &arr.elements[0]
                && expr_is_sym(&sp.argument, param_sym, semantic)
            {
                Some(false)
            } else {
                None
            }
        }
        Expression::NewExpression(ne) => {
            if ne.arguments.len() == 1 && ne.arguments[0].as_expression().is_some_and(|e| expr_is_sym(e, param_sym, semantic)) {
                Some(false)
            } else {
                None
            }
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn match_suspended_constructor(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    fn_name: &str,
    fn_span: Span,
    param_sym: SymbolId,
    param_name: &str,
    is_pair: bool,
    body: CallableBody<'_>,
    semantic: &Semantic<'_>,
    cell_imports: &ResolvedCellImports,
    converter_names: &BTreeSet<String>,
    eager_snaps: &[EagerSnapshotBinding],
) -> Option<RetryOperationIr> {
    let kind = if is_pair { RetryOpKind::ConstructMap } else { RetryOpKind::ConstructSet };
    let ret_expr = extract_single_return_expr(body)?;

    if let Expression::CallExpression(call) = unwrap_parens(ret_expr)
        && let Expression::Identifier(callee) = unwrap_parens(&call.callee)
        && converter_names.contains(callee.name.as_str())
        && call.arguments.len() == 1
        && let Some(arg) = call.arguments[0].as_expression()
    {
        let eager_direct = classify_eager_materialization(arg, param_sym, semantic).is_some();
        let eager_via_local = eager_snaps.iter().any(|s| expr_is_sym(arg, s.sym, semantic));
        if eager_direct || eager_via_local {
            let consume_span = eager_snaps.first().map_or(arg.span(), |s| s.span);
            return Some(RetryOperationIr {
                kind,
                fn_name: fn_name.to_string(),
                param_name: param_name.to_string(),
                eager: true,
                site: make_site(path, text, lines, fn_span, format!("transactional constructor `{fn_name}`")),
                consume_site: make_site(path, text, lines, consume_span, "iterable eagerly materialized before suspended boundary"),
                boundary_site: Some(make_site(path, text, lines, call.span, format!("delegates to suspended converter `{}`", callee.name))),
            });
        }
    }

    let (boundary_span, gen_body) = find_suspended_generator_call(ret_expr, semantic, cell_imports)?;

    if let Some(ref_span) = find_sym_reference_in_span(gen_body.span, param_sym, semantic) {
        return Some(RetryOperationIr {
            kind,
            fn_name: fn_name.to_string(),
            param_name: param_name.to_string(),
            eager: false,
            site: make_site(
                path,
                text,
                lines,
                fn_span,
                format!("transactional constructor `{fn_name}` captures outer iterable inside suspended generator"),
            ),
            consume_site: make_site(path, text, lines, ref_span, format!("iterable `{param_name}` consumed inside retried generator body")),
            boundary_site: Some(make_site(path, text, lines, boundary_span, "suspended transaction generator re-executed on retry")),
        });
    }

    for snap in eager_snaps {
        if find_sym_reference_in_span(gen_body.span, snap.sym, semantic).is_some() {
            return Some(RetryOperationIr {
                kind,
                fn_name: fn_name.to_string(),
                param_name: param_name.to_string(),
                eager: true,
                site: make_site(path, text, lines, fn_span, format!("transactional constructor `{fn_name}`")),
                consume_site: make_site(path, text, lines, snap.span, "iterable eagerly materialized before suspended generator"),
                boundary_site: Some(make_site(path, text, lines, boundary_span, "suspended transaction generator")),
            });
        }
    }

    None
}

#[allow(clippy::too_many_arguments)]
fn match_transactional_batch_update(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    fn_name: &str,
    fn_span: Span,
    param_sym: SymbolId,
    param_name: &str,
    is_pair: bool,
    body: CallableBody<'_>,
    semantic: &Semantic<'_>,
    cell_imports: &ResolvedCellImports,
    eager_snaps: &[EagerSnapshotBinding],
) -> Option<RetryOperationIr> {
    let ret_expr = extract_single_return_expr(body)?;
    let Expression::CallExpression(call) = unwrap_parens(ret_expr) else {
        return None;
    };

    if is_cell_update_call(call, cell_imports) && call.arguments.len() >= 2 {
        let cb_expr = call.arguments.last()?.as_expression()?;
        let cb_span = callback_body_span(cb_expr)?;

        if let Some(ref_span) = find_sym_reference_in_span(cb_span, param_sym, semantic) {
            let is_sorted = span_has_sort_call(cb_span, semantic);
            let kind = if is_sorted {
                RetryOpKind::OfferSorted
            } else if is_pair {
                RetryOpKind::PutEntries
            } else {
                RetryOpKind::RemoveKeys
            };
            return Some(RetryOperationIr {
                kind,
                fn_name: fn_name.to_string(),
                param_name: param_name.to_string(),
                eager: false,
                site: make_site(
                    path,
                    text,
                    lines,
                    fn_span,
                    format!("transactional batch update `{fn_name}` consumes outer iterable inside retried callback"),
                ),
                consume_site: make_site(
                    path,
                    text,
                    lines,
                    ref_span,
                    format!("iterable `{param_name}` consumed inside retried update callback"),
                ),
                boundary_site: Some(make_site(path, text, lines, call.span, "transactional cell update callback re-runs on rollback")),
            });
        }

        for snap in eager_snaps {
            if find_sym_reference_in_span(cb_span, snap.sym, semantic).is_some() {
                let kind = if snap.is_sorted {
                    RetryOpKind::OfferSorted
                } else if is_pair {
                    RetryOpKind::PutEntries
                } else {
                    RetryOpKind::RemoveKeys
                };
                return Some(RetryOperationIr {
                    kind,
                    fn_name: fn_name.to_string(),
                    param_name: param_name.to_string(),
                    eager: true,
                    site: make_site(path, text, lines, fn_span, format!("transactional batch update `{fn_name}`")),
                    consume_site: make_site(path, text, lines, snap.span, "iterable eagerly snapshotted before retried update callback"),
                    boundary_site: Some(make_site(path, text, lines, call.span, "transactional cell update")),
                });
            }
        }
    }

    if call.arguments.len() == 4
        && let Some(first_arg) = call.arguments[0].as_expression()
        && let Some(second_arg) = call.arguments[1].as_expression()
        && let Some(fourth_arg) = call.arguments[3].as_expression()
        && is_cell_update_expr(second_arg, cell_imports)
        && let Some(cb_span) = callback_body_span(fourth_arg)
        && find_sym_reference_in_span(cb_span, param_sym, semantic).is_none()
        && let Some(is_sorted) = classify_eager_materialization(first_arg, param_sym, semantic)
    {
        let kind = if is_sorted {
            RetryOpKind::OfferSorted
        } else if is_pair {
            RetryOpKind::PutEntries
        } else {
            RetryOpKind::RemoveKeys
        };
        return Some(RetryOperationIr {
            kind,
            fn_name: fn_name.to_string(),
            param_name: param_name.to_string(),
            eager: true,
            site: make_site(path, text, lines, fn_span, format!("transactional batch update `{fn_name}`")),
            consume_site: make_site(path, text, lines, first_arg.span(), "iterable eagerly snapshotted as argument before retried update"),
            boundary_site: Some(make_site(path, text, lines, call.span, "snapshot-forwarding transactional cell update")),
        });
    }

    None
}

// ---------------------------------------------------------------------------
// AST Utility Helpers
// ---------------------------------------------------------------------------

fn unwrap_parens<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    while let Expression::ParenthesizedExpression(p) = expr {
        expr = &p.expression;
    }
    expr
}

fn extract_single_return_expr<'a>(body: CallableBody<'a>) -> Option<&'a Expression<'a>> {
    match body {
        CallableBody::Expr(expr) => Some(expr),
        CallableBody::Block(stmts) => {
            for stmt in stmts.iter().rev() {
                if let Statement::ReturnStatement(ret) = stmt {
                    return ret.argument.as_ref();
                }
            }
            None
        }
    }
}

fn callback_body_span(expr: &Expression<'_>) -> Option<Span> {
    match unwrap_parens(expr) {
        Expression::ArrowFunctionExpression(arrow) => Some(arrow.body.span()),
        Expression::FunctionExpression(func) => func.body.as_ref().map(|b| b.span),
        _ => None,
    }
}

fn is_cell_update_expr(expr: &Expression<'_>, cell_imports: &ResolvedCellImports) -> bool {
    match unwrap_parens(expr) {
        Expression::StaticMemberExpression(mem) => {
            if let Expression::Identifier(obj) = unwrap_parens(&mem.object)
                && let Some((updates, _)) = cell_imports.namespaces.get(obj.name.as_str())
            {
                return updates.contains(mem.property.name.as_str());
            }
            false
        }
        Expression::Identifier(id) => cell_imports.direct_updates.contains(id.name.as_str()),
        _ => false,
    }
}

fn is_cell_update_call(call: &CallExpression<'_>, cell_imports: &ResolvedCellImports) -> bool {
    is_cell_update_expr(&call.callee, cell_imports)
}

fn find_suspended_generator_call<'a>(
    expr: &'a Expression<'a>,
    semantic: &Semantic<'_>,
    cell_imports: &ResolvedCellImports,
) -> Option<(Span, &'a FunctionBody<'a>)> {
    let Expression::CallExpression(call) = unwrap_parens(expr) else {
        return None;
    };
    if matches!(unwrap_parens(&call.callee), Expression::FunctionExpression(_)) {
        return None;
    }
    for arg in &call.arguments {
        let Some(arg_expr) = arg.as_expression() else { continue };
        if let Expression::FunctionExpression(func) = unwrap_parens(arg_expr)
            && func.generator
            && let Some(body) = func.body.as_ref()
            && span_yields_transactional_cell(body.span, semantic, cell_imports)
        {
            return Some((call.span, body));
        }
    }
    None
}

fn span_yields_transactional_cell(span: Span, semantic: &Semantic<'_>, cell_imports: &ResolvedCellImports) -> bool {
    let mut has_yield_star = false;
    let mut calls_cell_make = false;
    for node in semantic.nodes().iter() {
        if !span_contains(span, node.kind().span()) {
            continue;
        }
        let AstKind::YieldExpression(y) = node.kind() else { continue };
        if !y.delegate {
            continue;
        }
        has_yield_star = true;
        if let Some(arg) = y.argument.as_ref()
            && let Expression::CallExpression(call) = unwrap_parens(arg)
        {
            match unwrap_parens(&call.callee) {
                Expression::StaticMemberExpression(mem) => {
                    if let Expression::Identifier(obj) = unwrap_parens(&mem.object)
                        && let Some((_, makes)) = cell_imports.namespaces.get(obj.name.as_str())
                        && (makes.contains(mem.property.name.as_str()) || makes.is_empty())
                    {
                        calls_cell_make = true;
                    }
                }
                Expression::Identifier(id) if cell_imports.direct_makes.contains(id.name.as_str()) => {
                    calls_cell_make = true;
                }
                _ => {}
            }
        }
    }
    has_yield_star && (calls_cell_make || !cell_imports.namespaces.is_empty() || !cell_imports.direct_updates.is_empty())
}

fn span_contains_suspended_yield(span: Span, semantic: &Semantic<'_>) -> bool {
    let mut gen_spans = Vec::new();
    for node in semantic.nodes().iter() {
        if !span_contains(span, node.kind().span()) {
            continue;
        }
        if let AstKind::Function(f) = node.kind()
            && f.generator
        {
            gen_spans.push(f.span);
        }
    }
    if gen_spans.is_empty() {
        return false;
    }
    for node in semantic.nodes().iter() {
        if let AstKind::YieldExpression(y) = node.kind()
            && y.delegate
            && gen_spans.iter().any(|&gs| span_contains(gs, y.span))
        {
            return true;
        }
    }
    false
}

fn body_has_transactional_boundary(
    body_span: Span,
    body: CallableBody<'_>,
    semantic: &Semantic<'_>,
    cell_imports: &ResolvedCellImports,
    converter_names: &BTreeSet<String>,
    has_retry_loop: bool,
) -> bool {
    if span_contains_suspended_yield(body_span, semantic) {
        return true;
    }
    let Some(ret_expr) = extract_single_return_expr(body) else {
        return has_retry_loop && !cell_imports.namespaces.is_empty();
    };
    if let Expression::CallExpression(call) = unwrap_parens(ret_expr) {
        if is_cell_update_call(call, cell_imports) {
            return true;
        }
        if let Expression::Identifier(id) = unwrap_parens(&call.callee)
            && converter_names.contains(id.name.as_str())
        {
            return true;
        }
        if call.arguments.len() == 4
            && let Some(second) = call.arguments[1].as_expression()
            && is_cell_update_expr(second, cell_imports)
        {
            return true;
        }
    }
    false
}

fn expr_is_sym(expr: &Expression<'_>, sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    let Expression::Identifier(id) = unwrap_parens(expr) else {
        return false;
    };
    id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id()) == Some(sym)
}

fn find_sym_reference_in_span(span: Span, sym: SymbolId, semantic: &Semantic<'_>) -> Option<Span> {
    for reference in semantic.scoping().get_resolved_references(sym) {
        let ref_span = semantic.nodes().kind(reference.node_id()).span();
        if span_contains(span, ref_span) {
            return Some(ref_span);
        }
    }
    None
}

fn calls_next_on_sym(span: Span, sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    for node in semantic.nodes().iter() {
        if !span_contains(span, node.kind().span()) {
            continue;
        }
        if let AstKind::CallExpression(call) = node.kind()
            && let Expression::StaticMemberExpression(mem) = unwrap_parens(&call.callee)
            && mem.property.name.as_str() == "next"
            && expr_is_sym(&mem.object, sym, semantic)
        {
            return true;
        }
    }
    false
}

fn span_has_sort_call(span: Span, semantic: &Semantic<'_>) -> bool {
    for node in semantic.nodes().iter() {
        if !span_contains(span, node.kind().span()) {
            continue;
        }
        if let AstKind::CallExpression(call) = node.kind()
            && let Expression::StaticMemberExpression(mem) = unwrap_parens(&call.callee)
            && matches!(mem.property.name.as_str(), "sort" | "toSorted")
        {
            return true;
        }
    }
    false
}
