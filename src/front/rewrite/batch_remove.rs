//! Front-end AST extractor and reference-identity-preserving synthesizer for batched immutable
//! record/map deletion (`repeated-immutable-map-rebuild` / `BatchRemove`).
//!
//! All `oxc_*` AST inspection stays inside `src/front/`; `src/plan/batch_remove.rs` consumes only
//! plain-data `BatchRemoveOpportunity` and `RewriteCandidate` structs.

use super::{RewriteCandidate, TextReplacement, contains_ident, fresh_ident, newline, valid_after_edits, with_semantic};
use crate::finding::{MODULE_ANCHOR, Span};
use crate::front::local::LineIndex;
use crate::model::{ExportSource, FileId, FileKind, Program, RepoPath};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrayExpressionElement, ArrowFunctionBody, ArrowFunctionExpression, AssignmentOperator, AssignmentTarget, BinaryOperator,
    BindingPattern, CallExpression, Declaration, Expression, ForStatementInit, ForStatementLeft, FormalParameters, Function, FunctionBody,
    ImportDeclarationSpecifier, ImportOrExportKind, LogicalOperator, ObjectPropertyKind, PropertyKey, SimpleAssignmentTarget, Statement,
    TSSignature, TSType, TSTypeName, UnaryOperator, VariableDeclaration, VariableDeclarator,
};
use oxc_semantic::{Semantic, SymbolId};
use oxc_span::{GetSpan, Span as OxcSpan};
use std::collections::{BTreeMap, BTreeSet};

/// One detected repeated immutable map-removal call site (`.reduce(...)` or `for`/`for..of` loop).
#[derive(Clone, Debug)]
pub struct BatchRemoveCallSite {
    pub file: FileId,
    pub span: Span,
    pub anchor: String,
    pub loop_kind: &'static str,
    pub callee_name: String,
}

/// One detected repeated immutable map-removal pipeline: a pure helper and all its repeated sites.
#[derive(Clone, Debug)]
pub struct BatchRemoveOpportunity {
    pub helper_file: FileId,
    pub helper_name: String,
    pub helper_span: Span,
    pub batch_name: String,
    pub field_count: usize,
    pub sites: Vec<BatchRemoveCallSite>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum KeyMatcher {
    /// Exact key match: `k === key` / `key in map` / `{ [key]: _, ...rest } = map` / `delete copy[key]`.
    Exact,
    /// Leading space-delimited token match: `k.split(' ')[0] === name` or `k === name || k.startsWith(name + ' ')`.
    FirstWord,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct MapFieldSpec {
    field: String,
    optional: bool,
    drop_when_empty: bool,
    matcher: KeyMatcher,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum HelperShape {
    DirectRecord { matcher: KeyMatcher },
    StateFields { fields: Vec<MapFieldSpec> },
}

#[derive(Clone, Debug)]
struct RemovalHelper {
    file: FileId,
    name: String,
    exported: bool,
    span: Span,
    fn_end: u32,
    state_param: String,
    type_params_text: String,
    state_type_text: Option<String>,
    return_type_text: Option<String>,
    shape: HelperShape,
}

#[derive(Clone, Debug)]
struct FieldTypeInfo {
    optional: bool,
    is_record: bool,
}

#[derive(Clone, Debug)]
struct TypeDeclInfo {
    has_unsafe_member: bool,
    fields: BTreeMap<String, FieldTypeInfo>,
}

/// Fast text pre-filter: a module can only declare an immutable map-deletion helper if it
/// contains a function syntax and at least one record-copy/deletion token.
fn may_declare_removal_helper(text: &str) -> bool {
    (text.contains("function ") || text.contains("=>"))
        && (text.contains("Object.fromEntries") || text.contains("delete ") || text.contains("..."))
}

/// Fast text pre-filter for repeated call sites.
fn may_have_repeated_call(text: &str) -> bool {
    text.contains(".reduce(") || text.contains(".reduce (") || text.contains("for (") || text.contains("for(")
}

/// Scan the whole program for repeated immutable map-deletion pipelines.
pub fn find_opportunities(program: &Program) -> Vec<BatchRemoveOpportunity> {
    let helpers = collect_program_helpers(program);
    if helpers.is_empty() {
        return Vec::new();
    }
    let mut sites_by_helper: Vec<Vec<BatchRemoveCallSite>> = vec![Vec::new(); helpers.len()];
    let mut helper_files: BTreeMap<FileId, Vec<usize>> = BTreeMap::new();
    for (idx, h) in helpers.iter().enumerate() {
        helper_files.entry(h.file).or_default().push(idx);
    }

    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source {
            continue;
        }
        let Some(text) = program.snapshot.text(&facts.path) else { continue };
        if !may_have_repeated_call(text) {
            continue;
        }
        let has_local = helper_files.contains_key(&file);
        let imports_any_helper_file = program
            .imports
            .of(file)
            .any(|(_, target, _)| helper_files.contains_key(&target) || reexport_targets_helper_file(program, target, &helper_files));
        if !has_local && !imports_any_helper_file {
            continue;
        }
        let found = extract_call_sites_in_file(program, file, text, &helpers);
        for (helper_idx, site) in found {
            sites_by_helper[helper_idx].push(site);
        }
    }

    let mut opportunities = Vec::new();
    for (idx, helper) in helpers.into_iter().enumerate() {
        let sites = std::mem::take(&mut sites_by_helper[idx]);
        if sites.is_empty() {
            continue;
        }
        let Some(helper_text) = program.snapshot.text(&program.files[helper.file].path) else {
            continue;
        };
        let batch_name = choose_batch_name(&helper.name, helper_text);
        let field_count = match &helper.shape {
            HelperShape::DirectRecord { .. } => 1,
            HelperShape::StateFields { fields } => fields.len(),
        };
        opportunities.push(BatchRemoveOpportunity {
            helper_file: helper.file,
            helper_name: helper.name,
            helper_span: helper.span,
            batch_name,
            field_count,
            sites,
        });
    }
    opportunities
}

fn reexport_targets_helper_file(program: &Program, file: FileId, helper_files: &BTreeMap<FileId, Vec<usize>>) -> bool {
    program.files[file].exports.iter().any(|exp| match &exp.source {
        ExportSource::Reexport { import, .. } | ExportSource::Namespace { import } => {
            program.imports.target(file, *import).is_some_and(|t| helper_files.contains_key(&t))
        }
        ExportSource::Local { .. } => false,
    })
}

fn choose_batch_name(helper_name: &str, helper_text: &str) -> String {
    let base = format!("{helper_name}Batch");
    fresh_ident(&BTreeSet::new(), helper_text, &base)
}

/// Synthesize one atomic multi-file `RewriteCandidate` for `opportunity`.
pub fn synthesize_batch_remove(program: &Program, opportunity: &BatchRemoveOpportunity) -> Option<RewriteCandidate> {
    let helper_facts = &program.files[opportunity.helper_file];
    let helper_text = program.snapshot.text(&helper_facts.path)?;
    let helpers = extract_helpers_in_file(opportunity.helper_file, &helper_facts.path, helper_text);
    let helper = helpers.into_iter().find(|h| h.name == opportunity.helper_name && h.span == opportunity.helper_span)?;

    let needs_export = helper.exported && opportunity.sites.iter().any(|s| s.file != helper.file);
    let batch_name = opportunity.batch_name.clone();
    let is_ts = is_ts_path(&helper_facts.path);
    let batch_snippet = render_batch_helper(&helper, &batch_name, needs_export, is_ts, helper_text);

    let mut edits: Vec<TextReplacement> = Vec::new();
    let nl = newline(helper_text);
    edits.push(TextReplacement { file: helper.file, start: helper.fn_end, end: helper.fn_end, text: format!("{nl}{nl}{batch_snippet}") });

    // Group matched call sites by file and rewrite every site + update imports in caller files.
    let mut sites_by_file: BTreeMap<FileId, BTreeSet<(u32, u32)>> = BTreeMap::new();
    for s in &opportunity.sites {
        sites_by_file.entry(s.file).or_default().insert((s.span.start, s.span.end));
    }

    for (file, wanted_spans) in sites_by_file {
        let facts = &program.files[file];
        let text = program.snapshot.text(&facts.path)?;
        let file_edits = synthesize_caller_file_edits(program, file, text, &helper, &batch_name, &wanted_spans)?;
        edits.extend(file_edits);
    }

    // Validate every edited file parses cleanly with 0 Oxc diagnostics.
    let mut by_file: BTreeMap<FileId, Vec<(u32, u32, &str)>> = BTreeMap::new();
    for e in &edits {
        by_file.entry(e.file).or_default().push((e.start, e.end, e.text.as_str()));
    }
    for (file, raw) in &by_file {
        let path = &program.files[*file].path;
        let text = program.snapshot.text(path)?;
        if !valid_after_edits(path, text, raw) {
            return None;
        }
    }

    let site_count = opportunity.sites.len();
    let step = format!(
        "add `{batch_name}` preserving no-op reference identity and batch {site_count} repeated `{}` call{}",
        helper.name,
        if site_count == 1 { "" } else { "s" }
    );
    Some(RewriteCandidate { strategy: "batch-immutable-remove", step, edits, text: Some(batch_snippet), cascading: false })
}

fn is_ts_path(path: &RepoPath) -> bool {
    matches!(path.as_str().rsplit('.').next(), Some("ts" | "tsx" | "mts" | "cts"))
}

// ============================================================================
// 1. Helper Detection
// ============================================================================

fn collect_program_helpers(program: &Program) -> Vec<RemovalHelper> {
    let mut all = Vec::new();
    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source {
            continue;
        }
        let Some(text) = program.snapshot.text(&facts.path) else { continue };
        if !may_declare_removal_helper(text) {
            continue;
        }
        all.extend(extract_helpers_in_file(file, &facts.path, text));
    }
    all
}

struct CandidateFn<'a> {
    name: String,
    exported: bool,
    decl_span: OxcSpan,
    stmt_end: u32,
    params: &'a FormalParameters<'a>,
    type_params: Option<OxcSpan>,
    return_type: Option<OxcSpan>,
    body: &'a FunctionBody<'a>,
    is_async: bool,
    is_generator: bool,
}

struct FileScanCx<'a> {
    file: FileId,
    text: &'a str,
    lines: &'a LineIndex<'a>,
    sem: &'a Semantic<'a>,
    field_consts: &'a BTreeMap<String, Vec<String>>,
    type_decls: &'a BTreeMap<String, TypeDeclInfo>,
}

struct SingleFieldDeleteHelper {
    requires_undefined_4th: bool,
    drop_when_empty: bool,
}

fn extract_helpers_in_file(file: FileId, path: &RepoPath, text: &str) -> Vec<RemovalHelper> {
    let lines = LineIndex::new(text);
    with_semantic(path, text, |prog, sem| {
        let field_consts = collect_field_list_consts(prog);
        let type_decls = collect_type_decls(prog);
        let candidates = collect_top_level_candidates(prog);
        let scan_cx = FileScanCx { file, text, lines: &lines, sem, field_consts: &field_consts, type_decls: &type_decls };

        // Pass 0: single-field set-or-delete helpers `(state, fieldKey, entryKey[, value])`.
        let single_field_helpers: BTreeMap<String, SingleFieldDeleteHelper> =
            candidates.iter().filter_map(|c| analyze_single_field_delete_helper(c).map(|h| (c.name.clone(), h))).collect();

        // Pass 1: direct single-map, inline multi-field, and `FIELDS.reduce(singleFieldHelper)` state helpers.
        let mut helpers: Vec<RemovalHelper> = Vec::new();
        let mut seen_names: BTreeSet<String> = BTreeSet::new();
        for cand in &candidates {
            if let Some(h) = analyze_candidate(&scan_cx, cand, &[], &single_field_helpers) {
                seen_names.insert(h.name.clone());
                helpers.push(h);
            }
        }

        // Pass 2: helpers delegating to a Pass-1 pure removal helper in the same module.
        let pass1_snapshot = helpers.clone();
        for cand in &candidates {
            if seen_names.contains(&cand.name) {
                continue;
            }
            if let Some(h) = analyze_candidate(&scan_cx, cand, &pass1_snapshot, &single_field_helpers) {
                seen_names.insert(h.name.clone());
                helpers.push(h);
            }
        }
        helpers
    })
    .unwrap_or_default()
}

fn collect_top_level_candidates<'a>(prog: &'a oxc_ast::ast::Program<'a>) -> Vec<CandidateFn<'a>> {
    let mut out = Vec::new();
    for stmt in &prog.body {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(c) = candidate_from_function(f, false, stmt.span().end) {
                    out.push(c);
                }
            }
            Statement::VariableDeclaration(v) => {
                collect_var_candidates(v, false, stmt.span().end, &mut out);
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(c) = candidate_from_function(f, true, stmt.span().end) {
                        out.push(c);
                    }
                }
                Declaration::VariableDeclaration(v) => {
                    collect_var_candidates(v, true, stmt.span().end, &mut out);
                }
                _ => {}
            },
            _ => {}
        }
    }
    out
}

fn candidate_from_function<'a>(f: &'a Function<'a>, exported: bool, stmt_end: u32) -> Option<CandidateFn<'a>> {
    let id = f.id.as_ref()?;
    let body = f.body.as_deref()?;
    Some(CandidateFn {
        name: id.name.to_string(),
        exported,
        decl_span: id.span,
        stmt_end,
        params: &f.params,
        type_params: f.type_parameters.as_ref().map(|tp| tp.span),
        return_type: f.return_type.as_ref().map(|rt| rt.type_annotation.span()),
        body,
        is_async: f.r#async,
        is_generator: f.generator,
    })
}

fn collect_var_candidates<'a>(v: &'a VariableDeclaration<'a>, exported: bool, stmt_end: u32, out: &mut Vec<CandidateFn<'a>>) {
    if v.declarations.len() != 1 {
        return;
    }
    let d = &v.declarations[0];
    let BindingPattern::BindingIdentifier(id) = &d.id else { return };
    let Some(init) = &d.init else { return };
    match init.get_inner_expression() {
        Expression::ArrowFunctionExpression(arr) => {
            if let ArrowFunctionBody::FunctionBody(body) = &arr.body {
                out.push(CandidateFn {
                    name: id.name.to_string(),
                    exported,
                    decl_span: id.span,
                    stmt_end,
                    params: &arr.params,
                    type_params: arr.type_parameters.as_ref().map(|tp| tp.span),
                    return_type: arr.return_type.as_ref().map(|rt| rt.type_annotation.span()),
                    body,
                    is_async: arr.r#async,
                    is_generator: false,
                });
            }
        }
        Expression::FunctionExpression(f) => {
            if let Some(body) = f.body.as_deref() {
                out.push(CandidateFn {
                    name: id.name.to_string(),
                    exported,
                    decl_span: id.span,
                    stmt_end,
                    params: &f.params,
                    type_params: f.type_parameters.as_ref().map(|tp| tp.span),
                    return_type: f.return_type.as_ref().map(|rt| rt.type_annotation.span()),
                    body,
                    is_async: f.r#async,
                    is_generator: f.generator,
                });
            }
        }
        _ => {}
    }
}

/// Collect module-level `const FIELDS = ['a', 'b'] as const` string-literal arrays.
fn collect_field_list_consts(prog: &oxc_ast::ast::Program<'_>) -> BTreeMap<String, Vec<String>> {
    let mut out = BTreeMap::new();
    for stmt in &prog.body {
        let var_decl = match stmt {
            Statement::VariableDeclaration(v) => Some(v.as_ref()),
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::VariableDeclaration(v) => Some(v.as_ref()),
                _ => None,
            },
            _ => None,
        };
        let Some(v) = var_decl else { continue };
        for d in &v.declarations {
            let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
            let Some(init) = &d.init else { continue };
            if let Some(items) = extract_string_array(init) {
                out.insert(id.name.to_string(), items);
            }
        }
    }
    out
}

fn extract_string_array(expr: &Expression<'_>) -> Option<Vec<String>> {
    let Expression::ArrayExpression(arr) = unwrap_ts_expr(expr) else {
        return None;
    };
    if arr.elements.is_empty() {
        return None;
    }
    let mut out = Vec::with_capacity(arr.elements.len());
    for el in &arr.elements {
        match el {
            ArrayExpressionElement::StringLiteral(s) => out.push(s.value.as_str()?.to_string()),
            _ => return None,
        }
    }
    Some(out)
}

fn collect_type_decls(prog: &oxc_ast::ast::Program<'_>) -> BTreeMap<String, TypeDeclInfo> {
    let mut out = BTreeMap::new();
    for stmt in &prog.body {
        let decl = match stmt {
            Statement::TSInterfaceDeclaration(i) => {
                out.insert(i.id.name.to_string(), analyze_ts_signatures(&i.body.body));
                continue;
            }
            Statement::TSTypeAliasDeclaration(t) => Some(t.as_ref()),
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::TSInterfaceDeclaration(i) => {
                    out.insert(i.id.name.to_string(), analyze_ts_signatures(&i.body.body));
                    continue;
                }
                Declaration::TSTypeAliasDeclaration(t) => Some(t.as_ref()),
                _ => None,
            },
            _ => None,
        };
        if let Some(t) = decl
            && let TSType::TSTypeLiteral(lit) = &t.type_annotation
        {
            out.insert(t.id.name.to_string(), analyze_ts_signatures(&lit.members));
        }
    }
    out
}

fn analyze_ts_signatures(members: &[TSSignature<'_>]) -> TypeDeclInfo {
    let mut info = TypeDeclInfo { has_unsafe_member: false, fields: BTreeMap::new() };
    for sig in members {
        match sig {
            TSSignature::TSMethodSignature(m) => {
                if matches!(m.kind, oxc_ast::ast::TSMethodSignatureKind::Get | oxc_ast::ast::TSMethodSignatureKind::Set) {
                    info.has_unsafe_member = true;
                }
            }
            TSSignature::TSPropertySignature(p) => {
                let Some(name) = property_key_name(&p.key) else { continue };
                let (is_rec, maybe_undef) =
                    p.type_annotation.as_ref().map_or((false, false), |ta| classify_record_type(&ta.type_annotation));
                info.fields.insert(name, FieldTypeInfo { optional: p.optional || maybe_undef, is_record: is_rec });
            }
            _ => {}
        }
    }
    info
}

fn classify_record_type(ty: &TSType<'_>) -> (bool, bool) {
    match ty {
        TSType::TSUnionType(u) => {
            let mut has_rec = false;
            let mut has_undef = false;
            for t in &u.types {
                match t {
                    TSType::TSUndefinedKeyword(_) => has_undef = true,
                    other => {
                        let (r, u2) = classify_record_type(other);
                        if r {
                            has_rec = true;
                        } else {
                            return (false, has_undef || u2);
                        }
                    }
                }
            }
            (has_rec, has_undef)
        }
        TSType::TSTypeReference(r) => {
            let name = match &r.type_name {
                TSTypeName::IdentifierReference(id) => id.name.as_str(),
                _ => return (false, false),
            };
            if matches!(name, "Record") {
                return (true, false);
            }
            if matches!(name, "Readonly" | "Partial")
                && let Some(args) = &r.type_arguments
                && let Some(first) = args.params.first()
            {
                return classify_record_type(first);
            }
            (false, false)
        }
        TSType::TSTypeLiteral(lit) => {
            let is_index = !lit.members.is_empty() && lit.members.iter().all(|m| matches!(m, TSSignature::TSIndexSignature(_)));
            (is_index, false)
        }
        TSType::TSParenthesizedType(p) => classify_record_type(&p.type_annotation),
        _ => (false, false),
    }
}

fn analyze_candidate(
    scan: &FileScanCx<'_>,
    cand: &CandidateFn<'_>,
    prior_helpers: &[RemovalHelper],
    single_field_helpers: &BTreeMap<String, SingleFieldDeleteHelper>,
) -> Option<RemovalHelper> {
    let (file, text, lines, sem, field_consts, type_decls) =
        (scan.file, scan.text, scan.lines, scan.sem, scan.field_consts, scan.type_decls);
    if cand.is_async || cand.is_generator || cand.params.rest.is_some() || cand.params.items.len() != 2 {
        return None;
    }
    let p0 = &cand.params.items[0];
    let p1 = &cand.params.items[1];
    let BindingPattern::BindingIdentifier(state_id) = &p0.pattern else { return None };
    let BindingPattern::BindingIdentifier(key_id) = &p1.pattern else { return None };
    let state_param = state_id.name.to_string();
    let key_param = key_id.name.to_string();

    // Reject already-batched helpers whose second parameter is a Set/Iterable/Array.
    if let Some(ta) = &p1.type_annotation {
        let key_ty = ta.type_annotation.span().source_text(text);
        if is_collection_type_text(key_ty) {
            return None;
        }
    }
    if body_treats_param_as_collection(cand.body, &key_param) {
        return None;
    }

    let state_type_text = p0.type_annotation.as_ref().map(|ta| ta.type_annotation.span().source_text(text).to_string());
    let return_type_text = cand.return_type.map(|sp| sp.source_text(text).to_string());
    let type_params_text = cand.type_params.map_or_else(String::new, |sp| sp.source_text(text).to_string());

    // Reject if the declared State type has getters/setters.
    let state_type_info = state_type_text.as_deref().and_then(|name| type_decls.get(name.trim()));
    if state_type_info.is_some_and(|ti| ti.has_unsafe_member) {
        return None;
    }

    let prior_map: BTreeMap<&str, &RemovalHelper> = prior_helpers.iter().map(|h| (h.name.as_str(), h)).collect();

    // Functional Pass-1 form: `return FIELDS.reduce((acc, fieldKey) => withPick(acc, fieldKey, command, undefined), state)`.
    if let Some(fields) =
        try_match_field_reduce_helper(cand.body, &state_param, &key_param, field_consts, state_type_info, single_field_helpers)
    {
        return Some(RemovalHelper {
            file,
            name: cand.name.clone(),
            exported: cand.exported,
            span: lines.span(cand.decl_span.start, cand.decl_span.end),
            fn_end: cand.stmt_end,
            state_param,
            type_params_text,
            state_type_text,
            return_type_text,
            shape: HelperShape::StateFields { fields },
        });
    }

    // Functional Pass-2 form: `const matched = FIELDS.flatMap(k => Object.keys(state[k] ?? {})).filter(...); return matched.reduce(delegate, state)`.
    if !prior_map.is_empty()
        && let Some(fields) = try_match_functional_delegated_helper(cand.body, &state_param, &key_param, field_consts, &prior_map)
    {
        return Some(RemovalHelper {
            file,
            name: cand.name.clone(),
            exported: cand.exported,
            span: lines.span(cand.decl_span.start, cand.decl_span.end),
            fn_end: cand.stmt_end,
            state_param,
            type_params_text,
            state_type_text,
            return_type_text,
            shape: HelperShape::StateFields { fields },
        });
    }

    let mut analyzer = BodyAnalyzer {
        sem,
        fn_span: cand.body.span,
        state_param: &state_param,
        key_param: &key_param,
        field_consts,
        state_type_info,
        prior_helpers: &prior_map,
        fresh_state_copies: BTreeSet::new(),
        fresh_map_copies: BTreeMap::new(),
        map_aliases: BTreeMap::new(),
        entries_aliases: BTreeMap::new(),
        kept_aliases: BTreeMap::new(),
        local_sets: BTreeSet::new(),
        local_predicates: BTreeMap::new(),
        local_field_vars: BTreeMap::new(),
        delegated_map_results: BTreeMap::new(),
        state_alias_vars: BTreeSet::new(),
        uninit_locals: BTreeSet::new(),
        direct_matcher: None,
        field_specs: BTreeMap::new(),
        field_order: Vec::new(),
        returns_state_on_noop: false,
        saw_delegated_loop: None,
        unsafe_reason: false,
    };
    analyzer.state_alias_vars.insert(state_param.clone());
    analyzer.visit_stmts(&cand.body.statements);

    if analyzer.unsafe_reason || !analyzer.returns_state_on_noop {
        return None;
    }

    let shape = if let Some(delegated_fields) = analyzer.saw_delegated_loop {
        if delegated_fields.is_empty() {
            return None;
        }
        HelperShape::StateFields { fields: delegated_fields }
    } else if !analyzer.field_order.is_empty() {
        let mut fields = Vec::new();
        for name in &analyzer.field_order {
            let Some(mut spec) = analyzer.field_specs.remove(name) else { continue };
            if let Some(ti) = state_type_info
                && let Some(fi) = ti.fields.get(name)
            {
                if !fi.is_record {
                    return None;
                }
                if fi.optional {
                    spec.optional = true;
                }
            }
            if spec.drop_when_empty {
                spec.optional = true;
            }
            fields.push(spec);
        }
        if fields.is_empty() {
            return None;
        }
        HelperShape::StateFields { fields }
    } else {
        let matcher = analyzer.direct_matcher?;
        HelperShape::DirectRecord { matcher }
    };

    Some(RemovalHelper {
        file,
        name: cand.name.clone(),
        exported: cand.exported,
        span: lines.span(cand.decl_span.start, cand.decl_span.end),
        fn_end: cand.stmt_end,
        state_param,
        type_params_text,
        state_type_text,
        return_type_text,
        shape,
    })
}

/// Recognize a pure single-field immutable delete (or set-or-delete when 4th param is `undefined`)
/// helper: `(state, fieldKey, entryKey[, value]) => State`.
fn analyze_single_field_delete_helper(cand: &CandidateFn<'_>) -> Option<SingleFieldDeleteHelper> {
    if cand.is_async || cand.is_generator || cand.params.rest.is_some() {
        return None;
    }
    let n = cand.params.items.len();
    if n != 3 && n != 4 {
        return None;
    }
    let state_param = cand.params.items[0].pattern.get_binding_identifier()?.name.as_str();
    let field_param = cand.params.items[1].pattern.get_binding_identifier()?.name.as_str();
    let entry_param = cand.params.items[2].pattern.get_binding_identifier()?.name.as_str();
    let val_param = if n == 4 { Some(cand.params.items[3].pattern.get_binding_identifier()?.name.as_str()) } else { None };

    let mut picks_vars: BTreeSet<&str> = BTreeSet::new();
    let mut fresh_state_vars: BTreeSet<&str> = BTreeSet::new();
    let mut has_noop_return = false;
    let mut has_omit_destructure = false;
    let mut has_assign_or_set = false;
    let mut drop_when_empty = false;

    for stmt in &cand.body.statements {
        match stmt {
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let BindingPattern::ObjectPattern(pat) = &d.id
                        && let Some(init) = &d.init
                        && ident_name(unwrap_ts_expr(init)).is_some_and(|id| picks_vars.contains(id))
                        && pat.properties.len() == 1
                        && pat.rest.is_some()
                        && pat.properties[0].key.is_computed()
                        && pat.properties[0].key.as_expression().is_some_and(|e| ident_name(unwrap_ts_expr(e)) == Some(entry_param))
                    {
                        has_omit_destructure = true;
                        continue;
                    }
                    let id = d.id.get_binding_identifier()?;
                    let Some(init) = &d.init else { continue };
                    let inner = unwrap_ts_expr(init);
                    if is_state_field_lookup_or_empty(inner, state_param, field_param) {
                        picks_vars.insert(id.name.as_str());
                    } else if let Expression::ObjectExpression(obj) = inner
                        && single_spread_object(obj).is_some_and(|sp| ident_name(unwrap_ts_expr(sp)) == Some(state_param))
                    {
                        fresh_state_vars.insert(id.name.as_str());
                    }
                }
            }
            Statement::IfStatement(i) => {
                if is_return_ident_stmt(&i.consequent, state_param) && cond_checks_missing_key(&i.test, &picks_vars, entry_param, val_param)
                {
                    has_noop_return = true;
                }
                if stmt_assigns_fresh_state_field(&i.consequent, &fresh_state_vars, field_param) {
                    has_assign_or_set = true;
                }
                if i.alternate.as_ref().is_some_and(|a| stmt_deletes_fresh_state_field(a, &fresh_state_vars, field_param)) {
                    drop_when_empty = true;
                }
                if stmt_deletes_fresh_state_field(&i.consequent, &fresh_state_vars, field_param) {
                    drop_when_empty = true;
                }
                if i.alternate.as_ref().is_some_and(|a| stmt_assigns_fresh_state_field(a, &fresh_state_vars, field_param)) {
                    has_assign_or_set = true;
                }
            }
            Statement::ExpressionStatement(e) => {
                if expr_assigns_fresh_state_field(&e.expression, &fresh_state_vars, field_param) {
                    has_assign_or_set = true;
                }
            }
            Statement::ReturnStatement(r) => {
                if r.argument.as_ref().is_some_and(|e| ident_name(unwrap_ts_expr(e)) == Some(state_param)) {
                    has_noop_return = true;
                }
            }
            _ => return None,
        }
    }

    if has_noop_return && has_omit_destructure && has_assign_or_set {
        Some(SingleFieldDeleteHelper { requires_undefined_4th: val_param.is_some(), drop_when_empty })
    } else {
        None
    }
}

fn is_state_field_lookup_or_empty(expr: &Expression<'_>, state_param: &str, field_param: &str) -> bool {
    match unwrap_ts_expr(expr) {
        Expression::LogicalExpression(l) if matches!(l.operator, LogicalOperator::Coalesce | LogicalOperator::Or) => {
            is_state_field_lookup(&l.left, state_param, field_param)
                && matches!(unwrap_ts_expr(&l.right), Expression::ObjectExpression(o) if o.properties.is_empty())
        }
        other => is_state_field_lookup(other, state_param, field_param),
    }
}

fn is_state_field_lookup(expr: &Expression<'_>, state_param: &str, field_param: &str) -> bool {
    matches!(
        unwrap_ts_expr(expr),
        Expression::ComputedMemberExpression(m)
            if ident_name(unwrap_ts_expr(&m.object)) == Some(state_param)
                && ident_name(unwrap_ts_expr(&m.expression)) == Some(field_param)
    )
}

fn is_return_ident_stmt(stmt: &Statement<'_>, name: &str) -> bool {
    matches!(
        single_stmt_in(stmt),
        Some(Statement::ReturnStatement(r))
            if r.argument.as_ref().is_some_and(|e| ident_name(unwrap_ts_expr(e)) == Some(name))
    )
}

fn cond_checks_missing_key(expr: &Expression<'_>, picks_vars: &BTreeSet<&str>, entry_param: &str, val_param: Option<&str>) -> bool {
    fn has_missing_check(e: &Expression<'_>, picks_vars: &BTreeSet<&str>, entry_param: &str) -> bool {
        match unwrap_ts_expr(e) {
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => match unwrap_ts_expr(&u.argument) {
                Expression::CallExpression(c) if is_object_static_method(&c.callee, "hasOwn") && c.arguments.len() == 2 => {
                    c.arguments[0].as_expression().and_then(|a| ident_name(unwrap_ts_expr(a))).is_some_and(|n| picks_vars.contains(n))
                        && c.arguments[1].as_expression().is_some_and(|a| ident_name(unwrap_ts_expr(a)) == Some(entry_param))
                }
                Expression::BinaryExpression(b) if b.operator == BinaryOperator::In => {
                    ident_name(unwrap_ts_expr(&b.left)) == Some(entry_param)
                        && ident_name(unwrap_ts_expr(&b.right)).is_some_and(|n| picks_vars.contains(n))
                }
                _ => false,
            },
            Expression::LogicalExpression(l) if l.operator == LogicalOperator::And => {
                has_missing_check(&l.left, picks_vars, entry_param) || has_missing_check(&l.right, picks_vars, entry_param)
            }
            _ => false,
        }
    }
    fn checks_val_undefined(e: &Expression<'_>, val_param: &str) -> bool {
        match unwrap_ts_expr(e) {
            Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
                (ident_name(unwrap_ts_expr(&b.left)) == Some(val_param) && ident_name(unwrap_ts_expr(&b.right)) == Some("undefined"))
                    || (ident_name(unwrap_ts_expr(&b.right)) == Some(val_param) && ident_name(unwrap_ts_expr(&b.left)) == Some("undefined"))
            }
            Expression::LogicalExpression(l) if l.operator == LogicalOperator::And => {
                checks_val_undefined(&l.left, val_param) || checks_val_undefined(&l.right, val_param)
            }
            _ => false,
        }
    }
    has_missing_check(expr, picks_vars, entry_param) && val_param.is_none_or(|vp| checks_val_undefined(expr, vp))
}

fn stmt_assigns_fresh_state_field(stmt: &Statement<'_>, fresh_state_vars: &BTreeSet<&str>, field_param: &str) -> bool {
    matches!(
        single_stmt_in(stmt),
        Some(Statement::ExpressionStatement(e)) if expr_assigns_fresh_state_field(&e.expression, fresh_state_vars, field_param)
    )
}

fn expr_assigns_fresh_state_field(expr: &Expression<'_>, fresh_state_vars: &BTreeSet<&str>, field_param: &str) -> bool {
    match unwrap_ts_expr(expr) {
        Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Assign => {
            matches!(
                &a.left,
                AssignmentTarget::ComputedMemberExpression(m)
                    if ident_name(unwrap_ts_expr(&m.object)).is_some_and(|n| fresh_state_vars.contains(n))
                        && ident_name(unwrap_ts_expr(&m.expression)) == Some(field_param)
            )
        }
        Expression::CallExpression(c) if is_object_static_method(&c.callee, "assign") && c.arguments.len() == 2 => {
            c.arguments[0].as_expression().and_then(|a| ident_name(unwrap_ts_expr(a))).is_some_and(|n| fresh_state_vars.contains(n))
                && c.arguments[1].as_expression().is_some_and(|a| match unwrap_ts_expr(a) {
                    Expression::ObjectExpression(obj) if obj.properties.len() == 1 => matches!(
                        &obj.properties[0],
                        ObjectPropertyKind::ObjectProperty(p)
                            if p.key.is_computed()
                                && p.key.as_expression().is_some_and(|e| ident_name(unwrap_ts_expr(e)) == Some(field_param))
                    ),
                    _ => false,
                })
        }
        _ => false,
    }
}

fn stmt_deletes_fresh_state_field(stmt: &Statement<'_>, fresh_state_vars: &BTreeSet<&str>, field_param: &str) -> bool {
    matches!(
        single_stmt_in(stmt),
        Some(Statement::ExpressionStatement(e))
            if matches!(
                unwrap_ts_expr(&e.expression),
                Expression::UnaryExpression(u)
                    if u.operator == UnaryOperator::Delete
                        && matches!(
                            unwrap_ts_expr(&u.argument),
                            Expression::ComputedMemberExpression(m)
                                if ident_name(unwrap_ts_expr(&m.object)).is_some_and(|n| fresh_state_vars.contains(n))
                                    && ident_name(unwrap_ts_expr(&m.expression)) == Some(field_param)
                        )
            )
    )
}

/// Match `return FIELD_LIST.reduce((acc, fieldVar) => singleHelper(acc, fieldVar, keyParam[, undefined]), stateParam)`.
fn try_match_field_reduce_helper(
    body: &FunctionBody<'_>,
    state_param: &str,
    key_param: &str,
    field_consts: &BTreeMap<String, Vec<String>>,
    state_type_info: Option<&TypeDeclInfo>,
    single_field_helpers: &BTreeMap<String, SingleFieldDeleteHelper>,
) -> Option<Vec<MapFieldSpec>> {
    if body.statements.len() != 1 || single_field_helpers.is_empty() {
        return None;
    }
    let Statement::ReturnStatement(ret) = &body.statements[0] else { return None };
    let Expression::CallExpression(call) = unwrap_ts_expr(ret.argument.as_ref()?) else { return None };
    let Expression::StaticMemberExpression(m) = unwrap_ts_expr(&call.callee) else { return None };
    if m.property.name != "reduce" || call.arguments.len() != 2 {
        return None;
    }
    let field_list =
        extract_string_array(&m.object).or_else(|| ident_name(unwrap_ts_expr(&m.object)).and_then(|n| field_consts.get(n).cloned()))?;
    if ident_name(unwrap_ts_expr(call.arguments[1].as_expression()?)) != Some(state_param) {
        return None;
    }
    let Expression::ArrowFunctionExpression(arr) = unwrap_ts_expr(call.arguments[0].as_expression()?) else {
        return None;
    };
    if arr.params.items.len() != 2 {
        return None;
    }
    let acc_var = arr.params.items[0].pattern.get_binding_identifier()?.name.as_str();
    let field_var = arr.params.items[1].pattern.get_binding_identifier()?.name.as_str();
    let Expression::CallExpression(inner) = unwrap_ts_expr(arrow_single_return_expr(arr)?) else {
        return None;
    };
    let callee = ident_name(unwrap_ts_expr(&inner.callee))?;
    let sfh = single_field_helpers.get(callee)?;
    let expected_args = if sfh.requires_undefined_4th { 4 } else { 3 };
    if inner.arguments.len() != expected_args {
        return None;
    }
    if ident_name(unwrap_ts_expr(inner.arguments[0].as_expression()?)) != Some(acc_var)
        || ident_name(unwrap_ts_expr(inner.arguments[1].as_expression()?)) != Some(field_var)
        || ident_name(unwrap_ts_expr(inner.arguments[2].as_expression()?)) != Some(key_param)
    {
        return None;
    }
    if sfh.requires_undefined_4th && ident_name(unwrap_ts_expr(inner.arguments[3].as_expression()?)) != Some("undefined") {
        return None;
    }
    let mut fields = Vec::with_capacity(field_list.len());
    for name in field_list {
        let mut optional = sfh.drop_when_empty;
        if let Some(ti) = state_type_info
            && let Some(fi) = ti.fields.get(&name)
        {
            if !fi.is_record {
                return None;
            }
            optional |= fi.optional;
        }
        fields.push(MapFieldSpec { field: name, optional, drop_when_empty: sfh.drop_when_empty, matcher: KeyMatcher::Exact });
    }
    Some(fields)
}

/// Match functional Pass-2 delegation:
/// `const matched = FIELDS.flatMap(k => Object.keys(state[k] ?? {})).filter(cmd => matcher(cmd, keyParam));`
/// `return matched.reduce(delegate, state);`
fn try_match_functional_delegated_helper(
    body: &FunctionBody<'_>,
    state_param: &str,
    key_param: &str,
    field_consts: &BTreeMap<String, Vec<String>>,
    prior_map: &BTreeMap<&str, &RemovalHelper>,
) -> Option<Vec<MapFieldSpec>> {
    let (filter_expr, reduce_call) = match body.statements.as_slice() {
        [Statement::VariableDeclaration(v), Statement::ReturnStatement(ret)] if v.declarations.len() == 1 => {
            let d = &v.declarations[0];
            let var_name = d.id.get_binding_identifier()?.name.as_str();
            let init = d.init.as_ref()?;
            let Expression::CallExpression(red) = unwrap_ts_expr(ret.argument.as_ref()?) else { return None };
            let Expression::StaticMemberExpression(rm) = unwrap_ts_expr(&red.callee) else { return None };
            if rm.property.name != "reduce" || ident_name(unwrap_ts_expr(&rm.object)) != Some(var_name) {
                return None;
            }
            (init, red)
        }
        [Statement::ReturnStatement(ret)] => {
            let Expression::CallExpression(red) = unwrap_ts_expr(ret.argument.as_ref()?) else { return None };
            let Expression::StaticMemberExpression(rm) = unwrap_ts_expr(&red.callee) else { return None };
            if rm.property.name != "reduce" {
                return None;
            }
            (&rm.object, red)
        }
        _ => return None,
    };

    // Verify `.reduce(delegate, stateParam)`
    if reduce_call.arguments.len() != 2 {
        return None;
    }
    let delegate_name = ident_name(unwrap_ts_expr(reduce_call.arguments[0].as_expression()?))?;
    if ident_name(unwrap_ts_expr(reduce_call.arguments[1].as_expression()?)) != Some(state_param) {
        return None;
    }
    let delegate = prior_map.get(delegate_name)?;
    let HelperShape::StateFields { fields: delegate_fields } = &delegate.shape else { return None };

    // Verify `FIELDS.flatMap(k => Object.keys(state[k] ?? {})).filter(cmd => matcher)`
    let Expression::CallExpression(filter_call) = unwrap_ts_expr(filter_expr) else { return None };
    let Expression::StaticMemberExpression(fm) = unwrap_ts_expr(&filter_call.callee) else { return None };
    if fm.property.name != "filter" || filter_call.arguments.len() != 1 {
        return None;
    }
    let Expression::ArrowFunctionExpression(filter_arrow) = unwrap_ts_expr(filter_call.arguments[0].as_expression()?) else {
        return None;
    };
    let matcher = extract_predicate_arrow(filter_arrow, key_param, false)?;

    let Expression::CallExpression(flat_call) = unwrap_ts_expr(&fm.object) else { return None };
    let Expression::StaticMemberExpression(flm) = unwrap_ts_expr(&flat_call.callee) else { return None };
    if flm.property.name != "flatMap" || flat_call.arguments.len() != 1 {
        return None;
    }
    let field_list =
        extract_string_array(&flm.object).or_else(|| ident_name(unwrap_ts_expr(&flm.object)).and_then(|n| field_consts.get(n).cloned()))?;
    let Expression::ArrowFunctionExpression(flat_arrow) = unwrap_ts_expr(flat_call.arguments[0].as_expression()?) else {
        return None;
    };
    if flat_arrow.params.items.len() != 1 {
        return None;
    }
    let field_var = flat_arrow.params.items[0].pattern.get_binding_identifier()?.name.as_str();
    let Expression::CallExpression(keys_call) = unwrap_ts_expr(arrow_single_return_expr(flat_arrow)?) else {
        return None;
    };
    if !is_object_static_method(&keys_call.callee, "keys")
        || keys_call.arguments.len() != 1
        || !is_state_field_lookup_or_empty(keys_call.arguments[0].as_expression()?, state_param, field_var)
    {
        return None;
    }

    // Require every discovered field to be covered by the delegate helper.
    let delegate_by_name: BTreeMap<&str, &MapFieldSpec> = delegate_fields.iter().map(|f| (f.field.as_str(), f)).collect();
    let mut out = Vec::with_capacity(field_list.len());
    for name in field_list {
        let df = delegate_by_name.get(name.as_str())?;
        out.push(MapFieldSpec { field: df.field.clone(), optional: df.optional, drop_when_empty: df.drop_when_empty, matcher });
    }
    Some(out)
}

fn is_collection_type_text(ty: &str) -> bool {
    let t = ty.trim();
    t.starts_with("Set<")
        || t.starts_with("ReadonlySet<")
        || t.starts_with("Iterable<")
        || t.starts_with("Array<")
        || t.starts_with("ReadonlyArray<")
        || t.ends_with("[]")
        || t.contains("Set<")
        || t.contains("Iterable<")
}

fn body_treats_param_as_collection(body: &FunctionBody<'_>, key_param: &str) -> bool {
    fn check_stmts(stmts: &[Statement<'_>], key_param: &str) -> bool {
        stmts.iter().any(|s| check_stmt(s, key_param))
    }
    fn check_stmt(stmt: &Statement<'_>, key_param: &str) -> bool {
        match stmt {
            Statement::ForOfStatement(f) => ident_name(f.right.get_inner_expression()) == Some(key_param) || check_stmt(&f.body, key_param),
            Statement::BlockStatement(b) => check_stmts(&b.body, key_param),
            Statement::IfStatement(i) => {
                check_expr(&i.test, key_param)
                    || check_stmt(&i.consequent, key_param)
                    || i.alternate.as_ref().is_some_and(|a| check_stmt(a, key_param))
            }
            Statement::VariableDeclaration(v) => v.declarations.iter().any(|d| d.init.as_ref().is_some_and(|e| check_expr(e, key_param))),
            Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|e| check_expr(e, key_param)),
            Statement::ExpressionStatement(e) => check_expr(&e.expression, key_param),
            _ => false,
        }
    }
    fn check_expr(expr: &Expression<'_>, key_param: &str) -> bool {
        match expr.get_inner_expression() {
            Expression::NewExpression(n) => {
                ident_name(n.callee.get_inner_expression()) == Some("Set")
                    && n.arguments
                        .first()
                        .and_then(Argument::as_expression)
                        .is_some_and(|a| ident_name(a.get_inner_expression()) == Some(key_param))
            }
            Expression::CallExpression(c) => {
                if let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression()
                    && ident_name(m.object.get_inner_expression()) == Some(key_param)
                    && matches!(m.property.name.as_str(), "has" | "includes" | "forEach" | "map" | "filter")
                {
                    return true;
                }
                check_expr(&c.callee, key_param) || c.arguments.iter().filter_map(Argument::as_expression).any(|a| check_expr(a, key_param))
            }
            Expression::ConditionalExpression(c) => {
                check_expr(&c.test, key_param) || check_expr(&c.consequent, key_param) || check_expr(&c.alternate, key_param)
            }
            Expression::LogicalExpression(l) => check_expr(&l.left, key_param) || check_expr(&l.right, key_param),
            Expression::BinaryExpression(b) => check_expr(&b.left, key_param) || check_expr(&b.right, key_param),
            Expression::UnaryExpression(u) => check_expr(&u.argument, key_param),
            Expression::ArrowFunctionExpression(a) => match &a.body {
                ArrowFunctionBody::FunctionBody(b) => check_stmts(&b.statements, key_param),
                other => other.as_expression().is_some_and(|e| check_expr(e, key_param)),
            },
            _ => false,
        }
    }
    check_stmts(&body.statements, key_param)
}

#[derive(Clone, Debug)]
enum MapOrigin {
    DirectParam,
    StateField(String),
    FieldList(Vec<String>),
}

struct BodyAnalyzer<'a> {
    sem: &'a Semantic<'a>,
    fn_span: OxcSpan,
    state_param: &'a str,
    key_param: &'a str,
    field_consts: &'a BTreeMap<String, Vec<String>>,
    state_type_info: Option<&'a TypeDeclInfo>,
    prior_helpers: &'a BTreeMap<&'a str, &'a RemovalHelper>,
    fresh_state_copies: BTreeSet<String>,
    fresh_map_copies: BTreeMap<String, MapOrigin>,
    map_aliases: BTreeMap<String, MapOrigin>,
    entries_aliases: BTreeMap<String, MapOrigin>,
    kept_aliases: BTreeMap<String, (MapOrigin, KeyMatcher)>,
    local_sets: BTreeSet<String>,
    local_predicates: BTreeMap<String, KeyMatcher>,
    local_field_vars: BTreeMap<String, Vec<String>>,
    delegated_map_results: BTreeMap<String, (String, KeyMatcher)>,
    state_alias_vars: BTreeSet<String>,
    uninit_locals: BTreeSet<String>,
    direct_matcher: Option<KeyMatcher>,
    field_specs: BTreeMap<String, MapFieldSpec>,
    field_order: Vec<String>,
    returns_state_on_noop: bool,
    saw_delegated_loop: Option<Vec<MapFieldSpec>>,
    unsafe_reason: bool,
}

impl<'a> BodyAnalyzer<'a> {
    fn record_field(&mut self, field: &str, optional: bool, drop_when_empty: bool, matcher: KeyMatcher) {
        if let Some(existing) = self.field_specs.get_mut(field) {
            existing.optional |= optional;
            existing.drop_when_empty |= drop_when_empty;
            if existing.matcher != matcher {
                self.unsafe_reason = true;
            }
        } else {
            self.field_order.push(field.to_string());
            self.field_specs.insert(field.to_string(), MapFieldSpec { field: field.to_string(), optional, drop_when_empty, matcher });
        }
    }

    fn record_origin(&mut self, origin: &MapOrigin, optional: bool, drop_when_empty: bool, matcher: KeyMatcher) {
        match origin {
            MapOrigin::DirectParam => {
                if let Some(prev) = self.direct_matcher
                    && prev != matcher
                {
                    self.unsafe_reason = true;
                }
                self.direct_matcher = Some(matcher);
            }
            MapOrigin::StateField(f) => self.record_field(f, optional, drop_when_empty, matcher),
            MapOrigin::FieldList(fs) => {
                for f in fs {
                    self.record_field(f, true, drop_when_empty, matcher);
                }
            }
        }
    }

    fn resolve_map_origin(&self, expr: &Expression<'_>) -> Option<MapOrigin> {
        let e = unwrap_ts_expr(expr);
        if let Some(id) = ident_name(e) {
            if id == self.state_param {
                return Some(MapOrigin::DirectParam);
            }
            if let Some(orig) = self.map_aliases.get(id) {
                return Some(orig.clone());
            }
            return None;
        }
        match e {
            Expression::StaticMemberExpression(m) => {
                if self.is_state_expr(&m.object) {
                    return Some(MapOrigin::StateField(m.property.name.to_string()));
                }
                None
            }
            Expression::ComputedMemberExpression(m) => {
                if self.is_state_expr(&m.object) {
                    if let Expression::StringLiteral(s) = unwrap_ts_expr(&m.expression)
                        && let Some(val) = s.value.as_str()
                    {
                        return Some(MapOrigin::StateField(val.to_string()));
                    }
                    if let Some(var) = ident_name(unwrap_ts_expr(&m.expression))
                        && let Some(fields) = self.local_field_vars.get(var)
                    {
                        return Some(MapOrigin::FieldList(fields.clone()));
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn is_state_expr(&self, expr: &Expression<'_>) -> bool {
        match unwrap_ts_expr(expr) {
            Expression::Identifier(id) => {
                id.name == self.state_param
                    || self.fresh_state_copies.contains(id.name.as_str())
                    || self.state_alias_vars.contains(id.name.as_str())
            }
            Expression::LogicalExpression(l) if matches!(l.operator, LogicalOperator::Coalesce | LogicalOperator::Or) => {
                (self.is_state_expr(&l.left) || ident_name(unwrap_ts_expr(&l.left)).is_some_and(|n| self.uninit_locals.contains(n)))
                    && self.is_state_expr(&l.right)
            }
            _ => false,
        }
    }

    fn visit_stmts(&mut self, stmts: &[Statement<'_>]) {
        for stmt in stmts {
            if self.unsafe_reason {
                return;
            }
            self.visit_stmt(stmt);
        }
    }

    fn visit_stmt(&mut self, stmt: &Statement<'_>) {
        match stmt {
            Statement::BlockStatement(b) => self.visit_stmts(&b.body),
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    self.visit_declarator(d);
                }
            }
            Statement::IfStatement(i) => {
                self.check_expr_safety(&i.test);
                // Detect optional field guard: `if (!map) ...` or `if (state.field && ...)`
                self.note_optional_guard(&i.test);
                self.visit_stmt(&i.consequent);
                if let Some(alt) = &i.alternate {
                    self.visit_stmt(alt);
                }
            }
            Statement::ForOfStatement(f) => {
                if f.r#await {
                    self.unsafe_reason = true;
                    return;
                }
                self.check_expr_safety(&f.right);
                self.visit_for_of(f);
            }
            Statement::ForStatement(f) => {
                if let Some(ForStatementInit::VariableDeclaration(v)) = &f.init {
                    for d in &v.declarations {
                        self.visit_declarator(d);
                    }
                }
                if let Some(t) = &f.test {
                    self.check_expr_safety(t);
                }
                if let Some(u) = &f.update {
                    self.check_expr_safety(u);
                }
                self.visit_stmt(&f.body);
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    self.visit_return_expr(arg);
                }
            }
            Statement::ExpressionStatement(e) => {
                self.visit_expr_stmt(&e.expression);
            }
            Statement::ContinueStatement(_) | Statement::BreakStatement(_) | Statement::EmptyStatement(_) => {}
            _ => {
                // `throw`, `try`, `while`, `with`, `debugger`, etc. are conservatively rejected.
                self.unsafe_reason = true;
            }
        }
    }

    fn visit_for_of(&mut self, f: &oxc_ast::ast::ForOfStatement<'_>) {
        let loop_var = match &f.left {
            ForStatementLeft::VariableDeclaration(v) => v.declarations.first().and_then(|d| match &d.id {
                BindingPattern::BindingIdentifier(id) => Some(id.name.to_string()),
                _ => None,
            }),
            _ => None,
        };
        let Some(var) = loop_var else {
            self.unsafe_reason = true;
            return;
        };

        // Case 1: `for (const field of MAP_FIELDS)` or `for (const field of ['a', 'b'] as const)`
        let field_list =
            extract_string_array(&f.right).or_else(|| ident_name(unwrap_ts_expr(&f.right)).and_then(|n| self.field_consts.get(n).cloned()));
        if let Some(fields) = field_list {
            self.local_field_vars.insert(var.clone(), fields);
            self.visit_stmt(&f.body);
            self.local_field_vars.remove(&var);
            return;
        }

        // Case 2: `for (const k of Object.keys(map))` collecting keys into a local Set
        if let Some(origin) = match_object_keys_call(&f.right, |e| self.resolve_map_origin(e)) {
            if let Some(matcher) = extract_key_collection_body(&f.body, &var, self.key_param, &self.local_sets) {
                self.record_origin(&origin, false, false, matcher);
                return;
            }
            self.unsafe_reason = true;
            return;
        }

        // Case 3: `for (const k of matchedKeys) { next = withoutCommand(next, k); }` (OpenAgent delegation!)
        if let Some(set_name) = ident_name(unwrap_ts_expr(&f.right))
            && self.local_sets.contains(set_name)
        {
            if let Some((target_var, callee_name)) = match_delegated_loop_body(&f.body, &var)
                && self.state_alias_vars.contains(&target_var)
                && let Some(delegate) = self.prior_helpers.get(callee_name.as_str())
                && let HelperShape::StateFields { fields } = &delegate.shape
            {
                let mut delegated = Vec::new();
                for df in fields {
                    let matcher = self.field_specs.get(&df.field).map_or(df.matcher, |s| s.matcher);
                    delegated.push(MapFieldSpec {
                        field: df.field.clone(),
                        optional: df.optional,
                        drop_when_empty: df.drop_when_empty,
                        matcher,
                    });
                }
                self.saw_delegated_loop = Some(delegated);
                self.returns_state_on_noop = true;
                return;
            }
            self.unsafe_reason = true;
            return;
        }

        self.unsafe_reason = true;
    }

    fn visit_declarator(&mut self, d: &VariableDeclarator<'_>) {
        // Destructuring rest: `const { [key]: _, ...rest } = map;`
        if let BindingPattern::ObjectPattern(obj_pat) = &d.id {
            let Some(init) = &d.init else {
                self.unsafe_reason = true;
                return;
            };
            self.check_expr_safety(init);
            if let Some(origin) = self.resolve_map_origin(init)
                && obj_pat.properties.len() == 1
                && obj_pat.rest.is_some()
            {
                let prop = &obj_pat.properties[0];
                if prop.key.is_computed() && prop.key.as_expression().is_some_and(|e| ident_name(unwrap_ts_expr(e)) == Some(self.key_param))
                {
                    self.record_origin(&origin, false, false, KeyMatcher::Exact);
                    if let Some(rest) = &obj_pat.rest
                        && let BindingPattern::BindingIdentifier(rest_id) = &rest.argument
                    {
                        self.kept_aliases.insert(rest_id.name.to_string(), (origin, KeyMatcher::Exact));
                    }
                    return;
                }
            }
            self.unsafe_reason = true;
            return;
        }

        let BindingPattern::BindingIdentifier(id) = &d.id else {
            self.unsafe_reason = true;
            return;
        };
        let var = id.name.to_string();
        let Some(init) = &d.init else {
            self.uninit_locals.insert(var);
            return;
        };
        if ident_name(unwrap_ts_expr(init)) == Some("undefined") {
            self.uninit_locals.insert(var);
            return;
        }

        // Local pure arrow predicate: `const matches = (k: string) => ...`
        if let Expression::ArrowFunctionExpression(arr) = unwrap_ts_expr(init)
            && let Some(matcher) = extract_predicate_arrow(arr, self.key_param, false)
        {
            self.local_predicates.insert(var, matcher);
            return;
        }

        self.check_expr_safety(init);
        let init_inner = unwrap_ts_expr(init);

        // `let next = state;`
        if ident_name(init_inner) == Some(self.state_param) {
            self.state_alias_vars.insert(var);
            return;
        }

        // `const keys = new Set<string>()`
        if let Expression::NewExpression(n) = init_inner
            && ident_name(unwrap_ts_expr(&n.callee)) == Some("Set")
            && n.arguments.is_empty()
        {
            self.local_sets.insert(var);
            return;
        }

        // `const next = { ...state }` or `const copy = { ...map }`
        if let Expression::ObjectExpression(obj) = init_inner {
            if let Some(spread_arg) = single_spread_object(obj) {
                if self.is_state_expr(spread_arg) && !matches!(self.resolve_map_origin(spread_arg), Some(MapOrigin::StateField(_))) {
                    if self.state_type_info.is_some() {
                        self.fresh_state_copies.insert(var.clone());
                    }
                    self.fresh_map_copies.insert(var, MapOrigin::DirectParam);
                    return;
                }
                if let Some(origin) = self.resolve_map_origin(spread_arg) {
                    self.fresh_map_copies.insert(var, origin);
                    return;
                }
            }
            // `{ ...state, field: updated }`
            if self.inspect_state_spread_object(obj) {
                self.fresh_state_copies.insert(var);
                return;
            }
        }

        // `const map = state.enabled` or `const map = state[field]`
        if let Some(origin) = self.resolve_map_origin(init_inner) {
            self.map_aliases.insert(var, origin);
            return;
        }

        // `const entries = Object.entries(map)`
        if let Some(origin) = match_object_entries_call(init_inner, |e| self.resolve_map_origin(e)) {
            self.entries_aliases.insert(var, origin);
            return;
        }

        // `const kept = entries.filter(...)` or `Object.entries(map).filter(...)`
        if let Some((origin, matcher)) = self.match_entries_filter_call(init_inner) {
            self.record_origin(&origin, false, false, matcher);
            self.kept_aliases.insert(var, (origin, matcher));
            return;
        }

        // `const filtered = Object.fromEntries(kept)`
        if let Some((origin, matcher)) = self.match_from_entries_call(init_inner) {
            self.record_origin(&origin, false, false, matcher);
            self.kept_aliases.insert(var, (origin, matcher));
            return;
        }

        // `const enabled = omitKey(state.enabled, name)` (Pass-2 delegation to DirectRecord helper)
        if let Expression::CallExpression(c) = init_inner
            && let Some(callee) = ident_name(unwrap_ts_expr(&c.callee))
            && let Some(delegate) = self.prior_helpers.get(callee)
            && let HelperShape::DirectRecord { matcher } = delegate.shape
            && c.arguments.len() == 2
            && let (Some(a0), Some(a1)) = (c.arguments[0].as_expression(), c.arguments[1].as_expression())
            && ident_name(unwrap_ts_expr(a1)) == Some(self.key_param)
            && let Some(MapOrigin::StateField(field)) = self.resolve_map_origin(a0)
        {
            self.delegated_map_results.insert(var, (field.clone(), matcher));
            self.record_field(&field, false, false, matcher);
        }
    }

    fn visit_expr_stmt(&mut self, expr: &Expression<'_>) {
        let e = unwrap_ts_expr(expr);
        match e {
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::Delete => {
                self.handle_delete_expr(&u.argument);
            }
            Expression::AssignmentExpression(a) => {
                self.check_expr_safety(&a.right);
                self.handle_assignment(a);
            }
            _ => {
                self.check_expr_safety(e);
            }
        }
    }

    fn handle_delete_expr(&mut self, target: &Expression<'_>) {
        match unwrap_ts_expr(target) {
            // `delete copy[key]` where `copy` is a fresh copy of a map
            Expression::ComputedMemberExpression(m) => {
                if let Some(obj_name) = ident_name(unwrap_ts_expr(&m.object)) {
                    if let Some(origin) = self.fresh_map_copies.get(obj_name).cloned()
                        && ident_name(unwrap_ts_expr(&m.expression)) == Some(self.key_param)
                    {
                        self.record_origin(&origin, false, false, KeyMatcher::Exact);
                        return;
                    }
                    // `delete next[field]` where `next` is a fresh copy of state
                    if self.fresh_state_copies.contains(obj_name) {
                        if let Some(var) = ident_name(unwrap_ts_expr(&m.expression))
                            && let Some(fields) = self.local_field_vars.get(var).cloned()
                        {
                            for f in fields {
                                if let Some(spec) = self.field_specs.get_mut(&f) {
                                    spec.drop_when_empty = true;
                                    spec.optional = true;
                                }
                            }
                            return;
                        }
                        if let Expression::StringLiteral(s) = unwrap_ts_expr(&m.expression)
                            && let Some(val) = s.value.as_str()
                            && let Some(spec) = self.field_specs.get_mut(val)
                        {
                            spec.drop_when_empty = true;
                            spec.optional = true;
                            return;
                        }
                    }
                }
                // Deleting directly on parameter or unknown object is an unsafe in-place mutation!
                self.unsafe_reason = true;
            }
            // `delete next.schedules`
            Expression::StaticMemberExpression(m) => {
                if let Some(obj_name) = ident_name(unwrap_ts_expr(&m.object))
                    && self.fresh_state_copies.contains(obj_name)
                {
                    let field = m.property.name.as_str();
                    if let Some(spec) = self.field_specs.get_mut(field) {
                        spec.drop_when_empty = true;
                        spec.optional = true;
                        return;
                    }
                }
                self.unsafe_reason = true;
            }
            _ => {
                self.unsafe_reason = true;
            }
        }
    }

    fn handle_assignment(&mut self, a: &oxc_ast::ast::AssignmentExpression<'_>) {
        match &a.left {
            AssignmentTarget::AssignmentTargetIdentifier(id) => {
                let name = id.name.as_str();
                // Reject writes to outer/module variables (must be declared inside this function).
                if !self.is_local_symbol(id.reference_id.get()) {
                    self.unsafe_reason = true;
                    return;
                }
                if name == self.state_param {
                    self.unsafe_reason = true;
                    return;
                }
                let rhs = unwrap_ts_expr(&a.right);
                // `next ??= { ...state }` or `next = { ...(next ?? state), enabled: rest }`
                if let Expression::ObjectExpression(obj) = rhs {
                    if let Some(spread_arg) = single_spread_object(obj)
                        && self.is_state_expr(spread_arg)
                    {
                        self.fresh_state_copies.insert(name.to_string());
                        return;
                    }
                    if self.inspect_state_spread_object(obj) {
                        self.fresh_state_copies.insert(name.to_string());
                        return;
                    }
                }
                if !matches!(rhs, Expression::BooleanLiteral(_)) {
                    self.unsafe_reason = true;
                }
            }
            AssignmentTarget::StaticMemberExpression(m) => {
                if let Some(obj_name) = ident_name(unwrap_ts_expr(&m.object))
                    && self.fresh_state_copies.contains(obj_name)
                {
                    let field = m.property.name.as_str();
                    if self.handle_field_value_rhs(field, &a.right) {
                        return;
                    }
                }
                // Mutating `state.foo = ...` or non-map field is unsafe!
                self.unsafe_reason = true;
            }
            AssignmentTarget::ComputedMemberExpression(m) => {
                if let Some(obj_name) = ident_name(unwrap_ts_expr(&m.object))
                    && self.fresh_state_copies.contains(obj_name)
                    && let Some(var) = ident_name(unwrap_ts_expr(&m.expression))
                    && let Some(fields) = self.local_field_vars.get(var).cloned()
                {
                    if let Some((_, matcher)) = self.match_from_entries_call(&a.right) {
                        for f in fields {
                            self.record_field(&f, true, false, matcher);
                        }
                        return;
                    }
                    if let Some(rhs_id) = ident_name(unwrap_ts_expr(&a.right))
                        && (self.kept_aliases.contains_key(rhs_id) || self.fresh_map_copies.contains_key(rhs_id))
                    {
                        return;
                    }
                }
                self.unsafe_reason = true;
            }
            _ => {
                self.unsafe_reason = true;
            }
        }
    }

    fn handle_field_value_rhs(&mut self, field: &str, rhs: &Expression<'_>) -> bool {
        let e = unwrap_ts_expr(rhs);
        if let Some((_, matcher)) = self.match_from_entries_call(e) {
            self.record_field(field, false, false, matcher);
            return true;
        }
        if let Some(id) = ident_name(e) {
            if let Some((_, matcher)) = self.kept_aliases.get(id).cloned() {
                self.record_field(field, false, false, matcher);
                return true;
            }
            if let Some(MapOrigin::StateField(f)) = self.fresh_map_copies.get(id)
                && f == field
            {
                return true;
            }
            if let Some((f, matcher)) = self.delegated_map_results.get(id).cloned()
                && f == field
            {
                self.record_field(field, false, false, matcher);
                return true;
            }
        }
        false
    }

    /// Inspect `{ ...(next ?? state), field: updatedVal }` — returns true if it spreads state
    /// and ONLY updates recognized map fields.
    fn inspect_state_spread_object(&mut self, obj: &oxc_ast::ast::ObjectExpression<'_>) -> bool {
        let mut saw_state_spread = false;
        let mut updated_any = false;
        for prop in &obj.properties {
            match prop {
                ObjectPropertyKind::SpreadProperty(sp) => {
                    if self.is_state_expr(&sp.argument) {
                        saw_state_spread = true;
                    } else {
                        self.unsafe_reason = true;
                        return false;
                    }
                }
                ObjectPropertyKind::ObjectProperty(p) => {
                    if p.key.is_computed() {
                        self.unsafe_reason = true;
                        return false;
                    }
                    let Some(field) = property_key_name(&p.key) else {
                        self.unsafe_reason = true;
                        return false;
                    };
                    if !self.handle_field_value_rhs(&field, &p.value) {
                        // Writing a non-map field on state!
                        self.unsafe_reason = true;
                        return false;
                    }
                    updated_any = true;
                }
                ObjectPropertyKind::MethodProperty(_) => {
                    self.unsafe_reason = true;
                    return false;
                }
            }
        }
        saw_state_spread && updated_any
    }

    fn visit_return_expr(&mut self, expr: &Expression<'_>) {
        self.check_expr_safety(expr);
        let e = unwrap_ts_expr(expr);
        if ident_name(e) == Some(self.state_param) {
            self.returns_state_on_noop = true;
            return;
        }
        if let Some(id) = ident_name(e)
            && self.state_alias_vars.contains(id)
        {
            self.returns_state_on_noop = true;
            return;
        }
        match e {
            Expression::LogicalExpression(l) if matches!(l.operator, LogicalOperator::Coalesce | LogicalOperator::Or) => {
                if ident_name(unwrap_ts_expr(&l.right)) == Some(self.state_param) {
                    self.returns_state_on_noop = true;
                }
            }
            Expression::ConditionalExpression(c) => {
                if ident_name(unwrap_ts_expr(&c.consequent)) == Some(self.state_param)
                    || ident_name(unwrap_ts_expr(&c.alternate)) == Some(self.state_param)
                {
                    self.returns_state_on_noop = true;
                }
                if let Some((origin, matcher)) = self.match_from_entries_call(&c.consequent) {
                    self.record_origin(&origin, false, false, matcher);
                }
                if let Some((origin, matcher)) = self.match_from_entries_call(&c.alternate) {
                    self.record_origin(&origin, false, false, matcher);
                }
            }
            Expression::ObjectExpression(obj) => {
                if !self.inspect_state_spread_object(obj) {
                    self.unsafe_reason = true;
                }
            }
            _ => {
                if let Some((origin, matcher)) = self.match_from_entries_call(e) {
                    self.record_origin(&origin, false, false, matcher);
                }
            }
        }
    }

    fn note_optional_guard(&mut self, test: &Expression<'_>) {
        match unwrap_ts_expr(test) {
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
                if let Some(MapOrigin::StateField(f)) = self.resolve_map_origin(&u.argument)
                    && let Some(spec) = self.field_specs.get_mut(&f)
                {
                    spec.optional = true;
                }
            }
            Expression::LogicalExpression(l) => {
                self.note_optional_guard(&l.left);
                self.note_optional_guard(&l.right);
            }
            Expression::StaticMemberExpression(_) => {
                if let Some(MapOrigin::StateField(f)) = self.resolve_map_origin(test)
                    && let Some(spec) = self.field_specs.get_mut(&f)
                {
                    spec.optional = true;
                }
            }
            _ => {}
        }
    }

    fn match_entries_filter_call(&self, expr: &Expression<'_>) -> Option<(MapOrigin, KeyMatcher)> {
        let Expression::CallExpression(c) = unwrap_ts_expr(expr) else { return None };
        let Expression::StaticMemberExpression(m) = unwrap_ts_expr(&c.callee) else { return None };
        if m.property.name != "filter" || c.arguments.len() != 1 {
            return None;
        }
        let origin = if let Some(id) = ident_name(unwrap_ts_expr(&m.object)) {
            self.entries_aliases.get(id).cloned()?
        } else {
            match_object_entries_call(&m.object, |e| self.resolve_map_origin(e))?
        };
        let cb = c.arguments[0].as_expression()?;
        let Expression::ArrowFunctionExpression(arr) = unwrap_ts_expr(cb) else { return None };
        let matcher = extract_filter_keep_matcher(arr, self.key_param, &self.local_predicates)?;
        Some((origin, matcher))
    }

    fn match_from_entries_call(&self, expr: &Expression<'_>) -> Option<(MapOrigin, KeyMatcher)> {
        let Expression::CallExpression(c) = unwrap_ts_expr(expr) else { return None };
        if !is_object_static_method(&c.callee, "fromEntries") || c.arguments.len() != 1 {
            return None;
        }
        let arg = c.arguments[0].as_expression()?;
        if let Some(id) = ident_name(unwrap_ts_expr(arg))
            && let Some(pair) = self.kept_aliases.get(id)
        {
            return Some(pair.clone());
        }
        self.match_entries_filter_call(arg)
    }

    fn is_local_symbol(&self, ref_id: Option<oxc_semantic::ReferenceId>) -> bool {
        let Some(rid) = ref_id else { return false };
        let Some(sym) = self.sem.scoping().get_reference(rid).symbol_id() else { return false };
        let decl_span = self.sem.nodes().kind(self.sem.scoping().symbol_declaration(sym)).span();
        decl_span.start >= self.fn_span.start && decl_span.end <= self.fn_span.end
    }

    /// Strict purity & safety verification over every expression inside the helper body.
    fn check_expr_safety(&mut self, expr: &Expression<'_>) {
        if self.unsafe_reason {
            return;
        }
        match expr.get_inner_expression() {
            Expression::AwaitExpression(_)
            | Expression::YieldExpression(_)
            | Expression::ThisExpression(_)
            | Expression::Super(_)
            | Expression::ImportExpression(_) => {
                self.unsafe_reason = true;
            }
            Expression::NewExpression(n) => {
                let Some(name) = ident_name(unwrap_ts_expr(&n.callee)) else {
                    self.unsafe_reason = true;
                    return;
                };
                if name != "Set" {
                    // Reject `new Proxy(...)`, `new Date()`, etc.
                    self.unsafe_reason = true;
                    return;
                }
                for a in &n.arguments {
                    if let Some(ae) = a.as_expression() {
                        self.check_expr_safety(ae);
                    }
                }
            }
            Expression::CallExpression(c) => {
                if !self.is_allowed_pure_call(c) {
                    self.unsafe_reason = true;
                    return;
                }
                for a in &c.arguments {
                    if let Some(ae) = a.as_expression() {
                        self.check_expr_safety(ae);
                    }
                }
            }
            Expression::ObjectExpression(o) => {
                for p in &o.properties {
                    match p {
                        ObjectPropertyKind::ObjectProperty(op) => self.check_expr_safety(&op.value),
                        ObjectPropertyKind::MethodProperty(_) => {
                            // Reject getters/setters/methods in object literals.
                            self.unsafe_reason = true;
                            return;
                        }
                        ObjectPropertyKind::SpreadProperty(sp) => self.check_expr_safety(&sp.argument),
                    }
                }
            }
            Expression::BinaryExpression(b) => {
                self.check_expr_safety(&b.left);
                self.check_expr_safety(&b.right);
            }
            Expression::LogicalExpression(l) => {
                self.check_expr_safety(&l.left);
                self.check_expr_safety(&l.right);
            }
            Expression::UnaryExpression(u) => {
                if u.operator == UnaryOperator::Delete {
                    self.unsafe_reason = true;
                } else {
                    self.check_expr_safety(&u.argument);
                }
            }
            Expression::ConditionalExpression(c) => {
                self.check_expr_safety(&c.test);
                self.check_expr_safety(&c.consequent);
                self.check_expr_safety(&c.alternate);
            }
            Expression::StaticMemberExpression(m) => {
                if ident_name(unwrap_ts_expr(&m.object)) == Some("Reflect") {
                    self.unsafe_reason = true;
                    return;
                }
                self.check_expr_safety(&m.object);
            }
            Expression::ComputedMemberExpression(m) => {
                self.check_expr_safety(&m.object);
                self.check_expr_safety(&m.expression);
            }
            Expression::ChainExpression(c) => match &c.expression {
                oxc_ast::ast::ChainElement::StaticMemberExpression(m) => self.check_expr_safety(&m.object),
                oxc_ast::ast::ChainElement::ComputedMemberExpression(m) => {
                    self.check_expr_safety(&m.object);
                    self.check_expr_safety(&m.expression);
                }
                oxc_ast::ast::ChainElement::CallExpression(call) => {
                    if !self.is_allowed_pure_call(call) {
                        self.unsafe_reason = true;
                    }
                }
                _ => self.unsafe_reason = true,
            },
            Expression::ArrayExpression(a) => {
                for el in &a.elements {
                    if let Some(ae) = el.as_expression() {
                        self.check_expr_safety(ae);
                    }
                }
            }
            Expression::TemplateLiteral(t) => {
                for ex in &t.expressions {
                    self.check_expr_safety(ex);
                }
            }
            Expression::ArrowFunctionExpression(a) => {
                if a.r#async {
                    self.unsafe_reason = true;
                    return;
                }
                match &a.body {
                    ArrowFunctionBody::FunctionBody(b) => {
                        for st in &b.statements {
                            match st {
                                Statement::ExpressionStatement(e) => self.check_expr_safety(&e.expression),
                                Statement::ReturnStatement(r) => {
                                    if let Some(arg) = &r.argument {
                                        self.check_expr_safety(arg);
                                    }
                                }
                                _ => self.unsafe_reason = true,
                            }
                        }
                    }
                    other => {
                        if let Some(e) = other.as_expression() {
                            self.check_expr_safety(e);
                        }
                    }
                }
            }
            Expression::Identifier(_)
            | Expression::StringLiteral(_)
            | Expression::NumericLiteral(_)
            | Expression::BooleanLiteral(_)
            | Expression::NullLiteral(_)
            | Expression::BigIntLiteral(_) => {}
            Expression::UpdateExpression(_) | Expression::AssignmentExpression(_) | Expression::SequenceExpression(_) => {
                self.unsafe_reason = true;
            }
            _ => {}
        }
    }

    fn is_allowed_pure_call(&self, c: &CallExpression<'_>) -> bool {
        match unwrap_ts_expr(&c.callee) {
            Expression::Identifier(id) => {
                let name = id.name.as_str();
                self.local_predicates.contains_key(name) || self.prior_helpers.contains_key(name)
            }
            Expression::StaticMemberExpression(m) => {
                let prop = m.property.name.as_str();
                if let Some(obj) = ident_name(unwrap_ts_expr(&m.object)) {
                    if obj == "Object" {
                        return matches!(prop, "entries" | "keys" | "values" | "fromEntries" | "hasOwn");
                    }
                    if self.local_sets.contains(obj) {
                        return matches!(prop, "add" | "has" | "delete");
                    }
                }
                matches!(
                    prop,
                    "filter"
                        | "map"
                        | "some"
                        | "every"
                        | "includes"
                        | "find"
                        | "slice"
                        | "concat"
                        | "flat"
                        | "flatMap"
                        | "split"
                        | "startsWith"
                        | "endsWith"
                        | "trim"
                        | "toLowerCase"
                        | "toUpperCase"
                        | "indexOf"
                        | "has"
                )
            }
            _ => false,
        }
    }
}

fn match_object_entries_call<F>(expr: &Expression<'_>, resolve: F) -> Option<MapOrigin>
where
    F: Fn(&Expression<'_>) -> Option<MapOrigin>,
{
    let Expression::CallExpression(c) = unwrap_ts_expr(expr) else { return None };
    if !is_object_static_method(&c.callee, "entries") || c.arguments.len() != 1 {
        return None;
    }
    resolve(c.arguments[0].as_expression()?)
}

fn match_object_keys_call<F>(expr: &Expression<'_>, resolve: F) -> Option<MapOrigin>
where
    F: Fn(&Expression<'_>) -> Option<MapOrigin>,
{
    let Expression::CallExpression(c) = unwrap_ts_expr(expr) else { return None };
    if !is_object_static_method(&c.callee, "keys") || c.arguments.len() != 1 {
        return None;
    }
    resolve(c.arguments[0].as_expression()?)
}

fn is_object_static_method(callee: &Expression<'_>, method: &str) -> bool {
    matches!(
        unwrap_ts_expr(callee),
        Expression::StaticMemberExpression(m)
            if ident_name(unwrap_ts_expr(&m.object)) == Some("Object") && m.property.name == method
    )
}

fn single_spread_object<'a>(obj: &'a oxc_ast::ast::ObjectExpression<'a>) -> Option<&'a Expression<'a>> {
    if obj.properties.len() == 1
        && let ObjectPropertyKind::SpreadProperty(sp) = &obj.properties[0]
    {
        return Some(&sp.argument);
    }
    None
}

/// Extract `KeyMatcher` from a `.filter(([k]) => keepPred)` or `.filter((e) => keepPred)` callback.
fn extract_filter_keep_matcher(
    arr: &ArrowFunctionExpression<'_>,
    key_param: &str,
    local_predicates: &BTreeMap<String, KeyMatcher>,
) -> Option<KeyMatcher> {
    if arr.params.items.len() != 1 {
        return None;
    }
    let key_expr_kind = match &arr.params.items[0].pattern {
        BindingPattern::ArrayPattern(ap) => {
            let id = ap.elements.first()?.as_binding_pattern()?.get_binding_identifier()?;
            KeyExprKind::Ident(id.name.as_str())
        }
        BindingPattern::BindingIdentifier(id) => KeyExprKind::TupleIndex0(id.name.as_str()),
        _ => return None,
    };
    let ret = arrow_single_return_expr(arr)?;
    match_keep_predicate(ret, key_expr_kind, key_param, local_predicates)
}

fn extract_predicate_arrow(arr: &ArrowFunctionExpression<'_>, key_param: &str, negated: bool) -> Option<KeyMatcher> {
    if arr.params.items.len() != 1 {
        return None;
    }
    let BindingPattern::BindingIdentifier(id) = &arr.params.items[0].pattern else { return None };
    let ret = arrow_single_return_expr(arr)?;
    if negated {
        match_keep_predicate(ret, KeyExprKind::Ident(id.name.as_str()), key_param, &BTreeMap::new())
    } else {
        match_drop_predicate(ret, KeyExprKind::Ident(id.name.as_str()), key_param, &BTreeMap::new())
    }
}

#[derive(Clone, Copy)]
enum KeyExprKind<'a> {
    Ident(&'a str),
    TupleIndex0(&'a str),
}

fn is_key_ref(expr: &Expression<'_>, kind: KeyExprKind<'_>) -> bool {
    let e = unwrap_ts_expr(expr);
    match kind {
        KeyExprKind::Ident(name) => ident_name(e) == Some(name),
        KeyExprKind::TupleIndex0(name) => matches!(
            e,
            Expression::ComputedMemberExpression(m)
                if ident_name(unwrap_ts_expr(&m.object)) == Some(name)
                    && matches!(unwrap_ts_expr(&m.expression), Expression::NumericLiteral(n) if n.value == 0.0)
        ),
    }
}

fn is_first_word_expr(expr: &Expression<'_>, kind: KeyExprKind<'_>) -> bool {
    let Expression::ComputedMemberExpression(m) = unwrap_ts_expr(expr) else { return false };
    if !matches!(unwrap_ts_expr(&m.expression), Expression::NumericLiteral(n) if n.value == 0.0) {
        return false;
    }
    let Expression::CallExpression(c) = unwrap_ts_expr(&m.object) else { return false };
    let Expression::StaticMemberExpression(sm) = unwrap_ts_expr(&c.callee) else { return false };
    sm.property.name == "split"
        && is_key_ref(&sm.object, kind)
        && c.arguments.len() == 1
        && matches!(c.arguments[0].as_expression().map(unwrap_ts_expr), Some(Expression::StringLiteral(s)) if s.value == " ")
}

fn is_starts_with_space_expr(expr: &Expression<'_>, kind: KeyExprKind<'_>, key_param: &str) -> bool {
    let Expression::CallExpression(c) = unwrap_ts_expr(expr) else { return false };
    let Expression::StaticMemberExpression(sm) = unwrap_ts_expr(&c.callee) else { return false };
    if sm.property.name != "startsWith" || !is_key_ref(&sm.object, kind) || c.arguments.len() != 1 {
        return false;
    }
    let Some(arg) = c.arguments[0].as_expression().map(unwrap_ts_expr) else { return false };
    match arg {
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            ident_name(unwrap_ts_expr(&b.left)) == Some(key_param)
                && matches!(unwrap_ts_expr(&b.right), Expression::StringLiteral(s) if s.value == " ")
        }
        Expression::TemplateLiteral(t) => {
            t.expressions.len() == 1
                && ident_name(unwrap_ts_expr(&t.expressions[0])) == Some(key_param)
                && t.quasis.len() == 2
                && t.quasis[0].value.raw.is_empty()
                && t.quasis[1].value.raw == " "
        }
        _ => false,
    }
}

/// Match a predicate that returns `true` when key should be KEPT (used in `.filter(...)`).
fn match_keep_predicate(
    expr: &Expression<'_>,
    kind: KeyExprKind<'_>,
    key_param: &str,
    local_predicates: &BTreeMap<String, KeyMatcher>,
) -> Option<KeyMatcher> {
    let e = unwrap_ts_expr(expr);
    if let Expression::UnaryExpression(u) = e
        && u.operator == UnaryOperator::LogicalNot
    {
        return match_drop_predicate(&u.argument, kind, key_param, local_predicates);
    }
    if let Expression::BinaryExpression(b) = e
        && matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality)
    {
        if (is_key_ref(&b.left, kind) && ident_name(unwrap_ts_expr(&b.right)) == Some(key_param))
            || (is_key_ref(&b.right, kind) && ident_name(unwrap_ts_expr(&b.left)) == Some(key_param))
        {
            return Some(KeyMatcher::Exact);
        }
        if (is_first_word_expr(&b.left, kind) && ident_name(unwrap_ts_expr(&b.right)) == Some(key_param))
            || (is_first_word_expr(&b.right, kind) && ident_name(unwrap_ts_expr(&b.left)) == Some(key_param))
        {
            return Some(KeyMatcher::FirstWord);
        }
    }
    if let Expression::LogicalExpression(l) = e
        && l.operator == LogicalOperator::And
    {
        let left_exact = match_keep_predicate(&l.left, kind, key_param, local_predicates) == Some(KeyMatcher::Exact);
        let right_not_starts = matches!(
            unwrap_ts_expr(&l.right),
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot && is_starts_with_space_expr(&u.argument, kind, key_param)
        );
        if left_exact && right_not_starts {
            return Some(KeyMatcher::FirstWord);
        }
    }
    None
}

/// Match a predicate that returns `true` when key should be DROPPED.
fn match_drop_predicate(
    expr: &Expression<'_>,
    kind: KeyExprKind<'_>,
    key_param: &str,
    local_predicates: &BTreeMap<String, KeyMatcher>,
) -> Option<KeyMatcher> {
    let e = unwrap_ts_expr(expr);
    if let Expression::CallExpression(c) = e
        && let Some(callee) = ident_name(unwrap_ts_expr(&c.callee))
        && let Some(&matcher) = local_predicates.get(callee)
        && c.arguments.len() == 1
        && c.arguments[0].as_expression().is_some_and(|a| is_key_ref(a, kind))
    {
        return Some(matcher);
    }
    if let Expression::BinaryExpression(b) = e
        && matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality)
    {
        if (is_key_ref(&b.left, kind) && ident_name(unwrap_ts_expr(&b.right)) == Some(key_param))
            || (is_key_ref(&b.right, kind) && ident_name(unwrap_ts_expr(&b.left)) == Some(key_param))
        {
            return Some(KeyMatcher::Exact);
        }
        if (is_first_word_expr(&b.left, kind) && ident_name(unwrap_ts_expr(&b.right)) == Some(key_param))
            || (is_first_word_expr(&b.right, kind) && ident_name(unwrap_ts_expr(&b.left)) == Some(key_param))
        {
            return Some(KeyMatcher::FirstWord);
        }
    }
    if let Expression::LogicalExpression(l) = e
        && l.operator == LogicalOperator::Or
    {
        let left_exact = match_drop_predicate(&l.left, kind, key_param, local_predicates) == Some(KeyMatcher::Exact);
        let right_starts = is_starts_with_space_expr(&l.right, kind, key_param);
        if left_exact && right_starts {
            return Some(KeyMatcher::FirstWord);
        }
    }
    None
}

fn extract_key_collection_body(body: &Statement<'_>, key_var: &str, key_param: &str, local_sets: &BTreeSet<String>) -> Option<KeyMatcher> {
    let inner = single_stmt_in(body)?;
    let Statement::IfStatement(i) = inner else { return None };
    if i.alternate.is_some() {
        return None;
    }
    let matcher = match_drop_predicate(&i.test, KeyExprKind::Ident(key_var), key_param, &BTreeMap::new())?;
    let add_stmt = single_stmt_in(&i.consequent)?;
    let Statement::ExpressionStatement(e) = add_stmt else { return None };
    let Expression::CallExpression(c) = unwrap_ts_expr(&e.expression) else { return None };
    let Expression::StaticMemberExpression(m) = unwrap_ts_expr(&c.callee) else { return None };
    if m.property.name == "add"
        && ident_name(unwrap_ts_expr(&m.object)).is_some_and(|s| local_sets.contains(s))
        && c.arguments.len() == 1
        && c.arguments[0].as_expression().is_some_and(|a| ident_name(unwrap_ts_expr(a)) == Some(key_var))
    {
        Some(matcher)
    } else {
        None
    }
}

fn match_delegated_loop_body(body: &Statement<'_>, key_var: &str) -> Option<(String, String)> {
    let inner = single_stmt_in(body)?;
    let Statement::ExpressionStatement(e) = inner else { return None };
    let Expression::AssignmentExpression(a) = unwrap_ts_expr(&e.expression) else { return None };
    if a.operator != AssignmentOperator::Assign {
        return None;
    }
    let AssignmentTarget::AssignmentTargetIdentifier(target) = &a.left else { return None };
    let Expression::CallExpression(c) = unwrap_ts_expr(&a.right) else { return None };
    let callee = ident_name(unwrap_ts_expr(&c.callee))?;
    if c.arguments.len() != 2 {
        return None;
    }
    let a0 = c.arguments[0].as_expression()?;
    let a1 = c.arguments[1].as_expression()?;
    if ident_name(unwrap_ts_expr(a0)) == Some(target.name.as_str()) && ident_name(unwrap_ts_expr(a1)) == Some(key_var) {
        Some((target.name.to_string(), callee.to_string()))
    } else {
        None
    }
}

// ============================================================================
// 2. Call-Site Detection Across Files
// ============================================================================

#[derive(Clone, Debug)]
enum BoundHelper {
    /// Direct binding (same-file decl or named import).
    Direct { helper_idx: usize, import_spec_span: Option<OxcSpan> },
    /// Namespace import (`import * as ns from './state'`).
    Namespace { target_file: FileId },
}

struct ResolvedCallee {
    helper_idx: usize,
    callee_name: String,
    callee_symbol: Option<SymbolId>,
    namespace_prefix: Option<String>,
}

struct ResolvedCall {
    callee: ResolvedCallee,
    key_expr: String,
}

#[derive(Clone, Debug)]
enum SiteRewrite {
    /// `collection.reduce(fn, init)` -> `{batch}(init, collection)`
    DirectReduce { init: String, collection: String },
    /// `collection.reduce((a, x) => fn(a, keyExpr), init)`
    CallbackReduce { init: String, collection: String, item: String, cond: Option<(String, bool)>, key_expr: String },
    /// `for (const x of collection) { state = fn(state, keyExpr); }`
    ForOfLoop { state_var: String, collection: String, item: String, cond: Option<String>, key_expr: String, semi: &'static str },
    /// `for (let i = 0; i < arr.length; i++) { state = fn(state, arr[i]); }`
    IndexedForLoop { state_var: String, arr: String, prop_suffix: Option<String>, semi: &'static str },
}

struct MatchedSite {
    helper_idx: usize,
    span: OxcSpan,
    loop_kind: &'static str,
    callee_name: String,
    callee_symbol: Option<SymbolId>,
    namespace_prefix: Option<String>,
    rewrite: SiteRewrite,
}

fn extract_call_sites_in_file(program: &Program, file: FileId, text: &str, helpers: &[RemovalHelper]) -> Vec<(usize, BatchRemoveCallSite)> {
    let facts = &program.files[file];
    let lines = LineIndex::new(text);
    with_semantic(&facts.path, text, |prog, sem| {
        let bindings = resolve_helper_bindings(program, file, prog, sem, helpers);
        if bindings.is_empty() {
            return Vec::new();
        }
        let local_helper_ranges: Vec<(u32, u32)> = helpers.iter().filter(|h| h.file == file).map(|h| (h.span.start, h.fn_end)).collect();
        let matched = scan_matched_sites(prog, sem, text, helpers, &bindings, &local_helper_ranges);
        matched
            .into_iter()
            .map(|m| {
                let span = lines.span(m.span.start, m.span.end);
                let anchor = enclosing_anchor(&facts.functions, span);
                (m.helper_idx, BatchRemoveCallSite { file, span, anchor, loop_kind: m.loop_kind, callee_name: m.callee_name })
            })
            .collect()
    })
    .unwrap_or_default()
}

fn enclosing_anchor(functions: &[crate::model::Function], span: Span) -> String {
    functions
        .iter()
        .filter(|f| f.span.contains(span))
        .min_by_key(|f| f.span.end - f.span.start)
        .map_or_else(|| MODULE_ANCHOR.to_string(), |f| f.anchor.clone())
}

fn resolve_helper_bindings(
    program: &Program,
    file: FileId,
    prog: &oxc_ast::ast::Program<'_>,
    _sem: &Semantic<'_>,
    helpers: &[RemovalHelper],
) -> BTreeMap<SymbolId, BoundHelper> {
    let mut map = BTreeMap::new();

    // 1. Same-file helpers
    for stmt in &prog.body {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && let Some(sym) = id.symbol_id.get()
                    && let Some(idx) = helpers.iter().position(|h| h.file == file && h.name.as_str() == id.name.as_str())
                {
                    map.insert(sym, BoundHelper::Direct { helper_idx: idx, import_spec_span: None });
                }
            }
            Statement::VariableDeclaration(v) => {
                bind_local_var_helpers(file, v, helpers, &mut map);
            }
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id
                        && let Some(sym) = id.symbol_id.get()
                        && let Some(idx) = helpers.iter().position(|h| h.file == file && h.name.as_str() == id.name.as_str())
                    {
                        map.insert(sym, BoundHelper::Direct { helper_idx: idx, import_spec_span: None });
                    }
                }
                Declaration::VariableDeclaration(v) => {
                    bind_local_var_helpers(file, v, helpers, &mut map);
                }
                _ => {}
            },
            _ => {}
        }
    }

    // 2. Imported helpers
    let file_imports = &program.files[file].imports;
    for stmt in &prog.body {
        let Statement::ImportDeclaration(decl) = stmt else { continue };
        if decl.import_kind == ImportOrExportKind::Type {
            continue;
        }
        let Some(imp_idx) = file_imports.iter().position(|imp| imp.span.start == decl.source.span.start) else {
            continue;
        };
        let Some(target_file) = program.imports.target(file, imp_idx) else { continue };
        let Some(specs) = &decl.specifiers else { continue };
        for spec in specs {
            match spec {
                ImportDeclarationSpecifier::ImportSpecifier(s) => {
                    if s.import_kind == ImportOrExportKind::Type {
                        continue;
                    }
                    let imported_name = s.imported.name().as_str();
                    let Some(sym) = s.local.symbol_id.get() else { continue };
                    if let Some(idx) = resolve_exported_helper(program, target_file, imported_name, helpers) {
                        map.insert(sym, BoundHelper::Direct { helper_idx: idx, import_spec_span: Some(s.span) });
                    }
                }
                ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) => {
                    if let Some(sym) = ns.local.symbol_id.get() {
                        map.insert(sym, BoundHelper::Namespace { target_file });
                    }
                }
                _ => {}
            }
        }
    }
    map
}

fn bind_local_var_helpers(file: FileId, v: &VariableDeclaration<'_>, helpers: &[RemovalHelper], map: &mut BTreeMap<SymbolId, BoundHelper>) {
    for d in &v.declarations {
        if let BindingPattern::BindingIdentifier(id) = &d.id
            && let Some(sym) = id.symbol_id.get()
            && let Some(idx) = helpers.iter().position(|h| h.file == file && h.name.as_str() == id.name.as_str())
        {
            map.insert(sym, BoundHelper::Direct { helper_idx: idx, import_spec_span: None });
        }
    }
}

fn resolve_exported_helper(program: &Program, target_file: FileId, imported_name: &str, helpers: &[RemovalHelper]) -> Option<usize> {
    if let Some(idx) = helpers.iter().position(|h| h.file == target_file && h.exported && h.name == imported_name) {
        return Some(idx);
    }
    // Follow 1-hop re-export (barrel file).
    for exp in &program.files[target_file].exports {
        if exp.name != imported_name {
            continue;
        }
        if let ExportSource::Reexport { import, name } = &exp.source
            && let Some(real_file) = program.imports.target(target_file, *import)
            && let Some(idx) = helpers.iter().position(|h| h.file == real_file && h.exported && h.name == *name)
        {
            return Some(idx);
        }
    }
    None
}

fn scan_matched_sites(
    _prog: &oxc_ast::ast::Program<'_>,
    sem: &Semantic<'_>,
    text: &str,
    helpers: &[RemovalHelper],
    bindings: &BTreeMap<SymbolId, BoundHelper>,
    skip_ranges: &[(u32, u32)],
) -> Vec<MatchedSite> {
    let mut out = Vec::new();
    let in_skip = |sp: OxcSpan| skip_ranges.iter().any(|&(s, e)| sp.start >= s && sp.end <= e);

    for node in sem.nodes().iter() {
        match node.kind() {
            AstKind::CallExpression(call) => {
                if in_skip(call.span) || subtree_has_await(sem, node.id()) {
                    continue;
                }
                if let Some(m) = match_reduce_call(call, sem, text, helpers, bindings) {
                    out.push(m);
                }
            }
            AstKind::ForOfStatement(for_of) => {
                if for_of.r#await || in_skip(for_of.span) || subtree_has_await(sem, node.id()) {
                    continue;
                }
                if let Some(m) = match_for_of_loop(for_of, sem, text, helpers, bindings) {
                    out.push(m);
                }
            }
            AstKind::ForStatement(for_stmt) => {
                if in_skip(for_stmt.span) || subtree_has_await(sem, node.id()) {
                    continue;
                }
                if let Some(m) = match_indexed_for_loop(for_stmt, sem, text, helpers, bindings) {
                    out.push(m);
                }
            }
            _ => {}
        }
    }

    // Drop any site nested inside another matched site (keep outer).
    out.sort_by_key(|m| (m.span.start, std::cmp::Reverse(m.span.end)));
    let mut deduped: Vec<MatchedSite> = Vec::new();
    let mut last_end = 0u32;
    for m in out {
        if m.span.start < last_end {
            continue;
        }
        last_end = m.span.end;
        deduped.push(m);
    }
    deduped
}

fn subtree_has_await(sem: &Semantic<'_>, root: oxc_semantic::NodeId) -> bool {
    let root_span = sem.nodes().kind(root).span();
    sem.nodes().iter().any(|n| {
        let sp = n.kind().span();
        sp.start >= root_span.start
            && sp.end <= root_span.end
            && matches!(n.kind(), AstKind::AwaitExpression(_) | AstKind::ForOfStatement(oxc_ast::ast::ForOfStatement { r#await: true, .. }))
    })
}

fn resolve_callee_expr(
    expr: &Expression<'_>,
    sem: &Semantic<'_>,
    helpers: &[RemovalHelper],
    bindings: &BTreeMap<SymbolId, BoundHelper>,
) -> Option<ResolvedCallee> {
    match unwrap_ts_expr(expr) {
        Expression::Identifier(id) => {
            let sym = id.reference_id.get().and_then(|r| sem.scoping().get_reference(r).symbol_id())?;
            if let Some(BoundHelper::Direct { helper_idx, .. }) = bindings.get(&sym) {
                return Some(ResolvedCallee {
                    helper_idx: *helper_idx,
                    callee_name: id.name.to_string(),
                    callee_symbol: Some(sym),
                    namespace_prefix: None,
                });
            }
            None
        }
        Expression::StaticMemberExpression(m) => {
            let Expression::Identifier(obj) = unwrap_ts_expr(&m.object) else { return None };
            let sym = obj.reference_id.get().and_then(|r| sem.scoping().get_reference(r).symbol_id())?;
            let Some(BoundHelper::Namespace { target_file }) = bindings.get(&sym) else { return None };
            let idx = helpers.iter().position(|h| h.file == *target_file && h.exported && h.name.as_str() == m.property.name.as_str())?;
            Some(ResolvedCallee {
                helper_idx: idx,
                callee_name: format!("{}.{}", obj.name, m.property.name),
                callee_symbol: None,
                namespace_prefix: Some(obj.name.to_string()),
            })
        }
        _ => None,
    }
}

fn match_reduce_call(
    call: &CallExpression<'_>,
    sem: &Semantic<'_>,
    text: &str,
    helpers: &[RemovalHelper],
    bindings: &BTreeMap<SymbolId, BoundHelper>,
) -> Option<MatchedSite> {
    let Expression::StaticMemberExpression(member) = unwrap_ts_expr(&call.callee) else { return None };
    if member.property.name != "reduce" || call.arguments.len() != 2 {
        return None;
    }
    let cb_arg = call.arguments[0].as_expression()?;
    let init_arg = call.arguments[1].as_expression()?;
    let collection_src = member.object.span().source_text(text).to_string();
    let init_src = init_arg.span().source_text(text).to_string();

    // R1: `items.reduce(withoutName, state)`
    if let Some(callee) = resolve_callee_expr(cb_arg, sem, helpers, bindings) {
        return Some(MatchedSite {
            helper_idx: callee.helper_idx,
            span: call.span,
            loop_kind: ".reduce()",
            callee_name: callee.callee_name,
            callee_symbol: callee.callee_symbol,
            namespace_prefix: callee.namespace_prefix,
            rewrite: SiteRewrite::DirectReduce { init: init_src, collection: collection_src },
        });
    }

    // R2: `items.reduce((acc, item) => ..., state)`
    let (params, ret_expr) = match unwrap_ts_expr(cb_arg) {
        Expression::ArrowFunctionExpression(arr) if !arr.r#async => (&arr.params, arrow_single_return_expr(arr)?),
        Expression::FunctionExpression(f) if !f.r#async && !f.generator => {
            let body = f.body.as_deref()?;
            let ret = block_single_return_expr(&body.statements)?;
            (&f.params, ret)
        }
        _ => return None,
    };
    if params.rest.is_some() || params.items.len() != 2 {
        return None;
    }
    let BindingPattern::BindingIdentifier(acc_id) = &params.items[0].pattern else { return None };
    let BindingPattern::BindingIdentifier(item_id) = &params.items[1].pattern else { return None };
    let acc_name = acc_id.name.as_str();
    let item_name = item_id.name.as_str();

    // R2a: `(acc, item) => removeFn(acc, keyExpr)`
    if let Some(found) = match_helper_call_with_acc(ret_expr, acc_name, sem, text, helpers, bindings) {
        return Some(MatchedSite {
            helper_idx: found.callee.helper_idx,
            span: call.span,
            loop_kind: ".reduce()",
            callee_name: found.callee.callee_name,
            callee_symbol: found.callee.callee_symbol,
            namespace_prefix: found.callee.namespace_prefix,
            rewrite: SiteRewrite::CallbackReduce {
                init: init_src,
                collection: collection_src,
                item: item_name.to_string(),
                cond: None,
                key_expr: found.key_expr,
            },
        });
    }

    // R2b: `(acc, item) => cond ? removeFn(acc, keyExpr) : acc` (or inverted)
    if let Expression::ConditionalExpression(cond) = unwrap_ts_expr(ret_expr)
        && is_pure_side_effect_free_expr(&cond.test)
        && !expr_mentions_ident(&cond.test, acc_name)
    {
        if ident_name(unwrap_ts_expr(&cond.alternate)) == Some(acc_name)
            && let Some(found) = match_helper_call_with_acc(&cond.consequent, acc_name, sem, text, helpers, bindings)
        {
            return Some(MatchedSite {
                helper_idx: found.callee.helper_idx,
                span: call.span,
                loop_kind: ".reduce()",
                callee_name: found.callee.callee_name,
                callee_symbol: found.callee.callee_symbol,
                namespace_prefix: found.callee.namespace_prefix,
                rewrite: SiteRewrite::CallbackReduce {
                    init: init_src,
                    collection: collection_src,
                    item: item_name.to_string(),
                    cond: Some((cond.test.span().source_text(text).to_string(), true)),
                    key_expr: found.key_expr,
                },
            });
        }
        if ident_name(unwrap_ts_expr(&cond.consequent)) == Some(acc_name)
            && let Some(found) = match_helper_call_with_acc(&cond.alternate, acc_name, sem, text, helpers, bindings)
        {
            return Some(MatchedSite {
                helper_idx: found.callee.helper_idx,
                span: call.span,
                loop_kind: ".reduce()",
                callee_name: found.callee.callee_name,
                callee_symbol: found.callee.callee_symbol,
                namespace_prefix: found.callee.namespace_prefix,
                rewrite: SiteRewrite::CallbackReduce {
                    init: init_src,
                    collection: collection_src,
                    item: item_name.to_string(),
                    cond: Some((cond.test.span().source_text(text).to_string(), false)),
                    key_expr: found.key_expr,
                },
            });
        }
    }

    None
}

fn match_for_of_loop(
    for_of: &oxc_ast::ast::ForOfStatement<'_>,
    sem: &Semantic<'_>,
    text: &str,
    helpers: &[RemovalHelper],
    bindings: &BTreeMap<SymbolId, BoundHelper>,
) -> Option<MatchedSite> {
    let item_name = match &for_of.left {
        ForStatementLeft::VariableDeclaration(v) if v.declarations.len() == 1 => {
            let BindingPattern::BindingIdentifier(id) = &v.declarations[0].id else { return None };
            id.name.as_str()
        }
        _ => return None,
    };
    let collection = for_of.right.span().source_text(text).to_string();
    let stmt = single_stmt_in(&for_of.body)?;

    let (cond_src, assign_stmt) = match stmt {
        Statement::IfStatement(i) if i.alternate.is_none() && is_pure_side_effect_free_expr(&i.test) => {
            (Some(i.test.span().source_text(text).to_string()), single_stmt_in(&i.consequent)?)
        }
        other => (None, other),
    };

    let Statement::ExpressionStatement(expr_stmt) = assign_stmt else { return None };
    let Expression::AssignmentExpression(assign) = unwrap_ts_expr(&expr_stmt.expression) else { return None };
    if assign.operator != AssignmentOperator::Assign {
        return None;
    }
    let AssignmentTarget::AssignmentTargetIdentifier(state_id) = &assign.left else { return None };
    let state_var = state_id.name.as_str();
    if let Some(c) = &cond_src
        && contains_ident(c, state_var)
    {
        return None;
    }

    let found = match_helper_call_with_acc(&assign.right, state_var, sem, text, helpers, bindings)?;
    let semi = if expr_stmt.span.source_text(text).trim_end().ends_with(';') { ";" } else { "" };

    Some(MatchedSite {
        helper_idx: found.callee.helper_idx,
        span: for_of.span,
        loop_kind: "`for..of` loop",
        callee_name: found.callee.callee_name,
        callee_symbol: found.callee.callee_symbol,
        namespace_prefix: found.callee.namespace_prefix,
        rewrite: SiteRewrite::ForOfLoop {
            state_var: state_var.to_string(),
            collection,
            item: item_name.to_string(),
            cond: cond_src,
            key_expr: found.key_expr,
            semi,
        },
    })
}

fn match_indexed_for_loop(
    for_stmt: &oxc_ast::ast::ForStatement<'_>,
    sem: &Semantic<'_>,
    text: &str,
    helpers: &[RemovalHelper],
    bindings: &BTreeMap<SymbolId, BoundHelper>,
) -> Option<MatchedSite> {
    // Match `for (let i = 0; i < arr.length; i++)`
    let Some(ForStatementInit::VariableDeclaration(v)) = &for_stmt.init else { return None };
    if v.declarations.len() != 1 {
        return None;
    }
    let BindingPattern::BindingIdentifier(idx_id) = &v.declarations[0].id else { return None };
    let idx_name = idx_id.name.as_str();
    if !matches!(v.declarations[0].init.as_ref().map(unwrap_ts_expr), Some(Expression::NumericLiteral(n)) if n.value == 0.0) {
        return None;
    }
    let Expression::BinaryExpression(test) = unwrap_ts_expr(for_stmt.test.as_ref()?) else { return None };
    if test.operator != BinaryOperator::LessThan || ident_name(unwrap_ts_expr(&test.left)) != Some(idx_name) {
        return None;
    }
    let Expression::StaticMemberExpression(len_mem) = unwrap_ts_expr(&test.right) else { return None };
    if len_mem.property.name != "length" {
        return None;
    }
    let arr_src = len_mem.object.span().source_text(text).to_string();

    // Update: `i++` or `++i` or `i += 1`
    let update = unwrap_ts_expr(for_stmt.update.as_ref()?);
    let ok_update = match update {
        Expression::UpdateExpression(u) => {
            u.operator == oxc_syntax::operator::UpdateOperator::Increment
                && matches!(&u.argument, SimpleAssignmentTarget::AssignmentTargetIdentifier(id) if id.name == idx_name)
        }
        Expression::AssignmentExpression(a) => {
            a.operator == AssignmentOperator::Addition
                && matches!(&a.left, AssignmentTarget::AssignmentTargetIdentifier(id) if id.name == idx_name)
                && matches!(unwrap_ts_expr(&a.right), Expression::NumericLiteral(n) if n.value == 1.0)
        }
        _ => false,
    };
    if !ok_update {
        return None;
    }

    let Statement::ExpressionStatement(expr_stmt) = single_stmt_in(&for_stmt.body)? else { return None };
    let Expression::AssignmentExpression(assign) = unwrap_ts_expr(&expr_stmt.expression) else { return None };
    if assign.operator != AssignmentOperator::Assign {
        return None;
    }
    let AssignmentTarget::AssignmentTargetIdentifier(state_id) = &assign.left else { return None };
    let state_var = state_id.name.as_str();

    let Expression::CallExpression(call) = unwrap_ts_expr(&assign.right) else { return None };
    let callee = resolve_callee_expr(&call.callee, sem, helpers, bindings)?;
    if call.arguments.len() != 2 {
        return None;
    }
    let a0 = call.arguments[0].as_expression()?;
    let a1 = call.arguments[1].as_expression()?;
    if ident_name(unwrap_ts_expr(a0)) != Some(state_var) {
        return None;
    }

    let prop_suffix = match unwrap_ts_expr(a1) {
        Expression::ComputedMemberExpression(m)
            if m.object.span().source_text(text) == arr_src && ident_name(unwrap_ts_expr(&m.expression)) == Some(idx_name) =>
        {
            None
        }
        Expression::StaticMemberExpression(sm) => {
            let Expression::ComputedMemberExpression(m) = unwrap_ts_expr(&sm.object) else { return None };
            if m.object.span().source_text(text) == arr_src && ident_name(unwrap_ts_expr(&m.expression)) == Some(idx_name) {
                Some(sm.property.name.to_string())
            } else {
                return None;
            }
        }
        _ => return None,
    };

    let semi = if expr_stmt.span.source_text(text).trim_end().ends_with(';') { ";" } else { "" };
    Some(MatchedSite {
        helper_idx: callee.helper_idx,
        span: for_stmt.span,
        loop_kind: "`for` loop",
        callee_name: callee.callee_name,
        callee_symbol: callee.callee_symbol,
        namespace_prefix: callee.namespace_prefix,
        rewrite: SiteRewrite::IndexedForLoop { state_var: state_var.to_string(), arr: arr_src, prop_suffix, semi },
    })
}

fn match_helper_call_with_acc(
    expr: &Expression<'_>,
    acc_name: &str,
    sem: &Semantic<'_>,
    text: &str,
    helpers: &[RemovalHelper],
    bindings: &BTreeMap<SymbolId, BoundHelper>,
) -> Option<ResolvedCall> {
    let Expression::CallExpression(c) = unwrap_ts_expr(expr) else { return None };
    let callee = resolve_callee_expr(&c.callee, sem, helpers, bindings)?;
    if c.arguments.len() != 2 {
        return None;
    }
    let a0 = c.arguments[0].as_expression()?;
    let a1 = c.arguments[1].as_expression()?;
    if ident_name(unwrap_ts_expr(a0)) != Some(acc_name) {
        return None;
    }
    if !is_pure_side_effect_free_expr(a1) || expr_mentions_ident(a1, acc_name) {
        return None;
    }
    Some(ResolvedCall { callee, key_expr: a1.span().source_text(text).to_string() })
}

fn is_pure_side_effect_free_expr(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::Identifier(_)
        | Expression::StringLiteral(_)
        | Expression::NumericLiteral(_)
        | Expression::BooleanLiteral(_)
        | Expression::NullLiteral(_)
        | Expression::BigIntLiteral(_) => true,
        Expression::StaticMemberExpression(m) => is_pure_side_effect_free_expr(&m.object),
        Expression::ComputedMemberExpression(m) => is_pure_side_effect_free_expr(&m.object) && is_pure_side_effect_free_expr(&m.expression),
        Expression::UnaryExpression(u) => !matches!(u.operator, UnaryOperator::Delete) && is_pure_side_effect_free_expr(&u.argument),
        Expression::BinaryExpression(b) => is_pure_side_effect_free_expr(&b.left) && is_pure_side_effect_free_expr(&b.right),
        Expression::LogicalExpression(l) => is_pure_side_effect_free_expr(&l.left) && is_pure_side_effect_free_expr(&l.right),
        Expression::ConditionalExpression(c) => {
            is_pure_side_effect_free_expr(&c.test)
                && is_pure_side_effect_free_expr(&c.consequent)
                && is_pure_side_effect_free_expr(&c.alternate)
        }
        Expression::TemplateLiteral(t) => t.expressions.iter().all(is_pure_side_effect_free_expr),
        _ => false,
    }
}

fn expr_mentions_ident(expr: &Expression<'_>, target: &str) -> bool {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => id.name == target,
        Expression::StaticMemberExpression(m) => expr_mentions_ident(&m.object, target),
        Expression::ComputedMemberExpression(m) => expr_mentions_ident(&m.object, target) || expr_mentions_ident(&m.expression, target),
        Expression::UnaryExpression(u) => expr_mentions_ident(&u.argument, target),
        Expression::BinaryExpression(b) => expr_mentions_ident(&b.left, target) || expr_mentions_ident(&b.right, target),
        Expression::LogicalExpression(l) => expr_mentions_ident(&l.left, target) || expr_mentions_ident(&l.right, target),
        Expression::ConditionalExpression(c) => {
            expr_mentions_ident(&c.test, target) || expr_mentions_ident(&c.consequent, target) || expr_mentions_ident(&c.alternate, target)
        }
        Expression::TemplateLiteral(t) => t.expressions.iter().any(|e| expr_mentions_ident(e, target)),
        _ => false,
    }
}

// ============================================================================
// 3. Rewrite Synthesis (Batched Helper + Caller Rewrites + Import Updates)
// ============================================================================

fn render_batch_helper(helper: &RemovalHelper, batch_name: &str, exported: bool, is_ts: bool, helper_text: &str) -> String {
    let nl = newline(helper_text);
    let export_kw = if exported { "export " } else { "" };
    let semi = if helper_text.contains(";\n") || helper_text.contains(";\r\n") { ";" } else { "" };
    let state_param = &helper.state_param;
    let keys_param = if state_param == "keys" { "dropKeys" } else { "keys" };
    let drop_var = if state_param == "drop" { "dropSet" } else { "drop" };
    let next_var = if state_param == "next" { "nextState" } else { "next" };

    let state_ann = if is_ts { helper.state_type_text.as_deref().map_or_else(String::new, |t| format!(": {t}")) } else { String::new() };
    let keys_ann = if is_ts { ": Iterable<string>" } else { "" };
    let ret_ann = if is_ts {
        helper.return_type_text.as_deref().or(helper.state_type_text.as_deref()).map_or_else(String::new, |t| format!(": {t}"))
    } else {
        String::new()
    };
    let tparams = if is_ts { helper.type_params_text.as_str() } else { "" };

    match &helper.shape {
        HelperShape::DirectRecord { matcher } => {
            let pred = render_keep_pred(*matcher, drop_var);
            format!(
                "{export_kw}function {batch_name}{tparams}({state_param}{state_ann}, {keys_param}{keys_ann}){ret_ann} {{{nl}\
                 \x20\x20const {drop_var} = new Set({keys_param}){semi}{nl}\
                 \x20\x20if ({drop_var}.size === 0) return {state_param}{semi}{nl}\
                 \x20\x20const entries = Object.entries({state_param}){semi}{nl}\
                 \x20\x20const kept = entries.filter(([k]) => {pred}){semi}{nl}\
                 \x20\x20return kept.length === entries.length ? {state_param} : Object.fromEntries(kept){semi}{nl}\
                 }}"
            )
        }
        HelperShape::StateFields { fields } => {
            let mut used = BTreeSet::new();
            used.insert(batch_name.to_string());
            let mut parts: Vec<String> = Vec::new();

            let needs_keep_helper = fields.iter().any(|f| !f.drop_when_empty);
            let needs_drop_helper = fields.iter().any(|f| f.drop_when_empty);
            let drop_count = fields.iter().filter(|f| f.drop_when_empty).count();
            let needs_setter_helper = drop_count >= 5;

            let exact_keep = fields.iter().any(|f| !f.drop_when_empty && f.matcher == KeyMatcher::Exact);
            let word_keep = fields.iter().any(|f| !f.drop_when_empty && f.matcher == KeyMatcher::FirstWord);
            let exact_drop = fields.iter().any(|f| f.drop_when_empty && f.matcher == KeyMatcher::Exact);
            let word_drop = fields.iter().any(|f| f.drop_when_empty && f.matcher == KeyMatcher::FirstWord);

            let omit_keep_exact = if needs_keep_helper && exact_keep {
                let name = fresh_ident(&used, helper_text, "omitBatchKeys");
                used.insert(name.clone());
                parts.push(render_omit_keep_helper(&name, KeyMatcher::Exact, is_ts, nl, semi));
                Some(name)
            } else {
                None
            };
            let omit_keep_word = if needs_keep_helper && word_keep {
                let name = fresh_ident(&used, helper_text, "omitBatchWordKeys");
                used.insert(name.clone());
                parts.push(render_omit_keep_helper(&name, KeyMatcher::FirstWord, is_ts, nl, semi));
                Some(name)
            } else {
                None
            };
            let omit_drop_exact = if needs_drop_helper && exact_drop {
                let name = fresh_ident(&used, helper_text, "omitOptionalBatchKeys");
                used.insert(name.clone());
                parts.push(render_omit_drop_helper(&name, KeyMatcher::Exact, is_ts, nl, semi));
                Some(name)
            } else {
                None
            };
            let omit_drop_word = if needs_drop_helper && word_drop {
                let name = fresh_ident(&used, helper_text, "omitOptionalBatchWordKeys");
                used.insert(name.clone());
                parts.push(render_omit_drop_helper(&name, KeyMatcher::FirstWord, is_ts, nl, semi));
                Some(name)
            } else {
                None
            };
            let setter_name = if needs_setter_helper {
                let name = fresh_ident(&used, helper_text, "setOptionalRecord");
                used.insert(name.clone());
                parts.push(render_set_optional_helper(&name, is_ts, nl, semi));
                Some(name)
            } else {
                None
            };

            let next_decl = if is_ts && let Some(st) = &helper.state_type_text {
                format!("let {next_var}: {st} | undefined{semi}")
            } else {
                format!("let {next_var}{semi}")
            };

            let mut body_lines = vec![
                format!("  const {drop_var} = new Set({keys_param}){semi}"),
                format!("  if ({drop_var}.size === 0) return {state_param}{semi}"),
                format!("  {next_decl}"),
            ];

            for (i, f) in fields.iter().enumerate() {
                let acc_state = prop_access(state_param, &f.field);
                let acc_next = prop_access(next_var, &f.field);
                let local_next = format!("nextField{i}");
                if f.drop_when_empty {
                    let helper_fn = match f.matcher {
                        KeyMatcher::Exact => omit_drop_exact.as_deref().unwrap(),
                        KeyMatcher::FirstWord => omit_drop_word.as_deref().unwrap(),
                    };
                    body_lines.push(format!("  const {local_next} = {helper_fn}({acc_state}, {drop_var}){semi}"));
                    body_lines.push(format!("  if ({local_next} !== {acc_state}) {{"));
                    body_lines.push(format!("    {next_var} ??= {{ ...{state_param} }}{semi}"));
                    if let Some(setter) = &setter_name {
                        let key_lit = js_string_literal(&f.field);
                        body_lines.push(format!("    {setter}({next_var}, {key_lit}, {local_next}){semi}"));
                    } else {
                        body_lines.push(format!("    if ({local_next} === undefined) delete {acc_next}{semi}"));
                        body_lines.push(format!("    else {acc_next} = {local_next}{semi}"));
                    }
                    body_lines.push("  }".to_string());
                } else {
                    let helper_fn = match f.matcher {
                        KeyMatcher::Exact => omit_keep_exact.as_deref().unwrap(),
                        KeyMatcher::FirstWord => omit_keep_word.as_deref().unwrap(),
                    };
                    if f.optional {
                        body_lines.push(format!("  if ({acc_state}) {{"));
                        body_lines.push(format!("    const {local_next} = {helper_fn}({acc_state}, {drop_var}){semi}"));
                        body_lines.push(format!("    if ({local_next} !== {acc_state}) {{"));
                        body_lines.push(format!("      {next_var} ??= {{ ...{state_param} }}{semi}"));
                        body_lines.push(format!("      {acc_next} = {local_next}{semi}"));
                        body_lines.push("    }".to_string());
                        body_lines.push("  }".to_string());
                    } else {
                        body_lines.push(format!("  const {local_next} = {helper_fn}({acc_state}, {drop_var}){semi}"));
                        body_lines.push(format!("  if ({local_next} !== {acc_state}) {{"));
                        body_lines.push(format!("    {next_var} ??= {{ ...{state_param} }}{semi}"));
                        body_lines.push(format!("    {acc_next} = {local_next}{semi}"));
                        body_lines.push("  }".to_string());
                    }
                }
            }
            body_lines.push(format!("  return {next_var} ?? {state_param}{semi}"));

            let main_fn = format!(
                "{export_kw}function {batch_name}{tparams}({state_param}{state_ann}, {keys_param}{keys_ann}){ret_ann} {{{nl}{}{nl}}}",
                body_lines.join(nl)
            );
            parts.push(main_fn);
            parts.join(&format!("{nl}{nl}"))
        }
    }
}

fn render_keep_pred(matcher: KeyMatcher, drop_var: &str) -> String {
    match matcher {
        KeyMatcher::Exact => format!("!{drop_var}.has(k)"),
        KeyMatcher::FirstWord => format!("!{drop_var}.has(k.split(' ')[0])"),
    }
}

fn render_omit_keep_helper(name: &str, matcher: KeyMatcher, is_ts: bool, nl: &str, semi: &str) -> String {
    let pred = render_keep_pred(matcher, "drop");
    if is_ts {
        format!(
            "function {name}<V>(map: Record<string, V>, drop: ReadonlySet<string>): Record<string, V> {{{nl}\
             \x20\x20const entries = Object.entries(map){semi}{nl}\
             \x20\x20const kept = entries.filter(([k]) => {pred}){semi}{nl}\
             \x20\x20return kept.length === entries.length ? map : Object.fromEntries(kept){semi}{nl}\
             }}"
        )
    } else {
        format!(
            "function {name}(map, drop) {{{nl}\
             \x20\x20const entries = Object.entries(map){semi}{nl}\
             \x20\x20const kept = entries.filter(([k]) => {pred}){semi}{nl}\
             \x20\x20return kept.length === entries.length ? map : Object.fromEntries(kept){semi}{nl}\
             }}"
        )
    }
}

fn render_omit_drop_helper(name: &str, matcher: KeyMatcher, is_ts: bool, nl: &str, semi: &str) -> String {
    let pred = render_keep_pred(matcher, "drop");
    if is_ts {
        format!(
            "function {name}<V>(map: Record<string, V> | undefined, drop: ReadonlySet<string>): Record<string, V> | undefined {{{nl}\
             \x20\x20if (!map) return map{semi}{nl}\
             \x20\x20const entries = Object.entries(map){semi}{nl}\
             \x20\x20const kept = entries.filter(([k]) => {pred}){semi}{nl}\
             \x20\x20if (kept.length === entries.length) return map{semi}{nl}\
             \x20\x20return kept.length === 0 ? undefined : Object.fromEntries(kept){semi}{nl}\
             }}"
        )
    } else {
        format!(
            "function {name}(map, drop) {{{nl}\
             \x20\x20if (!map) return map{semi}{nl}\
             \x20\x20const entries = Object.entries(map){semi}{nl}\
             \x20\x20const kept = entries.filter(([k]) => {pred}){semi}{nl}\
             \x20\x20if (kept.length === entries.length) return map{semi}{nl}\
             \x20\x20return kept.length === 0 ? undefined : Object.fromEntries(kept){semi}{nl}\
             }}"
        )
    }
}

fn render_set_optional_helper(name: &str, is_ts: bool, nl: &str, semi: &str) -> String {
    if is_ts {
        format!(
            "function {name}<K extends string, V>(target: Partial<Record<K, V>>, key: K, value: V | undefined): void {{{nl}\
             \x20\x20if (value === undefined) delete target[key]{semi}{nl}\
             \x20\x20else target[key] = value{semi}{nl}\
             }}"
        )
    } else {
        format!(
            "function {name}(target, key, value) {{{nl}\
             \x20\x20if (value === undefined) delete target[key]{semi}{nl}\
             \x20\x20else target[key] = value{semi}{nl}\
             }}"
        )
    }
}

fn synthesize_caller_file_edits(
    program: &Program,
    file: FileId,
    text: &str,
    helper: &RemovalHelper,
    batch_name: &str,
    wanted_spans: &BTreeSet<(u32, u32)>,
) -> Option<Vec<TextReplacement>> {
    let helpers = [helper.clone()];
    let facts = &program.files[file];
    with_semantic(&facts.path, text, |prog, sem| {
        let bindings = resolve_helper_bindings(program, file, prog, sem, &helpers);
        let skip_ranges: Vec<(u32, u32)> = if file == helper.file { vec![(helper.span.start, helper.fn_end)] } else { Vec::new() };
        let matched: Vec<MatchedSite> = scan_matched_sites(prog, sem, text, &helpers, &bindings, &skip_ranges)
            .into_iter()
            .filter(|m| wanted_spans.contains(&(m.span.start, m.span.end)))
            .collect();
        if matched.is_empty() {
            return None;
        }

        let mut edits = Vec::new();
        let local_batch_ident = if file == helper.file || !contains_ident(text, batch_name) {
            batch_name.to_string()
        } else {
            fresh_ident(&BTreeSet::new(), text, batch_name)
        };

        // Track imported symbol specs that need updating in this caller file.
        let mut touched_import_syms: BTreeSet<SymbolId> = BTreeSet::new();
        for m in &matched {
            let batch_callee = match &m.namespace_prefix {
                Some(ns) => format!("{ns}.{batch_name}"),
                None => local_batch_ident.clone(),
            };
            let replacement = render_site_rewrite(&m.rewrite, &batch_callee);
            edits.push(TextReplacement { file, start: m.span.start, end: m.span.end, text: replacement });
            if let Some(sym) = m.callee_symbol
                && matches!(bindings.get(&sym), Some(BoundHelper::Direct { import_spec_span: Some(_), .. }))
            {
                touched_import_syms.insert(sym);
            }
        }

        // Update import specifiers cleanly: replace if all references were rewritten, else append.
        for sym in touched_import_syms {
            let Some(BoundHelper::Direct { import_spec_span: Some(spec_span), .. }) = bindings.get(&sym) else {
                continue;
            };
            let all_rewritten = sem.scoping().get_resolved_references(sym).all(|r| {
                let sp = sem.nodes().kind(r.node_id()).span();
                matched.iter().any(|m| sp.start >= m.span.start && sp.end <= m.span.end)
            });
            let import_item =
                if local_batch_ident == batch_name { batch_name.to_string() } else { format!("{batch_name} as {local_batch_ident}") };
            if all_rewritten {
                edits.push(TextReplacement { file, start: spec_span.start, end: spec_span.end, text: import_item });
            } else {
                edits.push(TextReplacement { file, start: spec_span.end, end: spec_span.end, text: format!(", {import_item}") });
            }
        }

        Some(edits)
    })
    .flatten()
}

fn render_site_rewrite(rw: &SiteRewrite, batch_callee: &str) -> String {
    match rw {
        SiteRewrite::DirectReduce { init, collection } => format!("{batch_callee}({init}, {collection})"),
        SiteRewrite::CallbackReduce { init, collection, item, cond, key_expr } => {
            let col = parenthesize_receiver(collection);
            let keys_arg = match cond {
                None => {
                    if key_expr.trim() == item {
                        collection.clone()
                    } else {
                        format!("{col}.map(({item}) => {key_expr})")
                    }
                }
                Some((cond_src, true)) => {
                    if key_expr.trim() == item {
                        format!("{col}.filter(({item}) => {cond_src})")
                    } else {
                        format!("{col}.filter(({item}) => {cond_src}).map(({item}) => {key_expr})")
                    }
                }
                Some((cond_src, false)) => {
                    if key_expr.trim() == item {
                        format!("{col}.filter(({item}) => !({cond_src}))")
                    } else {
                        format!("{col}.filter(({item}) => !({cond_src})).map(({item}) => {key_expr})")
                    }
                }
            };
            format!("{batch_callee}({init}, {keys_arg})")
        }
        SiteRewrite::ForOfLoop { state_var, collection, item, cond, key_expr, semi } => {
            let keys_arg = match cond {
                None => {
                    if key_expr.trim() == item {
                        collection.clone()
                    } else {
                        format!("Array.from({collection}, ({item}) => {key_expr})")
                    }
                }
                Some(cond_src) => {
                    if key_expr.trim() == item {
                        format!("Array.from({collection}).filter(({item}) => {cond_src})")
                    } else {
                        format!("Array.from({collection}).filter(({item}) => {cond_src}).map(({item}) => {key_expr})")
                    }
                }
            };
            format!("{state_var} = {batch_callee}({state_var}, {keys_arg}){semi}")
        }
        SiteRewrite::IndexedForLoop { state_var, arr, prop_suffix, semi } => {
            let keys_arg = match prop_suffix {
                None => arr.clone(),
                Some(prop) => format!("{}.map((item) => item.{prop})", parenthesize_receiver(arr)),
            };
            format!("{state_var} = {batch_callee}({state_var}, {keys_arg}){semi}")
        }
    }
}

fn parenthesize_receiver(src: &str) -> String {
    let t = src.trim();
    if t.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '$' | '.'))
        || (t.starts_with('(') && t.ends_with(')'))
        || (t.starts_with('[') && t.ends_with(']'))
    {
        t.to_string()
    } else {
        format!("({t})")
    }
}

// ============================================================================
// 4. Small AST Utilities
// ============================================================================

fn unwrap_ts_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(a) => expr = &a.expression,
            Expression::TSSatisfiesExpression(s) => expr = &s.expression,
            Expression::TSNonNullExpression(n) => expr = &n.expression,
            Expression::TSTypeAssertion(t) => expr = &t.expression,
            _ => return expr,
        }
    }
}

fn ident_name<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match expr {
        Expression::Identifier(id) => Some(id.name.as_str()),
        _ => None,
    }
}

fn property_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.to_string()),
        PropertyKey::StaticStringLiteral(s) => s.value.as_str().map(str::to_string),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_string),
        _ => None,
    }
}

fn arrow_single_return_expr<'a>(arr: &'a ArrowFunctionExpression<'a>) -> Option<&'a Expression<'a>> {
    match &arr.body {
        ArrowFunctionBody::FunctionBody(b) => block_single_return_expr(&b.statements),
        other => other.as_expression(),
    }
}

fn block_single_return_expr<'a>(stmts: &'a [Statement<'a>]) -> Option<&'a Expression<'a>> {
    if stmts.len() != 1 {
        return None;
    }
    match &stmts[0] {
        Statement::ReturnStatement(r) => r.argument.as_ref(),
        _ => None,
    }
}

fn single_stmt_in<'a>(stmt: &'a Statement<'a>) -> Option<&'a Statement<'a>> {
    match stmt {
        Statement::BlockStatement(b) if b.body.len() == 1 => Some(&b.body[0]),
        Statement::BlockStatement(_) => None,
        other => Some(other),
    }
}

fn is_valid_js_ident(name: &str) -> bool {
    let mut chars = name.chars();
    let Some(first) = chars.next() else { return false };
    (first.is_ascii_alphabetic() || first == '_' || first == '$') && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$')
}

fn prop_access(obj: &str, field: &str) -> String {
    if is_valid_js_ident(field) { format!("{obj}.{field}") } else { format!("{obj}[{}]", js_string_literal(field)) }
}

fn js_string_literal(s: &str) -> String {
    let escaped = s.replace('\\', "\\\\").replace('\'', "\\'");
    format!("'{escaped}'")
}
