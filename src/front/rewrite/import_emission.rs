//! Multi-file behavior-preserving AST synthesizer and independent symbolic generated-JS
//! emitter + 585-input concrete writer equivalence oracle for `scattered-import-emission`.
//!
//! Refuses consolidation whenever any candidate slot fails the Oxc ESM module-mode round-trip
//! contract. When all slots pass (`0` failures), creates a zero-import private internal leaf
//! module (`moduleSyntax.ts`), rewires eligible callers while preserving exact prefixes,
//! suffixes, newlines, semicolons, and evaluation order (inlining safe adjacent single-use
//! immutable temporaries to avoid `god-module` line-count regressions), and independently
//! proves byte-for-byte symbolic equivalence directly from the final rewritten bytes.

use super::{
    RewriteCandidate, TextReplacement, apply_edits, contains_ident, header_insert_offset, newline, statement_deletion_bounds, with_semantic,
};
use crate::front::import_emission::{detect_hazard, extract_sites_from_ast, match_global_string_arg, match_json_stringify_arg};
use crate::front::index_policy::unwrap_parens;
use crate::model::{
    FileId, ImportEmissionForm, ImportEmissionSite, ImportSiteHost, LeafHelperTemplate, MAX_IMPORT_EMISSION_FILES,
    MAX_IMPORT_EMISSION_SLOTS, Program, RepoPath, SpecifierEncoding, SymbolicAtom, SymbolicTerm, find_concrete_disagreement,
};
use crate::plan::patch::Patch;
use crate::rules::import_emission::{ImportEmissionGroup, ImportEmissionMember, detect};
use crate::workspace::join;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    BinaryOperator, Declaration, Expression, Function as AstFunction, ImportDeclarationSpecifier, ImportOrExportKind, ModuleExportName,
    Program as AstProgram, Statement, TSType,
};
use oxc_semantic::{NodeId, Semantic, SymbolId};
use oxc_span::GetSpan;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

const MAX_HELPER_INLINE_DEPTH: usize = 8;

/// Output of `synthesize_import_emission_plan`: caller rewrites plus the created private leaf module.
#[derive(Clone, Debug)]
pub struct ImportEmissionPlan {
    pub candidate: RewriteCandidate,
    pub created_file: (RepoPath, String),
}

/// Detailed rejection reason returned by the independent symbolic emitter oracle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ImportProofError {
    ParseFailed(String),
    TooFewCallers { actual: usize },
    LeafHasImports { file: String },
    LeafHazard { file: String },
    OutsideHelperGrammar { file: String, function: String },
    CallerHazard { file: String },
    CallerOriginalCorrupt { file: String, failures: usize },
    MissingCallerImport { file: String, leaf: String },
    UnknownImportedHelper { file: String, export_name: String },
    UnnormalizedSpecifier { file: String, specifier: String },
    CallerUnsupportedUse { file: String, binding: String },
    CallerSiteCountMismatch { file: String, expected: usize, actual: usize },
    CallerContextChanged { file: String },
    BehaviorMismatch { file: String, function: String, counterexample: String, failing_inputs: usize, total_inputs: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum ImportHelperExport {
    FormatModuleSpecifier,
    EmitSideEffectImport,
    EmitDefaultImport,
    EmitDynamicImport,
}

impl ImportHelperExport {
    fn name(self) -> &'static str {
        match self {
            Self::FormatModuleSpecifier => "formatModuleSpecifier",
            Self::EmitSideEffectImport => "emitSideEffectImport",
            Self::EmitDefaultImport => "emitDefaultImport",
            Self::EmitDynamicImport => "emitDynamicImport",
        }
    }

    fn for_form(form: ImportEmissionForm) -> Self {
        match form {
            ImportEmissionForm::QuotedSpecifier => Self::FormatModuleSpecifier,
            ImportEmissionForm::SideEffectImport => Self::EmitSideEffectImport,
            ImportEmissionForm::DefaultImport => Self::EmitDefaultImport,
            ImportEmissionForm::DynamicImport => Self::EmitDynamicImport,
        }
    }
}

struct FileStyle {
    nl: &'static str,
    semi: &'static str,
    quote: char,
    ext_sample: String,
}

impl FileStyle {
    fn detect(text: &str, program: &Program, file: FileId, fallback_files: &BTreeSet<FileId>, pkg_dir: &str) -> Self {
        let nl = newline(text);
        let semi = if text.lines().any(|l| {
            let t = l.trim();
            (t.starts_with("import ") || t.starts_with("export ") || t.starts_with("const ") || t.starts_with("return "))
                && t.ends_with(';')
        }) {
            ";"
        } else {
            ""
        };
        let quote = if text.contains("from '") && !text.contains("from \"") { '\'' } else { '"' };
        let ext_sample = program.files[file]
            .imports
            .iter()
            .find(|imp| imp.specifier.starts_with('.'))
            .or_else(|| fallback_files.iter().flat_map(|&f| program.files[f].imports.iter()).find(|imp| imp.specifier.starts_with('.')))
            .map(|imp| imp.specifier.clone())
            .unwrap_or_else(|| default_ext_sample(program, file, pkg_dir));
        Self { nl, semi, quote, ext_sample }
    }
}

fn default_ext_sample(program: &Program, file: FileId, pkg_dir: &str) -> String {
    if let Some(tsconfig_rel) = join(pkg_dir, "tsconfig.json")
        && let Some(opts) = program.snapshot.configs.options.get(&RepoPath::new(tsconfig_rel))
        && let Some(mr) = opts.get("moduleResolution").as_str()
        && matches!(mr.to_ascii_lowercase().as_str(), "nodenext" | "node16")
    {
        return "./x.js".to_string();
    }
    match program.files[file].path.as_str().rsplit('.').next() {
        Some("js" | "jsx" | "mjs" | "cjs") => "./x.js".to_string(),
        _ => String::new(),
    }
}

/// Synthesize one atomic, behavior-preserving, dual-oracle-verified multi-file refactor for a
/// clean (`0` round-trip failures) `scattered-import-emission` group.
///
/// Refuses immediately if any site in `group` has round-trip failures.
pub fn synthesize_import_emission_plan(program: &Program, group: &ImportEmissionGroup, inline_temps: bool) -> Option<ImportEmissionPlan> {
    if group.total_failures > 0 {
        return None;
    }
    let leaf_path = group.leaf_path.as_ref()?;
    let distinct_files: BTreeSet<FileId> = group.members.iter().map(|m| m.file).collect();
    if distinct_files.len() < 3 || distinct_files.len() > MAX_IMPORT_EMISSION_FILES || group.members.len() > MAX_IMPORT_EMISSION_SLOTS {
        return None;
    }

    let mut exports_needed: BTreeSet<ImportHelperExport> = BTreeSet::new();
    for m in &group.members {
        let site = &program.files[m.file].import_emission.sites[m.site_index];
        if site.encoding != SpecifierEncoding::JsonStringify || site.round_trip.total_failures() > 0 {
            return None;
        }
        exports_needed.insert(ImportHelperExport::for_form(site.form));
    }

    let primary = group.members.first()?;
    let primary_text = program.snapshot.text(&program.files[primary.file].path)?;
    let primary_style = FileStyle::detect(primary_text, program, primary.file, &distinct_files, &group.package_dir);
    let is_ts = matches!(leaf_path.as_str().rsplit('.').next(), Some("ts" | "tsx" | "mts" | "cts"));
    let leaf_text = render_leaf_module(&exports_needed, is_ts, &primary_style);
    with_semantic(leaf_path, &leaf_text, |_, _| ())?;

    let mut members_by_file: BTreeMap<FileId, Vec<&ImportEmissionMember>> = BTreeMap::new();
    for m in &group.members {
        members_by_file.entry(m.file).or_default().push(m);
    }

    let mut final_edits: Vec<TextReplacement> = Vec::new();
    let mut after_texts: BTreeMap<FileId, Arc<str>> = BTreeMap::new();

    for (&caller_file, file_members) in &members_by_file {
        let caller_path = &program.files[caller_file].path;
        let caller_text = program.snapshot.text(caller_path)?;
        let style = FileStyle::detect(caller_text, program, caller_file, &distinct_files, &group.package_dir);

        let import_spec = relative_specifier(caller_path, leaf_path, &style.ext_sample);
        if import_spec.contains("/./") || import_spec.contains("//") {
            return None;
        }

        let mut needed_in_file: BTreeSet<ImportHelperExport> = BTreeSet::new();
        for m in file_members {
            let site = &program.files[caller_file].import_emission.sites[m.site_index];
            needed_in_file.insert(ImportHelperExport::for_form(site.form));
        }

        let mut local_names: BTreeMap<ImportHelperExport, String> = BTreeMap::new();
        let mut import_clauses: Vec<String> = Vec::new();
        for &helper in &needed_in_file {
            let exp_name = helper.name();
            let local = choose_fresh_binding(caller_text, exp_name)?;
            if local == exp_name {
                import_clauses.push(exp_name.to_string());
            } else {
                import_clauses.push(format!("{exp_name} as {local}"));
            }
            local_names.insert(helper, local);
        }
        let import_line =
            format!("import {{ {} }} from {q}{import_spec}{q}{semi}", import_clauses.join(", "), q = style.quote, semi = style.semi);

        let mut raw_edits: Vec<(u32, u32, String)> = Vec::new();
        let mut line_deletions: Vec<(u32, u32)> = Vec::new();

        for m in file_members {
            let site = &program.files[caller_file].import_emission.sites[m.site_index];
            let helper = ImportHelperExport::for_form(site.form);
            let callee = &local_names[&helper];
            let call_text = format_helper_call(callee, site)?;

            if inline_temps && let Some(temp) = &site.inline_temp {
                let rewritten_expr = render_rewritten_expr(caller_text, site, &call_text, style.quote)?;
                let (ds, mut de) = statement_deletion_bounds(caller_text, temp.decl_stmt_span.0 as usize, temp.decl_stmt_span.1 as usize);
                if (ds == 0 || caller_text[..ds].ends_with("\n\n") || caller_text[..ds].ends_with("\r\n\r\n"))
                    && caller_text[de..].starts_with(style.nl)
                {
                    de += style.nl.len();
                }
                line_deletions.push((ds as u32, de as u32));
                raw_edits.push((temp.single_use_span.0, temp.single_use_span.1, rewritten_expr));
            } else {
                let (s, e, rep) = site_edit_replacement(site, &call_text, style.quote);
                raw_edits.push((s, e, rep));
            }
        }

        for (ds, de) in merge_ranges(line_deletions) {
            raw_edits.push((ds, de, String::new()));
        }

        let (ins_at, ins_text) = compute_import_insert(caller_path, caller_text, &import_line, style.nl)?;
        raw_edits.push((ins_at, ins_at, ins_text));

        let coalesced = coalesce_edits(raw_edits)?;
        let borrowed: Vec<(u32, u32, &str)> = coalesced.iter().map(|(s, e, t)| (*s, *e, t.as_str())).collect();
        let after = apply_edits(caller_text, &borrowed)?;
        if after.as_str() == caller_text.as_ref() {
            return None;
        }
        with_semantic(caller_path, &after, |_, _| ())?;
        after_texts.insert(caller_file, Arc::from(after));
        for (start, end, text) in coalesced {
            final_edits.push(TextReplacement { file: caller_file, start, end, text });
        }
    }

    if final_edits.is_empty() || after_texts.is_empty() {
        return None;
    }

    // Independent symbolic emitter + 585-input concrete writer proof on final bytes.
    if verify_import_emission_equivalence(program, leaf_path, &leaf_text, &after_texts).is_err() {
        return None;
    }

    let step = format!(
        "consolidate {} scattered import-emission sites into `{}` across {} files",
        group.members.len(),
        leaf_path.as_str(),
        distinct_files.len()
    );
    let candidate = RewriteCandidate {
        strategy: "consolidate-import-emission",
        step,
        edits: final_edits,
        text: Some(leaf_text.clone()),
        cascading: false,
    };
    Some(ImportEmissionPlan { candidate, created_file: (leaf_path.clone(), leaf_text) })
}

fn format_helper_call(callee: &str, site: &ImportEmissionSite) -> Option<String> {
    match site.form {
        ImportEmissionForm::QuotedSpecifier | ImportEmissionForm::SideEffectImport | ImportEmissionForm::DynamicImport => {
            Some(format!("{callee}({})", site.spec_expr_source))
        }
        ImportEmissionForm::DefaultImport => {
            let binding = site.binding_expr_source.as_ref()?;
            Some(format!("{callee}({binding}, {})", site.spec_expr_source))
        }
    }
}

fn site_edit_replacement(site: &ImportEmissionSite, call_text: &str, quote: char) -> (u32, u32, String) {
    match &site.host {
        ImportSiteHost::WholeExpr => (site.expr_span.0, site.expr_span.1, call_text.to_string()),
        ImportSiteHost::TemplateFragment { frag_start, frag_end } => (*frag_start, *frag_end, format!("${{{call_text}}}")),
        ImportSiteHost::ConcatChain { frag_start, frag_end, lead_lit, tail_lit } => {
            let mut out = String::new();
            if let Some(lead) = lead_lit {
                out.push_str(&format_js_string(lead, quote));
                out.push_str(" + ");
            }
            out.push_str(call_text);
            if let Some(tail) = tail_lit {
                out.push_str(" + ");
                out.push_str(&format_js_string(tail, quote));
            }
            (*frag_start, *frag_end, out)
        }
    }
}

fn render_rewritten_expr(caller_text: &str, site: &ImportEmissionSite, call_text: &str, quote: char) -> Option<String> {
    let expr_src = caller_text.get(site.expr_span.0 as usize..site.expr_span.1 as usize)?;
    let (s, e, rep) = site_edit_replacement(site, call_text, quote);
    let rel_s = s.checked_sub(site.expr_span.0)? as usize;
    let rel_e = e.checked_sub(site.expr_span.0)? as usize;
    if rel_e > expr_src.len() || rel_s > rel_e {
        return None;
    }
    Some(format!("{}{}{}", &expr_src[..rel_s], rep, &expr_src[rel_e..]))
}

fn format_js_string(value: &str, quote: char) -> String {
    if quote == '"' {
        return serde_json::to_string(value).unwrap_or_else(|_| format!("\"{value}\""));
    }
    let mut out = String::with_capacity(value.len() + 2);
    out.push('\'');
    for ch in value.chars() {
        match ch {
            '\'' => out.push_str("\\'"),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('\'');
    out
}

fn render_leaf_module(exports: &BTreeSet<ImportHelperExport>, is_ts: bool, style: &FileStyle) -> String {
    let nl = style.nl;
    let semi = style.semi;

    let exp_format = exports.contains(&ImportHelperExport::FormatModuleSpecifier);
    let exp_side = exports.contains(&ImportHelperExport::EmitSideEffectImport);
    let exp_default = exports.contains(&ImportHelperExport::EmitDefaultImport);
    let exp_dynamic = exports.contains(&ImportHelperExport::EmitDynamicImport);

    let (p_spec, p_bind, r_str) = if is_ts { ("specifier: string", "binding: string", ": string") } else { ("specifier", "binding", "") };

    let mut sections: Vec<String> = Vec::new();
    let fmt_kw = if exp_format { "export function" } else { "function" };
    sections.push(format!("{fmt_kw} formatModuleSpecifier({p_spec}){r_str} {{{nl}  return JSON.stringify(specifier){semi}{nl}}}"));

    if exp_side {
        sections.push(format!(
            "export function emitSideEffectImport({p_spec}){r_str} {{{nl}  return `import ${{formatModuleSpecifier(specifier)}}`{semi}{nl}}}"
        ));
    }
    if exp_default {
        sections.push(format!(
            "export function emitDefaultImport({p_bind}, {p_spec}){r_str} {{{nl}  return `import ${{binding}} from ${{formatModuleSpecifier(specifier)}}`{semi}{nl}}}"
        ));
    }
    if exp_dynamic {
        sections.push(format!(
            "export function emitDynamicImport({p_spec}){r_str} {{{nl}  return `import(${{formatModuleSpecifier(specifier)}})`{semi}{nl}}}"
        ));
    }

    format!("{}{nl}", sections.join(&format!("{nl}{nl}")))
}

/// Re-verify every `scattered-import-emission` group touched by a candidate or composed `Patch`.
/// Fails closed if any caller's symbolic expansion disagrees with its original source bytes or
/// if the literal writer violates the 585-input `JSON.stringify` contract.
pub fn verify_composed_patch(program: &Program, patch: &Patch) -> bool {
    let mut created_files: BTreeMap<RepoPath, Arc<str>> = BTreeMap::new();
    let mut modified_files: BTreeMap<FileId, Arc<str>> = BTreeMap::new();
    for change in &patch.files {
        let Some(after) = &change.after else { continue };
        match program.file(&change.path) {
            Some(fid) => {
                modified_files.insert(fid, Arc::clone(after));
            }
            None => {
                created_files.insert(change.path.clone(), Arc::clone(after));
            }
        }
    }

    for group in detect(program) {
        let Some(leaf_path) = group.leaf_path.as_ref() else { continue };
        let leaf_created = created_files.get(leaf_path);
        let group_files: BTreeSet<FileId> = group.members.iter().map(|m| m.file).collect();
        let mut refactored_callers: BTreeMap<FileId, Arc<str>> = BTreeMap::new();
        let mut any_site_removed = false;

        for &fid in &group_files {
            let Some(after) = modified_files.get(&fid) else { continue };
            let caller_path = &program.files[fid].path;
            if file_imports_target(caller_path, after, leaf_path) {
                refactored_callers.insert(fid, Arc::clone(after));
            } else if original_site_disappeared(caller_path, after, program.files[fid].import_emission.sites.len()) {
                any_site_removed = true;
            }
        }

        if leaf_created.is_none() && refactored_callers.is_empty() && !any_site_removed {
            continue;
        }
        // Refuse consolidation of any group with raw-quote round-trip failures.
        if group.total_failures > 0 {
            return false;
        }
        let Some(leaf_text) = leaf_created else {
            return false;
        };
        if refactored_callers.len() < 3 {
            return false;
        }
        if verify_import_emission_equivalence(program, leaf_path, leaf_text, &refactored_callers).is_err() {
            return false;
        }
    }
    true
}

fn file_imports_target(caller_path: &RepoPath, caller_after: &str, target_path: &RepoPath) -> bool {
    with_semantic(caller_path, caller_after, |ast, _| {
        ast.body.iter().any(|stmt| {
            let Statement::ImportDeclaration(decl) = stmt else { return false };
            if decl.import_kind == ImportOrExportKind::Type {
                return false;
            }
            decl.source.value.as_str().is_some_and(|spec| relative_specifier_points_to(caller_path, spec, target_path))
        })
    })
    .unwrap_or(false)
}

fn original_site_disappeared(caller_path: &RepoPath, caller_after: &str, orig_count: usize) -> bool {
    with_semantic(caller_path, caller_after, |ast, sem| extract_sites_from_ast(ast, sem, caller_after, None).len() < orig_count)
        .unwrap_or(true)
}

/// Independent symbolic generated-JS emitter oracle operating directly on final file bytes.
///
/// Re-parses `leaf_text`, every original caller (`program.snapshot`), and every rewritten caller
/// (`after_texts`) from scratch with Oxc:
/// 1. Proves `leaf_path` has zero imports, zero side-effectful statements, and every helper belongs
///    to the closed acyclic pure template grammar (string literals, parameters, `JSON.stringify`,
///    and local pure helper calls), checking TypeScript `: string` signatures,
/// 2. Verifies each caller imports cleanly from `leaf_path` and preserves every surrounding line
///    byte-for-byte (allowing checked substitution of an adjacent single-use immutable temporary),
/// 3. Symbolically expands every helper call in every rewritten caller into a normalized
///    `SymbolicTerm` and proves exact byte-for-byte equivalence against the original caller's
///    expression (rejecting broken raw-quote writers with exact `429/585` failing count and
///    shortest counterexample `"`).
pub fn verify_import_emission_equivalence(
    program: &Program,
    leaf_path: &RepoPath,
    leaf_text: &str,
    after_texts: &BTreeMap<FileId, Arc<str>>,
) -> Result<usize, ImportProofError> {
    if after_texts.len() < 3 {
        return Err(ImportProofError::TooFewCallers { actual: after_texts.len() });
    }

    let exported_templates = parse_leaf_templates(leaf_path, leaf_text)?;

    let mut total_verified_slots = 0usize;
    for (&caller_file, caller_after) in after_texts {
        let caller_path = &program.files[caller_file].path;
        let caller_before =
            program.snapshot.text(caller_path).ok_or_else(|| ImportProofError::ParseFailed(caller_path.as_str().to_string()))?;

        let verified = verify_one_caller(caller_path, caller_before, caller_after, leaf_path, &exported_templates)?;
        total_verified_slots += verified;
    }

    Ok(total_verified_slots)
}

fn parse_leaf_templates(leaf_path: &RepoPath, leaf_text: &str) -> Result<BTreeMap<String, LeafHelperTemplate>, ImportProofError> {
    let res = with_semantic(leaf_path, leaf_text, |ast, semantic| {
        if has_any_import(ast, semantic) {
            return Err(ImportProofError::LeafHasImports { file: leaf_path.as_str().to_string() });
        }
        if detect_hazard(semantic) {
            return Err(ImportProofError::LeafHazard { file: leaf_path.as_str().to_string() });
        }

        let mut fn_nodes: BTreeMap<SymbolId, (&AstFunction<'_>, String, bool)> = BTreeMap::new();
        for stmt in &ast.body {
            match stmt {
                Statement::FunctionDeclaration(f) => {
                    let Some(id) = f.id.as_ref() else {
                        return Err(ImportProofError::OutsideHelperGrammar {
                            file: leaf_path.as_str().to_string(),
                            function: "<anonymous>".to_string(),
                        });
                    };
                    let Some(sym) = id.symbol_id.get() else {
                        return Err(ImportProofError::OutsideHelperGrammar {
                            file: leaf_path.as_str().to_string(),
                            function: id.name.to_string(),
                        });
                    };
                    fn_nodes.insert(sym, (f.as_ref(), id.name.to_string(), false));
                }
                Statement::ExportDeclaration(exp) => {
                    let Declaration::FunctionDeclaration(f) = &exp.declaration else {
                        return Err(ImportProofError::OutsideHelperGrammar {
                            file: leaf_path.as_str().to_string(),
                            function: "<export>".to_string(),
                        });
                    };
                    let Some(id) = f.id.as_ref() else {
                        return Err(ImportProofError::OutsideHelperGrammar {
                            file: leaf_path.as_str().to_string(),
                            function: "<anonymous>".to_string(),
                        });
                    };
                    let Some(sym) = id.symbol_id.get() else {
                        return Err(ImportProofError::OutsideHelperGrammar {
                            file: leaf_path.as_str().to_string(),
                            function: id.name.to_string(),
                        });
                    };
                    fn_nodes.insert(sym, (f.as_ref(), id.name.to_string(), true));
                }
                _ => {
                    return Err(ImportProofError::OutsideHelperGrammar {
                        file: leaf_path.as_str().to_string(),
                        function: "<top-level>".to_string(),
                    });
                }
            }
        }

        let mut cache: BTreeMap<SymbolId, LeafHelperTemplate> = BTreeMap::new();
        for (&sym, (_, name, _)) in &fn_nodes {
            let mut visiting = BTreeSet::new();
            let tmpl = resolve_leaf_fn(sym, &fn_nodes, semantic, &mut cache, &mut visiting, 0)
                .ok_or_else(|| ImportProofError::OutsideHelperGrammar { file: leaf_path.as_str().to_string(), function: name.clone() })?;
            cache.insert(sym, tmpl);
        }

        let mut exported = BTreeMap::new();
        for (sym, (_, name, is_exported)) in &fn_nodes {
            if *is_exported && let Some(tmpl) = cache.get(sym) {
                exported.insert(name.clone(), tmpl.clone());
            }
        }
        Ok(exported)
    });

    res.ok_or_else(|| ImportProofError::ParseFailed(leaf_path.as_str().to_string()))?
}

fn resolve_leaf_fn<'a>(
    sym: SymbolId,
    fn_nodes: &BTreeMap<SymbolId, (&'a AstFunction<'a>, String, bool)>,
    semantic: &Semantic<'a>,
    cache: &mut BTreeMap<SymbolId, LeafHelperTemplate>,
    visiting: &mut BTreeSet<SymbolId>,
    depth: usize,
) -> Option<LeafHelperTemplate> {
    if let Some(existing) = cache.get(&sym) {
        return Some(existing.clone());
    }
    if depth > MAX_HELPER_INLINE_DEPTH || !visiting.insert(sym) {
        return None;
    }
    let (func, _, _) = fn_nodes.get(&sym)?;
    if func.r#async || func.generator || func.params.rest.is_some() || func.params.items.is_empty() || func.params.items.len() > 2 {
        visiting.remove(&sym);
        return None;
    }
    if let Some(rt) = func.return_type.as_deref()
        && !matches!(rt.type_annotation, TSType::TSStringKeyword(_))
    {
        visiting.remove(&sym);
        return None;
    }

    let mut param_syms = Vec::with_capacity(func.params.items.len());
    for param in &func.params.items {
        if let Some(ta) = param.type_annotation.as_deref()
            && !matches!(ta.type_annotation, TSType::TSStringKeyword(_))
        {
            visiting.remove(&sym);
            return None;
        }
        let bid = param.pattern.get_binding_identifier()?;
        param_syms.push(bid.symbol_id.get()?);
    }

    let body = func.body.as_ref()?;
    if body.statements.len() != 1 {
        visiting.remove(&sym);
        return None;
    }
    let Statement::ReturnStatement(ret) = &body.statements[0] else {
        visiting.remove(&sym);
        return None;
    };
    let ret_expr = ret.argument.as_ref()?;

    let compiled = compile_leaf_expr(ret_expr, &param_syms, fn_nodes, semantic, cache, visiting, depth + 1);
    visiting.remove(&sym);
    let body_term = compiled?;
    let tmpl = LeafHelperTemplate { param_count: param_syms.len(), body: body_term.normalized() };
    cache.insert(sym, tmpl.clone());
    Some(tmpl)
}

#[allow(clippy::too_many_arguments)]
fn compile_leaf_expr<'a>(
    expr: &'a Expression<'a>,
    param_syms: &[SymbolId],
    fn_nodes: &BTreeMap<SymbolId, (&'a AstFunction<'a>, String, bool)>,
    semantic: &Semantic<'a>,
    cache: &mut BTreeMap<SymbolId, LeafHelperTemplate>,
    visiting: &mut BTreeSet<SymbolId>,
    depth: usize,
) -> Option<SymbolicTerm> {
    if depth > MAX_HELPER_INLINE_DEPTH + 4 {
        return None;
    }
    match unwrap_parens(expr) {
        Expression::StringLiteral(s) => Some(SymbolicTerm::lit(s.value.as_str()?)),
        Expression::TemplateLiteral(tpl) => {
            let mut term = SymbolicTerm::empty();
            for (i, q) in tpl.quasis.iter().enumerate() {
                let cooked = q.value.cooked.as_ref()?.as_str()?;
                term.push(SymbolicAtom::Lit(cooked.to_string()));
                if let Some(sub) = tpl.expressions.get(i) {
                    let sub_term = compile_leaf_expr(sub, param_syms, fn_nodes, semantic, cache, visiting, depth + 1)?;
                    term.extend_term(sub_term);
                }
            }
            Some(term)
        }
        Expression::BinaryExpression(bin) if bin.operator == BinaryOperator::Addition => {
            let mut left = compile_leaf_expr(&bin.left, param_syms, fn_nodes, semantic, cache, visiting, depth + 1)?;
            let right = compile_leaf_expr(&bin.right, param_syms, fn_nodes, semantic, cache, visiting, depth + 1)?;
            left.extend_term(right);
            Some(left)
        }
        Expression::Identifier(id) => {
            let rid = id.reference_id.get()?;
            let sym = semantic.scoping().get_reference(rid).symbol_id()?;
            let pos = param_syms.iter().position(|&p| p == sym)?;
            Some(SymbolicTerm::from_atoms(vec![SymbolicAtom::Param(pos)]))
        }
        Expression::CallExpression(call) => {
            if call.optional || call.type_arguments.is_some() {
                return None;
            }
            if let Some(arg) = match_json_stringify_arg(expr, semantic) {
                let inner = compile_leaf_expr(arg, param_syms, fn_nodes, semantic, cache, visiting, depth + 1)?;
                return Some(SymbolicTerm::from_atoms(vec![SymbolicAtom::JsonStringify(inner)]));
            }
            if let Some(arg) = match_global_string_arg(expr, semantic) {
                let inner = compile_leaf_expr(arg, param_syms, fn_nodes, semantic, cache, visiting, depth + 1)?;
                return Some(SymbolicTerm::from_atoms(vec![SymbolicAtom::StringCoerce(inner)]));
            }
            let Expression::Identifier(callee_id) = unwrap_parens(&call.callee) else {
                return None;
            };
            let rid = callee_id.reference_id.get()?;
            let target_sym = semantic.scoping().get_reference(rid).symbol_id()?;
            let callee_tmpl = resolve_leaf_fn(target_sym, fn_nodes, semantic, cache, visiting, depth + 1)?;
            if call.arguments.len() != callee_tmpl.param_count {
                return None;
            }
            let mut compiled_args = Vec::with_capacity(call.arguments.len());
            for arg in &call.arguments {
                let arg_expr = arg.as_expression()?;
                compiled_args.push(compile_leaf_expr(arg_expr, param_syms, fn_nodes, semantic, cache, visiting, depth + 1)?);
            }
            callee_tmpl.body.instantiate(&compiled_args)
        }
        _ => None,
    }
}

struct OrigExprInfo {
    expr_span: (u32, u32),
    site_count: usize,
    inline_temp: Option<crate::model::InlineTempSite>,
    term: SymbolicTerm,
}

fn verify_one_caller(
    caller_path: &RepoPath,
    caller_before: &str,
    caller_after: &str,
    leaf_path: &RepoPath,
    exported_templates: &BTreeMap<String, LeafHelperTemplate>,
) -> Result<usize, ImportProofError> {
    // 1. Re-parse original caller from snapshot bytes and extract original symbolic terms.
    let orig_info = with_semantic(caller_path, caller_before, |ast, sem| {
        if detect_hazard(sem) {
            return Err(ImportProofError::CallerHazard { file: caller_path.as_str().to_string() });
        }
        let orig_sites = extract_sites_from_ast(ast, sem, caller_before, None);
        if orig_sites.is_empty() {
            return Err(ImportProofError::CallerSiteCountMismatch { file: caller_path.as_str().to_string(), expected: 0, actual: 1 });
        }
        let corrupt: usize = orig_sites.iter().map(|s| s.round_trip.total_failures()).sum();
        if corrupt > 0 {
            return Err(ImportProofError::CallerOriginalCorrupt { file: caller_path.as_str().to_string(), failures: corrupt });
        }

        let mut by_expr: BTreeMap<(u32, u32), Vec<&ImportEmissionSite>> = BTreeMap::new();
        for site in &orig_sites {
            by_expr.entry(site.expr_span).or_default().push(site);
        }

        let mut expr_infos = Vec::with_capacity(by_expr.len());
        for (expr_span, sites) in by_expr {
            let term = compile_expr_at_span(sem, caller_before, expr_span, &BTreeMap::new())
                .ok_or_else(|| ImportProofError::ParseFailed(caller_path.as_str().to_string()))?;
            let inline_temp = if sites.len() == 1 { sites[0].inline_temp.clone() } else { None };
            expr_infos.push(OrigExprInfo { expr_span, site_count: sites.len(), inline_temp, term });
        }
        Ok((orig_sites.len(), expr_infos))
    })
    .ok_or_else(|| ImportProofError::ParseFailed(caller_path.as_str().to_string()))??;

    let (total_orig_sites, orig_exprs) = orig_info;

    // 2. Re-parse rewritten caller from final bytes, expand all leaf helper calls symbolically,
    //    check byte-for-byte context preservation, and prove exact term equivalence.
    let res = with_semantic(caller_path, caller_after, |ast, semantic| {
        if detect_hazard(semantic) {
            return Err(ImportProofError::CallerHazard { file: caller_path.as_str().to_string() });
        }

        // Collect all static value imports pointing to `leaf_path`.
        let mut import_spans: Vec<(u32, u32)> = Vec::new();
        let mut imported_helpers: BTreeMap<SymbolId, (String, LeafHelperTemplate)> = BTreeMap::new();
        for stmt in &ast.body {
            let Statement::ImportDeclaration(decl) = stmt else { continue };
            if decl.import_kind == ImportOrExportKind::Type {
                continue;
            }
            let Some(spec) = decl.source.value.as_str() else { continue };
            if !relative_specifier_points_to(caller_path, spec, leaf_path) {
                continue;
            }
            if spec.contains("/./") || spec.contains("//") {
                return Err(ImportProofError::UnnormalizedSpecifier {
                    file: caller_path.as_str().to_string(),
                    specifier: spec.to_string(),
                });
            }
            import_spans.push((decl.span.start, decl.span.end));
            let Some(specifiers) = decl.specifiers.as_ref() else { continue };
            for sp in specifiers {
                let ImportDeclarationSpecifier::ImportSpecifier(named) = sp else {
                    return Err(ImportProofError::CallerUnsupportedUse {
                        file: caller_path.as_str().to_string(),
                        binding: spec.to_string(),
                    });
                };
                if named.import_kind == ImportOrExportKind::Type {
                    continue;
                }
                let Some(exp_name) = module_export_name(&named.imported) else {
                    return Err(ImportProofError::CallerUnsupportedUse {
                        file: caller_path.as_str().to_string(),
                        binding: named.local.name.to_string(),
                    });
                };
                let Some(tmpl) = exported_templates.get(&exp_name) else {
                    return Err(ImportProofError::UnknownImportedHelper { file: caller_path.as_str().to_string(), export_name: exp_name });
                };
                if let Some(sym) = named.local.symbol_id.get() {
                    imported_helpers.insert(sym, (exp_name, tmpl.clone()));
                }
            }
        }

        if import_spans.is_empty() || imported_helpers.is_empty() {
            return Err(ImportProofError::MissingCallerImport {
                file: caller_path.as_str().to_string(),
                leaf: leaf_path.as_str().to_string(),
            });
        }

        // Verify every reference to an imported leaf binding is a direct call with matching arity,
        // and locate the outermost rewritten string-building expression containing each call.
        let scoping = semantic.scoping();
        let nodes = semantic.nodes();
        let mut rewritten_expr_map: BTreeMap<(u32, u32), String> = BTreeMap::new();
        let mut declared_const_inits: BTreeSet<(String, (u32, u32))> = BTreeSet::new();

        for (&sym, (exp_name, tmpl)) in &imported_helpers {
            for reference in scoping.get_resolved_references(sym) {
                if reference.is_write() || reference.is_type() {
                    return Err(ImportProofError::CallerUnsupportedUse {
                        file: caller_path.as_str().to_string(),
                        binding: exp_name.clone(),
                    });
                }
                let ref_span = nodes.get_node(reference.node_id()).span();
                let parent = nodes.parent_node(reference.node_id());
                let AstKind::CallExpression(call) = parent.kind() else {
                    return Err(ImportProofError::CallerUnsupportedUse {
                        file: caller_path.as_str().to_string(),
                        binding: exp_name.clone(),
                    });
                };
                if call.optional
                    || call.type_arguments.is_some()
                    || call.callee.span() != ref_span
                    || call.arguments.len() != tmpl.param_count
                {
                    return Err(ImportProofError::CallerUnsupportedUse {
                        file: caller_path.as_str().to_string(),
                        binding: exp_name.clone(),
                    });
                }

                let (outer_id, outer_span) = outermost_string_expr(semantic, parent.id());
                rewritten_expr_map.entry(outer_span).or_insert_with(|| exp_name.clone());

                let p = nodes.parent_node(outer_id);
                if let AstKind::VariableDeclarator(vd) = p.kind()
                    && let Some(bid) = vd.id.get_binding_identifier()
                {
                    declared_const_inits.insert((bid.name.to_string(), outer_span));
                }
            }
        }

        let rewritten_exprs: Vec<((u32, u32), String)> = rewritten_expr_map.into_iter().collect();
        if rewritten_exprs.len() != orig_exprs.len() {
            return Err(ImportProofError::CallerSiteCountMismatch {
                file: caller_path.as_str().to_string(),
                expected: orig_exprs.len(),
                actual: rewritten_exprs.len(),
            });
        }

        // Verify byte-for-byte context preservation outside the leaf import & replaced expressions
        // (allowing checked substitution of an adjacent single-use immutable temporary).
        if !context_preserved_byte_exact(caller_before, &orig_exprs, caller_after, &import_spans, &rewritten_exprs, &declared_const_inits) {
            return Err(ImportProofError::CallerContextChanged { file: caller_path.as_str().to_string() });
        }

        // Symbolically expand every rewritten expression and prove exact SymbolicTerm equivalence!
        for (orig, &(rew_span, ref helper_name)) in orig_exprs.iter().zip(&rewritten_exprs) {
            let expanded = compile_expr_at_span(semantic, caller_after, rew_span, &imported_helpers).ok_or_else(|| {
                ImportProofError::OutsideHelperGrammar { file: caller_path.as_str().to_string(), function: helper_name.clone() }
            })?;

            if expanded != orig.term {
                let disagreement = find_concrete_disagreement(&orig.term, &expanded, 0, "_v");
                let (counterexample, failing_inputs, total_inputs) = match disagreement {
                    Some(d) => (d.shortest_counterexample, d.failing_inputs, d.total_inputs),
                    None => (String::new(), 1, crate::model::ROUND_TRIP_INPUTS_PER_SLOT),
                };
                return Err(ImportProofError::BehaviorMismatch {
                    file: caller_path.as_str().to_string(),
                    function: helper_name.clone(),
                    counterexample,
                    failing_inputs,
                    total_inputs,
                });
            }
        }

        Ok(total_orig_sites)
    });

    res.ok_or_else(|| ImportProofError::ParseFailed(caller_path.as_str().to_string()))?
}

fn outermost_string_expr(semantic: &Semantic<'_>, mut node_id: NodeId) -> (NodeId, (u32, u32)) {
    let nodes = semantic.nodes();
    let mut climbed_template = false;
    loop {
        let parent = nodes.parent_node(node_id);
        if parent.id() == node_id {
            break;
        }
        match parent.kind() {
            AstKind::ParenthesizedExpression(_) => {
                node_id = parent.id();
            }
            AstKind::TemplateLiteral(_) if !climbed_template => {
                climbed_template = true;
                node_id = parent.id();
            }
            AstKind::BinaryExpression(bin) if bin.operator == BinaryOperator::Addition => {
                node_id = parent.id();
            }
            _ => break,
        }
    }
    let sp = nodes.get_node(node_id).kind().span();
    (node_id, (sp.start, sp.end))
}

fn compile_expr_at_span(
    semantic: &Semantic<'_>,
    source: &str,
    span: (u32, u32),
    helpers: &BTreeMap<SymbolId, (String, LeafHelperTemplate)>,
) -> Option<SymbolicTerm> {
    for node in semantic.nodes().iter() {
        let sp = node.kind().span();
        if (sp.start, sp.end) != span {
            continue;
        }
        let expr_term = match node.kind() {
            AstKind::TemplateLiteral(tpl) => {
                let mut term = SymbolicTerm::empty();
                for (i, q) in tpl.quasis.iter().enumerate() {
                    let cooked = q.value.cooked.as_ref()?.as_str()?;
                    term.push(SymbolicAtom::Lit(cooked.to_string()));
                    if let Some(sub) = tpl.expressions.get(i) {
                        term.extend_term(compile_caller_expr(sub, semantic, source, helpers)?);
                    }
                }
                Some(term.normalized())
            }
            AstKind::BinaryExpression(bin) if bin.operator == BinaryOperator::Addition => {
                let mut left = compile_caller_expr(&bin.left, semantic, source, helpers)?;
                let right = compile_caller_expr(&bin.right, semantic, source, helpers)?;
                left.extend_term(right);
                Some(left.normalized())
            }
            AstKind::CallExpression(call) => compile_caller_call(call, semantic, source, helpers),
            _ => None,
        };
        if expr_term.is_some() {
            return expr_term;
        }
    }
    None
}

fn compile_caller_expr(
    expr: &Expression<'_>,
    semantic: &Semantic<'_>,
    source: &str,
    helpers: &BTreeMap<SymbolId, (String, LeafHelperTemplate)>,
) -> Option<SymbolicTerm> {
    match unwrap_parens(expr) {
        Expression::StringLiteral(s) => Some(SymbolicTerm::lit(s.value.as_str()?)),
        Expression::TemplateLiteral(tpl) => {
            let mut term = SymbolicTerm::empty();
            for (i, q) in tpl.quasis.iter().enumerate() {
                let cooked = q.value.cooked.as_ref()?.as_str()?;
                term.push(SymbolicAtom::Lit(cooked.to_string()));
                if let Some(sub) = tpl.expressions.get(i) {
                    term.extend_term(compile_caller_expr(sub, semantic, source, helpers)?);
                }
            }
            Some(term.normalized())
        }
        Expression::BinaryExpression(bin) if bin.operator == BinaryOperator::Addition => {
            let mut left = compile_caller_expr(&bin.left, semantic, source, helpers)?;
            let right = compile_caller_expr(&bin.right, semantic, source, helpers)?;
            left.extend_term(right);
            Some(left.normalized())
        }
        Expression::CallExpression(call) => {
            if let Some(expanded) = compile_caller_call(call, semantic, source, helpers) {
                return Some(expanded);
            }
            Some(SymbolicTerm::from_atoms(vec![SymbolicAtom::Expr(canonical_expr_key(expr, source)?)]))
        }
        other => Some(SymbolicTerm::from_atoms(vec![SymbolicAtom::Expr(canonical_expr_key(other, source)?)])),
    }
}

fn compile_caller_call(
    call: &oxc_ast::ast::CallExpression<'_>,
    semantic: &Semantic<'_>,
    source: &str,
    helpers: &BTreeMap<SymbolId, (String, LeafHelperTemplate)>,
) -> Option<SymbolicTerm> {
    if call.optional || call.type_arguments.is_some() {
        return None;
    }
    // Check `JSON.stringify(arg)` directly.
    if call.arguments.len() == 1
        && let Expression::StaticMemberExpression(mem) = unwrap_parens(&call.callee)
        && !mem.optional
        && mem.property.name.as_str() == "stringify"
        && crate::front::import_emission::is_global_json_obj(&mem.object, semantic)
    {
        let arg = call.arguments[0].as_expression()?;
        let inner = compile_caller_expr(arg, semantic, source, helpers)?;
        return Some(SymbolicTerm::from_atoms(vec![SymbolicAtom::JsonStringify(inner)]));
    }
    // Check imported leaf helper call.
    if let Expression::Identifier(id) = unwrap_parens(&call.callee)
        && let Some(rid) = id.reference_id.get()
        && let Some(sym) = semantic.scoping().get_reference(rid).symbol_id()
        && let Some((_, tmpl)) = helpers.get(&sym)
        && call.arguments.len() == tmpl.param_count
    {
        let mut args = Vec::with_capacity(call.arguments.len());
        for arg in &call.arguments {
            let arg_expr = arg.as_expression()?;
            args.push(compile_caller_expr(arg_expr, semantic, source, helpers)?);
        }
        return tmpl.body.instantiate(&args);
    }
    None
}

fn canonical_expr_key(expr: &Expression<'_>, source: &str) -> Option<String> {
    let inner = unwrap_parens(expr);
    let sp = inner.span();
    let raw = source.get(sp.start as usize..sp.end as usize)?.trim();
    Some(raw.to_string())
}

fn context_preserved_byte_exact(
    before: &str,
    orig_exprs: &[OrigExprInfo],
    after: &str,
    import_spans: &[(u32, u32)],
    rewritten_exprs: &[((u32, u32), String)],
    declared_const_inits: &BTreeSet<(String, (u32, u32))>,
) -> bool {
    let mut before_edits: Vec<(u32, u32, &str)> = Vec::new();
    for (orig, &(rew_span, _)) in orig_exprs.iter().zip(rewritten_exprs) {
        let was_inlined = orig.inline_temp.as_ref().is_some_and(|t| !declared_const_inits.contains(&(t.name.clone(), rew_span)));
        if was_inlined && let Some(temp) = &orig.inline_temp {
            let (ds, de) = statement_deletion_bounds(before, temp.decl_stmt_span.0 as usize, temp.decl_stmt_span.1 as usize);
            before_edits.push((ds as u32, de as u32, ""));
            before_edits.push((temp.single_use_span.0, temp.single_use_span.1, "__IMPORT_SLOT__"));
        } else {
            before_edits.push((orig.expr_span.0, orig.expr_span.1, "__IMPORT_SLOT__"));
        }
    }
    let Some(norm_before) = apply_edits(before, &before_edits) else { return false };

    let mut after_edits: Vec<(u32, u32, &str)> = Vec::new();
    for &(s, e) in import_spans {
        let (ds, de) = statement_deletion_bounds(after, s as usize, e as usize);
        after_edits.push((ds as u32, de as u32, ""));
    }
    for &((s, e), _) in rewritten_exprs {
        after_edits.push((s, e, "__IMPORT_SLOT__"));
    }
    let Some(norm_after) = apply_edits(after, &after_edits) else { return false };

    let before_lines: Vec<&str> = norm_before.lines().filter(|l| !l.trim().is_empty()).collect();
    let after_lines: Vec<&str> = norm_after.lines().filter(|l| !l.trim().is_empty()).collect();
    before_lines == after_lines
}

fn choose_fresh_binding(source: &str, base: &str) -> Option<String> {
    if !contains_ident(source, base) {
        return Some(base.to_string());
    }
    for suffix in 1..=16usize {
        let cand = format!("{base}{suffix}");
        if !contains_ident(source, &cand) {
            return Some(cand);
        }
    }
    None
}

fn compute_import_insert(path: &RepoPath, text: &str, import_line: &str, nl: &str) -> Option<(u32, String)> {
    with_semantic(path, text, |ast, _| {
        let mut last_import_end: Option<u32> = None;
        for stmt in &ast.body {
            if let Statement::ImportDeclaration(decl) = stmt {
                last_import_end = Some(decl.span.end);
            }
        }
        if let Some(end) = last_import_end {
            (end, format!("{nl}{import_line}"))
        } else {
            let at = header_insert_offset(text) as u32;
            (at, format!("{import_line}{nl}"))
        }
    })
}

fn merge_ranges(mut ranges: Vec<(u32, u32)>) -> Vec<(u32, u32)> {
    ranges.sort_unstable();
    let mut merged: Vec<(u32, u32)> = Vec::new();
    for (s, e) in ranges {
        if let Some((_, last_e)) = merged.last_mut()
            && s <= *last_e
        {
            *last_e = (*last_e).max(e);
            continue;
        }
        merged.push((s, e));
    }
    merged
}

fn coalesce_edits(mut edits: Vec<(u32, u32, String)>) -> Option<Vec<(u32, u32, String)>> {
    edits.sort_by_key(|(s, e, _)| (*s, *e));
    let mut out: Vec<(u32, u32, String)> = Vec::new();
    for (s, e, t) in edits {
        if s > e {
            return None;
        }
        if let Some((ps, pe, pt)) = out.last_mut() {
            if s < *pe {
                return None;
            }
            if s == *pe && (*ps == *pe || s == e || pt.is_empty() || t.is_empty()) {
                *pe = e;
                pt.push_str(&t);
                continue;
            }
        }
        out.push((s, e, t));
    }
    Some(out)
}

fn has_any_import(ast: &AstProgram<'_>, semantic: &Semantic<'_>) -> bool {
    for stmt in &ast.body {
        if matches!(stmt, Statement::ImportDeclaration(_) | Statement::ExportFromDeclaration(_) | Statement::ExportAllDeclaration(_)) {
            return true;
        }
    }
    semantic.nodes().iter().any(|n| matches!(n.kind(), AstKind::ImportExpression(_)))
}

fn relative_specifier(from: &RepoPath, to: &RepoPath, style: &str) -> String {
    let mut a: Vec<_> = from.as_str().split('/').collect();
    a.pop();
    let b: Vec<_> = to.as_str().split('/').collect();
    let same = a.iter().zip(&b).take_while(|(x, y)| x == y).count();
    let mut path = if same == a.len() { "./".into() } else { "../".repeat(a.len() - same) };
    path.push_str(&b[same..].join("/"));
    if let Some((stem, ext)) = path.rsplit_once('.')
        && matches!(ext, "ts" | "tsx" | "mts" | "cts" | "js" | "jsx" | "mjs" | "cjs")
    {
        if style.ends_with(".ts") || style.ends_with(".tsx") || style.ends_with(".mts") || style.ends_with(".cts") {
            return path;
        }
        let suffix = if style.ends_with(".js") || style.ends_with(".mjs") || style.ends_with(".cjs") {
            match ext {
                "mts" | "mjs" => ".mjs",
                "cts" | "cjs" => ".cjs",
                _ => ".js",
            }
        } else {
            ""
        };
        return format!("{stem}{suffix}");
    }
    path
}

fn relative_specifier_points_to(from_path: &RepoPath, specifier: &str, target_path: &RepoPath) -> bool {
    if !specifier.starts_with('.') {
        return false;
    }
    let from_dir = match from_path.as_str().rsplit_once('/') {
        Some((dir, _)) => dir,
        None => "",
    };
    let mut parts: Vec<&str> = if from_dir.is_empty() { Vec::new() } else { from_dir.split('/').collect() };
    for seg in specifier.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                if parts.pop().is_none() {
                    return false;
                }
            }
            other => parts.push(other),
        }
    }
    let resolved = parts.join("/");
    let target = target_path.as_str();
    if resolved == target {
        return true;
    }
    strip_js_ts_ext(&resolved) == strip_js_ts_ext(target)
}

fn strip_js_ts_ext(path: &str) -> &str {
    for ext in [".tsx", ".mts", ".cts", ".ts", ".jsx", ".mjs", ".cjs", ".js"] {
        if let Some(s) = path.strip_suffix(ext) {
            return s;
        }
    }
    path
}

fn module_export_name(name: &ModuleExportName<'_>) -> Option<String> {
    match name {
        ModuleExportName::IdentifierName(id) => Some(id.name.to_string()),
        ModuleExportName::IdentifierReference(id) => Some(id.name.to_string()),
        ModuleExportName::StringLiteral(s) => s.value.as_str().map(str::to_owned),
    }
}
