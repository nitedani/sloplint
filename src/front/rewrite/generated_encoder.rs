//! Multi-file behavior-preserving AST synthesizer and independent symbolic trace-equivalence
//! + package export-preservation oracle for `missing-generated-value-encoder`.
//!
//! Strictly refuses consolidation whenever any dialect branch drops the column encoder.
//! When all dialect branches already attach the column encoder via strict `??` fallback,
//! consolidates the duplicated update-set assignment loops into a private type-only-import
//! leaf helper (`assignments.ts`), updates any package export-reducer script so the helper
//! remains private, and independently verifies the materialized rewritten bytes over all
//! 1..=6 slot traces (`55,314` traces across 3 callers) plus exact original-byte recovery
//! and public export-map preservation.

use super::{RewriteCandidate, TextReplacement, apply_edits, contains_ident, header_insert_offset, line_indent, newline, with_semantic};
use crate::front::generated_encoder::{detect_hazard, extract_update_sites_from_ast, unwrap_ts};
use crate::front::local::LineIndex;
use crate::model::{
    AssignmentOp, FallbackOp, FileId, GeneratedValueHandling, MAX_GENERATED_ENCODER_CALLERS, Program, RepoPath, TraceDiffSummary,
    compare_assignment_traces, verify_export_inventory,
};
use crate::plan::patch::Patch;
use crate::rules::generated_encoder::{GeneratedEncoderFamily, detect};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    ArrowFunctionBody, BinaryOperator, BindingPattern, ClassElement, Declaration, Expression, Function as AstFunction,
    ImportDeclarationSpecifier, ImportOrExportKind, LogicalOperator, MethodDefinition, MethodDefinitionKind, ModuleExportName,
    ObjectPropertyKind, Program as AstProgram, Statement,
};
use oxc_span::GetSpan;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// Output of `synthesize_generated_encoder_plan`: caller + build-script edits and the private leaf module.
#[derive(Clone, Debug)]
pub struct GeneratedEncoderPlan {
    pub candidate: RewriteCandidate,
    pub created_file: (RepoPath, String),
}

/// Verified summary returned by the independent symbolic trace-equivalence + export oracle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedEquivalence {
    pub callers: usize,
    pub total_traces: usize,
    pub public_export_keys: Option<usize>,
}

/// Detailed rejection reason returned by the independent symbolic oracle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GeneratedEncoderProofError {
    ParseFailed(String),
    TooFewCallers { actual: usize },
    LeafHasRuntimeImports { file: String },
    LeafHasExtraStatements { file: String },
    LeafHazard { file: String },
    OutsideHelperGrammar { file: String, reason: String },
    CallerHazard { file: String },
    CallerNotCleanNullishBound { file: String },
    MissingCallerImport { file: String, leaf: String },
    UnnormalizedSpecifier { file: String, specifier: String },
    CallerWrapperMismatch { file: String, reason: String },
    OriginalBytesNotRecovered { file: String },
    StructuralBodyMismatch { file: String },
    TraceMismatch { callers: usize, differing_traces: usize, total_traces: usize, shortest_counterexample: Option<Vec<u8>> },
    ExportReducerMissingSkip { file: String, helper_rel: String },
    ExportReducerBytesNotRecovered { file: String },
    ExportMapDrift { reason: String },
}

struct FileStyle {
    nl: &'static str,
    semi: &'static str,
    quote: char,
    indent: &'static str,
    ext_sample: String,
}

impl FileStyle {
    fn detect(text: &str, program: &Program, file: FileId, fallback_files: &BTreeSet<FileId>) -> Self {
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
        let indent = if text.lines().any(|l| l.starts_with('\t')) { "\t" } else { "  " };
        let ext_sample = program.files[file]
            .imports
            .iter()
            .find(|imp| imp.specifier.starts_with('.'))
            .or_else(|| fallback_files.iter().flat_map(|&f| program.files[f].imports.iter()).find(|imp| imp.specifier.starts_with('.')))
            .map(|imp| imp.specifier.clone())
            .unwrap_or_default();
        Self { nl, semi, quote, indent, ext_sample }
    }
}

/// Synthesize one atomic, behavior-preserving, dual-oracle-verified multi-file refactor for a
/// clean (`0` failures, strict `??` column-encoder bound) multi-dialect update-set family.
///
/// Strictly refuses consolidation if any dialect branch drops the column encoder.
pub fn synthesize_generated_encoder_plan(program: &Program, family: &GeneratedEncoderFamily) -> Option<GeneratedEncoderPlan> {
    synthesize_generated_encoder_plan_checked(program, family).ok()
}

pub fn synthesize_generated_encoder_plan_checked(
    program: &Program,
    family: &GeneratedEncoderFamily,
) -> Result<GeneratedEncoderPlan, String> {
    if family.proof.total_failures() > 0 || !family.all_clean_nullish_bound {
        return Err("family not clean nullish bound".to_string());
    }
    let leaf_path = family.leaf_path.as_ref().ok_or("no leaf_path")?;
    let distinct_files: BTreeSet<FileId> = family.members.iter().map(|m| m.file).collect();
    if distinct_files.len() < 2 || distinct_files.len() > MAX_GENERATED_ENCODER_CALLERS {
        return Err("caller count out of range".to_string());
    }
    let (col_file, col_info) = family.column_class.as_ref().ok_or("no column_class")?;
    let primary_m = family.members.first().ok_or("no primary member")?;
    let primary_site = &program.files[primary_m.file].generated_encoder.update_sites[primary_m.site_index];
    let primary_text = program.snapshot.text(&program.files[primary_m.file].path).ok_or("no primary text")?;
    let primary_style = FileStyle::detect(primary_text, program, primary_m.file, &distinct_files);

    let GeneratedValueHandling::BoundWithColumnEncoder { param_method, fallback_op: FallbackOp::Nullish } = &primary_site.handling else {
        return Err("not nullish bound".to_string());
    };
    let sep_lit = primary_site.separator_literal.as_deref().ok_or("no separator_literal")?;
    let sql_type = primary_site.return_type.as_deref().ok_or("no return_type")?;
    let set_type = primary_site.set_type.as_deref().ok_or("no set_type")?;

    let col_spec = relative_specifier(leaf_path, &program.files[*col_file].path, &primary_style.ext_sample);
    let sql_spec = relative_specifier(leaf_path, &program.files[family.driver_file].path, &primary_style.ext_sample);
    let set_spec = relative_specifier(leaf_path, &program.files[family.explicit_mapper_file].path, &primary_style.ext_sample);

    let leaf_text = render_leaf_helper(
        &LeafRenderParams {
            col_type: &col_info.class_name,
            col_spec: &col_spec,
            sql_type,
            sql_spec: &sql_spec,
            set_type,
            set_spec: &set_spec,
            tag_var: &primary_site.tag_var,
            set_var: &primary_site.set_param,
            key_var: &primary_site.key_var,
            col_var: &primary_site.col_var,
            hook_prop: &primary_site.hook_prop,
            param_method,
            separator: sep_lit,
        },
        &primary_style,
    );
    with_semantic(leaf_path, &leaf_text, |_, _| ()).ok_or("leaf parse failed")?;

    let mut final_edits: Vec<TextReplacement> = Vec::new();
    let mut after_callers: BTreeMap<FileId, Arc<str>> = BTreeMap::new();

    for m in &family.members {
        let caller_file = m.file;
        let caller_path = &program.files[caller_file].path;
        let caller_text = program.snapshot.text(caller_path).ok_or("no caller text")?;
        let site = &program.files[caller_file].generated_encoder.update_sites[m.site_index];
        let style = FileStyle::detect(caller_text, program, caller_file, &distinct_files);

        let import_spec = relative_specifier(caller_path, leaf_path, &style.ext_sample);
        if import_spec.contains("/./") || import_spec.contains("//") {
            return Err("unnormalized import_spec".to_string());
        }
        let helper_local = choose_fresh_binding(caller_text, "renderAssignments").ok_or("no fresh binding")?;
        let import_clause = if helper_local == "renderAssignments" {
            "renderAssignments".to_string()
        } else {
            format!("renderAssignments as {helper_local}")
        };
        let import_line = format!("import {{ {import_clause} }} from {q}{import_spec}{q}{semi}", q = style.quote, semi = style.semi);

        let (ins_at, ins_text) = compute_import_insert(caller_path, caller_text, &import_line, style.nl).ok_or("import insert failed")?;

        let method_src = caller_text.get(site.method_bytes.0 as usize..site.method_bytes.1 as usize).ok_or("bad method_bytes")?;
        let cols_prefix_end = site.cols_stmt_bytes.1;
        if cols_prefix_end <= site.method_bytes.0 || cols_prefix_end >= site.body_bytes.1 {
            return Err("bad cols_stmt_bytes".to_string());
        }
        let method_indent = line_indent(caller_text, site.method_bytes.0 as usize);
        let body_indent = format!("{method_indent}{}", style.indent);
        let inner_indent = format!("{body_indent}{}", style.indent);
        let deepest_indent = format!("{inner_indent}{}", style.indent);
        let orig_newlines = method_src.bytes().filter(|&b| b == b'\n').count();

        let replacement_tail = render_caller_tail(&CallerTailParams {
            helper_local: &helper_local,
            tag_var: &site.tag_var,
            set_var: &site.set_param,
            cols_var: &site.cols_var,
            hook_prop: &site.hook_prop,
            method_indent,
            body_indent: &body_indent,
            inner_indent: &inner_indent,
            deepest_indent: &deepest_indent,
            nl: style.nl,
            semi: style.semi,
            target_tail_newlines: orig_newlines.saturating_sub(2),
        });

        let raw_edits = vec![(ins_at, ins_at, ins_text), (cols_prefix_end, site.body_bytes.1, replacement_tail)];
        let coalesced = coalesce_edits(raw_edits).ok_or("coalesce failed")?;
        let borrowed: Vec<(u32, u32, &str)> = coalesced.iter().map(|(s, e, t)| (*s, *e, t.as_str())).collect();
        let after = apply_edits(caller_text, &borrowed).ok_or("apply_edits failed")?;
        if after.as_str() == caller_text.as_ref() {
            return Err("caller unchanged".to_string());
        }
        with_semantic(caller_path, &after, |_, _| ()).ok_or("caller after parse failed")?;
        after_callers.insert(caller_file, Arc::from(after));
        for (start, end, text) in coalesced {
            final_edits.push(TextReplacement { file: caller_file, start, end, text });
        }
    }

    let mut modified_build: Option<(FileId, Arc<str>)> = None;
    if let Some((build_file, reducer_idx)) = family.export_reducer {
        let build_path = &program.files[build_file].path;
        let build_text = program.snapshot.text(build_path).ok_or("no build text")?;
        let reducer = &program.files[build_file].generated_encoder.export_reducers[reducer_idx];
        let nl = newline(build_text);
        let quote = if build_text.contains('\'') { '\'' } else { '"' };
        let semi = if build_text.contains(';') { ";" } else { "" };
        let rel_to_pkg = path_relative_to_pkg(&family.package_dir, leaf_path);
        let guard_line =
            format!("{nl}{}if ({} === {quote}{rel_to_pkg}{quote}) return {}{semi}", reducer.indent, reducer.path_param, reducer.acc_param);
        let ins_at = reducer.callback_brace_offset;
        let build_after = apply_edits(build_text, &[(ins_at, ins_at, guard_line.as_str())]).ok_or("build apply_edits failed")?;
        with_semantic(build_path, &build_after, |_, _| ()).ok_or("build parse failed")?;
        final_edits.push(TextReplacement { file: build_file, start: ins_at, end: ins_at, text: guard_line });
        modified_build = Some((build_file, Arc::from(build_after)));
    }

    // Independent symbolic trace-equivalence + export-preservation proof directly on final bytes.
    verify_generated_encoder_equivalence(
        program,
        &family.package_dir,
        leaf_path,
        &leaf_text,
        &after_callers,
        modified_build.as_ref(),
        None,
    )
    .map_err(|e| format!("oracle rejected: {e:?}"))?;

    let touched_files = distinct_files.len() + 1 + usize::from(modified_build.is_some());
    let step = format!(
        "consolidate {} duplicate update-set assignment builders into private `{}` ({} files)",
        distinct_files.len(),
        leaf_path.as_str(),
        touched_files
    );
    let candidate = RewriteCandidate {
        strategy: "consolidate-generated-encoder",
        step,
        edits: final_edits,
        text: Some(leaf_text.clone()),
        cascading: false,
    };
    Ok(GeneratedEncoderPlan { candidate, created_file: (leaf_path.clone(), leaf_text) })
}

struct LeafRenderParams<'a> {
    col_type: &'a str,
    col_spec: &'a str,
    sql_type: &'a str,
    sql_spec: &'a str,
    set_type: &'a str,
    set_spec: &'a str,
    tag_var: &'a str,
    set_var: &'a str,
    key_var: &'a str,
    col_var: &'a str,
    hook_prop: &'a str,
    param_method: &'a str,
    separator: &'a str,
}

fn render_leaf_helper(p: &LeafRenderParams<'_>, style: &FileStyle) -> String {
    let nl = style.nl;
    let semi = style.semi;
    let q = style.quote;
    let i1 = style.indent;
    let i2 = format!("{i1}{i1}");
    let i3 = format!("{i2}{i1}");
    let tag_alias = if p.tag_var == "tag" { "tagRef" } else { "tag" };
    let sep_quoted = format_js_string(p.separator, q);

    let mut imports = Vec::new();
    imports.push(format!("import type {{ {} }} from {q}{}{q}{semi}", p.col_type, p.col_spec));
    imports.push(format!("import type {{ {}, {} as {tag_alias} }} from {q}{}{q}{semi}", p.sql_type, p.tag_var, p.sql_spec));
    imports.push(format!("import type {{ {} }} from {q}{}{q}{semi}", p.set_type, p.set_spec));

    let tag = p.tag_var;
    let set = p.set_var;
    let key = p.key_var;
    let col = p.col_var;
    let hook = p.hook_prop;
    let pm = p.param_method;
    let col_ty = p.col_type;
    let set_ty = p.set_type;
    let sql_ty = p.sql_type;

    format!(
        "{imports}{nl}{nl}export function renderAssignments({{ {tag}, {set}, keys, column, generate }}: {{{nl}\
{i1}{tag}: typeof {tag_alias}{semi}{nl}\
{i1}{set}: {set_ty}{semi}{nl}\
{i1}keys: string[]{semi}{nl}\
{i1}column: (key: string) => {col_ty} | undefined{semi}{nl}\
{i1}generate: (target: {col_ty}) => unknown{semi}{nl}\
}}): {sql_ty} {{{nl}\
{i1}const columnNames = keys.filter(({key}) =>{nl}\
{i2}!!{set}[{key}] || column({key})?.{hook} !== undefined{nl}\
{i1}){semi}{nl}\
{nl}\
{i1}const setSize = columnNames.length{semi}{nl}\
{i1}return {tag}.join(columnNames.flatMap(({key}, i) => {{{nl}\
{i2}const {col} = column({key}){semi}{nl}\
{i2}if (!{col}) throw new TypeError({q}Missing update column{q}){semi}{nl}\
{i2}const value = {set}[{key}] ?? {tag}.{pm}(generate({col}), {col}){semi}{nl}\
{i2}const res = {tag}`${{{tag}.identifier({col}.name)}} = ${{value}}`{semi}{nl}\
{nl}\
{i2}if (i < setSize - 1) {{{nl}\
{i3}return [res, {tag}.raw({sep_quoted})]{semi}{nl}\
{i2}}}{nl}\
{i2}return [res]{semi}{nl}\
{i1}}})){semi}{nl}\
}}{nl}",
        imports = imports.join(nl),
    )
}

struct CallerTailParams<'a> {
    helper_local: &'a str,
    tag_var: &'a str,
    set_var: &'a str,
    cols_var: &'a str,
    hook_prop: &'a str,
    method_indent: &'a str,
    body_indent: &'a str,
    inner_indent: &'a str,
    deepest_indent: &'a str,
    nl: &'static str,
    semi: &'static str,
    target_tail_newlines: usize,
}

fn render_caller_tail(p: &CallerTailParams<'_>) -> String {
    let nl = p.nl;
    let semi = p.semi;
    let bi = p.body_indent;
    let ii = p.inner_indent;
    let di = p.deepest_indent;
    let mi = p.method_indent;

    // Base block has 14 newlines; add up to 3 blank separators between sections when matching a
    // 17..=19-line original method so subsequent method lines (e.g. LIMIT sites) keep their exact line numbers.
    let extra = p.target_tail_newlines.saturating_sub(14).min(3);
    let gap1 = if extra >= 1 { nl } else { "" };
    let gap2 = if extra >= 2 { nl } else { "" };
    let gap3 = if extra >= 3 { nl } else { "" };

    format!(
        "{nl}{bi}const keys = Object.keys({cols}){semi}{nl}\
{gap1}{bi}return {helper}({{{nl}\
{ii}{tag},{nl}\
{ii}{set},{nl}\
{ii}keys,{nl}\
{gap2}{ii}column(key) {{{nl}\
{di}return {cols}[key]{semi}{nl}\
{ii}}},{nl}\
{gap3}{ii}generate(target) {{{nl}\
{di}return target.{hook}?.(){semi}{nl}\
{ii}}},{nl}\
{bi}}}){semi}{nl}\
{mi}}}",
        cols = p.cols_var,
        helper = p.helper_local,
        tag = p.tag_var,
        set = p.set_var,
        hook = p.hook_prop,
    )
}

/// Re-verify every `consolidate-generated-encoder` refactor touched by a candidate or composed `Patch`.
/// Fails closed if any caller disagrees symbolically, fails original-byte recovery, drops the column
/// encoder or separator, or leaks a new public export.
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

    for family in detect(program) {
        let Some(leaf_path) = family.leaf_path.as_ref() else { continue };
        let leaf_created = created_files.get(leaf_path);
        let family_files: BTreeSet<FileId> = family.members.iter().map(|m| m.file).collect();
        let mut refactored_callers: BTreeMap<FileId, Arc<str>> = BTreeMap::new();
        for &fid in &family_files {
            if let Some(after) = modified_files.get(&fid)
                && file_imports_target(&program.files[fid].path, after, leaf_path)
            {
                refactored_callers.insert(fid, Arc::clone(after));
            }
        }

        if leaf_created.is_none() && refactored_callers.is_empty() {
            continue;
        }
        if family.proof.total_failures() > 0 || !family.all_clean_nullish_bound {
            return false;
        }
        let Some(leaf_text) = leaf_created else {
            return false;
        };
        if refactored_callers.len() < 2 {
            return false;
        }
        let modified_build = family.export_reducer.and_then(|(bf, _)| modified_files.get(&bf).map(|after| (bf, Arc::clone(after))));

        if verify_generated_encoder_equivalence(
            program,
            &family.package_dir,
            leaf_path,
            leaf_text,
            &refactored_callers,
            modified_build.as_ref(),
            None,
        )
        .is_err()
        {
            return false;
        }
    }
    true
}

/// Independent symbolic trace-equivalence and export-map preservation oracle operating directly
/// on the materialized rewritten bytes (with zero access to synthesizer decisions or Judge results).
///
/// Checks:
/// 1. `leaf_path` has only `import type` statements and one exported helper function (no runtime
///    imports, no extra top-level statements, no hazards), running filter-before-generate with
///    strict nullish `??` fallback and extracting `(bound, separator)` independently;
/// 2. Every rewritten caller keeps its exact signature + table-columns lookup, passes a
///    receiver-preserving `generate(target) { return target.<hook>?.(); }`, recovers original bytes
///    when the method and single import are restored, and matches the normalized assignment body;
/// 3. Exhaustive 1..=6 slot symbolic trace comparison (`55,314` traces across 3 callers) yields 0
///    differences (catching omitted encoder at `26,028/55,314` and space separator at `42,174/55,314`);
/// 4. Any package export-reducer build script skips exactly the new helper's relative path and
///    preserves the complete public export key map (`export_inventory` when supplied, else snapshot
///    source files under the package).
pub fn verify_generated_encoder_equivalence(
    program: &Program,
    pkg_dir: &str,
    leaf_path: &RepoPath,
    leaf_text: &str,
    after_callers: &BTreeMap<FileId, Arc<str>>,
    modified_build: Option<&(FileId, Arc<str>)>,
    explicit_export_inventory: Option<&[&str]>,
) -> Result<VerifiedEquivalence, GeneratedEncoderProofError> {
    if after_callers.len() < 2 {
        return Err(GeneratedEncoderProofError::TooFewCallers { actual: after_callers.len() });
    }

    let helper = parse_and_verify_leaf(leaf_path, leaf_text)?;
    let mut op_pairs: Vec<(AssignmentOp, AssignmentOp)> = Vec::with_capacity(after_callers.len());

    for (&caller_file, caller_after) in after_callers {
        let caller_path = &program.files[caller_file].path;
        let caller_before =
            program.snapshot.text(caller_path).ok_or_else(|| GeneratedEncoderProofError::ParseFailed(caller_path.as_str().to_string()))?;

        let (orig_op, after_op) = verify_one_caller(caller_path, caller_before, caller_after, leaf_path, &helper)?;
        op_pairs.push((orig_op, after_op));
    }

    let trace_summary: TraceDiffSummary = compare_assignment_traces(&op_pairs);
    if trace_summary.differing_traces > 0 {
        return Err(GeneratedEncoderProofError::TraceMismatch {
            callers: trace_summary.callers,
            differing_traces: trace_summary.differing_traces,
            total_traces: trace_summary.total_traces,
            shortest_counterexample: trace_summary.shortest_counterexample,
        });
    }

    // Export-reducer verification: check if this package has any export-reducer script in snapshot.
    let snapshot_reducer = find_package_export_reducer(program, pkg_dir);
    let public_export_keys = if let Some((build_file, reducer_idx)) = snapshot_reducer {
        let build_path = &program.files[build_file].path;
        let build_before =
            program.snapshot.text(build_path).ok_or_else(|| GeneratedEncoderProofError::ParseFailed(build_path.as_str().to_string()))?;
        let rel_to_pkg = path_relative_to_pkg(pkg_dir, leaf_path);
        let reducer = &program.files[build_file].generated_encoder.export_reducers[reducer_idx];

        let skipped = match modified_build {
            Some((bf, build_after)) if *bf == build_file => {
                verify_build_script_skip_only(build_path, build_before, build_after, &reducer.path_param, &reducer.acc_param, &rel_to_pkg)?;
                Some(rel_to_pkg.as_str())
            }
            _ => None,
        };

        if skipped.is_none() {
            return Err(GeneratedEncoderProofError::ExportReducerMissingSkip {
                file: build_path.as_str().to_string(),
                helper_rel: rel_to_pkg,
            });
        }

        let owned_entries: Vec<String>;
        let entries_refs: Vec<&str> = if let Some(inv) = explicit_export_inventory {
            inv.to_vec()
        } else {
            owned_entries = collect_package_src_ts_entries(program, pkg_dir);
            owned_entries.iter().map(String::as_str).collect()
        };

        let summary = verify_export_inventory(&entries_refs, &rel_to_pkg, skipped)
            .map_err(|reason| GeneratedEncoderProofError::ExportMapDrift { reason })?;
        Some(summary.public_keys)
    } else {
        None
    };

    Ok(VerifiedEquivalence { callers: op_pairs.len(), total_traces: trace_summary.total_traces, public_export_keys })
}

struct ParsedLeafHelper {
    fn_name: String,
    tag_param: String,
    set_param: String,
    keys_param: String,
    column_param: String,
    generate_param: String,
    key_var: String,
    col_var: String,
    hook_prop: String,
    param_method: String,
    op: AssignmentOp,
    normalized_skeleton: String,
}

fn parse_and_verify_leaf(leaf_path: &RepoPath, leaf_text: &str) -> Result<ParsedLeafHelper, GeneratedEncoderProofError> {
    let res = with_semantic(leaf_path, leaf_text, |ast, semantic| {
        if detect_hazard(semantic) {
            return Err(GeneratedEncoderProofError::LeafHazard { file: leaf_path.as_str().to_string() });
        }
        if semantic.nodes().iter().any(|n| matches!(n.kind(), AstKind::ImportExpression(_))) {
            return Err(GeneratedEncoderProofError::LeafHasRuntimeImports { file: leaf_path.as_str().to_string() });
        }

        let mut helper_fn: Option<&AstFunction<'_>> = None;
        for stmt in &ast.body {
            match stmt {
                Statement::ImportDeclaration(decl) => {
                    if decl.import_kind != ImportOrExportKind::Type {
                        return Err(GeneratedEncoderProofError::LeafHasRuntimeImports { file: leaf_path.as_str().to_string() });
                    }
                }
                Statement::ExportDeclaration(exp) => {
                    let Declaration::FunctionDeclaration(f) = &exp.declaration else {
                        return Err(GeneratedEncoderProofError::LeafHasExtraStatements { file: leaf_path.as_str().to_string() });
                    };
                    if helper_fn.is_some() {
                        return Err(GeneratedEncoderProofError::LeafHasExtraStatements { file: leaf_path.as_str().to_string() });
                    }
                    helper_fn = Some(f.as_ref());
                }
                Statement::ExportFromDeclaration(_) | Statement::ExportAllDeclaration(_) => {
                    return Err(GeneratedEncoderProofError::LeafHasRuntimeImports { file: leaf_path.as_str().to_string() });
                }
                _ => {
                    return Err(GeneratedEncoderProofError::LeafHasExtraStatements { file: leaf_path.as_str().to_string() });
                }
            }
        }

        let func = helper_fn.ok_or_else(|| GeneratedEncoderProofError::OutsideHelperGrammar {
            file: leaf_path.as_str().to_string(),
            reason: "missing exported helper function".to_string(),
        })?;
        analyze_leaf_function(leaf_path, leaf_text, func)
    });

    res.ok_or_else(|| GeneratedEncoderProofError::ParseFailed(leaf_path.as_str().to_string()))?
}

fn analyze_leaf_function(
    leaf_path: &RepoPath,
    leaf_text: &str,
    func: &AstFunction<'_>,
) -> Result<ParsedLeafHelper, GeneratedEncoderProofError> {
    let err = |reason: &str| GeneratedEncoderProofError::OutsideHelperGrammar {
        file: leaf_path.as_str().to_string(),
        reason: reason.to_string(),
    };
    if func.r#async || func.generator || func.params.items.len() != 1 {
        return Err(err("helper must be synchronous with one destructured options parameter"));
    }
    let fn_name = func.id.as_ref().ok_or_else(|| err("helper must be named"))?.name.to_string();

    // Extract destructured parameter names `{ tag, set, keys, column, generate }`.
    let BindingPattern::ObjectPattern(obj_pat) = &func.params.items[0].pattern else {
        return Err(err("helper parameter must be an object pattern"));
    };
    if obj_pat.properties.len() != 5 {
        return Err(err("helper options must have exactly 5 fields"));
    }
    let names: Vec<String> =
        obj_pat.properties.iter().filter_map(|p| p.value.get_binding_identifier().map(|b| b.name.to_string())).collect();
    if names.len() != 5 {
        return Err(err("helper options must bind simple identifiers"));
    }
    let (tag_param, set_param, keys_param, column_param, generate_param) =
        (names[0].clone(), names[1].clone(), names[2].clone(), names[3].clone(), names[4].clone());

    let body = func.body.as_ref().ok_or_else(|| err("helper has no body"))?;
    if body.statements.len() != 3 {
        return Err(err("helper body must contain only filter, setSize, and return sql.join(...)"));
    }

    // Statement 0: `const <colNames> = keys.filter((<k>) => !!<set>[<k>] || column(<k>)?.<hook> !== undefined);`
    let (col_names_var, key_var, hook_prop) = parse_leaf_filter_stmt(&body.statements[0], &keys_param, &set_param, &column_param)
        .ok_or_else(|| err("statement 0 must filter keys before generating"))?;

    // Statement 1: `const <setSize> = <colNames>.length;`
    let set_size_var =
        parse_length_stmt(&body.statements[1], &col_names_var).ok_or_else(|| err("statement 1 must bind filtered length"))?;

    // Statement 2: `return <tag>.join(<colNames>.flatMap((<k>, <i>) => { ... }));`
    let Statement::ReturnStatement(ret) = &body.statements[2] else {
        return Err(err("statement 2 must return sql.join(...)"));
    };
    let ret_arg = ret.argument.as_ref().ok_or_else(|| err("return must have argument"))?;
    let (col_var, idx_var, val_var, res_var, param_method, bound, separator) =
        parse_leaf_join_return(ret_arg, &tag_param, &col_names_var, &set_param, &column_param, &generate_param, &key_var, &set_size_var)
            .ok_or_else(|| err("return statement violates strict nullish encoder + separator contract"))?;

    let body_src = leaf_text.get(body.span.start as usize..body.span.end as usize).ok_or_else(|| err("invalid body span"))?;
    let normalized_skeleton = normalize_assignment_skeleton(
        body_src,
        &SkeletonVars {
            cols_expr: &keys_param,
            is_leaf: true,
            tag: &tag_param,
            set: &set_param,
            key: &key_var,
            col: &col_var,
            col_names: &col_names_var,
            set_size: &set_size_var,
            idx: &idx_var,
            val: &val_var,
            res: &res_var,
            hook: &hook_prop,
            param_method: &param_method,
            column_fn: &column_param,
            generate_fn: &generate_param,
        },
    )
    .ok_or_else(|| err("failed to normalize helper skeleton"))?;

    Ok(ParsedLeafHelper {
        fn_name,
        tag_param,
        set_param,
        keys_param,
        column_param,
        generate_param,
        key_var,
        col_var,
        hook_prop,
        param_method,
        op: AssignmentOp { bound, separator },
        normalized_skeleton,
    })
}

fn parse_leaf_filter_stmt(stmt: &Statement<'_>, keys_param: &str, set_param: &str, column_param: &str) -> Option<(String, String, String)> {
    let Statement::VariableDeclaration(vd) = stmt else { return None };
    let decl = vd.declarations.first()?;
    let col_names = decl.id.get_binding_identifier()?.name.to_string();
    let Expression::CallExpression(filter_call) = unwrap_ts(decl.init.as_ref()?) else { return None };
    let Expression::StaticMemberExpression(mem) = unwrap_ts(&filter_call.callee) else { return None };
    if ident(&mem.object) != Some(keys_param) || mem.property.name.as_str() != "filter" {
        return None;
    }
    let Expression::ArrowFunctionExpression(arrow) = unwrap_ts(filter_call.arguments.first()?.as_expression()?) else {
        return None;
    };
    let key_var = arrow.params.items.first()?.pattern.get_binding_identifier()?.name.to_string();
    let expr = arrow_expr(arrow)?;
    let Expression::LogicalExpression(log) = unwrap_ts(expr) else { return None };
    if log.operator != LogicalOperator::Or {
        return None;
    }
    if !is_double_bang_index(&log.left, set_param, &key_var) {
        return None;
    }
    // `column(colName)?.onUpdateFn !== undefined`
    let Expression::BinaryExpression(bin) = unwrap_ts(&log.right) else { return None };
    if bin.operator != BinaryOperator::StrictInequality || ident(&bin.right) != Some("undefined") {
        return None;
    }
    let (obj, hook_prop) = static_mem(&bin.left)?;
    let Expression::CallExpression(col_call) = unwrap_ts(obj) else { return None };
    if ident(&col_call.callee) != Some(column_param)
        || col_call.arguments.len() != 1
        || col_call.arguments[0].as_expression().and_then(ident) != Some(key_var.as_str())
    {
        return None;
    }
    Some((col_names, key_var, hook_prop.to_string()))
}

fn parse_length_stmt(stmt: &Statement<'_>, col_names_var: &str) -> Option<String> {
    let Statement::VariableDeclaration(vd) = stmt else { return None };
    let decl = vd.declarations.first()?;
    let size_var = decl.id.get_binding_identifier()?.name.to_string();
    let (obj, prop) = static_mem(decl.init.as_ref()?)?;
    (ident(obj) == Some(col_names_var) && prop == "length").then_some(size_var)
}

#[allow(clippy::too_many_arguments)]
fn parse_leaf_join_return(
    ret_expr: &Expression<'_>,
    tag_param: &str,
    col_names_var: &str,
    set_param: &str,
    column_param: &str,
    generate_param: &str,
    expected_key_var: &str,
    set_size_var: &str,
) -> Option<(String, String, String, String, String, bool, String)> {
    let Expression::CallExpression(join_call) = unwrap_ts(ret_expr) else { return None };
    let (tag_obj, join_m) = static_mem(&join_call.callee)?;
    if ident(tag_obj) != Some(tag_param) || join_m != "join" {
        return None;
    }
    let Expression::CallExpression(flat_call) = unwrap_ts(join_call.arguments.first()?.as_expression()?) else { return None };
    let (arr_obj, flat_m) = static_mem(&flat_call.callee)?;
    if ident(arr_obj) != Some(col_names_var) || flat_m != "flatMap" {
        return None;
    }
    let Expression::ArrowFunctionExpression(arrow) = unwrap_ts(flat_call.arguments.first()?.as_expression()?) else { return None };
    let key_var = arrow.params.items.first()?.pattern.get_binding_identifier()?.name.to_string();
    let idx_var = arrow.params.items.get(1)?.pattern.get_binding_identifier()?.name.to_string();
    if key_var != expected_key_var {
        return None;
    }
    let ArrowFunctionBody::FunctionBody(cb_body) = &arrow.body else { return None };
    let stmts = &cb_body.statements;
    if stmts.len() != 6 {
        return None;
    }

    // 0: `const col = column(colName);`
    let Statement::VariableDeclaration(vd0) = &stmts[0] else { return None };
    let col_var = vd0.declarations.first()?.id.get_binding_identifier()?.name.to_string();
    let Expression::CallExpression(col_call) = unwrap_ts(vd0.declarations.first()?.init.as_ref()?) else { return None };
    if ident(&col_call.callee) != Some(column_param)
        || col_call.arguments.len() != 1
        || col_call.arguments[0].as_expression().and_then(ident) != Some(key_var.as_str())
    {
        return None;
    }

    // 1: `if (!col) throw new TypeError('Missing update column');`
    let Statement::IfStatement(guard_if) = &stmts[1] else { return None };
    let Expression::UnaryExpression(not_col) = unwrap_ts(&guard_if.test) else { return None };
    if not_col.operator != oxc_ast::ast::UnaryOperator::LogicalNot || ident(&not_col.argument) != Some(col_var.as_str()) {
        return None;
    }
    if !matches!(guard_if.consequent, Statement::ThrowStatement(_)) {
        return None;
    }

    // 2: `const value = set[colName] ?? sql.param(generate(col), col);` (strict `??` required!)
    let Statement::VariableDeclaration(vd2) = &stmts[2] else { return None };
    let val_var = vd2.declarations.first()?.id.get_binding_identifier()?.name.to_string();
    let Expression::LogicalExpression(nullish) = unwrap_ts(vd2.declarations.first()?.init.as_ref()?) else { return None };
    if nullish.operator != LogicalOperator::Coalesce || !is_computed_index(&nullish.left, set_param, &key_var) {
        return None;
    }
    let Expression::CallExpression(param_call) = unwrap_ts(&nullish.right) else { return None };
    let (p_tag, param_method) = static_mem(&param_call.callee)?;
    if ident(p_tag) != Some(tag_param) {
        return None;
    }
    let Expression::CallExpression(gen_call) = unwrap_ts(param_call.arguments.first()?.as_expression()?) else { return None };
    if ident(&gen_call.callee) != Some(generate_param)
        || gen_call.arguments.len() != 1
        || gen_call.arguments[0].as_expression().and_then(ident) != Some(col_var.as_str())
    {
        return None;
    }
    let bound = match param_call.arguments.len() {
        1 => false,
        2 => param_call.arguments[1].as_expression().and_then(ident) == Some(col_var.as_str()),
        _ => return None,
    };

    // 3: `const res = sql`${sql.identifier(col.name)} = ${value}`;`
    let Statement::VariableDeclaration(vd3) = &stmts[3] else { return None };
    let res_var = vd3.declarations.first()?.id.get_binding_identifier()?.name.to_string();
    let Expression::TaggedTemplateExpression(tt) = unwrap_ts(vd3.declarations.first()?.init.as_ref()?) else { return None };
    if ident(&tt.tag) != Some(tag_param) || tt.quasi.expressions.len() != 2 || ident(&tt.quasi.expressions[1]) != Some(val_var.as_str()) {
        return None;
    }

    // 4: `if (i < setSize - 1) { return [res, sql.raw('<sep>')]; }`
    let Statement::IfStatement(sep_if) = &stmts[4] else { return None };
    let Expression::BinaryExpression(cmp) = unwrap_ts(&sep_if.test) else { return None };
    if cmp.operator != BinaryOperator::LessThan || ident(&cmp.left) != Some(idx_var.as_str()) {
        return None;
    }
    let Expression::BinaryExpression(sub) = unwrap_ts(&cmp.right) else { return None };
    if sub.operator != BinaryOperator::Subtraction || ident(&sub.left) != Some(set_size_var) {
        return None;
    }
    let sep = extract_sep_from_branch(&sep_if.consequent, &res_var, tag_param)?;

    // 5: `return [res];`
    let Statement::ReturnStatement(final_ret) = &stmts[5] else { return None };
    let Expression::ArrayExpression(arr) = unwrap_ts(final_ret.argument.as_ref()?) else { return None };
    if arr.elements.len() != 1 || arr.elements[0].as_expression().and_then(ident) != Some(res_var.as_str()) {
        return None;
    }

    Some((col_var, idx_var, val_var, res_var, param_method.to_string(), bound, sep))
}

fn extract_sep_from_branch(stmt: &Statement<'_>, res_var: &str, tag_param: &str) -> Option<String> {
    let ret = match stmt {
        Statement::ReturnStatement(r) => r,
        Statement::BlockStatement(b) if b.body.len() == 1 => match &b.body[0] {
            Statement::ReturnStatement(r) => r,
            _ => return None,
        },
        _ => return None,
    };
    let Expression::ArrayExpression(arr) = unwrap_ts(ret.argument.as_ref()?) else { return None };
    if arr.elements.len() != 2 || arr.elements[0].as_expression().and_then(ident) != Some(res_var) {
        return None;
    }
    let Expression::CallExpression(raw_call) = unwrap_ts(arr.elements[1].as_expression()?) else { return None };
    let (obj, m) = static_mem(&raw_call.callee)?;
    if ident(obj) != Some(tag_param) || m != "raw" || raw_call.arguments.len() != 1 {
        return None;
    }
    let Expression::StringLiteral(lit) = unwrap_ts(raw_call.arguments[0].as_expression()?) else { return None };
    lit.value.as_str().map(str::to_owned)
}

fn verify_one_caller(
    caller_path: &RepoPath,
    caller_before: &str,
    caller_after: &str,
    leaf_path: &RepoPath,
    helper: &ParsedLeafHelper,
) -> Result<(AssignmentOp, AssignmentOp), GeneratedEncoderProofError> {
    // 1. Re-parse original caller and extract its clean nullish-bound update-set builder.
    let orig = with_semantic(caller_path, caller_before, |ast, sem| {
        if detect_hazard(sem) {
            return Err(GeneratedEncoderProofError::CallerHazard { file: caller_path.as_str().to_string() });
        }
        let line_index = LineIndex::new(caller_before);
        let sites = extract_update_sites_from_ast(sem, caller_before, &line_index, None);
        let site = sites
            .into_iter()
            .find(|s| s.handling.is_clean_nullish_bound())
            .ok_or_else(|| GeneratedEncoderProofError::CallerNotCleanNullishBound { file: caller_path.as_str().to_string() })?;
        let GeneratedValueHandling::BoundWithColumnEncoder { ref param_method, fallback_op: FallbackOp::Nullish } = site.handling else {
            return Err(GeneratedEncoderProofError::CallerNotCleanNullishBound { file: caller_path.as_str().to_string() });
        };
        let sep = site
            .separator_literal
            .clone()
            .ok_or_else(|| GeneratedEncoderProofError::CallerNotCleanNullishBound { file: caller_path.as_str().to_string() })?;
        let orig_method = find_method_by_name(ast, &site.method_name)
            .ok_or_else(|| GeneratedEncoderProofError::StructuralBodyMismatch { file: caller_path.as_str().to_string() })?;
        let (col_names_var, set_size_var, idx_var, val_var, res_var) = extract_orig_loop_locals(orig_method)
            .ok_or_else(|| GeneratedEncoderProofError::StructuralBodyMismatch { file: caller_path.as_str().to_string() })?;
        let orig_body_tail = caller_before
            .get(site.cols_stmt_bytes.1 as usize..site.body_bytes.1 as usize)
            .ok_or_else(|| GeneratedEncoderProofError::ParseFailed(caller_path.as_str().to_string()))?;
        let orig_skeleton = normalize_assignment_skeleton(
            orig_body_tail,
            &SkeletonVars {
                cols_expr: &site.cols_var,
                is_leaf: false,
                tag: &site.tag_var,
                set: &site.set_param,
                key: &site.key_var,
                col: &site.col_var,
                col_names: &col_names_var,
                set_size: &set_size_var,
                idx: &idx_var,
                val: &val_var,
                res: &res_var,
                hook: &site.hook_prop,
                param_method,
                column_fn: "",
                generate_fn: "",
            },
        )
        .ok_or_else(|| GeneratedEncoderProofError::StructuralBodyMismatch { file: caller_path.as_str().to_string() })?;

        let orig_method_src = caller_before
            .get(site.method_bytes.0 as usize..site.method_bytes.1 as usize)
            .ok_or_else(|| GeneratedEncoderProofError::ParseFailed(caller_path.as_str().to_string()))?
            .to_string();
        let orig_prefix = caller_before
            .get(site.method_bytes.0 as usize..site.cols_stmt_bytes.1 as usize)
            .ok_or_else(|| GeneratedEncoderProofError::ParseFailed(caller_path.as_str().to_string()))?
            .to_string();

        Ok((site, AssignmentOp { bound: true, separator: sep }, orig_skeleton, orig_method_src, orig_prefix))
    })
    .ok_or_else(|| GeneratedEncoderProofError::ParseFailed(caller_path.as_str().to_string()))??;

    let (orig_site, orig_op, orig_skeleton, orig_method_src, orig_prefix) = orig;

    if orig_skeleton != helper.normalized_skeleton {
        return Err(GeneratedEncoderProofError::StructuralBodyMismatch { file: caller_path.as_str().to_string() });
    }

    // 2. Re-parse rewritten caller, verify its import, wrapper call, and exact original-byte recovery.
    let after_check = with_semantic(caller_path, caller_after, |ast, sem| {
        if detect_hazard(sem) {
            return Err(GeneratedEncoderProofError::CallerHazard { file: caller_path.as_str().to_string() });
        }

        let mut import_span: Option<(u32, u32)> = None;
        let mut local_helper_name: Option<String> = None;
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
                return Err(GeneratedEncoderProofError::UnnormalizedSpecifier {
                    file: caller_path.as_str().to_string(),
                    specifier: spec.to_string(),
                });
            }
            let Some(specifiers) = decl.specifiers.as_ref() else { continue };
            if specifiers.len() != 1 {
                return Err(GeneratedEncoderProofError::CallerWrapperMismatch {
                    file: caller_path.as_str().to_string(),
                    reason: "leaf import must import exactly one helper binding".to_string(),
                });
            }
            let ImportDeclarationSpecifier::ImportSpecifier(named) = &specifiers[0] else {
                return Err(GeneratedEncoderProofError::CallerWrapperMismatch {
                    file: caller_path.as_str().to_string(),
                    reason: "leaf import must be a named import".to_string(),
                });
            };
            if module_export_name(&named.imported).as_deref() != Some(helper.fn_name.as_str()) {
                return Err(GeneratedEncoderProofError::CallerWrapperMismatch {
                    file: caller_path.as_str().to_string(),
                    reason: "imported name does not match leaf helper export".to_string(),
                });
            }
            import_span = Some((decl.span.start, decl.span.end));
            local_helper_name = Some(named.local.name.to_string());
        }

        let (imp_span, local_helper) = match (import_span, local_helper_name) {
            (Some(sp), Some(name)) => (sp, name),
            _ => {
                return Err(GeneratedEncoderProofError::MissingCallerImport {
                    file: caller_path.as_str().to_string(),
                    leaf: leaf_path.as_str().to_string(),
                });
            }
        };

        let rewritten_method =
            find_method_by_name(ast, &orig_site.method_name).ok_or_else(|| GeneratedEncoderProofError::CallerWrapperMismatch {
                file: caller_path.as_str().to_string(),
                reason: format!("method `{}` missing after rewrite", orig_site.method_name),
            })?;
        verify_caller_wrapper_method(caller_path, caller_after, rewritten_method, &orig_site, &orig_prefix, helper, &local_helper)?;

        // Original-byte recovery: restoring the rewritten method and deleting the single import line
        // must match `caller_before` byte-for-byte.
        let mut restored = caller_after.to_string();
        let m_start = rewritten_method.span.start as usize;
        let m_end = rewritten_method.span.end as usize;
        restored.replace_range(m_start..m_end, &orig_method_src);
        let recovered = remove_import_line(&restored, imp_span)?;
        if recovered != caller_before {
            return Err(GeneratedEncoderProofError::OriginalBytesNotRecovered { file: caller_path.as_str().to_string() });
        }
        Ok(())
    })
    .ok_or_else(|| GeneratedEncoderProofError::ParseFailed(caller_path.as_str().to_string()))?;

    after_check?;
    Ok((orig_op, helper.op.clone()))
}

fn find_method_by_name<'a>(ast: &'a AstProgram<'a>, name: &str) -> Option<&'a MethodDefinition<'a>> {
    for stmt in &ast.body {
        let class = match stmt {
            Statement::ClassDeclaration(c) => Some(c.as_ref()),
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::ClassDeclaration(c) => Some(c.as_ref()),
                _ => None,
            },
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                oxc_ast::ast::ExportDefaultDeclarationKind::ClassDeclaration(c) => Some(c.as_ref()),
                _ => None,
            },
            _ => None,
        };
        if let Some(c) = class {
            for elem in &c.body.body {
                if let ClassElement::MethodDefinition(m) = elem
                    && m.kind == MethodDefinitionKind::Method
                    && m.key.static_name().is_some_and(|s| s == name)
                {
                    return Some(m);
                }
            }
        }
    }
    None
}

fn verify_caller_wrapper_method(
    caller_path: &RepoPath,
    caller_after: &str,
    method: &MethodDefinition<'_>,
    orig_site: &crate::model::GeneratedUpdateSite,
    orig_prefix: &str,
    helper: &ParsedLeafHelper,
    local_helper: &str,
) -> Result<(), GeneratedEncoderProofError> {
    let err = |reason: &str| GeneratedEncoderProofError::CallerWrapperMismatch {
        file: caller_path.as_str().to_string(),
        reason: reason.to_string(),
    };
    let body = method.value.body.as_ref().ok_or_else(|| err("rewritten method has no body"))?;
    if body.statements.len() != 3 {
        return Err(err("rewritten method must have 3 statements: cols, keys, return helper(...)"));
    }

    // Prefix up to end of statement 0 must match original signature + cols lookup byte-for-byte.
    let prefix_after =
        caller_after.get(method.span.start as usize..body.statements[0].span().end as usize).ok_or_else(|| err("invalid prefix span"))?;
    if prefix_after != orig_prefix {
        return Err(err("method signature or column lookup prefix changed"));
    }

    // Statement 1: `const keys = Object.keys(<cols>);`
    let Statement::VariableDeclaration(vd1) = &body.statements[1] else {
        return Err(err("statement 1 must bind keys"));
    };
    let keys_var = vd1
        .declarations
        .first()
        .and_then(|d| d.id.get_binding_identifier())
        .map(|b| b.name.as_str())
        .ok_or_else(|| err("invalid keys binding"))?;
    let Expression::CallExpression(ok_call) = unwrap_ts(vd1.declarations[0].init.as_ref().ok_or_else(|| err("missing keys init"))?) else {
        return Err(err("keys must call Object.keys(cols)"));
    };
    let Some((ok_obj, ok_m)) = static_mem(&ok_call.callee) else {
        return Err(err("keys must call Object.keys(cols)"));
    };
    if ident(ok_obj) != Some("Object")
        || ok_m != "keys"
        || ok_call.arguments.len() != 1
        || ok_call.arguments[0].as_expression().and_then(ident) != Some(orig_site.cols_var.as_str())
    {
        return Err(err("keys must call Object.keys(cols)"));
    }

    // Statement 2: `return <local_helper>({ <tag>, <set>, keys, column(k) { return <cols>[k]; }, generate(t) { return t.<hook>?.(); } });`
    let Statement::ReturnStatement(ret) = &body.statements[2] else {
        return Err(err("statement 2 must return helper call"));
    };
    let Expression::CallExpression(call) = unwrap_ts(ret.argument.as_ref().ok_or_else(|| err("empty return"))?) else {
        return Err(err("return must call helper"));
    };
    if ident(&call.callee) != Some(local_helper) || call.arguments.len() != 1 {
        return Err(err("helper callee or argument count mismatch"));
    }
    let Expression::ObjectExpression(arg_obj) = unwrap_ts(call.arguments[0].as_expression().ok_or_else(|| err("non-expr arg"))?) else {
        return Err(err("helper argument must be an object literal"));
    };
    if arg_obj.properties.len() != 5 {
        return Err(err("helper argument object must have 5 properties"));
    }

    let mut seen_tag = false;
    let mut seen_set = false;
    let mut seen_keys = false;
    let mut seen_column = false;
    let mut seen_generate = false;

    for prop in &arg_obj.properties {
        match prop {
            ObjectPropertyKind::ObjectProperty(op) => {
                let Some(k) = op.key.static_name().and_then(|s| s.as_str().map(str::to_owned)) else {
                    return Err(err("dynamic property key disallowed"));
                };
                if k == helper.tag_param && ident(&op.value) == Some(orig_site.tag_var.as_str()) {
                    seen_tag = true;
                } else if k == helper.set_param && ident(&op.value) == Some(orig_site.set_param.as_str()) {
                    seen_set = true;
                } else if k == helper.keys_param && ident(&op.value) == Some(keys_var) {
                    seen_keys = true;
                } else if k == helper.column_param && is_column_reader_fn(&op.value, &orig_site.cols_var) {
                    seen_column = true;
                } else if k == helper.generate_param && is_receiver_preserving_generator(&op.value, &orig_site.hook_prop) {
                    seen_generate = true;
                } else {
                    return Err(err("unexpected or altered helper option property"));
                }
            }
            ObjectPropertyKind::MethodProperty(m) => {
                let Some(k) = m.key.static_name().and_then(|s| s.as_str().map(str::to_owned)) else {
                    return Err(err("dynamic method key disallowed"));
                };
                if k == helper.column_param && is_column_reader_fn_body(&m.value, &orig_site.cols_var) {
                    seen_column = true;
                } else if k == helper.generate_param && is_receiver_preserving_generator_body(&m.value, &orig_site.hook_prop) {
                    seen_generate = true;
                } else {
                    return Err(err("unexpected or altered helper option method"));
                }
            }
            ObjectPropertyKind::SpreadProperty(_) => {
                return Err(err("spread properties disallowed in helper call"));
            }
        }
    }

    if !(seen_tag && seen_set && seen_keys && seen_column && seen_generate) {
        return Err(err("missing required helper option property"));
    }
    Ok(())
}

fn is_column_reader_fn_body(f: &AstFunction<'_>, cols_var: &str) -> bool {
    let Some(p_name) = f.params.items.first().and_then(|p| p.pattern.get_binding_identifier()).map(|b| b.name.as_str()) else {
        return false;
    };
    let Some(body) = f.body.as_ref().filter(|b| b.statements.len() == 1) else { return false };
    let Statement::ReturnStatement(r) = &body.statements[0] else { return false };
    r.argument.as_ref().is_some_and(|e| is_computed_index(e, cols_var, p_name))
}

fn is_column_reader_fn(expr: &Expression<'_>, cols_var: &str) -> bool {
    match unwrap_ts(expr) {
        Expression::FunctionExpression(f) => is_column_reader_fn_body(f, cols_var),
        Expression::ArrowFunctionExpression(a) => {
            let Some(p_name) = a.params.items.first().and_then(|p| p.pattern.get_binding_identifier()).map(|b| b.name.as_str()) else {
                return false;
            };
            arrow_expr(a).is_some_and(|e| is_computed_index(e, cols_var, p_name))
        }
        _ => false,
    }
}

fn is_receiver_preserving_generator_body(f: &AstFunction<'_>, hook_prop: &str) -> bool {
    let Some(p_name) = f.params.items.first().and_then(|p| p.pattern.get_binding_identifier()).map(|b| b.name.as_str()) else {
        return false;
    };
    let Some(body) = f.body.as_ref().filter(|b| b.statements.len() == 1) else { return false };
    let Statement::ReturnStatement(r) = &body.statements[0] else { return false };
    r.argument.as_ref().is_some_and(|e| expr_is_receiver_hook_call(e, p_name, hook_prop))
}

fn is_receiver_preserving_generator(expr: &Expression<'_>, hook_prop: &str) -> bool {
    match unwrap_ts(expr) {
        Expression::FunctionExpression(f) => is_receiver_preserving_generator_body(f, hook_prop),
        Expression::ArrowFunctionExpression(a) => {
            let Some(p_name) = a.params.items.first().and_then(|p| p.pattern.get_binding_identifier()).map(|b| b.name.as_str()) else {
                return false;
            };
            arrow_expr(a).is_some_and(|e| expr_is_receiver_hook_call(e, p_name, hook_prop))
        }
        _ => false,
    }
}

fn expr_is_receiver_hook_call(ret_expr: &Expression<'_>, p_name: &str, hook_prop: &str) -> bool {
    match unwrap_ts(ret_expr) {
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::CallExpression(call) => {
                call.arguments.is_empty() && static_mem(&call.callee).is_some_and(|(o, m)| ident(o) == Some(p_name) && m == hook_prop)
            }
            _ => false,
        },
        Expression::CallExpression(call) => {
            call.arguments.is_empty() && static_mem(&call.callee).is_some_and(|(o, m)| ident(o) == Some(p_name) && m == hook_prop)
        }
        _ => false,
    }
}

fn extract_orig_loop_locals(method: &MethodDefinition<'_>) -> Option<(String, String, String, String, String)> {
    let body = method.value.body.as_ref()?;
    if body.statements.len() != 4 {
        return None;
    }
    let Statement::VariableDeclaration(vd_names) = &body.statements[1] else { return None };
    let col_names = vd_names.declarations.first()?.id.get_binding_identifier()?.name.to_string();

    let Statement::VariableDeclaration(vd_size) = &body.statements[2] else { return None };
    let set_size = vd_size.declarations.first()?.id.get_binding_identifier()?.name.to_string();

    let Statement::ReturnStatement(ret) = &body.statements[3] else { return None };
    let Expression::CallExpression(join_call) = unwrap_ts(ret.argument.as_ref()?) else { return None };
    let Expression::CallExpression(flat_call) = unwrap_ts(join_call.arguments.first()?.as_expression()?) else { return None };
    let Expression::ArrowFunctionExpression(arrow) = unwrap_ts(flat_call.arguments.first()?.as_expression()?) else { return None };
    let idx = arrow.params.items.get(1)?.pattern.get_binding_identifier()?.name.to_string();
    let ArrowFunctionBody::FunctionBody(cb_body) = &arrow.body else { return None };
    let stmts = &cb_body.statements;
    if stmts.len() != 5 {
        return None;
    }
    let Statement::VariableDeclaration(vd_val) = &stmts[1] else { return None };
    let val = vd_val.declarations.first()?.id.get_binding_identifier()?.name.to_string();
    let Statement::VariableDeclaration(vd_res) = &stmts[2] else { return None };
    let res = vd_res.declarations.first()?.id.get_binding_identifier()?.name.to_string();
    Some((col_names, set_size, idx, val, res))
}

struct SkeletonVars<'a> {
    cols_expr: &'a str,
    is_leaf: bool,
    tag: &'a str,
    set: &'a str,
    key: &'a str,
    col: &'a str,
    col_names: &'a str,
    set_size: &'a str,
    idx: &'a str,
    val: &'a str,
    res: &'a str,
    hook: &'a str,
    param_method: &'a str,
    column_fn: &'a str,
    generate_fn: &'a str,
}

/// Normalize both the original caller tail and the leaf helper body into a canonical structural
/// form with the encoder argument and separator literal factored out into `AssignmentOp`.
fn normalize_assignment_skeleton(raw: &str, v: &SkeletonVars<'_>) -> Option<String> {
    let mut s = raw.trim().to_string();
    if let Some(stripped) = s.strip_prefix('{') {
        s = stripped.to_string();
    }
    if let Some(stripped) = s.strip_suffix('}') {
        s = stripped.to_string();
    }

    if v.is_leaf {
        // Discharge the unreachable missing-column guard and inline the caller adapters.
        s = s.replace(&format!("if (!{}) throw new TypeError('Missing update column');", v.col), "");
        s = s.replace(&format!("if (!{}) throw new TypeError(\"Missing update column\");", v.col), "");
        s = s.replace(&format!("if (!{}) throw new TypeError('Missing update column')", v.col), "");
        s = s.replace(&format!("if (!{}) throw new TypeError(\"Missing update column\")", v.col), "");
        s = s.replace(&format!("{}.filter(", v.cols_expr), "KEYS.filter(");
        s = s.replace(&format!("{}({})?.", v.column_fn, v.key), "COLS[KEY]?.");
        s = s.replace(&format!("{}({})", v.column_fn, v.key), "COLS[KEY]");
        s = s.replace(&format!("{}({})", v.generate_fn, v.col), "GEN()");
    } else {
        s = s.replace(&format!("Object.keys({}).filter(", v.cols_expr), "KEYS.filter(");
        s = s.replace(&format!("{}[{}]?.", v.cols_expr, v.key), "COLS[KEY]?.");
        s = s.replace(&format!("{}[{}]!", v.cols_expr, v.key), "COLS[KEY]");
        s = s.replace(&format!("{}[{}]", v.cols_expr, v.key), "COLS[KEY]");
        s = s.replace(&format!("{}.{}!()", v.col, v.hook), "GEN()");
        s = s.replace(&format!("{}.{}?.()", v.col, v.hook), "GEN()");
        s = s.replace(&format!("{}.{}()", v.col, v.hook), "GEN()");
    }

    // Factor out the encoder argument (`.param(GEN(), col)` or `.param(GEN())`) and separator literal (`.raw('...')`).
    let param_with_enc = format!(".{}(GEN(), {})", v.param_method, v.col);
    let param_without_enc = format!(".{}(GEN())", v.param_method);
    if s.matches(&param_with_enc).count() == 1 {
        s = s.replace(&param_with_enc, ".PARAM(GEN(), ENC)");
    } else if s.matches(&param_without_enc).count() == 1 {
        s = s.replace(&param_without_enc, ".PARAM(GEN(), ENC)");
    } else {
        return None;
    }

    s = replace_single_raw_sep(&s)?;

    // Canonicalize all local/parameter/property identifiers using token boundaries.
    for (from, to) in [
        (v.col_names, "COL_NAMES"),
        (v.set_size, "SET_SIZE"),
        (v.tag, "TAG"),
        (v.set, "SET"),
        (v.key, "KEY"),
        (v.col, "COL"),
        (v.idx, "IDX"),
        (v.val, "VAL"),
        (v.res, "RES"),
        (v.hook, "HOOK"),
    ] {
        s = replace_ident(&s, from, to);
    }

    let joined: String = s.lines().map(|l| l.trim().trim_end_matches(';')).filter(|l| !l.is_empty()).collect::<Vec<_>>().join(" ");
    let canonical = joined.split_whitespace().collect::<Vec<_>>().join(" ").replace("( ", "(").replace(" )", ")");
    Some(canonical)
}

fn replace_ident(input: &str, from: &str, to: &str) -> String {
    if from.is_empty() || from == to {
        return input.to_string();
    }
    let bytes = input.as_bytes();
    let fbytes = from.as_bytes();
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'$';
    let mut out = String::with_capacity(input.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if i + fbytes.len() <= bytes.len() && &bytes[i..i + fbytes.len()] == fbytes {
            let left_ok = i == 0 || !is_id(bytes[i - 1]);
            let right_ok = i + fbytes.len() == bytes.len() || !is_id(bytes[i + fbytes.len()]);
            if left_ok && right_ok {
                out.push_str(to);
                i += fbytes.len();
                continue;
            }
        }
        let ch = input[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn replace_single_raw_sep(s: &str) -> Option<String> {
    let needle = ".raw(";
    let idx = s.find(needle)?;
    if s[idx + needle.len()..].contains(needle) {
        return None;
    }
    let after = &s[idx + needle.len()..];
    let quote = after.chars().next().filter(|&c| c == '\'' || c == '"')?;
    let rest = &after[1..];
    let end_q = rest.find(quote)?;
    let after_q = &rest[end_q + 1..];
    if !after_q.starts_with(')') {
        return None;
    }
    let full_end = idx + needle.len() + 1 + end_q + 2;
    Some(format!("{}.raw(SEP){}", &s[..idx], &s[full_end..]))
}

fn verify_build_script_skip_only(
    build_path: &RepoPath,
    build_before: &str,
    build_after: &str,
    path_param: &str,
    acc_param: &str,
    rel_to_pkg: &str,
) -> Result<(), GeneratedEncoderProofError> {
    let nl = newline(build_before);
    let mut found_removed: Option<String> = None;
    for q in ['\'', '"'] {
        for semi in [";", ""] {
            let needle_core = format!("if ({path_param} === {q}{rel_to_pkg}{q}) return {acc_param}{semi}");
            if let Some(pos) = build_after.find(&needle_core) {
                let line_start = build_after[..pos].rfind('\n').map_or(0, |i| i + 1);
                let nl_start = if line_start >= nl.len() && &build_after[line_start - nl.len()..line_start] == nl {
                    line_start - nl.len()
                } else {
                    line_start
                };
                let line_end = pos + needle_core.len();
                let mut candidate = String::with_capacity(build_after.len());
                candidate.push_str(&build_after[..nl_start]);
                candidate.push_str(&build_after[line_end..]);
                if candidate == build_before {
                    found_removed = Some(candidate);
                    break;
                }
            }
        }
        if found_removed.is_some() {
            break;
        }
    }
    if found_removed.is_none() {
        return Err(GeneratedEncoderProofError::ExportReducerBytesNotRecovered { file: build_path.as_str().to_string() });
    }
    Ok(())
}

fn find_package_export_reducer(program: &Program, pkg_dir: &str) -> Option<(FileId, usize)> {
    for (file, facts) in program.files.iter().enumerate() {
        if !facts.parsed || facts.generated_encoder.export_reducers.is_empty() {
            continue;
        }
        let file_pkg = program.workspace.package_of(&facts.path).map_or("", |p| p.dir.as_str());
        if file_pkg == pkg_dir {
            return Some((file, 0));
        }
    }
    None
}

fn collect_package_src_ts_entries(program: &Program, pkg_dir: &str) -> Vec<String> {
    let mut entries: Vec<String> = program
        .snapshot
        .paths()
        .iter()
        .filter_map(|p| {
            let rel = path_relative_to_pkg(pkg_dir, p);
            if rel.starts_with("src/") && rel.ends_with(".ts") && !rel.ends_with(".d.ts") { Some(rel) } else { None }
        })
        .collect();
    entries.sort();
    entries
}

fn path_relative_to_pkg(pkg_dir: &str, path: &RepoPath) -> String {
    if pkg_dir.is_empty() {
        path.as_str().to_string()
    } else {
        path.as_str().strip_prefix(pkg_dir).and_then(|s| s.strip_prefix('/')).unwrap_or(path.as_str()).to_string()
    }
}

fn remove_import_line(text: &str, imp_span: (u32, u32)) -> Result<String, GeneratedEncoderProofError> {
    let start = imp_span.0 as usize;
    let end = imp_span.1 as usize;
    if end > text.len() {
        return Err(GeneratedEncoderProofError::OriginalBytesNotRecovered { file: "<caller>".to_string() });
    }
    let nl = newline(text);
    // Prefer removing the preceding newline when the import was appended after an existing import,
    // or the trailing newline when inserted at the top of the file.
    if start >= nl.len() && &text[start - nl.len()..start] == nl {
        let mut out = String::with_capacity(text.len());
        out.push_str(&text[..start - nl.len()]);
        out.push_str(&text[end..]);
        return Ok(out);
    }
    if text[end..].starts_with(nl) {
        let mut out = String::with_capacity(text.len());
        out.push_str(&text[..start]);
        out.push_str(&text[end + nl.len()..]);
        return Ok(out);
    }
    let mut out = String::with_capacity(text.len());
    out.push_str(&text[..start]);
    out.push_str(&text[end..]);
    Ok(out)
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

fn ident<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match unwrap_ts(expr) {
        Expression::Identifier(id) => Some(id.name.as_str()),
        _ => None,
    }
}

fn static_mem<'a>(expr: &'a Expression<'a>) -> Option<(&'a Expression<'a>, &'a str)> {
    match unwrap_ts(expr) {
        Expression::StaticMemberExpression(m) => Some((&m.object, m.property.name.as_str())),
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::StaticMemberExpression(m) => Some((&m.object, m.property.name.as_str())),
            _ => None,
        },
        _ => None,
    }
}

fn is_computed_index(expr: &Expression<'_>, obj: &str, key: &str) -> bool {
    match unwrap_ts(expr) {
        Expression::ComputedMemberExpression(m) => ident(&m.object) == Some(obj) && ident(&m.expression) == Some(key),
        _ => false,
    }
}

fn is_double_bang_index(expr: &Expression<'_>, obj: &str, key: &str) -> bool {
    match unwrap_ts(expr) {
        Expression::UnaryExpression(u) if u.operator == oxc_ast::ast::UnaryOperator::LogicalNot => {
            if let Expression::UnaryExpression(inner) = unwrap_ts(&u.argument)
                && inner.operator == oxc_ast::ast::UnaryOperator::LogicalNot
            {
                return is_computed_index(&inner.argument, obj, key);
            }
            false
        }
        _ => false,
    }
}

fn arrow_expr<'a>(arrow: &'a oxc_ast::ast::ArrowFunctionExpression<'a>) -> Option<&'a Expression<'a>> {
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
