//! Multi-file behavior-preserving AST synthesizer and completely independent symbolic
//! trace-equivalence oracle for `repeated-response-encoding`.
//!
//! Strictly separates behavioral fixes from equivalence refactors: refuses consolidation
//! whenever ANY site strips leading UTF-8 BOM (`total_bom_failures > 0`). When all sites
//! already preserve UTF-8 BOM (`ignoreBOM: true`), consolidates the primary package's shared
//! non-stateful media regexes and synchronous `chooseEncoder` into a private zero-import leaf
//! (`body-encoding.ts`), updates standalone single-file package siblings with a local nullable
//! decoder before their single `await` (zero cross-package imports), and verifies every
//! candidate and composed overlay with an independent symbolic trace-equivalence prover
//! directly from the final materialized bytes.

use super::{
    RewriteCandidate, TextReplacement, apply_edits, contains_ident, header_insert_offset, newline, statement_deletion_bounds, with_semantic,
};
use crate::config::{Filters, Policy};
use crate::front::FilePolicy;
use crate::front::index_policy::unwrap_parens;
use crate::front::local::{Cx, LineIndex, prototype_pollution_key};
use crate::front::response_encoding::{
    detect_hazard, extract_header_reads_in_fn, extract_media_regexes, extract_sites_from_ast, match_await_array_buffer,
    parse_text_decoder_new,
};
use crate::model::{
    EncoderBranchForm, FileId, FileKind, JsxRuntime, MAX_RESPONSE_ENCODING_HANDLERS, Program, RegexSpec, RepoPath, ResponseEncodingSite,
    TextDecodeMode, expand_caller_trace, find_bom_disagreement,
};
use crate::plan::patch::Patch;
use crate::rules::response_encoding::{ResponseEncodingGroup, ResponseEncodingMember, detect, package_dir};
use crate::workspace::join;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Declaration, Expression, Function as AstFunction, ImportDeclarationSpecifier, ImportOrExportKind, ModuleExportName,
    Program as AstProgram, Statement, VariableDeclarationKind,
};
use oxc_semantic::{NodeId, Semantic, SymbolId};
use oxc_span::GetSpan;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// Output of `synthesize_response_encoding_plan`: caller rewrites plus the created private leaf.
#[derive(Clone, Debug)]
pub struct ResponseEncodingPlan {
    pub candidate: RewriteCandidate,
    pub created_file: (RepoPath, String),
}

/// Detailed rejection reason returned by the independent symbolic trace-equivalence oracle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResponseEncodingProofError {
    ParseFailed(String),
    TooFewCallers { actual: usize },
    LeafHasImports { file: String },
    LeafHazard { file: String },
    LeafAsyncBoundary { file: String, function: String },
    OutsideHelperGrammar { file: String, function: String },
    CallerHazard { file: String },
    CallerOriginalStripsBom { file: String, failures: usize },
    MissingCallerImport { file: String, leaf: String },
    CrossPackageImport { file: String, specifier: String },
    UnknownImportedSymbol { file: String, export_name: String },
    UnnormalizedSpecifier { file: String, specifier: String },
    CallerUnsupportedUse { file: String, binding: String },
    CallerSiteCountMismatch { file: String, expected: usize, actual: usize },
    HeaderReadOrderChanged { file: String, expected: Vec<String>, actual: Vec<String> },
    RegexMismatch { file: String },
    ExtraAwaitBoundary { file: String },
    CallerContextChanged { file: String },
    DiagnosticMasked { file: String, rule: String, before: usize, after: usize },
    BehaviorMismatch { file: String, function: String, mismatches: usize, total_words: usize, first_witness_hex: String },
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
/// BOM-preserving (`0` BOM failures) `repeated-response-encoding` family.
///
/// Refuses immediately if ANY site strips leading UTF-8 BOM (`total_bom_failures > 0`).
pub fn synthesize_response_encoding_plan(program: &Program, group: &ResponseEncodingGroup) -> Option<ResponseEncodingPlan> {
    if group.total_bom_failures > 0 {
        return None;
    }
    let leaf_path = group.leaf_path.as_ref()?;
    let primary_files: BTreeSet<FileId> = group.primary_members.iter().map(|m| m.file).collect();
    if primary_files.len() < 2 || primary_files.len() > MAX_RESPONSE_ENCODING_HANDLERS {
        return None;
    }

    for m in group.all_members() {
        let site = &program.files[m.file].response_encoding.sites[m.site_index];
        if !site.decode_mode.preserves_utf8_bom() || site.bom_check.stripped_bom > 0 {
            return None;
        }
    }

    let primary_first = group.primary_members.first()?;
    let primary_text = program.snapshot.text(&program.files[primary_first.file].path)?;
    let primary_style = FileStyle::detect(primary_text, program, primary_first.file, &primary_files, &group.package_dir);
    let is_ts = matches!(leaf_path.as_str().rsplit('.').next(), Some("ts" | "tsx" | "mts" | "cts"));
    let leaf_text = render_leaf_module(&group.shared_regexes, is_ts, &primary_style);
    with_semantic(leaf_path, &leaf_text, |_, _| ())?;

    let shared_by_spec: BTreeMap<&RegexSpec, &str> = group.shared_regexes.iter().map(|(n, s)| (s, n.as_str())).collect();

    let mut primary_by_file: BTreeMap<FileId, Vec<&ResponseEncodingMember>> = BTreeMap::new();
    for m in &group.primary_members {
        primary_by_file.entry(m.file).or_default().push(m);
    }
    let mut sibling_by_file: BTreeMap<FileId, Vec<&ResponseEncodingMember>> = BTreeMap::new();
    for m in &group.sibling_members {
        sibling_by_file.entry(m.file).or_default().push(m);
    }

    let mut final_edits: Vec<TextReplacement> = Vec::new();
    let mut primary_after: BTreeMap<FileId, Arc<str>> = BTreeMap::new();
    let mut sibling_after: BTreeMap<FileId, Arc<str>> = BTreeMap::new();

    // 1. Rewrite primary-package callers to import shared regexes + `chooseEncoder` from `leaf_path`.
    for (&caller_file, file_members) in &primary_by_file {
        let caller_path = &program.files[caller_file].path;
        let caller_text = program.snapshot.text(caller_path)?;
        let style = FileStyle::detect(caller_text, program, caller_file, &primary_files, &group.package_dir);
        let import_spec = relative_specifier(caller_path, leaf_path, &style.ext_sample);
        if import_spec.contains("/./") || import_spec.contains("//") {
            return None;
        }

        let choose_local = choose_fresh_binding(caller_text, "chooseEncoder")?;
        let mut import_clauses: Vec<String> = Vec::new();
        let mut raw_edits: Vec<(u32, u32, String)> = Vec::new();
        let mut line_deletions: Vec<(u32, u32)> = Vec::new();
        let mut imported_regexes: BTreeMap<String, String> = BTreeMap::new();

        // Collect all shared regex uses in this caller (deduplicated by literal_span).
        let mut seen_rx_spans: BTreeSet<(u32, u32)> = BTreeSet::new();
        let mut rx_uses = Vec::new();
        for m in file_members {
            for rx in &program.files[caller_file].response_encoding.sites[m.site_index].regexes {
                if shared_by_spec.contains_key(&rx.spec) && seen_rx_spans.insert(rx.literal_span) {
                    rx_uses.push(rx.clone());
                }
            }
        }

        for rx in rx_uses {
            let Some(&exp_name) = shared_by_spec.get(&rx.spec) else { continue };
            if let Some((local_name, decl_span)) = rx.local_const {
                // Remove duplicate local `const` declaration and import directly under `local_name`.
                let (ds, mut de) = statement_deletion_bounds(caller_text, decl_span.0 as usize, decl_span.1 as usize);
                if (ds == 0 || caller_text[..ds].ends_with("\n\n") || caller_text[..ds].ends_with("\r\n\r\n"))
                    && caller_text[de..].starts_with(style.nl)
                {
                    de += style.nl.len();
                }
                line_deletions.push((ds as u32, de as u32));
                imported_regexes.entry(exp_name.to_string()).or_insert(local_name);
            } else {
                let local_name = if let Some(existing) = imported_regexes.get(exp_name) {
                    existing.clone()
                } else {
                    let fresh = choose_fresh_binding(caller_text, exp_name)?;
                    imported_regexes.insert(exp_name.to_string(), fresh.clone());
                    fresh
                };
                raw_edits.push((rx.literal_span.0, rx.literal_span.1, local_name));
            }
        }

        for (exp_name, local_name) in &imported_regexes {
            if exp_name == local_name {
                import_clauses.push(exp_name.clone());
            } else {
                import_clauses.push(format!("{exp_name} as {local_name}"));
            }
        }
        if choose_local == "chooseEncoder" {
            import_clauses.push("chooseEncoder".to_string());
        } else {
            import_clauses.push(format!("chooseEncoder as {choose_local}"));
        }

        let import_line =
            format!("import {{ {} }} from {q}{import_spec}{q}{semi}", import_clauses.join(", "), q = style.quote, semi = style.semi);

        for m in file_members {
            let site = &program.files[caller_file].response_encoding.sites[m.site_index];
            let rep = render_primary_site_replacement(site, &choose_local, style.semi);
            raw_edits.push((site.rewrite_span.0, site.rewrite_span.1, rep));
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
        primary_after.insert(caller_file, Arc::from(after));
        for (start, end, text) in coalesced {
            final_edits.push(TextReplacement { file: caller_file, start, end, text });
        }
    }

    // 2. Rewrite standalone single-file sibling packages locally using a nullable decoder selector
    //    before the single `await` (ZERO cross-package relative imports!).
    for (&sib_file, file_members) in &sibling_by_file {
        let sib_path = &program.files[sib_file].path;
        let sib_text = program.snapshot.text(sib_path)?;
        let style = FileStyle::detect(sib_text, program, sib_file, &primary_files, &package_dir(program, sib_file));
        let dec_ident = choose_fresh_binding(sib_text, "decoder")?;
        let mut raw_edits: Vec<(u32, u32, String)> = Vec::new();

        for m in file_members {
            let site = &program.files[sib_file].response_encoding.sites[m.site_index];
            if site.uses_local_selector {
                continue;
            }
            let (s, e, rep) = render_standalone_local_selector(sib_text, site, &dec_ident, style.nl, style.semi, style.quote)?;
            raw_edits.push((s, e, rep));
        }

        if raw_edits.is_empty() {
            continue;
        }
        let coalesced = coalesce_edits(raw_edits)?;
        let borrowed: Vec<(u32, u32, &str)> = coalesced.iter().map(|(s, e, t)| (*s, *e, t.as_str())).collect();
        let after = apply_edits(sib_text, &borrowed)?;
        if after.as_str() == sib_text.as_ref() {
            continue;
        }
        with_semantic(sib_path, &after, |_, _| ())?;
        sibling_after.insert(sib_file, Arc::from(after));
        for (start, end, text) in coalesced {
            final_edits.push(TextReplacement { file: sib_file, start, end, text });
        }
    }

    if final_edits.is_empty() || primary_after.len() < 2 {
        return None;
    }

    // Independent symbolic trace-equivalence verification directly from the materialized bytes.
    if verify_response_encoding_equivalence(program, leaf_path, &leaf_text, &primary_after, &sibling_after).is_err() {
        return None;
    }

    let total_files = primary_after.len() + sibling_after.len() + 1;
    let step = format!(
        "consolidate {} response-encoding sites via private `{}` across {} files",
        group.total_sites(),
        leaf_path.as_str(),
        total_files,
    );
    let candidate = RewriteCandidate {
        strategy: "consolidate-response-encoding",
        step,
        edits: final_edits,
        text: Some(leaf_text.clone()),
        cascading: false,
    };
    Some(ResponseEncodingPlan { candidate, created_file: (leaf_path.clone(), leaf_text) })
}

fn render_primary_site_replacement(site: &ResponseEncodingSite, choose_callee: &str, semi: &str) -> String {
    let inverted = match &site.form {
        EncoderBranchForm::TernaryInlineAwait { inverted, .. }
        | EncoderBranchForm::TernaryBuffered { inverted, .. }
        | EncoderBranchForm::IfElseAssign { inverted, .. } => *inverted,
    };
    let cond_arg = if inverted { format!("!({})", site.condition_source) } else { site.condition_source.clone() };
    let call_expr = format!("{choose_callee}({cond_arg}, {})({})", site.binary_encoder_source, site.buffer_expr_source);
    match &site.form {
        EncoderBranchForm::TernaryInlineAwait { .. } | EncoderBranchForm::TernaryBuffered { .. } => call_expr,
        EncoderBranchForm::IfElseAssign { target_ident, .. } => format!("{target_ident} = {call_expr}{semi}"),
    }
}

fn render_standalone_local_selector(
    source: &str,
    site: &ResponseEncodingSite,
    dec_ident: &str,
    nl: &str,
    semi: &str,
    quote: char,
) -> Option<(u32, u32, String)> {
    let q = quote;
    let new_dec = format!("new TextDecoder({q}utf-8{q}, {{ ignoreBOM: true }})");
    match &site.form {
        EncoderBranchForm::TernaryInlineAwait { inverted, stmt_span } | EncoderBranchForm::TernaryBuffered { inverted, stmt_span, .. } => {
            let stmt_start = stmt_span.0 as usize;
            let stmt_end = stmt_span.1 as usize;
            let orig_stmt = source.get(stmt_start..stmt_end)?;
            let rel_s = site.rewrite_span.0.checked_sub(stmt_span.0)? as usize;
            let rel_e = site.rewrite_span.1.checked_sub(stmt_span.0)? as usize;
            if rel_e > orig_stmt.len() || rel_s > rel_e {
                return None;
            }
            let indent = line_indent(source, stmt_start);
            let dec_decl = if *inverted {
                format!("const {dec_ident} = {} ? {new_dec} : null{semi}", site.condition_source)
            } else {
                format!("const {dec_ident} = {} ? null : {new_dec}{semi}", site.condition_source)
            };
            let new_ternary = format!(
                "{dec_ident} ? {dec_ident}.decode({}) : {}({})",
                site.buffer_expr_source, site.binary_encoder_source, site.buffer_expr_source
            );
            let rewritten_stmt = format!("{}{}{}", &orig_stmt[..rel_s], new_ternary, &orig_stmt[rel_e..]);
            Some((stmt_span.0, stmt_span.1, format!("{dec_decl}{nl}{indent}{rewritten_stmt}")))
        }
        EncoderBranchForm::IfElseAssign { target_ident, inverted } => {
            let indent = line_indent(source, site.rewrite_span.0 as usize);
            let dec_decl = if *inverted {
                format!("const {dec_ident} = {} ? {new_dec} : null{semi}", site.condition_source)
            } else {
                format!("const {dec_ident} = {} ? null : {new_dec}{semi}", site.condition_source)
            };
            let assign_line = format!(
                "{target_ident} = {dec_ident} ? {dec_ident}.decode({}) : {}({}){semi}",
                site.buffer_expr_source, site.binary_encoder_source, site.buffer_expr_source
            );
            Some((site.rewrite_span.0, site.rewrite_span.1, format!("{dec_decl}{nl}{indent}{assign_line}")))
        }
    }
}

fn render_leaf_module(shared_regexes: &[(String, RegexSpec)], is_ts: bool, style: &FileStyle) -> String {
    let nl = style.nl;
    let semi = style.semi;
    let q = style.quote;
    let mut sections: Vec<String> = Vec::new();

    if !shared_regexes.is_empty() {
        let mut lines = Vec::with_capacity(shared_regexes.len());
        for (name, spec) in shared_regexes {
            lines.push(format!("export const {name} = {}{semi}", spec.render_literal()));
        }
        sections.push(lines.join(nl));
    }

    let fn_block = if is_ts {
        format!(
            "export function chooseEncoder({nl}  isBinary: boolean,{nl}  encodeBinary: (buffer: ArrayBuffer) => string{nl}): (buffer: ArrayBuffer) => string {{{nl}  if (isBinary) {{{nl}    return encodeBinary{semi}{nl}  }}{nl}  const decoder = new TextDecoder({q}utf-8{q}, {{ ignoreBOM: true }}){semi}{nl}  return decoder.decode.bind(decoder){semi}{nl}}}"
        )
    } else {
        format!(
            "export function chooseEncoder(isBinary, encodeBinary) {{{nl}  if (isBinary) {{{nl}    return encodeBinary{semi}{nl}  }}{nl}  const decoder = new TextDecoder({q}utf-8{q}, {{ ignoreBOM: true }}){semi}{nl}  return decoder.decode.bind(decoder){semi}{nl}}}"
        )
    };
    sections.push(fn_block);

    format!("{}{nl}", sections.join(&format!("{nl}{nl}")))
}

/// Re-verify every `repeated-response-encoding` group touched by a candidate or composed `Patch`.
/// Fails closed if any caller's symbolic trace disagrees with its original source bytes, changes
/// `ignoreBOM`, adds an extra `await`, reorders header reads, drops retained diagnostics, or alters
/// non-target lines.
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
        let primary_files: BTreeSet<FileId> = group.primary_members.iter().map(|m| m.file).collect();
        let sibling_files: BTreeSet<FileId> = group.sibling_members.iter().map(|m| m.file).collect();

        let mut primary_after: BTreeMap<FileId, Arc<str>> = BTreeMap::new();
        let mut sibling_after: BTreeMap<FileId, Arc<str>> = BTreeMap::new();
        let mut any_site_removed = false;

        for &fid in &primary_files {
            let Some(after) = modified_files.get(&fid) else { continue };
            let caller_path = &program.files[fid].path;
            if file_imports_target(caller_path, after, leaf_path) {
                primary_after.insert(fid, Arc::clone(after));
            } else if original_site_disappeared(caller_path, after, program.files[fid].response_encoding.sites.len()) {
                any_site_removed = true;
            }
        }
        for &fid in &sibling_files {
            if let Some(after) = modified_files.get(&fid) {
                sibling_after.insert(fid, Arc::clone(after));
            }
        }

        if leaf_created.is_none() && primary_after.is_empty() && !any_site_removed {
            continue;
        }
        if group.total_bom_failures > 0 {
            return false;
        }
        let Some(leaf_text) = leaf_created else {
            return false;
        };
        if primary_after.len() < 2 {
            return false;
        }
        if verify_response_encoding_equivalence(program, leaf_path, leaf_text, &primary_after, &sibling_after).is_err() {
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
    with_semantic(caller_path, caller_after, |_, sem| extract_sites_from_ast(sem, caller_after, None).0.len() < orig_count).unwrap_or(true)
}

#[derive(Clone, Debug)]
struct LeafSelectorSpec {
    fn_name: String,
    label: String,
    ignore_bom: bool,
}

#[derive(Clone, Debug)]
struct ParsedLeaf {
    regexes: BTreeMap<String, RegexSpec>,
    selectors: BTreeMap<String, LeafSelectorSpec>,
}

/// Independent symbolic trace-equivalence verifier operating directly on final file bytes.
///
/// Re-parses `leaf_text`, every original caller (`program.snapshot`), every rewritten primary caller
/// (`primary_after`), and every rewritten standalone sibling caller (`sibling_after`) from scratch:
/// 1. Proves `leaf_path` has zero imports, zero hazards, only non-stateful exported regexes and
///    synchronous fresh-decoder `chooseEncoder` helpers;
/// 2. Expands all `(is_binary, read_outcome)` paths into exact `BranchTrace` operation sequences
///    (header read order + conditionality, regex patterns, decoder construction + `ignoreBOM`,
///    single `await` suspension, rejection propagation, and byte consumption);
/// 3. Proves byte-for-byte recovery of all untouched caller lines and retention of all pre-existing
///    `prototype-pollution-key` diagnostics;
/// 4. Catches a broken same-type `ignoreBOM: false` leaf helper with exact mismatch counts (`1,562`
///    across 2 callers, first witness `"EF BB BF"`).
pub fn verify_response_encoding_equivalence(
    program: &Program,
    leaf_path: &RepoPath,
    leaf_text: &str,
    primary_after: &BTreeMap<FileId, Arc<str>>,
    sibling_after: &BTreeMap<FileId, Arc<str>>,
) -> Result<usize, ResponseEncodingProofError> {
    if primary_after.len() < 2 {
        return Err(ResponseEncodingProofError::TooFewCallers { actual: primary_after.len() });
    }

    let leaf = parse_leaf_module(leaf_path, leaf_text)?;
    let leaf_pkg = program.workspace.package_of(leaf_path).map_or_else(String::new, |p| p.dir.clone());

    let mut total_verified_sites = 0usize;
    let mut accumulated_bom_mismatches = 0usize;
    let mut accumulated_bom_words = 0usize;
    let mut first_bom_mismatch: Option<(String, String, String)> = None;

    for (&caller_file, caller_after) in primary_after {
        let caller_path = &program.files[caller_file].path;
        let caller_pkg = package_dir(program, caller_file);
        if caller_pkg != leaf_pkg {
            return Err(ResponseEncodingProofError::CrossPackageImport {
                file: caller_path.as_str().to_string(),
                specifier: leaf_path.as_str().to_string(),
            });
        }
        let caller_before =
            program.snapshot.text(caller_path).ok_or_else(|| ResponseEncodingProofError::ParseFailed(caller_path.as_str().to_string()))?;

        match verify_primary_caller(caller_path, caller_before, caller_after, leaf_path, &leaf) {
            Ok(n) => total_verified_sites += n,
            Err(ResponseEncodingProofError::BehaviorMismatch { file, function, mismatches, total_words, first_witness_hex }) => {
                accumulated_bom_mismatches += mismatches;
                accumulated_bom_words += total_words;
                if first_bom_mismatch.is_none() {
                    first_bom_mismatch = Some((file, function, first_witness_hex));
                }
            }
            Err(other) => return Err(other),
        }
    }

    for (&sib_file, sib_after) in sibling_after {
        let sib_path = &program.files[sib_file].path;
        let sib_before =
            program.snapshot.text(sib_path).ok_or_else(|| ResponseEncodingProofError::ParseFailed(sib_path.as_str().to_string()))?;

        match verify_sibling_caller(sib_path, sib_before, sib_after, leaf_path) {
            Ok(n) => total_verified_sites += n,
            Err(ResponseEncodingProofError::BehaviorMismatch { file, function, mismatches, total_words, first_witness_hex }) => {
                accumulated_bom_mismatches += mismatches;
                accumulated_bom_words += total_words;
                if first_bom_mismatch.is_none() {
                    first_bom_mismatch = Some((file, function, first_witness_hex));
                }
            }
            Err(other) => return Err(other),
        }
    }

    if let Some((file, function, first_witness_hex)) = first_bom_mismatch {
        return Err(ResponseEncodingProofError::BehaviorMismatch {
            file,
            function,
            mismatches: accumulated_bom_mismatches,
            total_words: accumulated_bom_words,
            first_witness_hex,
        });
    }

    Ok(total_verified_sites)
}

fn parse_leaf_module(leaf_path: &RepoPath, leaf_text: &str) -> Result<ParsedLeaf, ResponseEncodingProofError> {
    let res = with_semantic(leaf_path, leaf_text, |ast, semantic| {
        if has_any_import(ast, semantic) {
            return Err(ResponseEncodingProofError::LeafHasImports { file: leaf_path.as_str().to_string() });
        }
        if detect_hazard(semantic) {
            return Err(ResponseEncodingProofError::LeafHazard { file: leaf_path.as_str().to_string() });
        }

        let mut regexes = BTreeMap::new();
        let mut selectors = BTreeMap::new();

        for stmt in &ast.body {
            let Statement::ExportDeclaration(exp) = stmt else {
                return Err(ResponseEncodingProofError::OutsideHelperGrammar {
                    file: leaf_path.as_str().to_string(),
                    function: "<top-level>".to_string(),
                });
            };
            match &exp.declaration {
                Declaration::VariableDeclaration(var_decl) if var_decl.kind == VariableDeclarationKind::Const => {
                    for vd in &var_decl.declarations {
                        let Some(bid) = vd.id.get_binding_identifier() else {
                            return Err(ResponseEncodingProofError::OutsideHelperGrammar {
                                file: leaf_path.as_str().to_string(),
                                function: "<const>".to_string(),
                            });
                        };
                        let Some(init) = vd.init.as_ref() else {
                            return Err(ResponseEncodingProofError::OutsideHelperGrammar {
                                file: leaf_path.as_str().to_string(),
                                function: bid.name.to_string(),
                            });
                        };
                        let Expression::RegExpLiteral(re) = unwrap_parens(init) else {
                            return Err(ResponseEncodingProofError::OutsideHelperGrammar {
                                file: leaf_path.as_str().to_string(),
                                function: bid.name.to_string(),
                            });
                        };
                        let spec = RegexSpec { pattern: re.regex.pattern.text.to_string(), flags: re.regex.flags.to_string() };
                        if spec.is_stateful() {
                            return Err(ResponseEncodingProofError::LeafHazard { file: leaf_path.as_str().to_string() });
                        }
                        regexes.insert(bid.name.to_string(), spec);
                    }
                }
                Declaration::FunctionDeclaration(f) => {
                    let spec = parse_leaf_selector_fn(leaf_path, f, semantic)?;
                    selectors.insert(spec.fn_name.clone(), spec);
                }
                _ => {
                    return Err(ResponseEncodingProofError::OutsideHelperGrammar {
                        file: leaf_path.as_str().to_string(),
                        function: "<export>".to_string(),
                    });
                }
            }
        }

        if selectors.is_empty() {
            return Err(ResponseEncodingProofError::OutsideHelperGrammar {
                file: leaf_path.as_str().to_string(),
                function: "<missing-selector>".to_string(),
            });
        }

        Ok(ParsedLeaf { regexes, selectors })
    });

    res.ok_or_else(|| ResponseEncodingProofError::ParseFailed(leaf_path.as_str().to_string()))?
}

fn parse_leaf_selector_fn(
    leaf_path: &RepoPath,
    func: &AstFunction<'_>,
    semantic: &Semantic<'_>,
) -> Result<LeafSelectorSpec, ResponseEncodingProofError> {
    let fn_name = func.id.as_ref().map_or_else(|| "<anonymous>".to_string(), |id| id.name.to_string());
    if func.r#async {
        return Err(ResponseEncodingProofError::LeafAsyncBoundary { file: leaf_path.as_str().to_string(), function: fn_name });
    }
    if func.generator || func.params.rest.is_some() || func.params.items.len() != 2 {
        return Err(ResponseEncodingProofError::OutsideHelperGrammar { file: leaf_path.as_str().to_string(), function: fn_name });
    }
    let Some(flag_sym) = func.params.items[0].pattern.get_binding_identifier().and_then(|b| b.symbol_id.get()) else {
        return Err(ResponseEncodingProofError::OutsideHelperGrammar { file: leaf_path.as_str().to_string(), function: fn_name });
    };
    let Some(bin_sym) = func.params.items[1].pattern.get_binding_identifier().and_then(|b| b.symbol_id.get()) else {
        return Err(ResponseEncodingProofError::OutsideHelperGrammar { file: leaf_path.as_str().to_string(), function: fn_name });
    };
    let Some(body) = func.body.as_ref() else {
        return Err(ResponseEncodingProofError::OutsideHelperGrammar { file: leaf_path.as_str().to_string(), function: fn_name });
    };

    // Accepted closed grammar:
    //   if (isBinary) { return encodeBinary }
    //   const decoder = new TextDecoder('utf-8', { ignoreBOM })
    //   return decoder.decode.bind(decoder)
    if body.statements.len() == 3
        && let Statement::IfStatement(ifs) = &body.statements[0]
        && ifs.alternate.is_none()
        && is_ident_sym(&ifs.test, flag_sym, semantic)
        && single_return_is_sym(&ifs.consequent, bin_sym, semantic)
        && let Statement::VariableDeclaration(vd_stmt) = &body.statements[1]
        && vd_stmt.kind == VariableDeclarationKind::Const
        && vd_stmt.declarations.len() == 1
        && let Some(dec_bid) = vd_stmt.declarations[0].id.get_binding_identifier()
        && let Some(dec_sym) = dec_bid.symbol_id.get()
        && let Some(dec_init) = vd_stmt.declarations[0].init.as_ref()
        && let Some((label, ignore_bom)) = parse_text_decoder_new(dec_init, semantic)
        && let Statement::ReturnStatement(ret) = &body.statements[2]
        && let Some(ret_arg) = ret.argument.as_ref()
        && is_bound_decode_method(ret_arg, dec_sym, semantic)
    {
        return Ok(LeafSelectorSpec { fn_name, label: label.to_string(), ignore_bom });
    }

    Err(ResponseEncodingProofError::OutsideHelperGrammar { file: leaf_path.as_str().to_string(), function: fn_name })
}

fn is_ident_sym(expr: &Expression<'_>, sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    let Expression::Identifier(id) = unwrap_parens(expr) else { return false };
    id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id()) == Some(sym)
}

fn single_return_is_sym(stmt: &Statement<'_>, sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    let inner = match stmt {
        Statement::BlockStatement(b) if b.body.len() == 1 => &b.body[0],
        other => other,
    };
    let Statement::ReturnStatement(ret) = inner else { return false };
    ret.argument.as_ref().is_some_and(|e| is_ident_sym(e, sym, semantic))
}

fn is_bound_decode_method(expr: &Expression<'_>, dec_sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    let Expression::CallExpression(call) = unwrap_parens(expr) else { return false };
    if call.optional || call.arguments.len() != 1 {
        return false;
    }
    let Some(arg) = call.arguments[0].as_expression() else { return false };
    if !is_ident_sym(arg, dec_sym, semantic) {
        return false;
    }
    let Expression::StaticMemberExpression(bind_mem) = unwrap_parens(&call.callee) else { return false };
    if bind_mem.optional || bind_mem.property.name.as_str() != "bind" {
        return false;
    }
    let Expression::StaticMemberExpression(dec_mem) = unwrap_parens(&bind_mem.object) else { return false };
    !dec_mem.optional && dec_mem.property.name.as_str() == "decode" && is_ident_sym(&dec_mem.object, dec_sym, semantic)
}

fn count_prototype_pollution_key(path: &RepoPath, source: &str) -> usize {
    let Ok(policy) =
        Policy::load(&crate::snapshot::Snapshot::from_texts(&[]), &Filters { strict: false, only: &[], ignore: &[], allow: None })
    else {
        return 0;
    };
    with_semantic(path, source, |_, semantic| {
        let lines = LineIndex::new(source);
        let file_policy = FilePolicy { kind: FileKind::Source, jsx: JsxRuntime::Unknown, released: false, bin: false, policy: &policy };
        let cx = Cx::new(semantic, path, &lines, FileKind::Source, &file_policy);
        let mut findings = Vec::new();
        prototype_pollution_key::check(&cx, &mut findings);
        findings.len()
    })
    .unwrap_or(0)
}

struct RewrittenPrimarySite {
    rewrite_span: (u32, u32),
    fn_span: (u32, u32),
    selector_name: String,
    binary_encoder: String,
    response_receiver: String,
    decoder_label: String,
    ignore_bom: bool,
    await_count: usize,
}

fn verify_primary_caller(
    caller_path: &RepoPath,
    caller_before: &str,
    caller_after: &str,
    leaf_path: &RepoPath,
    leaf: &ParsedLeaf,
) -> Result<usize, ResponseEncodingProofError> {
    let orig_sites = with_semantic(caller_path, caller_before, |_, sem| {
        if detect_hazard(sem) {
            return Err(ResponseEncodingProofError::CallerHazard { file: caller_path.as_str().to_string() });
        }
        let (sites, _) = extract_sites_from_ast(sem, caller_before, None);
        if sites.is_empty() {
            return Err(ResponseEncodingProofError::CallerSiteCountMismatch {
                file: caller_path.as_str().to_string(),
                expected: 0,
                actual: 1,
            });
        }
        let bom_fail: usize = sites.iter().map(|s| s.bom_check.stripped_bom).sum();
        if bom_fail > 0 {
            return Err(ResponseEncodingProofError::CallerOriginalStripsBom { file: caller_path.as_str().to_string(), failures: bom_fail });
        }
        Ok(sites)
    })
    .ok_or_else(|| ResponseEncodingProofError::ParseFailed(caller_path.as_str().to_string()))??;

    // Retained diagnostic check: refactoring MUST NOT silently hide pre-existing `prototype-pollution-key` warnings!
    let before_ppk = count_prototype_pollution_key(caller_path, caller_before);
    let after_ppk = count_prototype_pollution_key(caller_path, caller_after);
    if after_ppk < before_ppk {
        return Err(ResponseEncodingProofError::DiagnosticMasked {
            file: caller_path.as_str().to_string(),
            rule: "prototype-pollution-key".to_string(),
            before: before_ppk,
            after: after_ppk,
        });
    }

    let res = with_semantic(caller_path, caller_after, |ast, semantic| {
        if detect_hazard(semantic) {
            return Err(ResponseEncodingProofError::CallerHazard { file: caller_path.as_str().to_string() });
        }

        // Resolve value imports pointing to `leaf_path`.
        let mut import_spans: Vec<(u32, u32)> = Vec::new();
        let mut imported_selectors: BTreeMap<SymbolId, LeafSelectorSpec> = BTreeMap::new();
        let mut imported_regexes: BTreeMap<SymbolId, RegexSpec> = BTreeMap::new();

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
                return Err(ResponseEncodingProofError::UnnormalizedSpecifier {
                    file: caller_path.as_str().to_string(),
                    specifier: spec.to_string(),
                });
            }
            import_spans.push((decl.span.start, decl.span.end));
            let Some(specifiers) = decl.specifiers.as_ref() else { continue };
            for sp in specifiers {
                let ImportDeclarationSpecifier::ImportSpecifier(named) = sp else {
                    return Err(ResponseEncodingProofError::CallerUnsupportedUse {
                        file: caller_path.as_str().to_string(),
                        binding: spec.to_string(),
                    });
                };
                if named.import_kind == ImportOrExportKind::Type {
                    continue;
                }
                let Some(exp_name) = module_export_name(&named.imported) else {
                    return Err(ResponseEncodingProofError::CallerUnsupportedUse {
                        file: caller_path.as_str().to_string(),
                        binding: named.local.name.to_string(),
                    });
                };
                let Some(sym) = named.local.symbol_id.get() else { continue };
                if let Some(sel) = leaf.selectors.get(&exp_name) {
                    imported_selectors.insert(sym, sel.clone());
                } else if let Some(rx) = leaf.regexes.get(&exp_name) {
                    imported_regexes.insert(sym, rx.clone());
                } else {
                    return Err(ResponseEncodingProofError::UnknownImportedSymbol {
                        file: caller_path.as_str().to_string(),
                        export_name: exp_name,
                    });
                }
            }
        }

        if import_spans.is_empty() || imported_selectors.is_empty() {
            return Err(ResponseEncodingProofError::MissingCallerImport {
                file: caller_path.as_str().to_string(),
                leaf: leaf_path.as_str().to_string(),
            });
        }

        // Collect all imported regex test-receiver spans and verify they match original regexes.
        let scoping = semantic.scoping();
        let nodes = semantic.nodes();
        let mut after_rx_spans: Vec<(u32, u32)> = Vec::new();
        let mut after_rx_specs: BTreeSet<RegexSpec> = BTreeSet::new();

        for rx in extract_media_regexes(semantic) {
            after_rx_specs.insert(rx.spec);
        }
        for (&sym, spec) in &imported_regexes {
            for r in scoping.get_resolved_references(sym) {
                if r.is_write() || r.is_type() {
                    return Err(ResponseEncodingProofError::CallerUnsupportedUse {
                        file: caller_path.as_str().to_string(),
                        binding: spec.render_literal(),
                    });
                }
                let sp = nodes.get_node(r.node_id()).span();
                after_rx_spans.push((sp.start, sp.end));
                after_rx_specs.insert(spec.clone());
            }
        }

        // Collect buffered `const buf = await res.arrayBuffer()` bindings in rewritten file.
        let buffered = collect_buffered_reads_simple(semantic, caller_after);

        // Locate every `<selector>(cond, binFn)(bufExpr)` call in the rewritten caller.
        let mut rew_sites: Vec<RewrittenPrimarySite> = Vec::new();
        for (&sym, sel_spec) in &imported_selectors {
            for r in scoping.get_resolved_references(sym) {
                if r.is_write() || r.is_type() {
                    return Err(ResponseEncodingProofError::CallerUnsupportedUse {
                        file: caller_path.as_str().to_string(),
                        binding: sel_spec.fn_name.clone(),
                    });
                }
                let ref_span = nodes.get_node(r.node_id()).span();
                let inner_call_node = nodes.parent_node(r.node_id());
                let AstKind::CallExpression(inner_call) = inner_call_node.kind() else {
                    return Err(ResponseEncodingProofError::CallerUnsupportedUse {
                        file: caller_path.as_str().to_string(),
                        binding: sel_spec.fn_name.clone(),
                    });
                };
                if inner_call.optional || inner_call.callee.span() != ref_span || inner_call.arguments.len() != 2 {
                    return Err(ResponseEncodingProofError::CallerUnsupportedUse {
                        file: caller_path.as_str().to_string(),
                        binding: sel_spec.fn_name.clone(),
                    });
                }
                // Selector call must be immediately invoked synchronously: `chooseEncoder(c, bin)(buf)`.
                let outer_node = nodes.parent_node(inner_call_node.id());
                if matches!(outer_node.kind(), AstKind::AwaitExpression(_)) {
                    return Err(ResponseEncodingProofError::ExtraAwaitBoundary { file: caller_path.as_str().to_string() });
                }
                let AstKind::CallExpression(outer_call) = outer_node.kind() else {
                    return Err(ResponseEncodingProofError::CallerUnsupportedUse {
                        file: caller_path.as_str().to_string(),
                        binding: sel_spec.fn_name.clone(),
                    });
                };
                if outer_call.optional || outer_call.callee.span() != inner_call.span || outer_call.arguments.len() != 1 {
                    return Err(ResponseEncodingProofError::CallerUnsupportedUse {
                        file: caller_path.as_str().to_string(),
                        binding: sel_spec.fn_name.clone(),
                    });
                }
                // Check outer call itself is not awaited (would be an extra await boundary).
                if matches!(nodes.parent_node(outer_node.id()).kind(), AstKind::AwaitExpression(_)) {
                    return Err(ResponseEncodingProofError::ExtraAwaitBoundary { file: caller_path.as_str().to_string() });
                }

                let Some(bin_arg) = inner_call.arguments[1].as_expression() else {
                    return Err(ResponseEncodingProofError::CallerUnsupportedUse {
                        file: caller_path.as_str().to_string(),
                        binding: sel_spec.fn_name.clone(),
                    });
                };
                let bin_sp = unwrap_parens(bin_arg).span();
                let binary_encoder = caller_after
                    .get(bin_sp.start as usize..bin_sp.end as usize)
                    .map(|s| s.trim().to_string())
                    .ok_or_else(|| ResponseEncodingProofError::ParseFailed(caller_path.as_str().to_string()))?;

                let Some(buf_arg) = outer_call.arguments[0].as_expression() else {
                    return Err(ResponseEncodingProofError::CallerUnsupportedUse {
                        file: caller_path.as_str().to_string(),
                        binding: sel_spec.fn_name.clone(),
                    });
                };

                let (response_receiver, await_count) = if let Some(res_src) = match_await_array_buffer(buf_arg, caller_after) {
                    (res_src, 1usize)
                } else if let Expression::Identifier(id) = unwrap_parens(buf_arg)
                    && let Some(rid) = id.reference_id.get()
                    && let Some(b_sym) = scoping.get_reference(rid).symbol_id()
                    && let Some(res_src) = buffered.get(&b_sym)
                {
                    (res_src.clone(), 1usize)
                } else {
                    return Err(ResponseEncodingProofError::CallerUnsupportedUse {
                        file: caller_path.as_str().to_string(),
                        binding: sel_spec.fn_name.clone(),
                    });
                };

                let Some(fn_span) = enclosing_async_fn_span(semantic, outer_node.id()) else {
                    return Err(ResponseEncodingProofError::CallerUnsupportedUse {
                        file: caller_path.as_str().to_string(),
                        binding: sel_spec.fn_name.clone(),
                    });
                };

                // Detect if outer call is the RHS of `target = chooseEncoder(...)(...)` replacing an `if/else`.
                let rewrite_span = {
                    let p = nodes.parent_node(outer_node.id());
                    if let AstKind::AssignmentExpression(assign) = p.kind()
                        && matches!(&assign.left, oxc_ast::ast::AssignmentTarget::AssignmentTargetIdentifier(_))
                        && let AstKind::ExpressionStatement(es) = nodes.parent_node(p.id()).kind()
                    {
                        (es.span.start, es.span.end)
                    } else {
                        (outer_call.span.start, outer_call.span.end)
                    }
                };

                rew_sites.push(RewrittenPrimarySite {
                    rewrite_span,
                    fn_span,
                    selector_name: sel_spec.fn_name.clone(),
                    binary_encoder,
                    response_receiver,
                    decoder_label: sel_spec.label.clone(),
                    ignore_bom: sel_spec.ignore_bom,
                    await_count,
                });
            }
        }

        rew_sites.sort_by_key(|s| s.rewrite_span);
        if rew_sites.len() != orig_sites.len() {
            return Err(ResponseEncodingProofError::CallerSiteCountMismatch {
                file: caller_path.as_str().to_string(),
                expected: orig_sites.len(),
                actual: rew_sites.len(),
            });
        }

        // Verify all original regex specs are preserved identically in the rewritten caller.
        let orig_rx_specs: BTreeSet<RegexSpec> = orig_sites.iter().flat_map(|s| s.regexes.iter().map(|r| r.spec.clone())).collect();
        if orig_rx_specs != after_rx_specs {
            return Err(ResponseEncodingProofError::RegexMismatch { file: caller_path.as_str().to_string() });
        }

        // Verify exact byte-for-byte recovery on untouched caller lines.
        if !primary_context_preserved(caller_before, &orig_sites, caller_after, &import_spans, &rew_sites, &after_rx_spans, &leaf.regexes) {
            return Err(ResponseEncodingProofError::CallerContextChanged { file: caller_path.as_str().to_string() });
        }

        // Compare exact expanded symbolic traces for every site across all 4 `(is_binary, read_outcome)` paths!
        let mut bom_mismatch_total = 0usize;
        let mut bom_words_total = 0usize;
        let mut first_hex: Option<String> = None;
        let mut mismatch_fn: Option<String> = None;

        for (orig, rew) in orig_sites.iter().zip(&rew_sites) {
            let after_headers = extract_header_reads_in_fn(semantic, caller_after, rew.fn_span, &rew.response_receiver);
            if after_headers != orig.header_reads {
                return Err(ResponseEncodingProofError::HeaderReadOrderChanged {
                    file: caller_path.as_str().to_string(),
                    expected: orig.header_reads.clone(),
                    actual: after_headers,
                });
            }

            let orig_rxs: Vec<RegexSpec> = orig_rx_specs.iter().cloned().collect();
            let rew_rxs: Vec<RegexSpec> = after_rx_specs.iter().cloned().collect();
            let orig_trace = expand_caller_trace(
                &orig.header_reads,
                &orig_rxs,
                &orig.binary_encoder_source,
                &orig.response_source,
                &orig.decoder_label,
                orig.decode_mode,
                1,
            );
            let rew_mode = TextDecodeMode::TextDecoder { ignore_bom: rew.ignore_bom };
            let rew_trace = expand_caller_trace(
                &after_headers,
                &rew_rxs,
                &rew.binary_encoder,
                &rew.response_receiver,
                &rew.decoder_label,
                rew_mode,
                rew.await_count,
            );

            if orig_trace.await_count_per_branch != rew_trace.await_count_per_branch {
                return Err(ResponseEncodingProofError::ExtraAwaitBoundary { file: caller_path.as_str().to_string() });
            }

            if orig_trace != rew_trace {
                if let Some(diff) = find_bom_disagreement(orig.decode_mode, rew_mode) {
                    bom_mismatch_total += diff.failing_words;
                    bom_words_total += diff.total_words;
                    if first_hex.is_none() {
                        first_hex = Some(diff.first_witness_hex);
                        mismatch_fn = Some(rew.selector_name.clone());
                    }
                } else {
                    return Err(ResponseEncodingProofError::BehaviorMismatch {
                        file: caller_path.as_str().to_string(),
                        function: rew.selector_name.clone(),
                        mismatches: 1,
                        total_words: crate::model::BOM_WORDS_PER_SITE,
                        first_witness_hex: String::new(),
                    });
                }
            }
        }

        if let Some(hex) = first_hex {
            return Err(ResponseEncodingProofError::BehaviorMismatch {
                file: caller_path.as_str().to_string(),
                function: mismatch_fn.unwrap_or_default(),
                mismatches: bom_mismatch_total,
                total_words: bom_words_total,
                first_witness_hex: hex,
            });
        }

        Ok(orig_sites.len())
    });

    res.ok_or_else(|| ResponseEncodingProofError::ParseFailed(caller_path.as_str().to_string()))?
}

fn verify_sibling_caller(
    sib_path: &RepoPath,
    sib_before: &str,
    sib_after: &str,
    leaf_path: &RepoPath,
) -> Result<usize, ResponseEncodingProofError> {
    // Standalone sibling MUST NOT import the main package's private leaf!
    if file_imports_target(sib_path, sib_after, leaf_path) {
        return Err(ResponseEncodingProofError::CrossPackageImport {
            file: sib_path.as_str().to_string(),
            specifier: leaf_path.as_str().to_string(),
        });
    }

    let orig_sites = with_semantic(sib_path, sib_before, |_, sem| {
        if detect_hazard(sem) {
            return Err(ResponseEncodingProofError::CallerHazard { file: sib_path.as_str().to_string() });
        }
        let (sites, _) = extract_sites_from_ast(sem, sib_before, None);
        if sites.is_empty() {
            return Err(ResponseEncodingProofError::CallerSiteCountMismatch {
                file: sib_path.as_str().to_string(),
                expected: 0,
                actual: 1,
            });
        }
        let bom_fail: usize = sites.iter().map(|s| s.bom_check.stripped_bom).sum();
        if bom_fail > 0 {
            return Err(ResponseEncodingProofError::CallerOriginalStripsBom { file: sib_path.as_str().to_string(), failures: bom_fail });
        }
        Ok(sites)
    })
    .ok_or_else(|| ResponseEncodingProofError::ParseFailed(sib_path.as_str().to_string()))??;

    // Retained diagnostic check on standalone sibling too.
    let before_ppk = count_prototype_pollution_key(sib_path, sib_before);
    let after_ppk = count_prototype_pollution_key(sib_path, sib_after);
    if after_ppk < before_ppk {
        return Err(ResponseEncodingProofError::DiagnosticMasked {
            file: sib_path.as_str().to_string(),
            rule: "prototype-pollution-key".to_string(),
            before: before_ppk,
            after: after_ppk,
        });
    }

    let after_sites = with_semantic(sib_path, sib_after, |_, sem| {
        if detect_hazard(sem) {
            return Err(ResponseEncodingProofError::CallerHazard { file: sib_path.as_str().to_string() });
        }
        let (sites, _) = extract_sites_from_ast(sem, sib_after, None);
        Ok(sites)
    })
    .ok_or_else(|| ResponseEncodingProofError::ParseFailed(sib_path.as_str().to_string()))??;

    if after_sites.len() != orig_sites.len() {
        return Err(ResponseEncodingProofError::CallerSiteCountMismatch {
            file: sib_path.as_str().to_string(),
            expected: orig_sites.len(),
            actual: after_sites.len(),
        });
    }

    // Verify byte-for-byte recovery on untouched lines of the standalone sibling.
    if !sibling_context_preserved(sib_before, &orig_sites, sib_after, &after_sites) {
        return Err(ResponseEncodingProofError::CallerContextChanged { file: sib_path.as_str().to_string() });
    }

    for (orig, rew) in orig_sites.iter().zip(&after_sites) {
        if rew.header_reads != orig.header_reads {
            return Err(ResponseEncodingProofError::HeaderReadOrderChanged {
                file: sib_path.as_str().to_string(),
                expected: orig.header_reads.clone(),
                actual: rew.header_reads.clone(),
            });
        }
        let orig_rxs: Vec<RegexSpec> = orig.regexes.iter().map(|r| r.spec.clone()).collect();
        let rew_rxs: Vec<RegexSpec> = rew.regexes.iter().map(|r| r.spec.clone()).collect();
        if orig_rxs != rew_rxs {
            return Err(ResponseEncodingProofError::RegexMismatch { file: sib_path.as_str().to_string() });
        }

        let orig_trace = expand_caller_trace(
            &orig.header_reads,
            &orig_rxs,
            &orig.binary_encoder_source,
            &orig.response_source,
            &orig.decoder_label,
            orig.decode_mode,
            1,
        );
        let rew_trace = expand_caller_trace(
            &rew.header_reads,
            &rew_rxs,
            &rew.binary_encoder_source,
            &rew.response_source,
            &rew.decoder_label,
            rew.decode_mode,
            1,
        );

        if orig_trace != rew_trace {
            if let Some(diff) = find_bom_disagreement(orig.decode_mode, rew.decode_mode) {
                return Err(ResponseEncodingProofError::BehaviorMismatch {
                    file: sib_path.as_str().to_string(),
                    function: rew.fn_name.clone(),
                    mismatches: diff.failing_words,
                    total_words: diff.total_words,
                    first_witness_hex: diff.first_witness_hex,
                });
            }
            return Err(ResponseEncodingProofError::BehaviorMismatch {
                file: sib_path.as_str().to_string(),
                function: rew.fn_name.clone(),
                mismatches: 1,
                total_words: crate::model::BOM_WORDS_PER_SITE,
                first_witness_hex: String::new(),
            });
        }
    }

    Ok(orig_sites.len())
}

fn primary_context_preserved(
    before: &str,
    orig_sites: &[ResponseEncodingSite],
    after: &str,
    import_spans: &[(u32, u32)],
    rew_sites: &[RewrittenPrimarySite],
    after_rx_spans: &[(u32, u32)],
    leaf_regexes: &BTreeMap<String, RegexSpec>,
) -> bool {
    let shared_specs: BTreeSet<&RegexSpec> = leaf_regexes.values().collect();

    let mut before_edits: Vec<(u32, u32, &str)> = Vec::new();
    let mut seen_rx: BTreeSet<(u32, u32)> = BTreeSet::new();
    for site in orig_sites {
        before_edits.push((site.rewrite_span.0, site.rewrite_span.1, "__ENCODE_SLOT__"));
        for rx in &site.regexes {
            if !shared_specs.contains(&rx.spec) || !seen_rx.insert(rx.literal_span) {
                continue;
            }
            if let Some((_, decl_span)) = rx.local_const {
                let (ds, de) = statement_deletion_bounds(before, decl_span.0 as usize, decl_span.1 as usize);
                before_edits.push((ds as u32, de as u32, ""));
            } else {
                before_edits.push((rx.literal_span.0, rx.literal_span.1, "__REGEX_SLOT__"));
            }
        }
    }
    let Some(norm_before) = apply_dedup_edits(before, before_edits) else { return false };

    let mut after_edits: Vec<(u32, u32, &str)> = Vec::new();
    for &(s, e) in import_spans {
        let (ds, de) = statement_deletion_bounds(after, s as usize, e as usize);
        after_edits.push((ds as u32, de as u32, ""));
    }
    for rew in rew_sites {
        after_edits.push((rew.rewrite_span.0, rew.rewrite_span.1, "__ENCODE_SLOT__"));
    }
    // Only normalize inline regex references when original had inline regexes (local-const regexes
    // keep the exact same identifier text in both before and after!).
    let had_inline_shared =
        orig_sites.iter().flat_map(|s| s.regexes.iter()).any(|r| shared_specs.contains(&r.spec) && r.local_const.is_none());
    if had_inline_shared {
        for &(s, e) in after_rx_spans {
            after_edits.push((s, e, "__REGEX_SLOT__"));
        }
    }
    let Some(norm_after) = apply_dedup_edits(after, after_edits) else { return false };

    let before_lines: Vec<&str> = norm_before.lines().filter(|l| !l.trim().is_empty()).collect();
    let after_lines: Vec<&str> = norm_after.lines().filter(|l| !l.trim().is_empty()).collect();
    before_lines == after_lines
}

fn sibling_context_preserved(before: &str, orig_sites: &[ResponseEncodingSite], after: &str, after_sites: &[ResponseEncodingSite]) -> bool {
    let mut before_edits: Vec<(u32, u32, &str)> = Vec::new();
    for site in orig_sites {
        let span = match &site.form {
            EncoderBranchForm::TernaryInlineAwait { stmt_span, .. } | EncoderBranchForm::TernaryBuffered { stmt_span, .. } => *stmt_span,
            EncoderBranchForm::IfElseAssign { .. } => site.rewrite_span,
        };
        before_edits.push((span.0, span.1, "__ENCODE_STMT__"));
    }
    let Some(norm_before) = apply_dedup_edits(before, before_edits) else { return false };

    let mut after_edits: Vec<(u32, u32, &str)> = Vec::new();
    for site in after_sites {
        after_edits.push((site.rewrite_span.0, site.rewrite_span.1, "__ENCODE_STMT__"));
    }
    let Some(norm_after) = apply_dedup_edits(after, after_edits) else { return false };

    let before_lines: Vec<&str> = norm_before.lines().filter(|l| !l.trim().is_empty()).collect();
    let after_lines: Vec<&str> = norm_after.lines().filter(|l| !l.trim().is_empty()).collect();
    before_lines == after_lines
}

fn apply_dedup_edits(text: &str, mut edits: Vec<(u32, u32, &str)>) -> Option<String> {
    edits.sort_by_key(|&(s, e, _)| (s, e));
    edits.dedup();
    apply_edits(text, &edits)
}

fn collect_buffered_reads_simple(semantic: &Semantic<'_>, source: &str) -> BTreeMap<SymbolId, String> {
    let mut out = BTreeMap::new();
    let scoping = semantic.scoping();
    for node in semantic.nodes().iter() {
        let AstKind::VariableDeclarator(vd) = node.kind() else { continue };
        let parent = semantic.nodes().parent_node(node.id());
        let AstKind::VariableDeclaration(var_decl) = parent.kind() else { continue };
        if var_decl.kind != VariableDeclarationKind::Const || var_decl.declare {
            continue;
        }
        let Some(bid) = vd.id.get_binding_identifier() else { continue };
        let Some(sym) = bid.symbol_id.get() else { continue };
        if scoping.get_resolved_references(sym).any(|r| r.is_write()) {
            continue;
        }
        if let Some(init) = vd.init.as_ref()
            && let Some(res_src) = match_await_array_buffer(init, source)
        {
            out.insert(sym, res_src);
        }
    }
    out
}

fn enclosing_async_fn_span(semantic: &Semantic<'_>, mut node_id: NodeId) -> Option<(u32, u32)> {
    let nodes = semantic.nodes();
    loop {
        let parent = nodes.parent_node(node_id);
        if parent.id() == node_id {
            return None;
        }
        match parent.kind() {
            AstKind::Function(f) if f.r#async => return Some((f.span.start, f.span.end)),
            AstKind::ArrowFunctionExpression(a) if a.r#async => return Some((a.span.start, a.span.end)),
            AstKind::Function(_) | AstKind::ArrowFunctionExpression(_) => return None,
            _ => node_id = parent.id(),
        }
    }
}

fn line_indent(source: &str, offset: usize) -> &str {
    let line_start = source[..offset].rfind('\n').map_or(0, |i| i + 1);
    let prefix = &source[line_start..offset];
    let ws_len = prefix.bytes().take_while(|b| matches!(b, b' ' | b'\t')).count();
    &prefix[..ws_len]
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
