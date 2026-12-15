//! Multi-file behavior-preserving AST synthesizer and independent 46-state symbolic ASCII-digit
//! DFA equivalence verifier for `divergent-index-policy`.
//!
//! Creates a zero-import private internal leaf helper (`internal/decimalKey.ts`) containing the
//! shared digit/unpadded predicate and typed per-caller adapters, rewrites eligible callers while
//! preserving exact return values and throw sites, and independently proves 46-state symbolic DFA
//! equivalence directly from the final rewritten bytes.

use super::{
    RewriteCandidate, TextReplacement, apply_edits, contains_ident, header_insert_offset, line_indent, newline, statement_deletion_bounds,
    with_semantic,
};
use crate::front::index_policy::{
    eval_uint_const, extract_decimal_regex_policy, extract_sites_from_ast, is_global_number_obj, unwrap_parens,
};
use crate::model::{
    FileId, IndexCallerContract, IndexEquivalenceError, IndexPolicyKind, MAX_INDEX_POLICY_CALLERS, Program, RepoPath, SymbolicCmp,
    SymbolicDecision, SymbolicOutcome, SymbolicPredicate, prove_symbolic_decision_equivalence,
};
use crate::plan::patch::Patch;
use crate::rules::index_policy::{IndexPolicyGroup, IndexPolicyMember, detect};
use crate::workspace::join;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    BinaryOperator, Declaration, Expression, Function as AstFunction, ImportDeclarationSpecifier, ImportOrExportKind, LogicalOperator,
    ModuleExportName, Program as AstProgram, Statement, TSType, UnaryOperator, VariableDeclarationKind,
};
use oxc_semantic::{Semantic, SymbolId};
use oxc_span::GetSpan;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

const MAX_HELPER_INLINE_DEPTH: usize = 8;

/// Output of `synthesize_index_policy_subset`: caller rewrites plus the created private leaf module.
#[derive(Clone, Debug)]
pub struct IndexPolicyPlan {
    pub candidate: RewriteCandidate,
    pub created_file: (RepoPath, String),
}

/// Detailed rejection reason returned by the independent 46-state symbolic DFA verifier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IndexProofError {
    ParseFailed(String),
    TooFewCallers { actual: usize },
    LeafHasImports { file: String },
    UnsupportedLeafBody { file: String, function: String },
    MissingCallerImport { file: String, leaf: String },
    UnknownImportedHelper { file: String, export_name: String },
    UnnormalizedSpecifier { file: String, specifier: String },
    CallerOriginalDeclStillPresent { file: String, name: String },
    CallerUnsupportedUse { file: String, binding: String },
    CallerSiteCountMismatch { file: String, expected: usize, actual: usize },
    CallerArgumentMismatch { file: String, expected: String, actual: String },
    CallerContextChanged { file: String },
    BehaviorMismatch { file: String, counterexample: String, expected: SymbolicOutcome, actual: SymbolicOutcome, states_visited: usize },
    StateLimitExceeded { file: String, states_visited: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum HelperExport {
    HasDecimalDigits,
    IsUnpaddedDecimal,
    DecodeDigitsOrKey,
    DecodeUnpaddedOrKey,
    ParseDigitsDecimal,
    ParseUnpaddedDecimal,
    IsArrayIndexText,
}

impl HelperExport {
    fn name(self) -> &'static str {
        match self {
            Self::HasDecimalDigits => "hasDecimalDigits",
            Self::IsUnpaddedDecimal => "isUnpaddedDecimal",
            Self::DecodeDigitsOrKey => "decodeDigitsOrKey",
            Self::DecodeUnpaddedOrKey => "decodeUnpaddedOrKey",
            Self::ParseDigitsDecimal => "parseDigitsDecimal",
            Self::ParseUnpaddedDecimal => "parseUnpaddedDecimal",
            Self::IsArrayIndexText => "isArrayIndexText",
        }
    }

    fn for_site(policy: IndexPolicyKind, contract: IndexCallerContract) -> Option<Self> {
        match (policy, contract) {
            (IndexPolicyKind::AllDigits, IndexCallerContract::BoolCheckWithParseInt) => Some(Self::HasDecimalDigits),
            (IndexPolicyKind::UnpaddedDecimal, IndexCallerContract::BoolCheckWithParseInt) => Some(Self::IsUnpaddedDecimal),
            (IndexPolicyKind::AllDigits, IndexCallerContract::DecodeNumberOrKey) => Some(Self::DecodeDigitsOrKey),
            (IndexPolicyKind::UnpaddedDecimal, IndexCallerContract::DecodeNumberOrKey) => Some(Self::DecodeUnpaddedOrKey),
            (IndexPolicyKind::AllDigits, IndexCallerContract::ParseNumberOrThrow) => Some(Self::ParseDigitsDecimal),
            (IndexPolicyKind::UnpaddedDecimal, IndexCallerContract::ParseNumberOrThrow) => Some(Self::ParseUnpaddedDecimal),
            (IndexPolicyKind::CanonicalArrayIndex, IndexCallerContract::CanonicalIndexBranch) => Some(Self::IsArrayIndexText),
            _ => None,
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
        let quote = if text.contains("from \"") || !text.contains("from '") { '"' } else { '\'' };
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

/// Synthesize one atomic, behavior-preserving, 46-state-DFA-verified multi-file refactor
/// for a chosen subset of `group.members` (spanning `>= 3` distinct files).
pub fn synthesize_index_policy_subset(
    program: &Program,
    group: &IndexPolicyGroup,
    selected_members: &[IndexPolicyMember],
) -> Option<IndexPolicyPlan> {
    let distinct_files: BTreeSet<FileId> = selected_members.iter().map(|m| m.file).collect();
    if distinct_files.len() < 3 || distinct_files.len() > MAX_INDEX_POLICY_CALLERS {
        return None;
    }

    let primary = selected_members.first()?;
    let primary_text = program.snapshot.text(&program.files[primary.file].path)?;
    let primary_style = FileStyle::detect(primary_text, program, primary.file, &distinct_files, &group.package_dir);

    let mut exports_needed: BTreeSet<HelperExport> = BTreeSet::new();
    for m in selected_members {
        let site = &program.files[m.file].index_policy.sites[m.site_index];
        let helper = HelperExport::for_site(site.policy, site.contract)?;
        exports_needed.insert(helper);
    }

    let is_ts = matches!(group.leaf_path.as_str().rsplit('.').next(), Some("ts" | "tsx" | "mts" | "cts"));
    let leaf_text = render_leaf_module(&exports_needed, is_ts, &primary_style);
    with_semantic(&group.leaf_path, &leaf_text, |_, _| ())?;

    let mut members_by_file: BTreeMap<FileId, Vec<&IndexPolicyMember>> = BTreeMap::new();
    for m in selected_members {
        members_by_file.entry(m.file).or_default().push(m);
    }

    let mut final_edits: Vec<TextReplacement> = Vec::new();
    let mut after_texts: BTreeMap<FileId, Arc<str>> = BTreeMap::new();

    for (&caller_file, file_members) in &members_by_file {
        let caller_path = &program.files[caller_file].path;
        let caller_text = program.snapshot.text(caller_path)?;
        let style = FileStyle::detect(caller_text, program, caller_file, &distinct_files, &group.package_dir);

        let import_spec = relative_specifier(caller_path, &group.leaf_path, &style.ext_sample);
        if import_spec.contains("/./") || import_spec.contains("//") {
            return None;
        }

        let mut needed_in_file: BTreeSet<HelperExport> = BTreeSet::new();
        for m in file_members {
            let site = &program.files[caller_file].index_policy.sites[m.site_index];
            needed_in_file.insert(HelperExport::for_site(site.policy, site.contract)?);
        }

        let mut local_names: BTreeMap<HelperExport, String> = BTreeMap::new();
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

        // 1. Delete removable private regex declarations whose every use is rewritten.
        let mut del_spans: Vec<(u32, u32)> = Vec::new();
        for m in file_members {
            let site = &program.files[caller_file].index_policy.sites[m.site_index];
            if let Some(sp) = site.decl_stmt_span {
                del_spans.push(sp);
            }
        }
        del_spans.sort_unstable();
        del_spans.dedup();

        let mut line_deletions: Vec<(u32, u32)> = Vec::new();
        for (s, e) in del_spans {
            let (ds, mut de) = statement_deletion_bounds(caller_text, s as usize, e as usize);
            if (ds == 0 || caller_text[..ds].ends_with("\n\n") || caller_text[..ds].ends_with("\r\n\r\n"))
                && caller_text[de..].starts_with(style.nl)
            {
                de += style.nl.len();
            }
            line_deletions.push((ds as u32, de as u32));
        }
        for (ds, de) in merge_ranges(line_deletions) {
            raw_edits.push((ds, de, String::new()));
        }

        // 2. Rewrite each decision site with its exact behavior-preserving adapter call.
        let mut used_temps: BTreeSet<String> = BTreeSet::new();
        for m in file_members {
            let site = &program.files[caller_file].index_policy.sites[m.site_index];
            let helper = HelperExport::for_site(site.policy, site.contract)?;
            let callee = &local_names[&helper];
            let arg = &site.arg_name;

            match site.contract {
                IndexCallerContract::DecodeNumberOrKey | IndexCallerContract::BoolCheckWithParseInt => {
                    raw_edits.push((site.decision_span.0, site.decision_span.1, format!("{callee}({arg})")));
                }
                IndexCallerContract::ParseNumberOrThrow => {
                    let ret_span = site.return_expr_span?;
                    let tmp = choose_fresh_temp(caller_text, &used_temps)?;
                    used_temps.insert(tmp.clone());
                    let indent = line_indent(caller_text, site.decision_span.0 as usize);
                    let header = format!(
                        "const {tmp} = {callee}({arg}){semi}{nl}{indent}if ({tmp} === undefined)",
                        semi = style.semi,
                        nl = style.nl
                    );
                    raw_edits.push((site.decision_span.0, site.decision_span.1, header));
                    raw_edits.push((ret_span.0, ret_span.1, tmp));
                }
                IndexCallerContract::CanonicalIndexBranch => {
                    let replacement = if site.needs_string_guard {
                        format!("typeof {arg} === {q}string{q} && {callee}({arg})", q = style.quote)
                    } else {
                        format!("{callee}({arg})")
                    };
                    raw_edits.push((site.decision_span.0, site.decision_span.1, replacement));
                }
            }
        }

        // 3. Insert the new import statement.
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

    // 4. Independent 46-state symbolic ASCII-digit DFA proof on the final rewritten bytes.
    if verify_index_policy_equivalence(program, &group.leaf_path, &leaf_text, &after_texts).is_err() {
        return None;
    }

    let step = format!("factor shared decimal-key adapters into `{}` across {} files", group.leaf_path.as_str(), distinct_files.len());
    let candidate = RewriteCandidate {
        strategy: "consolidate-index-policy",
        step,
        edits: final_edits,
        text: Some(leaf_text.clone()),
        cascading: false,
    };
    Some(IndexPolicyPlan { candidate, created_file: (group.leaf_path.clone(), leaf_text) })
}

fn render_leaf_module(exports: &BTreeSet<HelperExport>, is_ts: bool, style: &FileStyle) -> String {
    let nl = style.nl;
    let semi = style.semi;
    let q = style.quote;

    let exp_digits = exports.contains(&HelperExport::HasDecimalDigits);
    let exp_unpadded = exports.contains(&HelperExport::IsUnpaddedDecimal);
    let exp_decode_digits = exports.contains(&HelperExport::DecodeDigitsOrKey);
    let exp_decode_unpadded = exports.contains(&HelperExport::DecodeUnpaddedOrKey);
    let exp_parse_digits = exports.contains(&HelperExport::ParseDigitsDecimal);
    let exp_parse_unpadded = exports.contains(&HelperExport::ParseUnpaddedDecimal);
    let exp_array_index = exports.contains(&HelperExport::IsArrayIndexText);

    let need_unpadded = exp_unpadded || exp_decode_unpadded || exp_parse_unpadded || exp_array_index;

    let (p_str, r_bool, r_num_str, r_num_undef) =
        if is_ts { ("text: string", ": boolean", ": number | string", ": number | undefined") } else { ("text", "", "", "") };

    let mut sections: Vec<String> = Vec::new();
    sections.push(format!("const digitsPattern = /^\\d+$/{semi}"));

    let digits_kw = if exp_digits { "export function" } else { "function" };
    sections.push(format!("{digits_kw} hasDecimalDigits({p_str}){r_bool} {{{nl}  return digitsPattern.test(text){semi}{nl}}}"));

    if need_unpadded {
        let unpadded_kw = if exp_unpadded { "export function" } else { "function" };
        sections.push(format!(
            "{unpadded_kw} isUnpaddedDecimal({p_str}){r_bool} {{{nl}  return hasDecimalDigits(text) && (text.length === 1 || !text.startsWith({q}0{q})){semi}{nl}}}"
        ));
    }

    if exp_decode_digits {
        sections.push(format!(
            "export function decodeDigitsOrKey({p_str}){r_num_str} {{{nl}  return hasDecimalDigits(text) ? Number(text) : text{semi}{nl}}}"
        ));
    }

    if exp_decode_unpadded {
        sections.push(format!(
            "export function decodeUnpaddedOrKey({p_str}){r_num_str} {{{nl}  return isUnpaddedDecimal(text) ? Number(text) : text{semi}{nl}}}"
        ));
    }

    if exp_parse_digits {
        sections.push(format!(
            "export function parseDigitsDecimal({p_str}){r_num_undef} {{{nl}  return hasDecimalDigits(text) ? Number(text) : undefined{semi}{nl}}}"
        ));
    }

    if exp_parse_unpadded {
        sections.push(format!(
            "export function parseUnpaddedDecimal({p_str}){r_num_undef} {{{nl}  return isUnpaddedDecimal(text) ? Number(text) : undefined{semi}{nl}}}"
        ));
    }

    if exp_array_index {
        sections.push(format!(
            "export function isArrayIndexText({p_str}){r_bool} {{{nl}  return isUnpaddedDecimal(text) && (text.length < 10 || (text.length === 10 && text < {q}4294967295{q})){semi}{nl}}}"
        ));
    }

    format!("{}{nl}", sections.join(&format!("{nl}{nl}")))
}

/// Re-verify every `divergent-index-policy` group touched by a candidate or composed `Patch`.
/// Fails closed if any caller's effective symbolic behavior diverges over the 46-state ASCII-digit DFA.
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
        let leaf_created = created_files.get(&group.leaf_path);
        let group_files: BTreeSet<FileId> = group.members.iter().map(|m| m.file).collect();
        let mut refactored_callers: BTreeMap<FileId, Arc<str>> = BTreeMap::new();
        let mut any_site_removed = false;

        for &fid in &group_files {
            let Some(after) = modified_files.get(&fid) else { continue };
            let caller_path = &program.files[fid].path;
            if file_imports_target(caller_path, after, &group.leaf_path) {
                refactored_callers.insert(fid, Arc::clone(after));
            } else if original_site_disappeared(caller_path, after, program.files[fid].index_policy.sites.len()) {
                any_site_removed = true;
            }
        }

        if leaf_created.is_none() && refactored_callers.is_empty() && !any_site_removed {
            continue;
        }
        let Some(leaf_text) = leaf_created else {
            return false;
        };
        if refactored_callers.len() < 3 {
            return false;
        }
        if verify_index_policy_equivalence(program, &group.leaf_path, leaf_text, &refactored_callers).is_err() {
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
    with_semantic(caller_path, caller_after, |ast, sem| extract_sites_from_ast(ast, sem, caller_after).len() < orig_count).unwrap_or(true)
}

#[derive(Clone, Debug)]
enum LeafSummary {
    Predicate(SymbolicPredicate),
    Adapter(SymbolicDecision),
}

struct RewrittenSlot {
    exported_name: String,
    arg_name: String,
    decision: SymbolicDecision,
    slot_span: (u32, u32),
    return_slot_span: Option<(u32, u32)>,
}

/// Independent 46-state symbolic ASCII-digit DFA equivalence verifier operating directly on final bytes.
///
/// Re-parses `leaf_text`, every original caller (`program.snapshot`), and every rewritten caller
/// (`after_texts`) from scratch with Oxc:
/// 1. Proves `leaf_path` has zero imports and compiles every helper/adapter function into a
///    `SymbolicPredicate` or `SymbolicDecision`, checking TypeScript return-type annotations,
/// 2. Verifies each caller imports cleanly from `leaf_path`, removes deleted private regex `const`s,
///    and preserves every non-blank line outside the replaced decision slot/import byte for byte,
/// 3. Symbolically expands each helper/adapter at every call site and proves exact outcome equivalence
///    against the original caller across all 46 reachable symbolic ASCII-digit DFA states.
pub fn verify_index_policy_equivalence(
    program: &Program,
    leaf_path: &RepoPath,
    leaf_text: &str,
    after_texts: &BTreeMap<FileId, Arc<str>>,
) -> Result<usize, IndexProofError> {
    if after_texts.len() < 3 {
        return Err(IndexProofError::TooFewCallers { actual: after_texts.len() });
    }

    // Step 1: Parse leaf module from final bytes and symbolically summarize every exported function.
    let exported_summaries = parse_leaf_module_summaries(leaf_path, leaf_text)?;

    // Step 2: Re-parse every original & rewritten caller and prove byte-exact context + 46-state DFA equivalence.
    let mut total_states = 0usize;
    for (&caller_file, caller_after) in after_texts {
        let caller_path = &program.files[caller_file].path;
        let caller_before =
            program.snapshot.text(caller_path).ok_or_else(|| IndexProofError::ParseFailed(caller_path.as_str().to_string()))?;

        let orig_sites = with_semantic(caller_path, caller_before, |ast, sem| extract_sites_from_ast(ast, sem, caller_before))
            .ok_or_else(|| IndexProofError::ParseFailed(caller_path.as_str().to_string()))?;
        if orig_sites.is_empty() {
            return Err(IndexProofError::CallerSiteCountMismatch { file: caller_path.as_str().to_string(), expected: 0, actual: 1 });
        }

        let states = verify_one_caller(caller_path, caller_before, caller_after, leaf_path, &exported_summaries, &orig_sites)?;
        total_states += states;
    }

    Ok(total_states)
}

fn parse_leaf_module_summaries(leaf_path: &RepoPath, leaf_text: &str) -> Result<BTreeMap<String, LeafSummary>, IndexProofError> {
    let res = with_semantic(leaf_path, leaf_text, |ast, semantic| {
        if has_any_import(ast, semantic) {
            return Err(IndexProofError::LeafHasImports { file: leaf_path.as_str().to_string() });
        }

        // Collect private top-level constant decimal regexes.
        let mut regex_consts: BTreeMap<SymbolId, IndexPolicyKind> = BTreeMap::new();
        for stmt in &ast.body {
            let Statement::VariableDeclaration(v) = stmt else { continue };
            if v.kind != VariableDeclarationKind::Const || v.declare {
                continue;
            }
            for d in &v.declarations {
                let Some(bid) = d.id.get_binding_identifier() else { continue };
                let Some(sym) = bid.symbol_id.get() else { continue };
                let Some(init) = d.init.as_ref() else { continue };
                if let Some(policy) = extract_decimal_regex_policy(init, semantic) {
                    regex_consts.insert(sym, policy);
                }
            }
        }

        // Collect all top-level function declarations (both internal and exported).
        let mut fn_nodes: BTreeMap<SymbolId, (&AstFunction<'_>, String, bool)> = BTreeMap::new();
        for stmt in &ast.body {
            match stmt {
                Statement::FunctionDeclaration(f) => {
                    if let Some(id) = f.id.as_ref()
                        && let Some(sym) = id.symbol_id.get()
                    {
                        fn_nodes.insert(sym, (f.as_ref(), id.name.to_string(), false));
                    }
                }
                Statement::ExportDeclaration(exp) => {
                    if let Declaration::FunctionDeclaration(f) = &exp.declaration
                        && let Some(id) = f.id.as_ref()
                        && let Some(sym) = id.symbol_id.get()
                    {
                        fn_nodes.insert(sym, (f.as_ref(), id.name.to_string(), true));
                    }
                }
                _ => {}
            }
        }

        let mut resolved: BTreeMap<SymbolId, LeafSummary> = BTreeMap::new();
        for (&sym, (_, name, _)) in &fn_nodes {
            let mut visiting = BTreeSet::new();
            let summary = resolve_leaf_fn(sym, &fn_nodes, &regex_consts, semantic, &mut resolved, &mut visiting, 0)
                .ok_or_else(|| IndexProofError::UnsupportedLeafBody { file: leaf_path.as_str().to_string(), function: name.clone() })?;
            resolved.insert(sym, summary);
        }

        let mut exported = BTreeMap::new();
        for (sym, (_, name, is_exported)) in &fn_nodes {
            if *is_exported && let Some(summary) = resolved.get(sym) {
                exported.insert(name.clone(), summary.clone());
            }
        }
        Ok(exported)
    });

    res.ok_or_else(|| IndexProofError::ParseFailed(leaf_path.as_str().to_string()))?
}

fn resolve_leaf_fn<'a>(
    sym: SymbolId,
    fn_nodes: &BTreeMap<SymbolId, (&'a AstFunction<'a>, String, bool)>,
    regex_consts: &BTreeMap<SymbolId, IndexPolicyKind>,
    semantic: &Semantic<'a>,
    cache: &mut BTreeMap<SymbolId, LeafSummary>,
    visiting: &mut BTreeSet<SymbolId>,
    depth: usize,
) -> Option<LeafSummary> {
    if let Some(existing) = cache.get(&sym) {
        return Some(existing.clone());
    }
    if depth > MAX_HELPER_INLINE_DEPTH || !visiting.insert(sym) {
        return None;
    }
    let (func, _, _) = fn_nodes.get(&sym)?;
    if func.r#async || func.generator || func.params.items.len() != 1 || func.params.rest.is_some() {
        visiting.remove(&sym);
        return None;
    }
    let param_bid = func.params.items[0].pattern.get_binding_identifier()?;
    let param_sym = param_bid.symbol_id.get()?;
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

    // Case 1: Adapter ternary `pred ? on_true : on_false`.
    let result = if let Expression::ConditionalExpression(cond) = unwrap_parens(ret_expr) {
        let predicate = compile_symbolic_predicate(&cond.test, param_sym, fn_nodes, regex_consts, semantic, cache, visiting, depth + 1)?;
        let on_true = compile_adapter_branch(&cond.consequent, param_sym, semantic)?;
        let on_false = compile_adapter_branch(&cond.alternate, param_sym, semantic)?;
        if !return_type_matches_adapter(func.return_type.as_deref(), on_true, on_false) {
            None
        } else {
            Some(LeafSummary::Adapter(SymbolicDecision { predicate, on_true, on_false }))
        }
    } else {
        // Case 2: Boolean predicate function.
        if let Some(rt) = func.return_type.as_deref()
            && !matches!(rt.type_annotation, TSType::TSBooleanKeyword(_))
        {
            None
        } else {
            let pred = compile_symbolic_predicate(ret_expr, param_sym, fn_nodes, regex_consts, semantic, cache, visiting, depth + 1)?;
            Some(LeafSummary::Predicate(pred))
        }
    };

    visiting.remove(&sym);
    if let Some(ref s) = result {
        cache.insert(sym, s.clone());
    }
    result
}

fn return_type_matches_adapter(
    ret: Option<&oxc_ast::ast::TSTypeAnnotation<'_>>,
    on_true: SymbolicOutcome,
    on_false: SymbolicOutcome,
) -> bool {
    let Some(rt) = ret else { return true };
    let TSType::TSUnionType(u) = &rt.type_annotation else { return false };
    let mut has_num = false;
    let mut has_str = false;
    let mut has_undef = false;
    for t in &u.types {
        match t {
            TSType::TSNumberKeyword(_) => has_num = true,
            TSType::TSStringKeyword(_) => has_str = true,
            TSType::TSUndefinedKeyword(_) => has_undef = true,
            _ => return false,
        }
    }
    match (on_true, on_false) {
        (SymbolicOutcome::NumberOfInput, SymbolicOutcome::OriginalInput)
        | (SymbolicOutcome::OriginalInput, SymbolicOutcome::NumberOfInput) => has_num && has_str && !has_undef,
        (SymbolicOutcome::NumberOfInput, SymbolicOutcome::Undefined) | (SymbolicOutcome::Undefined, SymbolicOutcome::NumberOfInput) => {
            has_num && has_undef && !has_str
        }
        _ => false,
    }
}

fn compile_adapter_branch(expr: &Expression<'_>, param_sym: SymbolId, semantic: &Semantic<'_>) -> Option<SymbolicOutcome> {
    match unwrap_parens(expr) {
        Expression::Identifier(id) => {
            if id.name.as_str() == "undefined"
                && id.reference_id.get().is_some_and(|rid| semantic.scoping().get_reference(rid).symbol_id().is_none())
            {
                return Some(SymbolicOutcome::Undefined);
            }
            let rid = id.reference_id.get()?;
            (semantic.scoping().get_reference(rid).symbol_id() == Some(param_sym)).then_some(SymbolicOutcome::OriginalInput)
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Void => Some(SymbolicOutcome::Undefined),
        Expression::CallExpression(call) => {
            if call.optional || call.type_arguments.is_some() || call.arguments.len() != 1 || !is_global_number_obj(&call.callee, semantic)
            {
                return None;
            }
            let arg = call.arguments[0].as_expression()?;
            let Expression::Identifier(id) = unwrap_parens(arg) else { return None };
            let rid = id.reference_id.get()?;
            (semantic.scoping().get_reference(rid).symbol_id() == Some(param_sym)).then_some(SymbolicOutcome::NumberOfInput)
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn compile_symbolic_predicate<'a>(
    expr: &'a Expression<'a>,
    param_sym: SymbolId,
    fn_nodes: &BTreeMap<SymbolId, (&'a AstFunction<'a>, String, bool)>,
    regex_consts: &BTreeMap<SymbolId, IndexPolicyKind>,
    semantic: &Semantic<'a>,
    cache: &mut BTreeMap<SymbolId, LeafSummary>,
    visiting: &mut BTreeSet<SymbolId>,
    depth: usize,
) -> Option<SymbolicPredicate> {
    if depth > MAX_HELPER_INLINE_DEPTH + 4 {
        return None;
    }
    match unwrap_parens(expr) {
        Expression::BooleanLiteral(b) => Some(SymbolicPredicate::Const(b.value)),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            let inner = compile_symbolic_predicate(&u.argument, param_sym, fn_nodes, regex_consts, semantic, cache, visiting, depth + 1)?;
            Some(SymbolicPredicate::Not(Box::new(inner)))
        }
        Expression::LogicalExpression(log) => {
            let left = compile_symbolic_predicate(&log.left, param_sym, fn_nodes, regex_consts, semantic, cache, visiting, depth + 1)?;
            let right = compile_symbolic_predicate(&log.right, param_sym, fn_nodes, regex_consts, semantic, cache, visiting, depth + 1)?;
            match log.operator {
                LogicalOperator::And => Some(SymbolicPredicate::And(Box::new(left), Box::new(right))),
                LogicalOperator::Or => Some(SymbolicPredicate::Or(Box::new(left), Box::new(right))),
                LogicalOperator::Coalesce => None,
            }
        }
        Expression::CallExpression(call) => {
            if call.optional || call.type_arguments.is_some() || call.arguments.len() != 1 {
                return None;
            }
            let arg = call.arguments[0].as_expression()?;
            match unwrap_parens(&call.callee) {
                // `digits.test(text)` or `/^\d+$/.test(text)` or `text.startsWith("0")`
                Expression::StaticMemberExpression(mem) if !mem.optional => {
                    let prop = mem.property.name.as_str();
                    if prop == "test" && is_param_ident(arg, param_sym, semantic) {
                        match unwrap_parens(&mem.object) {
                            Expression::RegExpLiteral(re) => {
                                let policy = IndexPolicyKind::from_regex(re.regex.pattern.text.as_str(), &re.regex.flags.to_string())?;
                                Some(SymbolicPredicate::Policy(policy))
                            }
                            Expression::Identifier(id) => {
                                let rid = id.reference_id.get()?;
                                let sym = semantic.scoping().get_reference(rid).symbol_id()?;
                                let policy = *regex_consts.get(&sym)?;
                                Some(SymbolicPredicate::Policy(policy))
                            }
                            _ => None,
                        }
                    } else if prop == "startsWith" && is_param_ident(&mem.object, param_sym, semantic) {
                        if matches!(unwrap_parens(arg), Expression::StringLiteral(s) if s.value.as_str() == Some("0")) {
                            Some(SymbolicPredicate::StartsWithZero)
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                }
                // Local helper call `hasDecimalDigits(text)` / `isUnpaddedDecimal(text)`
                Expression::Identifier(id) if is_param_ident(arg, param_sym, semantic) => {
                    let rid = id.reference_id.get()?;
                    let target_sym = semantic.scoping().get_reference(rid).symbol_id()?;
                    match resolve_leaf_fn(target_sym, fn_nodes, regex_consts, semantic, cache, visiting, depth + 1)? {
                        LeafSummary::Predicate(p) => Some(p),
                        LeafSummary::Adapter(_) => None,
                    }
                }
                _ => None,
            }
        }
        Expression::BinaryExpression(bin) => {
            let op = match bin.operator {
                BinaryOperator::StrictEquality => SymbolicCmp::Eq,
                BinaryOperator::StrictInequality => SymbolicCmp::Ne,
                BinaryOperator::LessThan => SymbolicCmp::Lt,
                BinaryOperator::LessEqualThan => SymbolicCmp::Le,
                BinaryOperator::GreaterThan => SymbolicCmp::Gt,
                BinaryOperator::GreaterEqualThan => SymbolicCmp::Ge,
                _ => return None,
            };
            // `text.length <op> k` or `k <op> text.length`
            if is_param_length(&bin.left, param_sym, semantic)
                && let Some(k) = eval_uint_const(&bin.right)
            {
                return usize::try_from(k).ok().map(|v| SymbolicPredicate::LengthCmp(op, v));
            }
            if is_param_length(&bin.right, param_sym, semantic)
                && let Some(k) = eval_uint_const(&bin.left)
            {
                return usize::try_from(k).ok().map(|v| SymbolicPredicate::LengthCmp(op.flip(), v));
            }
            // `text[0] === "0"` or `text.charCodeAt(0) === 48`
            if op == SymbolicCmp::Eq || op == SymbolicCmp::Ne {
                let starts_zero = (is_param_index_zero(&bin.left, param_sym, semantic) && is_zero_string(&bin.right))
                    || (is_param_index_zero(&bin.right, param_sym, semantic) && is_zero_string(&bin.left))
                    || (is_param_char_code_zero(&bin.left, param_sym, semantic) && eval_uint_const(&bin.right) == Some(48))
                    || (is_param_char_code_zero(&bin.right, param_sym, semantic) && eval_uint_const(&bin.left) == Some(48));
                if starts_zero {
                    return Some(if op == SymbolicCmp::Eq {
                        SymbolicPredicate::StartsWithZero
                    } else {
                        SymbolicPredicate::Not(Box::new(SymbolicPredicate::StartsWithZero))
                    });
                }
            }
            // `text <op> "4294967295"` or `"4294967295" <op> text`
            if is_param_ident(&bin.left, param_sym, semantic)
                && let Expression::StringLiteral(s) = unwrap_parens(&bin.right)
                && let Some(val) = s.value.as_str()
            {
                return Some(SymbolicPredicate::LexCmpLimit { op, limit: val.to_string() });
            }
            if is_param_ident(&bin.right, param_sym, semantic)
                && let Expression::StringLiteral(s) = unwrap_parens(&bin.left)
                && let Some(val) = s.value.as_str()
            {
                return Some(SymbolicPredicate::LexCmpLimit { op: op.flip(), limit: val.to_string() });
            }
            // `Number(text) <op> limit` or `limit <op> Number(text)`
            if is_number_of_param(&bin.left, param_sym, semantic)
                && let Some(limit) = eval_uint_const(&bin.right)
            {
                return Some(SymbolicPredicate::NumericCmpLimit { op, limit });
            }
            if is_number_of_param(&bin.right, param_sym, semantic)
                && let Some(limit) = eval_uint_const(&bin.left)
            {
                return Some(SymbolicPredicate::NumericCmpLimit { op: op.flip(), limit });
            }
            None
        }
        _ => None,
    }
}

fn is_param_ident(expr: &Expression<'_>, param_sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    let Expression::Identifier(id) = unwrap_parens(expr) else { return false };
    id.reference_id.get().is_some_and(|rid| semantic.scoping().get_reference(rid).symbol_id() == Some(param_sym))
}

fn is_param_length(expr: &Expression<'_>, param_sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    let Expression::StaticMemberExpression(mem) = unwrap_parens(expr) else { return false };
    !mem.optional && mem.property.name.as_str() == "length" && is_param_ident(&mem.object, param_sym, semantic)
}

fn is_param_index_zero(expr: &Expression<'_>, param_sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    let Expression::ComputedMemberExpression(mem) = unwrap_parens(expr) else { return false };
    !mem.optional && is_param_ident(&mem.object, param_sym, semantic) && eval_uint_const(&mem.expression) == Some(0)
}

fn is_param_char_code_zero(expr: &Expression<'_>, param_sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    let Expression::CallExpression(call) = unwrap_parens(expr) else { return false };
    if call.optional || call.arguments.len() != 1 {
        return false;
    }
    let Expression::StaticMemberExpression(mem) = unwrap_parens(&call.callee) else { return false };
    !mem.optional
        && mem.property.name.as_str() == "charCodeAt"
        && is_param_ident(&mem.object, param_sym, semantic)
        && call.arguments[0].as_expression().and_then(eval_uint_const) == Some(0)
}

fn is_zero_string(expr: &Expression<'_>) -> bool {
    matches!(unwrap_parens(expr), Expression::StringLiteral(s) if s.value.as_str() == Some("0"))
}

fn is_number_of_param(expr: &Expression<'_>, param_sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    let Expression::CallExpression(call) = unwrap_parens(expr) else { return false };
    !call.optional
        && call.arguments.len() == 1
        && is_global_number_obj(&call.callee, semantic)
        && call.arguments[0].as_expression().is_some_and(|a| is_param_ident(a, param_sym, semantic))
}

fn verify_one_caller(
    caller_path: &RepoPath,
    caller_before: &str,
    caller_after: &str,
    leaf_path: &RepoPath,
    exported_summaries: &BTreeMap<String, LeafSummary>,
    orig_sites: &[crate::model::IndexPolicySite],
) -> Result<usize, IndexProofError> {
    let res = with_semantic(caller_path, caller_after, |ast, semantic| {
        // 1. Removed private `const` regex declarations must no longer exist at top level.
        let removed_names: BTreeSet<&str> =
            orig_sites.iter().filter(|s| s.decl_stmt_span.is_some()).filter_map(|s| s.decl_name.as_deref()).collect();
        if !removed_names.is_empty() {
            for stmt in &ast.body {
                if let Statement::VariableDeclaration(v) = stmt
                    && v.kind == VariableDeclarationKind::Const
                {
                    for d in &v.declarations {
                        if let Some(bid) = d.id.get_binding_identifier()
                            && removed_names.contains(bid.name.as_str())
                        {
                            return Err(IndexProofError::CallerOriginalDeclStillPresent {
                                file: caller_path.as_str().to_string(),
                                name: bid.name.to_string(),
                            });
                        }
                    }
                }
            }
        }

        // 2. Locate all static value imports pointing cleanly to `leaf_path`.
        let mut imported_bindings: BTreeMap<SymbolId, (String, String)> = BTreeMap::new();
        let mut import_stmt_spans: Vec<(u32, u32)> = Vec::new();
        for stmt in &ast.body {
            let Statement::ImportDeclaration(decl) = stmt else { continue };
            if decl.import_kind == ImportOrExportKind::Type {
                continue;
            }
            let Some(spec_str) = decl.source.value.as_str() else { continue };
            if !relative_specifier_points_to(caller_path, spec_str, leaf_path) {
                continue;
            }
            if spec_str.contains("/./") || spec_str.contains("//") {
                return Err(IndexProofError::UnnormalizedSpecifier {
                    file: caller_path.as_str().to_string(),
                    specifier: spec_str.to_string(),
                });
            }
            let Some(specs) = &decl.specifiers else { continue };
            let mut matched_any = false;
            for spec in specs {
                let ImportDeclarationSpecifier::ImportSpecifier(s) = spec else { continue };
                if s.import_kind == ImportOrExportKind::Type {
                    continue;
                }
                let Some(exp_name) = module_export_name(&s.imported) else { continue };
                if !exported_summaries.contains_key(&exp_name) {
                    return Err(IndexProofError::UnknownImportedHelper { file: caller_path.as_str().to_string(), export_name: exp_name });
                }
                if let Some(sym) = s.local.symbol_id.get() {
                    imported_bindings.insert(sym, (exp_name, s.local.name.to_string()));
                    matched_any = true;
                }
            }
            if matched_any {
                import_stmt_spans.push((decl.span.start, decl.span.end));
            }
        }

        if imported_bindings.is_empty() {
            return Err(IndexProofError::MissingCallerImport {
                file: caller_path.as_str().to_string(),
                leaf: leaf_path.as_str().to_string(),
            });
        }

        // 3. Reconstruct every call site referencing the imported helpers.
        let scoping = semantic.scoping();
        let nodes = semantic.nodes();
        let mut rewritten_slots: Vec<RewrittenSlot> = Vec::new();

        for (&sym, (exp_name, local_name)) in &imported_bindings {
            let summary = &exported_summaries[exp_name];
            for reference in scoping.get_resolved_references(sym) {
                if reference.is_write() || reference.is_type() {
                    return Err(IndexProofError::CallerUnsupportedUse {
                        file: caller_path.as_str().to_string(),
                        binding: local_name.clone(),
                    });
                }
                let ref_span = nodes.get_node(reference.node_id()).span();
                let parent = nodes.parent_node(reference.node_id());
                let AstKind::CallExpression(call) = parent.kind() else {
                    return Err(IndexProofError::CallerUnsupportedUse {
                        file: caller_path.as_str().to_string(),
                        binding: local_name.clone(),
                    });
                };
                if call.optional || call.callee.span() != ref_span || call.type_arguments.is_some() || call.arguments.len() != 1 {
                    return Err(IndexProofError::CallerUnsupportedUse {
                        file: caller_path.as_str().to_string(),
                        binding: local_name.clone(),
                    });
                }
                let Some(arg_expr) = call.arguments[0].as_expression() else {
                    return Err(IndexProofError::CallerUnsupportedUse {
                        file: caller_path.as_str().to_string(),
                        binding: local_name.clone(),
                    });
                };
                let Expression::Identifier(arg_id) = unwrap_parens(arg_expr) else {
                    return Err(IndexProofError::CallerUnsupportedUse {
                        file: caller_path.as_str().to_string(),
                        binding: local_name.clone(),
                    });
                };
                let arg_name = arg_id.name.to_string();

                let slot = match summary {
                    LeafSummary::Predicate(pred) => {
                        let slot_span = find_enclosing_typeof_string_guard(semantic, parent.id(), &arg_name)
                            .unwrap_or((call.span.start, call.span.end));
                        RewrittenSlot {
                            exported_name: exp_name.clone(),
                            arg_name,
                            decision: SymbolicDecision {
                                predicate: pred.clone(),
                                on_true: SymbolicOutcome::Bool(true),
                                on_false: SymbolicOutcome::Bool(false),
                            },
                            slot_span,
                            return_slot_span: None,
                        }
                    }
                    LeafSummary::Adapter(dec)
                        if dec.on_true == SymbolicOutcome::Undefined || dec.on_false == SymbolicOutcome::Undefined =>
                    {
                        let Some((guard_span, ret_span)) = match_undefined_throw_adapter_usage(semantic, caller_after, parent.id()) else {
                            return Err(IndexProofError::CallerUnsupportedUse {
                                file: caller_path.as_str().to_string(),
                                binding: local_name.clone(),
                            });
                        };
                        let resolved_dec = SymbolicDecision {
                            predicate: dec.predicate.clone(),
                            on_true: if dec.on_true == SymbolicOutcome::Undefined {
                                SymbolicOutcome::ThrowAtOriginalSite
                            } else {
                                dec.on_true
                            },
                            on_false: if dec.on_false == SymbolicOutcome::Undefined {
                                SymbolicOutcome::ThrowAtOriginalSite
                            } else {
                                dec.on_false
                            },
                        };
                        RewrittenSlot {
                            exported_name: exp_name.clone(),
                            arg_name,
                            decision: resolved_dec,
                            slot_span: guard_span,
                            return_slot_span: Some(ret_span),
                        }
                    }
                    LeafSummary::Adapter(dec) => RewrittenSlot {
                        exported_name: exp_name.clone(),
                        arg_name,
                        decision: dec.clone(),
                        slot_span: (call.span.start, call.span.end),
                        return_slot_span: None,
                    },
                };
                rewritten_slots.push(slot);
            }
        }

        rewritten_slots.sort_by_key(|s| (s.slot_span.0, s.slot_span.1));
        if rewritten_slots.len() != orig_sites.len() {
            return Err(IndexProofError::CallerSiteCountMismatch {
                file: caller_path.as_str().to_string(),
                expected: orig_sites.len(),
                actual: rewritten_slots.len(),
            });
        }

        // 4. Verify byte-exact preservation of everything outside removed decls, new imports, and decision slots.
        if !context_preserved_byte_exact(caller_before, orig_sites, caller_after, &import_stmt_spans, &rewritten_slots) {
            return Err(IndexProofError::CallerContextChanged { file: caller_path.as_str().to_string() });
        }

        // 5. Run the 46-state symbolic ASCII-digit DFA equivalence proof at every call site!
        let mut caller_states = 0usize;
        for (orig, rew) in orig_sites.iter().zip(&rewritten_slots) {
            if orig.arg_name != rew.arg_name {
                return Err(IndexProofError::CallerArgumentMismatch {
                    file: caller_path.as_str().to_string(),
                    expected: orig.arg_name.clone(),
                    actual: rew.arg_name.clone(),
                });
            }
            let expected_dec = SymbolicDecision::for_original(orig.policy, orig.contract);
            match prove_symbolic_decision_equivalence(&expected_dec, &rew.decision) {
                Ok(states) => caller_states += states,
                Err(IndexEquivalenceError::Counterexample { shortest, expected, actual, states_visited }) => {
                    return Err(IndexProofError::BehaviorMismatch {
                        file: caller_path.as_str().to_string(),
                        counterexample: shortest,
                        expected,
                        actual,
                        states_visited,
                    });
                }
                Err(IndexEquivalenceError::UnsupportedPredicate) => {
                    return Err(IndexProofError::UnsupportedLeafBody {
                        file: leaf_path.as_str().to_string(),
                        function: rew.exported_name.clone(),
                    });
                }
                Err(IndexEquivalenceError::StateLimitExceeded { states_visited }) => {
                    return Err(IndexProofError::StateLimitExceeded { file: caller_path.as_str().to_string(), states_visited });
                }
            }
        }

        Ok(caller_states)
    });

    res.ok_or_else(|| IndexProofError::ParseFailed(caller_path.as_str().to_string()))?
}

fn find_enclosing_typeof_string_guard(semantic: &Semantic<'_>, call_id: oxc_semantic::NodeId, arg_name: &str) -> Option<(u32, u32)> {
    let parent = semantic.nodes().parent_node(call_id);
    let AstKind::LogicalExpression(log) = parent.kind() else { return None };
    if log.operator != LogicalOperator::And {
        return None;
    }
    let Expression::BinaryExpression(bin) = unwrap_parens(&log.left) else { return None };
    if bin.operator != BinaryOperator::StrictEquality {
        return None;
    }
    let matches_guard = (is_typeof_name(&bin.left, arg_name) && is_string_lit(&bin.right, "string"))
        || (is_typeof_name(&bin.right, arg_name) && is_string_lit(&bin.left, "string"));
    matches_guard.then_some((log.span.start, log.span.end))
}

fn is_typeof_name(expr: &Expression<'_>, name: &str) -> bool {
    let Expression::UnaryExpression(u) = unwrap_parens(expr) else { return false };
    u.operator == UnaryOperator::Typeof && matches!(unwrap_parens(&u.argument), Expression::Identifier(id) if id.name.as_str() == name)
}

fn is_string_lit(expr: &Expression<'_>, val: &str) -> bool {
    matches!(unwrap_parens(expr), Expression::StringLiteral(s) if s.value.as_str() == Some(val))
}

/// Match `const tmp = parseFn(x); if (tmp === undefined) { throw ... } return tmp`
/// and return `((const_decl_start, if_header_rparen_end), ret_arg_span)`.
fn match_undefined_throw_adapter_usage(
    semantic: &Semantic<'_>,
    source: &str,
    call_id: oxc_semantic::NodeId,
) -> Option<((u32, u32), (u32, u32))> {
    let nodes = semantic.nodes();
    let scoping = semantic.scoping();

    let decl_node = nodes.parent_node(call_id);
    let AstKind::VariableDeclarator(declarator) = decl_node.kind() else { return None };
    let bid = declarator.id.get_binding_identifier()?;
    let tmp_sym = bid.symbol_id.get()?;

    let var_decl_node = nodes.parent_node(decl_node.id());
    let AstKind::VariableDeclaration(var_decl) = var_decl_node.kind() else { return None };
    if var_decl.kind != VariableDeclarationKind::Const || var_decl.declarations.len() != 1 {
        return None;
    }

    // `tmp` must have exactly 2 resolved read references: the `=== undefined` guard and `return tmp`.
    let refs: Vec<_> = scoping.get_resolved_references(tmp_sym).collect();
    if refs.len() != 2 || refs.iter().any(|r| r.is_write() || r.is_type()) {
        return None;
    }

    let container = nodes.parent_node(var_decl_node.id());
    let stmts: &[Statement<'_>] = match container.kind() {
        AstKind::BlockStatement(b) => &b.body,
        AstKind::FunctionBody(b) => &b.statements,
        _ => return None,
    };
    let pos = stmts.iter().position(|s| s.span() == var_decl.span)?;
    let Statement::IfStatement(if_stmt) = stmts.get(pos + 1)? else { return None };
    let Statement::ReturnStatement(ret_stmt) = stmts.get(pos + 2)? else { return None };

    if if_stmt.alternate.is_some() || !is_eq_undefined_check(&if_stmt.test, tmp_sym, semantic) {
        return None;
    }
    let ret_arg = ret_stmt.argument.as_ref()?;
    let Expression::Identifier(ret_id) = unwrap_parens(ret_arg) else { return None };
    if ret_id.reference_id.get().and_then(|rid| scoping.get_reference(rid).symbol_id()) != Some(tmp_sym) {
        return None;
    }

    let between = source.get(if_stmt.test.span().end as usize..if_stmt.consequent.span().start as usize)?;
    let rparen_end = if_stmt.test.span().end + between.rfind(')')? as u32 + 1;
    let ret_sp = ret_arg.span();
    Some(((var_decl.span.start, rparen_end), (ret_sp.start, ret_sp.end)))
}

fn is_eq_undefined_check(expr: &Expression<'_>, sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    let Expression::BinaryExpression(bin) = unwrap_parens(expr) else { return false };
    if bin.operator != BinaryOperator::StrictEquality {
        return false;
    }
    let is_sym = |e: &Expression<'_>| matches!(unwrap_parens(e), Expression::Identifier(id) if id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id()) == Some(sym));
    let is_undef = |e: &Expression<'_>| matches!(unwrap_parens(e), Expression::Identifier(id) if id.name.as_str() == "undefined" && id.reference_id.get().is_some_and(|r| semantic.scoping().get_reference(r).symbol_id().is_none()));
    (is_sym(&bin.left) && is_undef(&bin.right)) || (is_sym(&bin.right) && is_undef(&bin.left))
}

fn context_preserved_byte_exact(
    before: &str,
    orig_sites: &[crate::model::IndexPolicySite],
    after: &str,
    import_spans: &[(u32, u32)],
    rewritten_slots: &[RewrittenSlot],
) -> bool {
    let mut before_edits: Vec<(u32, u32, &str)> = Vec::new();
    let mut del_spans: Vec<(u32, u32)> = orig_sites.iter().filter_map(|s| s.decl_stmt_span).collect();
    del_spans.sort_unstable();
    del_spans.dedup();
    for (s, e) in del_spans {
        let (ds, de) = statement_deletion_bounds(before, s as usize, e as usize);
        before_edits.push((ds as u32, de as u32, ""));
    }
    for s in orig_sites {
        if let Some(ret_sp) = s.return_expr_span {
            before_edits.push((s.decision_span.0, s.decision_span.1, "__SLOT_GUARD__"));
            before_edits.push((ret_sp.0, ret_sp.1, "__SLOT_RET__"));
        } else {
            before_edits.push((s.decision_span.0, s.decision_span.1, "__SLOT__"));
        }
    }
    let Some(norm_before) = apply_edits(before, &before_edits) else { return false };

    let mut after_edits: Vec<(u32, u32, &str)> = Vec::new();
    for &(s, e) in import_spans {
        let (ds, de) = statement_deletion_bounds(after, s as usize, e as usize);
        after_edits.push((ds as u32, de as u32, ""));
    }
    for slot in rewritten_slots {
        if let Some(ret_sp) = slot.return_slot_span {
            after_edits.push((slot.slot_span.0, slot.slot_span.1, "__SLOT_GUARD__"));
            after_edits.push((ret_sp.0, ret_sp.1, "__SLOT_RET__"));
        } else {
            after_edits.push((slot.slot_span.0, slot.slot_span.1, "__SLOT__"));
        }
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

fn choose_fresh_temp(source: &str, used: &BTreeSet<String>) -> Option<String> {
    if !contains_ident(source, "parsedIndex") && !used.contains("parsedIndex") {
        return Some("parsedIndex".to_string());
    }
    for suffix in 1..=16usize {
        let cand = format!("parsedIndex{suffix}");
        if !contains_ident(source, &cand) && !used.contains(&cand) {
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
