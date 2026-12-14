//! Multi-file AST synthesizer and independent DFA product-automaton language verifier
//! for `duplicate-regexp-language`.
//!
//! Synthesizes one zero-import leaf utility module exporting the shared constant regex literal,
//! removes each caller's private declaration (and any exclusively-used local string/array helper
//! constants), inserts normalized relative imports, updates `.test(...)` receivers when needed,
//! and independently proves exact regex language equivalence on the final rewritten bytes via
//! bounded DFA product-automaton search.

use super::{
    RewriteCandidate, TextReplacement, apply_edits, contains_ident, header_insert_offset, newline, statement_deletion_bounds, with_semantic,
};
use crate::front::regexp_language::extract_exported_const_matcher;
use crate::model::{EquivalenceError, FileId, Program, RepoPath, prove_dfa_equivalence};
use crate::plan::patch::Patch;
use crate::rules::regexp_language::{RegExpGroupMember, RegExpLanguageGroup, detect};
use crate::workspace::join;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Declaration, Expression, ImportDeclarationSpecifier, ImportOrExportKind, ModuleExportName, Statement, VariableDeclarationKind,
};
use oxc_semantic::SymbolId;
use oxc_span::GetSpan;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// Output of `synthesize_regexp_language`: edits to existing callers plus the created leaf module.
#[derive(Clone, Debug)]
pub struct RegExpLanguagePlan {
    pub candidate: RewriteCandidate,
    pub created_file: (RepoPath, String),
}

/// Detailed rejection reason returned by the independent DFA language-equivalence verifier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RegExpProofError {
    ParseFailed(String),
    MissingLeafModule(String),
    LeafHasImports { file: String },
    MissingLeafExport { file: String, export_name: String },
    UnsupportedLeafPattern { file: String, export_name: String },
    MissingCallerImport { file: String, export_name: String },
    UnnormalizedSpecifier { file: String, specifier: String },
    CallerImportTargetMismatch { file: String, specifier: String, expected: String },
    CallerOriginalDeclStillPresent { file: String, name: String },
    CallerUseMismatch { file: String, expected_calls: usize, actual_calls: usize },
    CallerNonBooleanUse { file: String, binding: String },
    LanguageMismatch { file: String, counterexample: String, original_accepts: bool, rewritten_accepts: bool, states_visited: usize },
    ProductStateLimitExceeded { file: String, states_visited: usize },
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
        let quote = if text.contains("from \"") { '"' } else { '\'' };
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

/// Synthesize one atomic, DFA-verified multi-file consolidation plan for `group`.
pub fn synthesize_regexp_language(program: &Program, group: &RegExpLanguageGroup) -> Option<RegExpLanguagePlan> {
    let primary = &group.members[0];
    let primary_text = program.snapshot.text(&program.files[primary.file].path)?;
    let distinct_files: BTreeSet<FileId> = group.members.iter().map(|m| m.file).collect();
    let primary_style = FileStyle::detect(primary_text, program, primary.file, &distinct_files, &group.package_dir);

    let literal = group.canonical_matcher.render_literal();
    let leaf_text = format!("export const {} = {}{}{}", group.export_name, literal, primary_style.semi, primary_style.nl);
    with_semantic(&group.leaf_path, &leaf_text, |_, _| ())?;

    let mut members_by_file: BTreeMap<FileId, Vec<&RegExpGroupMember>> = BTreeMap::new();
    for m in &group.members {
        members_by_file.entry(m.file).or_default().push(m);
    }

    let mut final_edits: Vec<TextReplacement> = Vec::new();
    let mut after_texts: BTreeMap<FileId, Arc<str>> = BTreeMap::new();

    for (&caller_file, file_members) in &members_by_file {
        let caller_path = &program.files[caller_file].path;
        let caller_text = program.snapshot.text(caller_path)?;
        let style = FileStyle::detect(caller_text, program, caller_file, &distinct_files, &group.package_dir);

        let local_binding = choose_caller_local_binding(program, caller_file, caller_text, file_members, &group.export_name);
        let import_spec = relative_specifier(caller_path, &group.leaf_path, &style.ext_sample);
        if import_spec.contains("/./") || import_spec.contains("//") {
            return None;
        }
        let import_clause = if local_binding == group.export_name {
            group.export_name.clone()
        } else {
            format!("{} as {}", group.export_name, local_binding)
        };
        let import_line = format!("import {{ {import_clause} }} from {q}{import_spec}{q}{semi}", q = style.quote, semi = style.semi);

        let mut raw_edits: Vec<(u32, u32, String)> = Vec::new();

        // 1. Delete private regex declarations and any exclusively-used local string/array helper constants.
        let mut del_spans: Vec<(u32, u32)> = Vec::new();
        for m in file_members {
            let decl = &program.files[caller_file].regexp_language.decls[m.decl_index];
            del_spans.push(decl.decl_stmt_span);
            del_spans.extend(decl.helper_stmt_spans.iter().copied());
        }
        del_spans.sort_unstable();
        del_spans.dedup();

        let mut line_deletions: Vec<(u32, u32)> = Vec::new();
        for (s, e) in del_spans {
            let (ds, mut de) = statement_deletion_bounds(caller_text, s as usize, e as usize);
            // Collapse a resulting double blank line after deleting a standalone top-level const.
            if (ds == 0 || caller_text[..ds].ends_with("\n\n") || caller_text[..ds].ends_with("\r\n\r\n"))
                && caller_text[de..].starts_with(style.nl)
            {
                de += style.nl.len();
            }
            line_deletions.push((ds as u32, de as u32));
        }
        let merged_deletions = merge_ranges(line_deletions);
        for (ds, de) in &merged_deletions {
            raw_edits.push((*ds, *de, String::new()));
        }

        // 2. Rename `.test(...)` receivers when the caller adopts the shared export name directly.
        for m in file_members {
            let decl = &program.files[caller_file].regexp_language.decls[m.decl_index];
            if decl.name != local_binding {
                for call in &decl.test_calls {
                    raw_edits.push((call.receiver_span.0, call.receiver_span.1, local_binding.clone()));
                }
            }
        }

        // 3. Insert the new import statement after existing imports (or at header offset).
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

    // 4. Independent DFA product-automaton language-equivalence proof on the final rewritten bytes.
    if verify_regexp_language_equivalence(program, group, &group.leaf_path, &group.export_name, &leaf_text, &after_texts).is_err() {
        return None;
    }

    let step = format!("share `{}` in `{}` across {} files", group.export_name, group.leaf_path.as_str(), distinct_files.len());
    let candidate = RewriteCandidate {
        strategy: "consolidate-regexp-language",
        step,
        edits: final_edits,
        text: Some(leaf_text.clone()),
        cascading: false,
    };
    Some(RegExpLanguagePlan { candidate, created_file: (group.leaf_path.clone(), leaf_text) })
}

/// Re-verify every `duplicate-regexp-language` group touched by a composed endstate `Patch`.
/// Suppresses the composed selection if any caller's effective regex language diverges or breaks.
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
        let touches_primary = modified_files.contains_key(&group.members[0].file);
        if leaf_created.is_none() && !touches_primary {
            continue;
        }
        // Only require verification when the composed patch actually targets this group's consolidation.
        let primary_removed = modified_files.get(&group.members[0].file).is_some_and(|after| {
            let primary_decl = &program.files[group.members[0].file].regexp_language.decls[group.members[0].decl_index];
            !has_top_level_private_const_decl(&program.files[group.members[0].file].path, after, &primary_decl.name)
        });
        if leaf_created.is_none() && !primary_removed {
            continue;
        }
        let Some(leaf_text) = leaf_created else {
            return false;
        };
        if verify_regexp_language_equivalence(program, &group, &group.leaf_path, &group.export_name, leaf_text, &modified_files).is_err() {
            return false;
        }
    }
    true
}

/// Independent DFA product-automaton language-equivalence verifier operating directly on final bytes.
///
/// Re-parses `leaf_text` and every caller's rewritten bytes from scratch with Oxc, verifies:
/// 1. `leaf_path` has zero imports and exports a constant supported extension-matcher regex named `export_name`,
/// 2. Every caller imports `export_name` from a normalized relative specifier resolving to `leaf_path`,
/// 3. Every caller removes its private declaration and uses the imported binding exclusively for `.test(arg)`
///    with identical ordered argument AST fingerprints,
/// 4. The DFA product-automaton search proves exact UTF-16 string language equality between each original
///    caller regex and the shared exported regex (failing with the shortest counterexample, e.g. `".styl"`).
pub fn verify_regexp_language_equivalence(
    program: &Program,
    group: &RegExpLanguageGroup,
    leaf_path: &RepoPath,
    export_name: &str,
    leaf_text: &str,
    after_texts: &BTreeMap<FileId, Arc<str>>,
) -> Result<usize, RegExpProofError> {
    // Step 1: Parse leaf module from final bytes, reject any imports, and extract exported matcher.
    let leaf_matcher = with_semantic(leaf_path, leaf_text, |ast, semantic| {
        if has_any_import(ast, semantic) {
            return Err(RegExpProofError::LeafHasImports { file: leaf_path.as_str().to_string() });
        }
        if !exports_value_name(ast, export_name) {
            return Err(RegExpProofError::MissingLeafExport { file: leaf_path.as_str().to_string(), export_name: export_name.to_string() });
        }
        extract_exported_const_matcher(ast, semantic, export_name).ok_or_else(|| RegExpProofError::UnsupportedLeafPattern {
            file: leaf_path.as_str().to_string(),
            export_name: export_name.to_string(),
        })
    })
    .ok_or_else(|| RegExpProofError::ParseFailed(leaf_path.as_str().to_string()))??;

    // Step 2: Re-parse every participating caller and prove exact call-site + DFA language equivalence.
    let mut members_by_file: BTreeMap<FileId, Vec<&RegExpGroupMember>> = BTreeMap::new();
    for m in &group.members {
        members_by_file.entry(m.file).or_default().push(m);
    }

    let mut total_states = 0usize;
    for (caller_file, file_members) in members_by_file {
        let caller_path = &program.files[caller_file].path;
        let caller_before =
            program.snapshot.text(caller_path).ok_or_else(|| RegExpProofError::ParseFailed(caller_path.as_str().to_string()))?;
        let caller_after = after_texts.get(&caller_file).map(AsRef::as_ref).ok_or_else(|| RegExpProofError::MissingCallerImport {
            file: caller_path.as_str().to_string(),
            export_name: export_name.to_string(),
        })?;

        let expected_arg_fps = extract_original_test_arg_fingerprints(caller_path, caller_before, program, caller_file, &file_members)?;
        let original_names: Vec<String> =
            file_members.iter().map(|m| program.files[caller_file].regexp_language.decls[m.decl_index].name.clone()).collect();

        verify_caller_rewritten_bytes(caller_path, caller_after, leaf_path, export_name, &original_names, &expected_arg_fps)?;

        for m in file_members {
            let orig_decl = &program.files[caller_file].regexp_language.decls[m.decl_index];
            match prove_dfa_equivalence(&orig_decl.matcher, &leaf_matcher) {
                Ok(states) => total_states += states,
                Err(EquivalenceError::Counterexample { shortest, left_accepts, right_accepts, states_visited }) => {
                    return Err(RegExpProofError::LanguageMismatch {
                        file: caller_path.as_str().to_string(),
                        counterexample: shortest,
                        original_accepts: left_accepts,
                        rewritten_accepts: right_accepts,
                        states_visited,
                    });
                }
                Err(EquivalenceError::StateLimitExceeded { states_visited }) => {
                    return Err(RegExpProofError::ProductStateLimitExceeded { file: caller_path.as_str().to_string(), states_visited });
                }
            }
        }
    }

    Ok(total_states)
}

fn choose_caller_local_binding(
    program: &Program,
    caller_file: FileId,
    caller_text: &str,
    file_members: &[&RegExpGroupMember],
    export_name: &str,
) -> String {
    if file_members.len() == 1 {
        let decl = &program.files[caller_file].regexp_language.decls[file_members[0].decl_index];
        if decl.name == export_name {
            return export_name.to_string();
        }
        if decl.test_calls.iter().any(|c| c.in_type_assertion) || contains_ident(caller_text, export_name) {
            return decl.name.clone();
        }
        return export_name.to_string();
    }
    let any_same = file_members.iter().any(|m| program.files[caller_file].regexp_language.decls[m.decl_index].name == export_name);
    if any_same || !contains_ident(caller_text, export_name) {
        export_name.to_string()
    } else {
        program.files[caller_file].regexp_language.decls[file_members[0].decl_index].name.clone()
    }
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

/// Coalesce abutting or zero-width-at-boundary edits into strictly non-overlapping replacements.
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

fn has_any_import(ast: &oxc_ast::ast::Program<'_>, semantic: &oxc_semantic::Semantic<'_>) -> bool {
    for stmt in &ast.body {
        if matches!(stmt, Statement::ImportDeclaration(_) | Statement::ExportFromDeclaration(_) | Statement::ExportAllDeclaration(_)) {
            return true;
        }
    }
    semantic.nodes().iter().any(|n| matches!(n.kind(), AstKind::ImportExpression(_)))
}

fn exports_value_name(ast: &oxc_ast::ast::Program<'_>, export_name: &str) -> bool {
    for stmt in &ast.body {
        match stmt {
            Statement::ExportDeclaration(exp) => {
                if let Declaration::VariableDeclaration(v) = &exp.declaration {
                    for d in &v.declarations {
                        if d.id.get_binding_identifier().is_some_and(|bid| bid.name.as_str() == export_name) {
                            return true;
                        }
                    }
                }
            }
            Statement::ExportNamedDeclaration(exp) if exp.export_kind != ImportOrExportKind::Type => {
                for spec in &exp.specifiers {
                    if spec.export_kind != ImportOrExportKind::Type && module_export_name(&spec.exported).as_deref() == Some(export_name) {
                        return true;
                    }
                }
            }
            _ => {}
        }
    }
    false
}

fn has_top_level_private_const_decl(path: &RepoPath, text: &str, name: &str) -> bool {
    with_semantic(path, text, |ast, _| {
        ast.body.iter().any(|stmt| {
            let Statement::VariableDeclaration(v) = stmt else { return false };
            v.kind == VariableDeclarationKind::Const
                && v.declarations.iter().any(|d| d.id.get_binding_identifier().is_some_and(|b| b.name.as_str() == name))
        })
    })
    .unwrap_or(false)
}

fn extract_original_test_arg_fingerprints(
    caller_path: &RepoPath,
    caller_before: &str,
    program: &Program,
    caller_file: FileId,
    members: &[&RegExpGroupMember],
) -> Result<Vec<String>, RegExpProofError> {
    let mut call_spans: Vec<(u32, u32)> = Vec::new();
    for m in members {
        for call in &program.files[caller_file].regexp_language.decls[m.decl_index].test_calls {
            call_spans.push(call.call_span);
        }
    }
    call_spans.sort_unstable();

    let res = with_semantic(caller_path, caller_before, |_ast, semantic| {
        let mut by_span: BTreeMap<(u32, u32), String> = BTreeMap::new();
        for node in semantic.nodes().iter() {
            let AstKind::CallExpression(call) = node.kind() else { continue };
            let key = (call.span.start, call.span.end);
            if !call_spans.contains(&key) {
                continue;
            }
            let Some(arg_expr) = call.arguments.first().and_then(|a| a.as_expression()) else { continue };
            by_span.insert(key, expr_fingerprint(caller_before, arg_expr));
        }
        let mut ordered = Vec::with_capacity(call_spans.len());
        for sp in &call_spans {
            let Some(fp) = by_span.remove(sp) else {
                return Err(RegExpProofError::ParseFailed(caller_path.as_str().to_string()));
            };
            ordered.push(fp);
        }
        Ok(ordered)
    });
    res.ok_or_else(|| RegExpProofError::ParseFailed(caller_path.as_str().to_string()))?
}

fn verify_caller_rewritten_bytes(
    caller_path: &RepoPath,
    caller_after: &str,
    leaf_path: &RepoPath,
    export_name: &str,
    original_names: &[String],
    expected_arg_fps: &[String],
) -> Result<(), RegExpProofError> {
    let res = with_semantic(caller_path, caller_after, |ast, semantic| {
        // 1. Original private `const` declaration(s) must be gone from top level.
        for stmt in &ast.body {
            if let Statement::VariableDeclaration(v) = stmt
                && v.kind == VariableDeclarationKind::Const
            {
                for d in &v.declarations {
                    if let Some(bid) = d.id.get_binding_identifier()
                        && original_names.iter().any(|n| n == bid.name.as_str())
                    {
                        return Err(RegExpProofError::CallerOriginalDeclStillPresent {
                            file: caller_path.as_str().to_string(),
                            name: bid.name.to_string(),
                        });
                    }
                }
            }
        }

        // 2. Locate the static value import of `export_name` pointing cleanly to `leaf_path`.
        let mut imported_sym: Option<(SymbolId, String)> = None;
        for stmt in &ast.body {
            let Statement::ImportDeclaration(decl) = stmt else { continue };
            if decl.import_kind == ImportOrExportKind::Type {
                continue;
            }
            let Some(spec_str) = decl.source.value.as_str() else { continue };
            let Some(specs) = &decl.specifiers else { continue };
            for spec in specs {
                let ImportDeclarationSpecifier::ImportSpecifier(s) = spec else { continue };
                if s.import_kind == ImportOrExportKind::Type {
                    continue;
                }
                if module_export_name(&s.imported).as_deref() != Some(export_name) {
                    continue;
                }
                if spec_str.contains("/./") || spec_str.contains("//") {
                    return Err(RegExpProofError::UnnormalizedSpecifier {
                        file: caller_path.as_str().to_string(),
                        specifier: spec_str.to_string(),
                    });
                }
                if !relative_specifier_points_to(caller_path, spec_str, leaf_path) {
                    return Err(RegExpProofError::CallerImportTargetMismatch {
                        file: caller_path.as_str().to_string(),
                        specifier: spec_str.to_string(),
                        expected: leaf_path.as_str().to_string(),
                    });
                }
                if let Some(sym) = s.local.symbol_id.get() {
                    imported_sym = Some((sym, s.local.name.to_string()));
                    break;
                }
            }
            if imported_sym.is_some() {
                break;
            }
        }

        let Some((sym, local_name)) = imported_sym else {
            return Err(RegExpProofError::MissingCallerImport {
                file: caller_path.as_str().to_string(),
                export_name: export_name.to_string(),
            });
        };

        // 3. Every reference to `sym` must be a boolean `.test(arg)` call matching original argument order.
        let scoping = semantic.scoping();
        let nodes = semantic.nodes();
        let mut actual_calls: Vec<(u32, String)> = Vec::new();
        for reference in scoping.get_resolved_references(sym) {
            if reference.is_write() || reference.is_type() {
                return Err(RegExpProofError::CallerNonBooleanUse { file: caller_path.as_str().to_string(), binding: local_name });
            }
            let ref_span = nodes.get_node(reference.node_id()).span();
            let parent = nodes.parent_node(reference.node_id());
            let AstKind::StaticMemberExpression(mem) = parent.kind() else {
                return Err(RegExpProofError::CallerNonBooleanUse { file: caller_path.as_str().to_string(), binding: local_name });
            };
            if mem.optional || mem.object.span() != ref_span || mem.property.name.as_str() != "test" {
                return Err(RegExpProofError::CallerNonBooleanUse { file: caller_path.as_str().to_string(), binding: local_name });
            }
            let grand = nodes.parent_node(parent.id());
            let AstKind::CallExpression(call) = grand.kind() else {
                return Err(RegExpProofError::CallerNonBooleanUse { file: caller_path.as_str().to_string(), binding: local_name });
            };
            if call.optional || call.callee.span() != mem.span || call.type_arguments.is_some() || call.arguments.len() != 1 {
                return Err(RegExpProofError::CallerNonBooleanUse { file: caller_path.as_str().to_string(), binding: local_name });
            }
            let Some(arg_expr) = call.arguments[0].as_expression() else {
                return Err(RegExpProofError::CallerNonBooleanUse { file: caller_path.as_str().to_string(), binding: local_name });
            };
            actual_calls.push((call.span.start, expr_fingerprint(caller_after, arg_expr)));
        }

        actual_calls.sort_by_key(|(start, _)| *start);
        if actual_calls.len() != expected_arg_fps.len() {
            return Err(RegExpProofError::CallerUseMismatch {
                file: caller_path.as_str().to_string(),
                expected_calls: expected_arg_fps.len(),
                actual_calls: actual_calls.len(),
            });
        }
        for ((_, actual), expected) in actual_calls.iter().zip(expected_arg_fps.iter()) {
            if actual != expected {
                return Err(RegExpProofError::CallerUseMismatch {
                    file: caller_path.as_str().to_string(),
                    expected_calls: expected_arg_fps.len(),
                    actual_calls: actual_calls.len(),
                });
            }
        }
        Ok(())
    });

    res.ok_or_else(|| RegExpProofError::ParseFailed(caller_path.as_str().to_string()))?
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

fn expr_fingerprint(source: &str, expr: &Expression<'_>) -> String {
    let sp = expr.span();
    let raw = source.get(sp.start as usize..sp.end as usize).unwrap_or("");
    raw.split_whitespace().collect::<Vec<_>>().join(" ")
}
