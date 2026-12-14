//! Type-only multi-file refactor synthesizer and TS 7.1 equivalence verifier for
//! `duplicate-literal-catalog`.
//!
//! Synthesizes `export type <Helper> = (typeof <catalog>)[number]` (or reuses an existing
//! projection), adds strictly `import type { <Helper> } from '<rel>'`, rewrites the union alias
//! RHS while preserving any open string tail verbatim, proves identical runtime AST skeletons
//! (0 runtime JS changes), and proves exact TS 7.1 literal-set equivalence with zero new errors.

use super::{RewriteCandidate, TextReplacement, apply_edits, contains_ident, fresh_ident, newline, with_semantic};
use crate::front::oracle::projects::{Answers, Request, with_projects};
use crate::front::typecheck;
use crate::model::{FileId, FileKind, Program, RepoPath, Resolution};
use crate::rules::literal_catalog::{DerivationPlan, LiteralCatalogMatch};
use crate::workspace::join;
use oxc_ast::ast::{Declaration, ImportDeclarationSpecifier, ImportOrExportKind, ModuleExportName, Statement, VariableDeclaration};
use oxc_span::GetSpan;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex};
use tsrs_ast::{Kind as TsKind, SourceFile as TsSourceFile};
use tsrs_checker::{Checker as TsChecker, LiteralValue, Type as TsType, TypeFlags};
use tsrs_compiler::Context as TsContext;
use tsrs_core::P;

#[derive(Clone, Debug, PartialEq, Eq)]
struct UnionSignature {
    literals: BTreeSet<String>,
    has_open_string_tail: bool,
    has_other_members: bool,
}

#[derive(Clone, Debug)]
struct AliasExpectation {
    alias_file: FileId,
    alias_name: String,
    expected_literals: BTreeSet<String>,
    expected_open_tail: bool,
}

#[derive(Clone, Debug)]
struct HelperExpectation {
    catalog_file: FileId,
    helper_name: String,
    expected_literals: BTreeSet<String>,
}

/// Synthesize one atomic, TS-7.1-verified, zero-runtime-change multi-file patch for a connected
/// group of `duplicate-literal-catalog` matches.
pub fn synthesize_literal_catalog_group(program: &Program, matches: &[LiteralCatalogMatch]) -> Option<RewriteCandidate> {
    if matches.is_empty() {
        return None;
    }

    // Group matches by `(catalog_file, catalog_index)` so each catalog synthesizes at most one helper.
    let mut by_catalog: BTreeMap<(FileId, usize), Vec<usize>> = BTreeMap::new();
    for (idx, m) in matches.iter().enumerate() {
        by_catalog.entry((m.catalog_file, m.catalog_index)).or_default().push(idx);
    }

    // Track newly allocated identifiers per file so synthesized helpers and aliases never collide.
    let mut used_in_file: BTreeMap<FileId, BTreeSet<String>> = BTreeMap::new();
    // Planned insertions in catalog files: `catalog_file -> offset -> Vec<line_to_insert>`.
    let mut catalog_inserts: BTreeMap<FileId, BTreeMap<u32, Vec<String>>> = BTreeMap::new();
    // Per match index: the RHS core expression (without open tail) to write in `alias_file`.
    let mut match_core_expr: Vec<String> = vec![String::new(); matches.len()];
    // Cross-file `import type` items needed per `(alias_file, catalog_file)`: `(imported, local)`.
    let mut needed_imports: BTreeMap<FileId, BTreeMap<FileId, Vec<(String, String)>>> = BTreeMap::new();
    // Expectations verified on TS 7.1 after applying the edits.
    let mut helper_checks: Vec<HelperExpectation> = Vec::new();
    let mut alias_checks: Vec<AliasExpectation> = Vec::with_capacity(matches.len());

    for ((cat_file, cat_idx), member_indices) in &by_catalog {
        let catalog = &program.files[*cat_file].literal_catalog.catalogs[*cat_idx];
        let cat_text = program.snapshot.text(&program.files[*cat_file].path)?;
        let expected_literals: BTreeSet<String> = catalog.unique_sorted.iter().cloned().collect();

        // Check if any member needs a newly synthesized helper export in `cat_file`.
        let needs_synth = member_indices.iter().any(|&i| matches[i].plan == DerivationPlan::CrossFileSynthesizeHelper);
        let synthesized_helper = if needs_synth {
            let first = &matches[member_indices[0]];
            let first_alias = &program.files[first.alias_file].literal_catalog.aliases[first.alias_index];
            let base = if first_alias.name.ends_with("Known") {
                format!("{}Literal", first_alias.name)
            } else {
                format!("{}Known", first_alias.name)
            };
            let affected_files: Vec<FileId> =
                std::iter::once(*cat_file).chain(member_indices.iter().map(|&i| matches[i].alias_file)).collect();
            let helper_name = pick_fresh_across_files(program, &affected_files, &mut used_in_file, &base)?;

            let semi = catalog_semicolon(cat_text, catalog.decl_span);
            let insert_at = after_statement_line_end(cat_text, catalog.decl_span.1);
            let decl_line = format!("export type {helper_name} = (typeof {})[number]{semi}", catalog.name);
            catalog_inserts.entry(*cat_file).or_default().entry(insert_at).or_default().push(decl_line);
            helper_checks.push(HelperExpectation {
                catalog_file: *cat_file,
                helper_name: helper_name.clone(),
                expected_literals: expected_literals.clone(),
            });
            Some(helper_name)
        } else {
            None
        };

        for &m_idx in member_indices {
            let m = &matches[m_idx];
            let alias = &program.files[m.alias_file].literal_catalog.aliases[m.alias_index];
            let alias_text = program.snapshot.text(&program.files[m.alias_file].path)?;

            alias_checks.push(AliasExpectation {
                alias_file: m.alias_file,
                alias_name: alias.name.clone(),
                expected_literals: expected_literals.clone(),
                expected_open_tail: alias.open_tail.is_some(),
            });

            match &m.plan {
                DerivationPlan::SameFileExistingProjection { helper_name } => {
                    match_core_expr[m_idx] = helper_name.clone();
                }
                DerivationPlan::SameFileDirectProjection => {
                    match_core_expr[m_idx] = format!("(typeof {})[number]", catalog.name);
                }
                DerivationPlan::CrossFileExistingProjection { helper_name } => {
                    let local = choose_import_local_name(program, m.alias_file, alias_text, *cat_file, helper_name, &mut used_in_file);
                    needed_imports
                        .entry(m.alias_file)
                        .or_default()
                        .entry(*cat_file)
                        .or_default()
                        .push((helper_name.clone(), local.clone()));
                    helper_checks.push(HelperExpectation {
                        catalog_file: *cat_file,
                        helper_name: helper_name.clone(),
                        expected_literals: expected_literals.clone(),
                    });
                    match_core_expr[m_idx] = local;
                }
                DerivationPlan::CrossFileSynthesizeHelper => {
                    let helper_name = synthesized_helper.as_ref()?.clone();
                    needed_imports
                        .entry(m.alias_file)
                        .or_default()
                        .entry(*cat_file)
                        .or_default()
                        .push((helper_name.clone(), helper_name.clone()));
                    match_core_expr[m_idx] = helper_name;
                }
                DerivationPlan::CrossFileTypeofExportedCatalog { exported_name } => {
                    let local = choose_import_local_name(program, m.alias_file, alias_text, *cat_file, exported_name, &mut used_in_file);
                    needed_imports
                        .entry(m.alias_file)
                        .or_default()
                        .entry(*cat_file)
                        .or_default()
                        .push((exported_name.clone(), local.clone()));
                    match_core_expr[m_idx] = format!("(typeof {local})[number]");
                }
            }
        }
    }

    // Assemble per-file TextReplacements (merging insertions at identical offsets).
    let mut raw_edits: BTreeMap<FileId, Vec<(u32, u32, String)>> = BTreeMap::new();

    // 1. Catalog file helper insertions.
    for (cat_file, offsets) in catalog_inserts {
        let text = program.snapshot.text(&program.files[cat_file].path)?;
        let nl = newline(text);
        for (offset, lines) in offsets {
            let needs_leading_nl = offset > 0 && !text[..offset as usize].ends_with('\n');
            let mut block = String::new();
            if needs_leading_nl {
                block.push_str(nl);
            }
            for line in lines {
                block.push_str(&line);
                block.push_str(nl);
            }
            raw_edits.entry(cat_file).or_default().push((offset, offset, block));
        }
    }

    // 2. Alias RHS replacements.
    for (m_idx, m) in matches.iter().enumerate() {
        let alias = &program.files[m.alias_file].literal_catalog.aliases[m.alias_index];
        let alias_text = program.snapshot.text(&program.files[m.alias_file].path)?;
        let core = &match_core_expr[m_idx];
        let rhs = match (&alias.open_tail, alias.open_tail_leading) {
            (None, _) => core.clone(),
            (Some(tail), false) => format!("{core} | {tail}"),
            (Some(tail), true) => format!("{tail} | {core}"),
        };
        let (rep_start, rep_text) = collapse_multiline_rhs_prefix(alias_text, alias.rhs_span.0, &rhs);
        raw_edits.entry(m.alias_file).or_default().push((rep_start, alias.rhs_span.1, rep_text));
    }

    // 3. Cross-file `import type` edits in alias files.
    for (alias_file, targets) in needed_imports {
        let text = program.snapshot.text(&program.files[alias_file].path)?;
        let nl = newline(text);
        let quote = detect_quote_style(program, alias_file, text);
        let semi = detect_import_semicolon(program, alias_file, text);
        let mut new_import_lines: Vec<String> = Vec::new();

        for (target_file, mut specs) in targets {
            specs.sort();
            specs.dedup();
            // Filter out items already imported from `target_file` under the same local name.
            specs.retain(|(imported, local)| !is_symbol_already_imported(program, alias_file, text, target_file, imported, local));
            if specs.is_empty() {
                continue;
            }
            if let Some(edit) = try_extend_existing_type_import(program, alias_file, text, target_file, &specs) {
                raw_edits.entry(alias_file).or_default().push(edit);
            } else {
                let rel = relative_specifier(program, alias_file, target_file);
                let spec_list = format_specifiers(&specs);
                new_import_lines.push(format!("import type {{ {spec_list} }} from {quote}{rel}{quote}{semi}"));
            }
        }

        if !new_import_lines.is_empty() {
            let (insert_at, add_blank_after) = safe_import_insert_offset(program, alias_file, text);
            let needs_leading_nl = insert_at > 0 && !text[..insert_at as usize].ends_with('\n');
            let mut block = String::new();
            if needs_leading_nl {
                block.push_str(nl);
            }
            for line in new_import_lines {
                block.push_str(&line);
                block.push_str(nl);
            }
            if add_blank_after {
                block.push_str(nl);
            }
            raw_edits.entry(alias_file).or_default().push((insert_at, insert_at, block));
        }
    }

    // Apply edits per file, verify zero overlaps and valid Oxc parse, and collect `after_texts`.
    let mut final_edits: Vec<TextReplacement> = Vec::new();
    let mut after_texts: BTreeMap<FileId, Arc<str>> = BTreeMap::new();
    for (file, mut edits) in raw_edits {
        edits = coalesce_zero_width_edits(edits);
        let path = &program.files[file].path;
        let before = program.snapshot.text(path)?;
        let borrowed: Vec<(u32, u32, &str)> = edits.iter().map(|(s, e, t)| (*s, *e, t.as_str())).collect();
        let after = apply_edits(before, &borrowed)?;
        if after.as_str() == before.as_ref() {
            return None;
        }
        with_semantic(path, &after, |_, _| ())?;
        after_texts.insert(file, Arc::from(after));
        for (start, end, text) in edits {
            final_edits.push(TextReplacement { file, start, end, text });
        }
    }

    if after_texts.is_empty() || final_edits.is_empty() {
        return None;
    }

    // Proof 1: 100% identical runtime AST skeleton on every edited file (zero emitted JS changes).
    if !verify_runtime_equivalence(program, &after_texts) {
        return None;
    }

    // Proof 2: TS 7.1 zero new diagnostics + exact literal-union & projection equivalence.
    if !verify_tsrs_equivalence_and_zero_new_errors(program, &after_texts, &alias_checks, &helper_checks) {
        return None;
    }

    let step = if matches.len() == 1 {
        let m = &matches[0];
        let alias = &program.files[m.alias_file].literal_catalog.aliases[m.alias_index];
        let catalog = &program.files[m.catalog_file].literal_catalog.catalogs[m.catalog_index];
        format!("derive `{}` from `{}` via type-only projection", alias.name, catalog.name)
    } else {
        let cat_path = &program.files[matches[0].catalog_file].path;
        format!("derive {} literal union aliases from `{}` via type-only projections", matches.len(), cat_path.as_str())
    };

    Some(RewriteCandidate { strategy: "derive-literal-catalog", step, edits: final_edits, text: None, cascading: false })
}

fn pick_fresh_across_files(
    program: &Program,
    files: &[FileId],
    used_in_file: &mut BTreeMap<FileId, BTreeSet<String>>,
    base: &str,
) -> Option<String> {
    let mut combined_used = BTreeSet::new();
    let mut combined_text = String::new();
    for &f in files {
        if let Some(set) = used_in_file.get(&f) {
            combined_used.extend(set.iter().cloned());
        }
        let text = program.snapshot.text(&program.files[f].path)?;
        combined_text.push_str(text);
        combined_text.push('\n');
    }
    let chosen = fresh_ident(&combined_used, &combined_text, base);
    for &f in files {
        used_in_file.entry(f).or_default().insert(chosen.clone());
    }
    Some(chosen)
}

fn choose_import_local_name(
    program: &Program,
    alias_file: FileId,
    alias_text: &str,
    target_file: FileId,
    imported: &str,
    used_in_file: &mut BTreeMap<FileId, BTreeSet<String>>,
) -> String {
    if is_symbol_already_imported(program, alias_file, alias_text, target_file, imported, imported) {
        return imported.to_string();
    }
    let used = used_in_file.entry(alias_file).or_default();
    if !used.contains(imported) && !contains_ident(alias_text, imported) {
        used.insert(imported.to_string());
        return imported.to_string();
    }
    let base = format!("{imported}Catalog");
    let chosen = fresh_ident(used, alias_text, &base);
    used.insert(chosen.clone());
    chosen
}

fn format_specifiers(specs: &[(String, String)]) -> String {
    specs.iter().map(|(imp, loc)| if imp == loc { imp.clone() } else { format!("{imp} as {loc}") }).collect::<Vec<_>>().join(", ")
}

fn coalesce_zero_width_edits(mut edits: Vec<(u32, u32, String)>) -> Vec<(u32, u32, String)> {
    edits.sort_by_key(|(s, e, _)| (*s, *e));
    let mut merged: Vec<(u32, u32, String)> = Vec::with_capacity(edits.len());
    for (s, e, text) in edits {
        if s == e
            && let Some(last) = merged.last_mut()
            && last.0 == s
            && last.1 == e
        {
            last.2.push_str(&text);
            continue;
        }
        merged.push((s, e, text));
    }
    merged
}

fn collapse_multiline_rhs_prefix(text: &str, rhs_start: u32, rhs: &str) -> (u32, String) {
    let bytes = text.as_bytes();
    let mut pos = (rhs_start as usize).min(bytes.len());
    let mut saw_newline = false;
    while pos > 0 {
        match bytes[pos - 1] {
            b' ' | b'\t' | b'\r' => pos -= 1,
            b'\n' => {
                saw_newline = true;
                pos -= 1;
            }
            b'|' => pos -= 1,
            b'=' if saw_newline => return (pos as u32, format!(" {rhs}")),
            _ => break,
        }
    }
    (rhs_start, rhs.to_string())
}

fn catalog_semicolon(text: &str, decl_span: (u32, u32)) -> &'static str {
    let slice = text.get(decl_span.0 as usize..decl_span.1 as usize).unwrap_or("");
    if slice.trim_end().ends_with(';') { ";" } else { "" }
}

fn after_statement_line_end(text: &str, end: u32) -> u32 {
    let mut pos = (end as usize).min(text.len());
    let bytes = text.as_bytes();
    while pos < bytes.len() && matches!(bytes[pos], b' ' | b'\t' | b';') {
        pos += 1;
    }
    if pos < bytes.len() && bytes[pos] == b'\r' {
        pos += 1;
    }
    if pos < bytes.len() && bytes[pos] == b'\n' {
        pos += 1;
    }
    pos as u32
}

/// Choose a safe insertion offset for a new `import type` statement without detaching a leading
/// JSDoc comment from the first declaration.
fn safe_import_insert_offset(program: &Program, file: FileId, text: &str) -> (u32, bool) {
    let path = &program.files[file].path;
    let last_import_end = with_semantic(path, text, |ast, _| {
        ast.body
            .iter()
            .filter_map(|stmt| match stmt {
                Statement::ImportDeclaration(d) => Some(d.span.end as usize),
                _ => None,
            })
            .max()
    })
    .flatten();
    if let Some(end) = last_import_end {
        return (after_statement_line_end(text, end as u32), false);
    }

    // No existing imports: skip only shebang and `'use ...'` directives, keeping any JSDoc attached
    // to the first declaration below our new `import type`.
    let mut offset = 0usize;
    for line in text.split_inclusive('\n') {
        let trimmed = line.trim();
        if trimmed.starts_with("#!") || trimmed.starts_with("'use ") || trimmed.starts_with("\"use ") {
            offset += line.len();
        } else {
            break;
        }
    }
    let has_content_below = !text[offset..].trim().is_empty();
    let starts_with_blank = text[offset..].starts_with('\n') || text[offset..].starts_with("\r\n");
    (offset as u32, has_content_below && !starts_with_blank)
}

fn is_symbol_already_imported(
    program: &Program,
    file: FileId,
    text: &str,
    target_file: FileId,
    imported_name: &str,
    local_name: &str,
) -> bool {
    let path = &program.files[file].path;
    with_semantic(path, text, |ast, _| {
        for stmt in &ast.body {
            let Statement::ImportDeclaration(decl) = stmt else { continue };
            let Some(src_spec) = decl.source.value.as_str() else { continue };
            if resolve_specifier(program, file, src_spec) != Some(target_file) {
                continue;
            }
            let Some(specs) = &decl.specifiers else { continue };
            for spec in specs {
                if let ImportDeclarationSpecifier::ImportSpecifier(s) = spec
                    && module_export_name(&s.imported).as_deref() == Some(imported_name)
                    && s.local.name.as_str() == local_name
                {
                    return true;
                }
            }
        }
        false
    })
    .unwrap_or(false)
}

fn try_extend_existing_type_import(
    program: &Program,
    file: FileId,
    text: &str,
    target_file: FileId,
    specs_to_add: &[(String, String)],
) -> Option<(u32, u32, String)> {
    let path = &program.files[file].path;
    with_semantic(path, text, |ast, _| {
        for stmt in &ast.body {
            let Statement::ImportDeclaration(decl) = stmt else { continue };
            if decl.import_kind != ImportOrExportKind::Type {
                continue;
            }
            let Some(src_spec) = decl.source.value.as_str() else { continue };
            if resolve_specifier(program, file, src_spec) != Some(target_file) {
                continue;
            }
            let Some(specs) = &decl.specifiers else { continue };
            let mut existing = Vec::new();
            let mut has_named = false;
            let mut incompatible = false;
            for spec in specs {
                if let ImportDeclarationSpecifier::ImportSpecifier(s) = spec {
                    has_named = true;
                    let sp = s.span();
                    existing.push(text[sp.start as usize..sp.end as usize].trim().to_string());
                } else {
                    incompatible = true;
                    break;
                }
            }
            if !has_named || incompatible {
                continue;
            }
            for (imp, loc) in specs_to_add {
                if imp == loc {
                    existing.push(imp.clone());
                } else {
                    existing.push(format!("{imp} as {loc}"));
                }
            }
            let src_raw = &text[decl.source.span.start as usize..decl.source.span.end as usize];
            let semi = if text[decl.span.start as usize..decl.span.end as usize].trim_end().ends_with(';') { ";" } else { "" };
            return Some((decl.span.start, decl.span.end, format!("import type {{ {} }} from {src_raw}{semi}", existing.join(", "))));
        }
        None
    })
    .flatten()
}

fn resolve_specifier(program: &Program, from_file: FileId, specifier: &str) -> Option<FileId> {
    let facts = &program.files[from_file];
    for (idx, imp) in facts.imports.iter().enumerate() {
        if imp.specifier == specifier
            && let Resolution::File(path) = &program.resolutions[from_file][idx]
        {
            return program.file(path);
        }
    }
    None
}

fn module_export_name(name: &ModuleExportName<'_>) -> Option<String> {
    match name {
        ModuleExportName::IdentifierName(id) => Some(id.name.to_string()),
        ModuleExportName::IdentifierReference(id) => Some(id.name.to_string()),
        ModuleExportName::StringLiteral(s) => s.value.as_str().map(str::to_owned),
    }
}

fn detect_quote_style(program: &Program, file: FileId, text: &str) -> char {
    if let Some(q) = quote_style_in_text(text) {
        return q;
    }
    let pkg_dir = program.workspace.package_of(&program.files[file].path).map(|p| p.dir.as_str());
    for (other_id, facts) in program.files.iter().enumerate() {
        if other_id == file || facts.kind != FileKind::Source || !facts.parsed {
            continue;
        }
        if program.workspace.package_of(&facts.path).map(|p| p.dir.as_str()) != pkg_dir {
            continue;
        }
        if let Some(other_text) = program.snapshot.text(&facts.path)
            && let Some(q) = quote_style_in_text(other_text)
        {
            return q;
        }
    }
    '\''
}

fn quote_style_in_text(text: &str) -> Option<char> {
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("import ")
            && let Some(idx) = trimmed.rfind("from ")
        {
            let rest = trimmed[idx + 5..].trim_start();
            if rest.starts_with('"') {
                return Some('"');
            }
            if rest.starts_with('\'') {
                return Some('\'');
            }
        }
    }
    None
}

fn detect_import_semicolon(program: &Program, file: FileId, text: &str) -> &'static str {
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("import ") && trimmed.contains("from ") {
            return if trimmed.ends_with(';') { ";" } else { "" };
        }
    }
    for line in text.lines() {
        let trimmed = line.trim();
        if (trimmed.starts_with("export type ") || trimmed.starts_with("type ")) && trimmed.ends_with(';') {
            return ";";
        }
    }
    let pkg_dir = program.workspace.package_of(&program.files[file].path).map(|p| p.dir.as_str());
    for (other_id, facts) in program.files.iter().enumerate() {
        if other_id == file || facts.kind != FileKind::Source || !facts.parsed {
            continue;
        }
        if program.workspace.package_of(&facts.path).map(|p| p.dir.as_str()) != pkg_dir {
            continue;
        }
        if let Some(other_text) = program.snapshot.text(&facts.path) {
            for line in other_text.lines() {
                let trimmed = line.trim();
                if trimmed.starts_with("import ") && trimmed.contains("from ") {
                    return if trimmed.ends_with(';') { ";" } else { "" };
                }
            }
        }
    }
    ";"
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ExtStyle {
    Js,
    Ts,
    None,
}

fn detect_ext_style(program: &Program, from_file: FileId, to_file: FileId) -> ExtStyle {
    let check_file = |fid: FileId| -> Option<ExtStyle> {
        let mut js = 0usize;
        let mut ts = 0usize;
        let mut bare = 0usize;
        for imp in &program.files[fid].imports {
            if !imp.specifier.starts_with('.') {
                continue;
            }
            if imp.specifier.ends_with(".js") || imp.specifier.ends_with(".mjs") || imp.specifier.ends_with(".cjs") {
                js += 1;
            } else if imp.specifier.ends_with(".ts")
                || imp.specifier.ends_with(".tsx")
                || imp.specifier.ends_with(".mts")
                || imp.specifier.ends_with(".cts")
            {
                ts += 1;
            } else {
                bare += 1;
            }
        }
        if js + ts + bare == 0 {
            return None;
        }
        if js >= ts && js >= bare {
            Some(ExtStyle::Js)
        } else if ts >= bare {
            Some(ExtStyle::Ts)
        } else {
            Some(ExtStyle::None)
        }
    };

    if let Some(style) = check_file(from_file).or_else(|| check_file(to_file)) {
        return style;
    }

    // Check sibling files in the same package when neither `from_file` nor `to_file` has relative imports.
    let pkg_dir = program.workspace.package_of(&program.files[from_file].path).map(|p| p.dir.as_str());
    let mut js = 0usize;
    let mut ts = 0usize;
    let mut bare = 0usize;
    for facts in &program.files {
        if facts.kind != FileKind::Source || !facts.parsed {
            continue;
        }
        if program.workspace.package_of(&facts.path).map(|p| p.dir.as_str()) != pkg_dir {
            continue;
        }
        for imp in &facts.imports {
            if !imp.specifier.starts_with('.') {
                continue;
            }
            if imp.specifier.ends_with(".js") || imp.specifier.ends_with(".mjs") || imp.specifier.ends_with(".cjs") {
                js += 1;
            } else if imp.specifier.ends_with(".ts")
                || imp.specifier.ends_with(".tsx")
                || imp.specifier.ends_with(".mts")
                || imp.specifier.ends_with(".cts")
            {
                ts += 1;
            } else {
                bare += 1;
            }
        }
    }
    if js + ts + bare > 0 {
        return if js >= ts && js >= bare {
            ExtStyle::Js
        } else if ts >= bare {
            ExtStyle::Ts
        } else {
            ExtStyle::None
        };
    }

    // Fall back to tsconfig `moduleResolution` (`nodenext` / `node16` require `.js` extensions).
    if let Some(dir) = pkg_dir
        && let Some(cfg_path) = join(dir, "tsconfig.json").map(RepoPath::new)
        && let Some(opts) = program.snapshot.configs.options.get(&cfg_path)
        && let Some(mr) = opts.get("moduleResolution").as_str()
        && matches!(mr.to_ascii_lowercase().as_str(), "nodenext" | "node16")
    {
        return ExtStyle::Js;
    }
    ExtStyle::None
}

fn relative_specifier(program: &Program, from_file: FileId, to_file: FileId) -> String {
    let style = detect_ext_style(program, from_file, to_file);
    let from = &program.files[from_file].path;
    let to = &program.files[to_file].path;
    let from_parts: Vec<&str> = from.as_str().split('/').collect();
    let to_parts: Vec<&str> = to.as_str().split('/').collect();
    let from_dir = &from_parts[..from_parts.len().saturating_sub(1)];
    let to_dir = &to_parts[..to_parts.len().saturating_sub(1)];
    let to_name = to_parts.last().copied().unwrap_or("");

    let mut common = 0usize;
    while common < from_dir.len() && common < to_dir.len() && from_dir[common] == to_dir[common] {
        common += 1;
    }
    let mut segs: Vec<&str> = vec![".."; from_dir.len() - common];
    segs.extend_from_slice(&to_dir[common..]);

    let final_name = match style {
        ExtStyle::Ts => to_name.to_string(),
        ExtStyle::Js => {
            if let Some((stem, ext)) = to_name.rsplit_once('.') {
                let suffix = match ext {
                    "mts" | "mjs" => ".mjs",
                    "cts" | "cjs" => ".cjs",
                    _ => ".js",
                };
                format!("{stem}{suffix}")
            } else {
                to_name.to_string()
            }
        }
        ExtStyle::None => strip_source_ext(to_name).to_string(),
    };
    if segs.is_empty() { format!("./{final_name}") } else { format!("{}/{final_name}", segs.join("/")) }
}

fn strip_source_ext(name: &str) -> &str {
    for ext in [".tsx", ".ts", ".mts", ".cts", ".jsx", ".js", ".mjs", ".cjs"] {
        if let Some(stem) = name.strip_suffix(ext) {
            return stem;
        }
    }
    name
}

/// Verify that erasing TypeScript type-only imports, type-only exports, and type declarations
/// produces the exact same runtime AST skeleton before and after on every edited file.
fn verify_runtime_equivalence(program: &Program, after_texts: &BTreeMap<FileId, Arc<str>>) -> bool {
    for (&file, after) in after_texts {
        let path = &program.files[file].path;
        let Some(before) = program.snapshot.text(path) else { return false };
        let Some(before_skel) = runtime_ast_skeleton(path, before) else { return false };
        let Some(after_skel) = runtime_ast_skeleton(path, after) else { return false };
        if before_skel != after_skel {
            return false;
        }
    }
    true
}

fn runtime_ast_skeleton(path: &RepoPath, text: &str) -> Option<Vec<String>> {
    with_semantic(path, text, |ast, _| {
        let mut items = Vec::new();
        for stmt in &ast.body {
            match stmt {
                Statement::ImportDeclaration(decl) => {
                    if decl.import_kind == ImportOrExportKind::Type {
                        continue;
                    }
                    let mut runtime_specs = Vec::new();
                    if let Some(specs) = &decl.specifiers {
                        for spec in specs {
                            match spec {
                                ImportDeclarationSpecifier::ImportSpecifier(s) => {
                                    if s.import_kind != ImportOrExportKind::Type {
                                        let imp_name = module_export_name(&s.imported).unwrap_or_default();
                                        runtime_specs.push(format!("{imp_name}=>{}", s.local.name));
                                    }
                                }
                                ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                                    runtime_specs.push(format!("default=>{}", s.local.name));
                                }
                                ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => {
                                    runtime_specs.push(format!("*=>{}", s.local.name));
                                }
                            }
                        }
                    } else {
                        runtime_specs.push("side-effect".to_string());
                    }
                    if !runtime_specs.is_empty() {
                        let src_s = decl.source.value.as_str().unwrap_or("");
                        items.push(format!("import:{src_s}:{}", runtime_specs.join(",")));
                    }
                }
                Statement::TSTypeAliasDeclaration(_) | Statement::TSInterfaceDeclaration(_) => {}
                Statement::ExportDeclaration(e) => match &e.declaration {
                    Declaration::TSTypeAliasDeclaration(_) | Declaration::TSInterfaceDeclaration(_) => continue,
                    Declaration::VariableDeclaration(v) => items.push(format!("export:{}", runtime_var_decl_sig(text, v))),
                    _ => {
                        let sp = e.span;
                        items.push(format!("stmt:{}", normalize_ws(&text[sp.start as usize..sp.end as usize])));
                    }
                },
                Statement::ExportNamedDeclaration(e) => {
                    if e.export_kind == ImportOrExportKind::Type {
                        continue;
                    }
                    let runtime_specs: Vec<String> = e
                        .specifiers
                        .iter()
                        .filter(|s| s.export_kind != ImportOrExportKind::Type)
                        .map(|s| {
                            format!(
                                "{}=>{}",
                                module_export_name(&s.local).unwrap_or_default(),
                                module_export_name(&s.exported).unwrap_or_default()
                            )
                        })
                        .collect();
                    if !runtime_specs.is_empty() {
                        items.push(format!("export-list:{}", runtime_specs.join(",")));
                    }
                }
                Statement::ExportAllDeclaration(e) => {
                    if e.export_kind != ImportOrExportKind::Type {
                        let src_s = e.source.value.as_str().unwrap_or("");
                        items.push(format!("export-all:{src_s}"));
                    }
                }
                Statement::VariableDeclaration(v) => items.push(runtime_var_decl_sig(text, v)),
                other => {
                    let sp = other.span();
                    items.push(format!("stmt:{}", normalize_ws(&text[sp.start as usize..sp.end as usize])));
                }
            }
        }
        items
    })
}

fn runtime_var_decl_sig(text: &str, v: &VariableDeclaration<'_>) -> String {
    let mut parts = Vec::with_capacity(v.declarations.len());
    for d in &v.declarations {
        let id_sp = d.id.span();
        let id_text = normalize_ws(&text[id_sp.start as usize..id_sp.end as usize]);
        let init_text = d
            .init
            .as_ref()
            .map(|expr| {
                let sp = expr.span();
                normalize_ws(&text[sp.start as usize..sp.end as usize])
            })
            .unwrap_or_default();
        parts.push(format!("{id_text}={init_text}"));
    }
    format!("var:{:?}:{}", v.kind, parts.join(","))
}

fn normalize_ws(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

type DiagCounts = BTreeMap<(i32, String), usize>;

#[derive(Default)]
struct TsrsRunResult {
    diags: BTreeMap<FileId, DiagCounts>,
    aliases: BTreeMap<(FileId, String), UnionSignature>,
}

/// Prove via in-process TS 7.1 (`tsrs`) that:
/// 1. Zero new syntactic or semantic diagnostics appear on edited files or same-package importers.
/// 2. Every synthesized/reused helper type projects to the exact expected string-literal union.
/// 3. Every rewritten alias keeps the exact same string-literal set and open-string-tail status.
fn verify_tsrs_equivalence_and_zero_new_errors(
    program: &Program,
    after_texts: &BTreeMap<FileId, Arc<str>>,
    alias_checks: &[AliasExpectation],
    helper_checks: &[HelperExpectation],
) -> bool {
    let edited_pkgs: BTreeSet<Option<&str>> =
        after_texts.keys().map(|&f| program.workspace.package_of(&program.files[f].path).map(|p| p.dir.as_str())).collect();
    let mut check_set: BTreeSet<FileId> = after_texts.keys().copied().collect();
    for a in alias_checks {
        check_set.insert(a.alias_file);
    }
    for h in helper_checks {
        check_set.insert(h.catalog_file);
    }
    let mut extra_importers = 0usize;
    for from in 0..program.files.len() {
        if extra_importers >= 16 || check_set.contains(&from) || !is_ts_source(program, from) {
            continue;
        }
        let pkg = program.workspace.package_of(&program.files[from].path).map(|p| p.dir.as_str());
        if edited_pkgs.contains(&pkg) && program.imports.of(from).any(|(_, to, _)| after_texts.contains_key(&to)) {
            check_set.insert(from);
            extra_importers += 1;
        }
    }
    let check_files: Vec<FileId> = check_set.into_iter().collect();

    let mut before_queries: BTreeMap<FileId, BTreeSet<String>> = BTreeMap::new();
    let mut after_queries: BTreeMap<FileId, BTreeSet<String>> = BTreeMap::new();
    for a in alias_checks {
        before_queries.entry(a.alias_file).or_default().insert(a.alias_name.clone());
        after_queries.entry(a.alias_file).or_default().insert(a.alias_name.clone());
    }
    for h in helper_checks {
        after_queries.entry(h.catalog_file).or_default().insert(h.helper_name.clone());
    }

    let Some(before) = run_tsrs_check(program, &BTreeMap::new(), &check_files, &before_queries) else {
        return false;
    };
    let Some(after) = run_tsrs_check(program, after_texts, &check_files, &after_queries) else {
        return false;
    };

    // 1. Zero new TS diagnostics across all edited files and same-package importers.
    for file in &check_files {
        let Some(after_map) = after.diags.get(file) else { return false };
        let before_map = before.diags.get(file);
        for (key, &after_n) in after_map {
            let before_n = before_map.and_then(|m| m.get(key)).copied().unwrap_or(0);
            if after_n > before_n {
                return false;
            }
        }
    }

    // 2. Every helper type resolves to the exact literal union (no widening to `string` or `never`).
    for h in helper_checks {
        let Some(sig) = after.aliases.get(&(h.catalog_file, h.helper_name.clone())) else {
            return false;
        };
        if sig.literals != h.expected_literals || sig.has_open_string_tail || sig.has_other_members {
            return false;
        }
    }

    // 3. Every rewritten alias resolves to the exact same literal set and open-string-tail shape.
    for a in alias_checks {
        let key = (a.alias_file, a.alias_name.clone());
        let (Some(b_sig), Some(a_sig)) = (before.aliases.get(&key), after.aliases.get(&key)) else {
            return false;
        };
        if b_sig != a_sig
            || a_sig.literals != a.expected_literals
            || a_sig.has_open_string_tail != a.expected_open_tail
            || a_sig.has_other_members
        {
            return false;
        }
    }

    true
}

fn is_ts_source(program: &Program, file: FileId) -> bool {
    let facts = &program.files[file];
    if facts.kind != FileKind::Source || !facts.parsed {
        return false;
    }
    let path = facts.path.as_str();
    !path.ends_with(".d.ts") && [".ts", ".tsx", ".mts", ".cts"].iter().any(|ext| path.ends_with(ext))
}

fn run_tsrs_check(
    program: &Program,
    overrides: &BTreeMap<FileId, Arc<str>>,
    check_files: &[FileId],
    alias_queries: &BTreeMap<FileId, BTreeSet<String>>,
) -> Option<TsrsRunResult> {
    if check_files.is_empty() {
        return Some(TsrsRunResult::default());
    }
    let mut files_map = (*typecheck::sources(program)).clone();
    for (&fid, text) in overrides {
        files_map.insert(program.files[fid].path.as_str().to_owned(), Arc::clone(text));
    }
    let empty_queries = BTreeMap::new();
    let req = Request {
        program,
        files: check_files.to_vec(),
        lint_only: false,
        disk_cache: false,
        checks: None,
        lint_files: None,
        queries: &empty_queries,
        snapshot_files: Arc::new(files_map),
    };
    let out = Mutex::new(TsrsRunResult::default());
    with_projects(req, None, |tsrs, sources, _| {
        tsrs.bind_source_files();
        let list: Vec<_> = sources.iter().map(|&(_, s)| s).collect();
        let ctx = TsContext::default();
        let per_source_diags: Vec<Mutex<DiagCounts>> = sources.iter().map(|_| Mutex::default()).collect();
        let per_source_aliases: Vec<Mutex<Vec<(String, UnionSignature)>>> = sources.iter().map(|_| Mutex::default()).collect();

        let pooled = tsrs.for_each_checker_group(&ctx, &list, |checker, idx, sf| {
            let file_id = sources[idx].0;
            {
                let mut counts = per_source_diags[idx].lock().unwrap_or_else(|e| e.into_inner());
                for diag in tsrs
                    .get_syntactic_diagnostics(&ctx, Some(sf))
                    .into_iter()
                    .chain(tsrs.get_semantic_diagnostics_with_checker(&ctx, checker, sf))
                {
                    if diag.file() == Some(sf) {
                        *counts.entry((diag.code(), diag.message_text().to_owned())).or_default() += 1;
                    }
                }
            }
            if let Some(names) = alias_queries.get(&file_id) {
                let sigs = inspect_type_aliases(checker, sf, names);
                let mut dst = per_source_aliases[idx].lock().unwrap_or_else(|e| e.into_inner());
                dst.extend(sigs);
            }
        });
        if !pooled {
            return Err("checker pool unavailable".to_string());
        }
        let mut res = out.lock().unwrap_or_else(|e| e.into_inner());
        for (((file_id, _), counts), aliases) in sources.iter().zip(per_source_diags).zip(per_source_aliases) {
            res.diags.insert(*file_id, counts.into_inner().unwrap_or_else(|e| e.into_inner()));
            for (name, sig) in aliases.into_inner().unwrap_or_else(|e| e.into_inner()) {
                res.aliases.insert((*file_id, name), sig);
            }
        }
        Ok(Answers::default())
    })
    .ok()?;
    Some(out.into_inner().unwrap_or_else(|e| e.into_inner()))
}

fn inspect_type_aliases(checker: &mut TsChecker, sf: P<TsSourceFile>, names: &BTreeSet<String>) -> Vec<(String, UnionSignature)> {
    let mut out = Vec::new();
    for &stmt in sf.statements().nodes() {
        if stmt.kind() != TsKind::TypeAliasDeclaration {
            continue;
        }
        let Some(name_node) = stmt.name() else { continue };
        let name = name_node.text();
        if !names.contains(name) {
            continue;
        }
        let ty = checker.get_type_at_location(stmt);
        out.push((name.to_string(), decompose_union_type(ty)));
    }
    out
}

fn decompose_union_type(t: P<TsType>) -> UnionSignature {
    let mut sig = UnionSignature { literals: BTreeSet::new(), has_open_string_tail: false, has_other_members: false };
    let parts: &[P<TsType>] = if t.flags().intersects(TypeFlags::Union) { t.types() } else { std::slice::from_ref(&t) };
    for &part in parts {
        let flags = part.flags();
        if flags.intersects(TypeFlags::StringLiteral) {
            if let Some(LiteralValue::String(text)) = part.as_literal_type().value() {
                sig.literals.insert(text.to_string());
            } else {
                sig.has_other_members = true;
            }
        } else if is_tsrs_open_string_tail(part) {
            sig.has_open_string_tail = true;
        } else {
            sig.has_other_members = true;
        }
    }
    sig
}

fn is_tsrs_open_string_tail(t: P<TsType>) -> bool {
    if !t.flags().intersects(TypeFlags::Intersection) {
        return false;
    }
    let members = t.types();
    if members.len() != 2 {
        return false;
    }
    let has_string = members.iter().any(|m| m.flags().intersects(TypeFlags::String));
    let has_empty_obj = members.iter().any(|m| m.flags().intersects(TypeFlags::Object | TypeFlags::NonPrimitive));
    has_string && has_empty_obj
}
