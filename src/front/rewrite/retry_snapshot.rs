//! Multi-file behavior-preserving AST synthesizer and completely independent 800-trace symbolic
//! trace-equivalence oracle for retried-transaction eager snapshot consolidation (`retry_snapshot`).
//!
//! Strictly separates behavioral bug-fixing from equivalence refactoring: refuses consolidation
//! whenever ANY candidate site in the family consumes an `Iterable` lazily inside a retried
//! callback/generator. When all sites already snapshot eagerly before the retry boundary,
//! consolidates duplicated `Array.from(...)[.sort(...)]` + `Cell.update(...)` sites through a
//! private type-only-import leaf helper (`internal/updateSnapshot.ts`) and delegates alpha-equivalent
//! constructor bodies to existing same-file converters.
//!
//! Every candidate and composed overlay is independently re-parsed and verified from its final
//! materialized bytes across `800` symbolic traces (`40` words × `4` tries × `5` sites), checking:
//! - exact type-only import invariant on the new private helper leaf (zero runtime cycles)
//! - private `package.json#exports` / `publishConfig.exports` exclusion preservation
//! - exact byte-for-byte original recovery when undoing rewritten arrows + added helper imports
//! - capture avoidance and alpha-equivalence for every delegated constructor & batch update
//! - exact rejection of same-type broken mutations (`snapshot.slice(1)` -> `351/800`,
//!   `snapshot.slice().reverse()` -> `234/800`) and out-of-grammar helpers (`sideEffect()`,
//!   `snapshot.slice(2)`, `false`).

use super::{RewriteCandidate, TextReplacement, apply_edits, contains_ident, newline, with_semantic};
use crate::front::retry_snapshot::{
    SameFileConverter, alpha_normalize_expr, collect_same_file_converters, compact_ws, count_ident_token, extract_arrow_sig_prefix,
    extract_from_ast, replace_ident_token,
};
use crate::model::{
    FileId, FileKind, HelperSliceTransform, Program, RepoPath, RetryBatchUpdateSite, RetryCtorSite, RetrySnapshotSiteKind,
    check_site_traces,
};
use crate::plan::patch::Patch;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    ArrowFunctionBody, ArrowFunctionExpression, Declaration, Expression, ImportDeclarationSpecifier, ImportOrExportKind,
    Program as AstProgram, Statement, TSType, TSTypeName, VariableDeclarationKind,
};
use oxc_semantic::{Semantic, SymbolId};
use oxc_span::{GetSpan, Span};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// One eligible eager retry-snapshot consolidation family in one directory.
#[derive(Clone, Debug)]
pub struct RetrySnapshotGroup {
    pub dir: String,
    pub package_dir: String,
    pub cell_file: RepoPath,
    pub cell_import_spec: String,
    pub update_member: String,
    pub cell_type_name: String,
    pub helper_path: RepoPath,
    pub files: Vec<FileId>,
    pub ctor_count: usize,
    pub batch_count: usize,
}

/// Output of `synthesize_retry_snapshot_plan`: caller edits plus the created private helper leaf.
#[derive(Clone, Debug)]
pub struct RetrySnapshotPlan {
    pub candidate: RewriteCandidate,
    pub created_file: (RepoPath, String),
    pub modified_after: BTreeMap<FileId, Arc<str>>,
    pub verification: RetrySnapshotVerification,
}

/// Successful independent symbolic verification certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RetrySnapshotVerification {
    pub total_traces: usize,
    pub constructors: usize,
    pub batch_updates: usize,
    pub modified_files: usize,
}

/// Detailed rejection reason returned by the independent symbolic trace-equivalence verifier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RetrySnapshotProofError {
    ParseFailed(String),
    HelperRuntimeImport {
        file: String,
    },
    OutsideHelperGrammar {
        file: String,
        reason: String,
    },
    CellFileModifiedOrMissing {
        file: String,
    },
    PrivateExportNotExcluded {
        file: String,
        key: String,
    },
    OriginalHasLazySite {
        file: String,
        count: usize,
    },
    CallerHazard {
        file: String,
    },
    SiteMismatch {
        file: String,
        reason: String,
    },
    MissingHelperImport {
        file: String,
        helper: String,
    },
    OriginalRecoveryMismatch {
        file: String,
    },
    NoSitesVerified,
    TraceMismatch {
        diffs: usize,
        total_traces: usize,
        by_kind: BTreeMap<RetrySnapshotSiteKind, (usize, usize)>,
        first_witness: Option<String>,
    },
}

// ---------------------------------------------------------------------------
// Group Detection (Strictly Refuses Lazy / Unrepaired Families)
// ---------------------------------------------------------------------------

/// Detect all clean, eagerly-snapshotted retry-snapshot families eligible for consolidation.
/// Strictly returns nothing for any directory where ANY site still consumes an `Iterable` lazily.
pub fn detect_retry_snapshot_groups(program: &Program) -> Vec<RetrySnapshotGroup> {
    let mut by_dir: BTreeMap<String, Vec<FileId>> = BTreeMap::new();
    for (fid, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source || !facts.parsed {
            continue;
        }
        let dir = parent_dir(facts.path.as_str()).to_string();
        by_dir.entry(dir).or_default().push(fid);
    }

    let mut groups = Vec::new();
    for (dir, mut fids) in by_dir {
        fids.sort_by(|&a, &b| program.files[a].path.cmp(&program.files[b].path));

        // Refuse the entire family if ANY file in the directory has a lazy site or hazard.
        if fids.iter().any(|&fid| {
            let rs = &program.files[fid].retry_snapshot;
            rs.lazy_sites > 0 || rs.has_hazard
        }) {
            continue;
        }

        let mut participating = Vec::new();
        let mut cell_spec_key: Option<(String, String, String)> = None;
        let mut cell_mismatch = false;
        let mut ctor_count = 0usize;
        let mut batch_count = 0usize;

        for &fid in &fids {
            let rs = &program.files[fid].retry_snapshot;
            let eligible_ctors: Vec<&RetryCtorSite> =
                rs.constructors.iter().filter(|c| c.is_eager && c.delegate_converter.is_some()).collect();
            let eligible_batches: Vec<&RetryBatchUpdateSite> =
                rs.batch_updates.iter().filter(|b| b.is_eager && b.local_var_uses_in_body == 1).collect();

            if eligible_ctors.is_empty() && eligible_batches.is_empty() {
                continue;
            }
            for b in &eligible_batches {
                let key = (b.update_import_spec.clone(), b.update_member.clone(), b.cell_type_name.clone());
                if let Some(ref existing) = cell_spec_key {
                    if existing != &key {
                        cell_mismatch = true;
                    }
                } else {
                    cell_spec_key = Some(key);
                }
            }
            ctor_count += eligible_ctors.len();
            batch_count += eligible_batches.len();
            participating.push(fid);
        }

        if cell_mismatch || batch_count < 2 {
            continue;
        }
        let Some((cell_import_spec, update_member, cell_type_name)) = cell_spec_key else {
            continue;
        };

        // Resolve the cell module path in the snapshot.
        let Some(cell_file) = resolve_relative_in_dir(program, &dir, &cell_import_spec) else {
            continue;
        };

        // Pick the package dir and ensure `internal/*` is excluded from public exports if `exports` is declared.
        let sample_path = &program.files[participating[0]].path;
        let package_dir = program.workspace.package_of(sample_path).map_or_else(String::new, |p| p.dir.clone());
        if !private_internal_dir_allowed(program, &package_dir, "internal") {
            continue;
        }

        // Choose a collision-free helper file path inside `<dir>/internal/`.
        let ext = extension_of(sample_path.as_str());
        let Some(helper_path) = choose_fresh_helper_path(program, &dir, "internal", "updateSnapshot", ext) else {
            continue;
        };

        groups.push(RetrySnapshotGroup {
            dir,
            package_dir,
            cell_file,
            cell_import_spec,
            update_member,
            cell_type_name,
            helper_path,
            files: participating,
            ctor_count,
            batch_count,
        });
    }

    groups
}

// ---------------------------------------------------------------------------
// 4-File Synthesizer
// ---------------------------------------------------------------------------

/// Synthesize one atomic, behavior-preserving, independently verified multi-file refactor for an
/// eager retry-snapshot family.
pub fn synthesize_retry_snapshot_plan(program: &Program, group: &RetrySnapshotGroup) -> Option<RetrySnapshotPlan> {
    if group.batch_count < 2 || group.files.is_empty() {
        return None;
    }

    // Double-check strict separation: refuse if ANY file has lazy sites or hazards.
    for &fid in &group.files {
        let rs = &program.files[fid].retry_snapshot;
        if rs.lazy_sites > 0 || rs.has_hazard {
            return None;
        }
    }

    // Choose collision-free helper export name and batch parameter name across all participating files.
    let all_texts: Vec<&str> =
        group.files.iter().filter_map(|&fid| program.snapshot.text(&program.files[fid].path).map(Arc::as_ref)).collect();
    let helper_name = choose_fresh_ident_across(&all_texts, "updateSnapshot")?;
    let batch_param = choose_fresh_ident_across(&all_texts, "frozenBatch")?;

    let first_text = *all_texts.first()?;
    let nl = newline(first_text);
    let quote = if first_text.contains("from '") && !first_text.contains("from \"") { '\'' } else { '"' };
    let semi = if has_semicolons(first_text) { ";" } else { "" };

    let cell_rel_for_helper = group.cell_import_spec.strip_prefix("./").unwrap_or(&group.cell_import_spec);
    let helper_text = format!(
        "import type * as Cell from {q}../{cell_rel_for_helper}{q}{semi}{nl}{nl}export const {helper_name} = <A, S>({nl}  snapshot: Array<A>,{nl}  update: typeof Cell.{upd},{nl}  ref: Cell.{ty}<S>,{nl}  apply: (state: S, items: Array<A>) => S{nl}) => update(ref, (state) => apply(state, snapshot)){semi}{nl}",
        q = quote,
        upd = group.update_member,
        ty = group.cell_type_name,
    );
    with_semantic(&group.helper_path, &helper_text, |_, _| ())?;

    // Compute caller relative specifier matching callers' import extension convention.
    let helper_file_name = group.helper_path.file_name();
    let caller_helper_spec = if group.cell_import_spec.ends_with(".ts") || group.cell_import_spec.ends_with(".mts") {
        format!("./internal/{helper_file_name}")
    } else if group.cell_import_spec.ends_with(".js") {
        format!("./internal/{}.js", helper_file_name.trim_end_matches(".ts"))
    } else {
        format!("./internal/{}", helper_file_name.trim_end_matches(".ts"))
    };

    let mut final_edits: Vec<TextReplacement> = Vec::new();
    let mut modified_after: BTreeMap<FileId, Arc<str>> = BTreeMap::new();

    for &fid in &group.files {
        let path = &program.files[fid].path;
        let text = program.snapshot.text(path)?;
        let rs = &program.files[fid].retry_snapshot;
        let file_nl = newline(text);
        let file_quote = if text.contains("from '") && !text.contains("from \"") { '\'' } else { '"' };
        let file_semi = if has_semicolons(text) { ";" } else { "" };

        let mut raw_edits: Vec<(u32, u32, String)> = Vec::new();
        let mut needs_helper_import = false;

        for c in &rs.constructors {
            if !c.is_eager {
                return None;
            }
            let Some(ref converter) = c.delegate_converter else {
                continue;
            };
            let replacement = format!("{}{file_nl}  {converter}({})", c.sig_prefix, c.prep_expr);
            raw_edits.push((c.arrow_span.0, c.arrow_span.1, replacement));
        }

        for b in &rs.batch_updates {
            if !b.is_eager {
                return None;
            }
            if b.local_var_uses_in_body != 1 {
                continue;
            }
            let substituted = replace_ident_token(&b.callback_body, &b.local_var, &batch_param);
            if !contains_ident(&substituted, &batch_param) {
                return None;
            }
            let replacement = format!(
                "{}{file_nl}    {helper_name}({}, {}.{}, {}, ({}, {batch_param}) => {substituted})",
                b.sig_prefix, b.prep_expr, b.update_ns, b.update_member, b.ref_expr, b.state_param
            );
            raw_edits.push((b.arrow_span.0, b.arrow_span.1, replacement));
            needs_helper_import = true;
        }

        if raw_edits.is_empty() {
            continue;
        }

        if needs_helper_import {
            let import_line = format!("import {{ {helper_name} }} from {q}{caller_helper_spec}{q}{file_semi}", q = file_quote);
            let (ins_at, ins_text) = compute_import_insert(path, text, &import_line, file_nl)?;
            raw_edits.push((ins_at, ins_at, ins_text));
        }

        let borrowed: Vec<(u32, u32, &str)> = raw_edits.iter().map(|(s, e, t)| (*s, *e, t.as_str())).collect();
        let after = apply_edits(text, &borrowed)?;
        if after.as_str() == text.as_ref() {
            continue;
        }
        // Check Oxc parse and idempotence (zero unconsolidated sites remain).
        let remaining_sites = with_semantic(path, &after, |_, sem| {
            let f = extract_from_ast(sem, &after);
            f.constructors.len() + f.batch_updates.len() + f.lazy_sites
        })?;
        if remaining_sites != 0 {
            return None;
        }

        modified_after.insert(fid, Arc::from(after));
        for (start, end, rep) in raw_edits {
            final_edits.push(TextReplacement { file: fid, start, end, text: rep });
        }
    }

    if final_edits.is_empty() || modified_after.is_empty() {
        return None;
    }

    // Independent 800-trace symbolic equivalence verification directly from the materialized bytes.
    let verification = verify_retry_snapshot_equivalence(program, &group.helper_path, &helper_text, &modified_after).ok()?;

    let total_files = modified_after.len() + 1;
    let step = format!(
        "consolidate {} eager retry-snapshot sites via type-only-import leaf `{}` across {} files ({}/{} traces verified)",
        verification.constructors + verification.batch_updates,
        group.helper_path.as_str(),
        total_files,
        verification.total_traces,
        verification.total_traces,
    );
    let candidate = RewriteCandidate {
        strategy: "consolidate-retry-snapshot",
        step,
        edits: final_edits,
        text: Some(helper_text.clone()),
        cascading: false,
    };
    Some(RetrySnapshotPlan { candidate, created_file: (group.helper_path.clone(), helper_text), modified_after, verification })
}

// ---------------------------------------------------------------------------
// Independent Symbolic 800-Trace Equivalence Oracle
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct ParsedHelperLeaf {
    helper_name: String,
    cell_rel_spec: String,
    update_member: String,
    transform: HelperSliceTransform,
}

/// Re-verify every retry-snapshot consolidation touched by a candidate or composed `Patch`.
/// Fails closed if the helper adds runtime imports or top-level side effects, if any batch site
/// mutates operand order or drops elements (`snapshot.slice(1)` -> `351/800`,
/// `snapshot.slice().reverse()` -> `234/800`), or if byte-for-byte original recovery fails.
pub fn verify_composed_patch(program: &Program, patch: &Patch) -> bool {
    let mut created: BTreeMap<RepoPath, Arc<str>> = BTreeMap::new();
    let mut modified: BTreeMap<FileId, Arc<str>> = BTreeMap::new();

    for change in &patch.files {
        let Some(after) = &change.after else { continue };
        match program.file(&change.path) {
            Some(fid) => {
                modified.insert(fid, Arc::clone(after));
            }
            None => {
                created.insert(change.path.clone(), Arc::clone(after));
            }
        }
    }

    for group in detect_retry_snapshot_groups(program) {
        let helper_created = created.get(&group.helper_path);
        let group_fids: BTreeSet<FileId> = group.files.iter().copied().collect();
        let mut group_modified: BTreeMap<FileId, Arc<str>> = BTreeMap::new();
        for (&fid, text) in &modified {
            if group_fids.contains(&fid) {
                group_modified.insert(fid, Arc::clone(text));
            }
        }
        if helper_created.is_none() && group_modified.is_empty() {
            continue;
        }
        let Some(helper_text) = helper_created else {
            return false;
        };
        if verify_retry_snapshot_equivalence(program, &group.helper_path, helper_text, &group_modified).is_err() {
            return false;
        }
    }

    // Also check any newly created `internal/*.ts` helper that isn't tied to an unchanged default path.
    for (created_path, helper_text) in &created {
        if !created_path.as_str().contains("/internal/") && !created_path.as_str().starts_with("internal/") {
            continue;
        }
        if detect_retry_snapshot_groups(program).iter().any(|g| g.helper_path == *created_path) {
            continue;
        }
        // If a patch created an internal helper with `import type * as` and `update(ref,`, verify it too.
        if helper_text.contains("import type * as") && helper_text.contains("=> update(") {
            let parent_parent = parent_dir(parent_dir(created_path.as_str()));
            let mut dir_modified = BTreeMap::new();
            for (&fid, text) in &modified {
                if parent_dir(program.files[fid].path.as_str()) == parent_parent {
                    dir_modified.insert(fid, Arc::clone(text));
                }
            }
            if !dir_modified.is_empty() && verify_retry_snapshot_equivalence(program, created_path, helper_text, &dir_modified).is_err() {
                return false;
            }
        }
    }

    true
}

/// Independent symbolic equivalence verifier operating directly on final materialized bytes.
///
/// Re-parses `helper_text`, every original file (`program.snapshot`), and every modified file
/// (`modified_after`) from scratch without trusting the synthesizer's edit list or classifications.
pub fn verify_retry_snapshot_equivalence(
    program: &Program,
    helper_path: &RepoPath,
    helper_text: &str,
    modified_after: &BTreeMap<FileId, Arc<str>>,
) -> Result<RetrySnapshotVerification, RetrySnapshotProofError> {
    if modified_after.is_empty() {
        return Err(RetrySnapshotProofError::NoSitesVerified);
    }

    // 1. Parse and verify the private type-only-import helper leaf from scratch.
    let helper = parse_helper_leaf(helper_path, helper_text)?;

    // 2. Verify the referenced cell module exists in `program.snapshot` and was NOT modified.
    let private_dir = parent_dir(helper_path.as_str());
    let private_dir_name = private_dir.rsplit('/').next().unwrap_or("");
    let owner_dir = parent_dir(private_dir);
    let cell_path = resolve_relative_in_dir(program, owner_dir, &format!("./{}", helper.cell_rel_spec))
        .ok_or_else(|| RetrySnapshotProofError::CellFileModifiedOrMissing { file: helper.cell_rel_spec.clone() })?;
    if let Some(cell_fid) = program.file(&cell_path)
        && modified_after.contains_key(&cell_fid)
    {
        return Err(RetrySnapshotProofError::CellFileModifiedOrMissing { file: cell_path.as_str().to_string() });
    }

    // 3. Verify `package.json#exports` and `publishConfig.exports` private exclusion when declared.
    let pkg_dir = program.workspace.package_of(&cell_path).map_or_else(String::new, |p| p.dir.clone());
    if !private_internal_dir_allowed(program, &pkg_dir, private_dir_name) {
        return Err(RetrySnapshotProofError::PrivateExportNotExcluded {
            file: helper_path.as_str().to_string(),
            key: format!("./{private_dir_name}/*"),
        });
    }

    // 4. Verify every modified file independently: constructor delegations, batch-update helper calls,
    //    capture avoidance, and exact byte-for-byte original recovery.
    let mut verified_site_kinds: Vec<RetrySnapshotSiteKind> = Vec::new();
    let mut ctor_count = 0usize;
    let mut batch_count = 0usize;

    for (&fid, after_text) in modified_after {
        let caller_path = &program.files[fid].path;
        let before_text =
            program.snapshot.text(caller_path).ok_or_else(|| RetrySnapshotProofError::ParseFailed(caller_path.as_str().to_string()))?;

        let (file_ctors, file_batches, file_kinds) =
            verify_modified_caller(caller_path, before_text, after_text, helper_path, &helper, &cell_path, program)?;
        ctor_count += file_ctors;
        batch_count += file_batches;
        verified_site_kinds.extend(file_kinds);
    }

    if verified_site_kinds.is_empty() {
        return Err(RetrySnapshotProofError::NoSitesVerified);
    }

    // 5. Run the finite symbolic operand-trace check (`160` traces per site = `800` for 5 sites).
    let trace_res = check_site_traces(&verified_site_kinds, helper.transform);
    if trace_res.diff_traces > 0 {
        return Err(RetrySnapshotProofError::TraceMismatch {
            diffs: trace_res.diff_traces,
            total_traces: trace_res.total_traces,
            by_kind: trace_res.by_kind,
            first_witness: trace_res.first_witness,
        });
    }

    Ok(RetrySnapshotVerification {
        total_traces: trace_res.total_traces,
        constructors: ctor_count,
        batch_updates: batch_count,
        modified_files: modified_after.len(),
    })
}

fn parse_helper_leaf(helper_path: &RepoPath, helper_text: &str) -> Result<ParsedHelperLeaf, RetrySnapshotProofError> {
    let file_str = helper_path.as_str().to_string();
    let res = with_semantic(helper_path, helper_text, |ast, semantic| {
        if ast.body.len() != 2 {
            return Err(RetrySnapshotProofError::OutsideHelperGrammar {
                file: file_str.clone(),
                reason: format!("expected exactly 2 top-level statements (type import + helper export), found {}", ast.body.len()),
            });
        }

        // Statement 0: MUST be `import type * as <CellAlias> from "../<rel>"`.
        let Statement::ImportDeclaration(imp) = &ast.body[0] else {
            return Err(RetrySnapshotProofError::OutsideHelperGrammar {
                file: file_str.clone(),
                reason: "first statement must be a type-only namespace import".to_string(),
            });
        };
        if imp.import_kind != ImportOrExportKind::Type {
            return Err(RetrySnapshotProofError::HelperRuntimeImport { file: file_str.clone() });
        }
        let Some(spec) = imp.source.value.as_str() else {
            return Err(RetrySnapshotProofError::OutsideHelperGrammar {
                file: file_str.clone(),
                reason: "helper import specifier is not valid UTF-8".to_string(),
            });
        };
        let Some(cell_rel_spec) = spec.strip_prefix("../") else {
            return Err(RetrySnapshotProofError::OutsideHelperGrammar {
                file: file_str.clone(),
                reason: format!("helper import `{spec}` must point to parent directory `../<cell>`"),
            });
        };
        let Some(specifiers) = imp.specifiers.as_ref() else {
            return Err(RetrySnapshotProofError::OutsideHelperGrammar {
                file: file_str.clone(),
                reason: "helper import missing namespace binding".to_string(),
            });
        };
        if specifiers.len() != 1 {
            return Err(RetrySnapshotProofError::OutsideHelperGrammar {
                file: file_str.clone(),
                reason: "helper import must bind exactly one namespace".to_string(),
            });
        }
        let ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) = &specifiers[0] else {
            return Err(RetrySnapshotProofError::OutsideHelperGrammar {
                file: file_str.clone(),
                reason: "helper import must be `import type * as Cell`".to_string(),
            });
        };
        let cell_alias = ns.local.name.as_str();

        // Statement 1: `export const <helper> = <A, S>(snapshot: Array<A>, update: typeof Cell.<upd>, ref: Cell.<Ty><S>, apply: (state: S, items: Array<A>) => S) => update(ref, (state) => apply(state, <snap_arg>))`
        let Statement::ExportDeclaration(exp) = &ast.body[1] else {
            return Err(RetrySnapshotProofError::OutsideHelperGrammar {
                file: file_str.clone(),
                reason: "second statement must be exported helper const".to_string(),
            });
        };
        let Declaration::VariableDeclaration(vd) = &exp.declaration else {
            return Err(RetrySnapshotProofError::OutsideHelperGrammar {
                file: file_str.clone(),
                reason: "exported declaration must be `const`".to_string(),
            });
        };
        if vd.kind != VariableDeclarationKind::Const || vd.declarations.len() != 1 {
            return Err(RetrySnapshotProofError::OutsideHelperGrammar {
                file: file_str.clone(),
                reason: "expected single `export const` declaration".to_string(),
            });
        }
        let decl = &vd.declarations[0];
        let Some(helper_bid) = decl.id.get_binding_identifier() else {
            return Err(RetrySnapshotProofError::OutsideHelperGrammar {
                file: file_str.clone(),
                reason: "helper binding must be an identifier".to_string(),
            });
        };
        let helper_name = helper_bid.name.to_string();
        let Some(init) = decl.init.as_ref() else {
            return Err(RetrySnapshotProofError::OutsideHelperGrammar {
                file: file_str.clone(),
                reason: "helper missing initializer".to_string(),
            });
        };
        let Expression::ArrowFunctionExpression(arrow) = unwrap_parens(init) else {
            return Err(RetrySnapshotProofError::OutsideHelperGrammar {
                file: file_str.clone(),
                reason: "helper initializer must be an arrow function".to_string(),
            });
        };
        if arrow.r#async || arrow.params.rest.is_some() || arrow.params.items.len() != 4 {
            return Err(RetrySnapshotProofError::OutsideHelperGrammar {
                file: file_str.clone(),
                reason: "helper must be synchronous with exactly 4 parameters".to_string(),
            });
        }

        // Verify type parameters `<A, S>`.
        let Some(tparams) = arrow.type_parameters.as_ref() else {
            return Err(RetrySnapshotProofError::OutsideHelperGrammar {
                file: file_str.clone(),
                reason: "helper must declare `<A, S>` type parameters".to_string(),
            });
        };
        if tparams.params.len() != 2 {
            return Err(RetrySnapshotProofError::OutsideHelperGrammar {
                file: file_str.clone(),
                reason: "helper must have exactly 2 type parameters".to_string(),
            });
        }
        let tp_a = tparams.params[0].name.name.as_str();
        let tp_s = tparams.params[1].name.name.as_str();

        // Parameter 0: `snapshot: Array<A>`
        let p0 = &arrow.params.items[0];
        let p0_sym = param_sym(p0).ok_or_else(|| outside(&file_str, "param 0 binding"))?;
        if !param_type_is_array_of(p0, tp_a) {
            return Err(outside(&file_str, "param 0 must be `Array<A>`"));
        }

        // Parameter 1: `update: typeof Cell.<upd>`
        let p1 = &arrow.params.items[1];
        let p1_sym = param_sym(p1).ok_or_else(|| outside(&file_str, "param 1 binding"))?;
        let update_member =
            param_type_typeof_member(p1, cell_alias).ok_or_else(|| outside(&file_str, "param 1 must be `typeof Cell.<update>`"))?;

        // Parameter 2: `ref: Cell.<Ty><S>`
        let p2 = &arrow.params.items[2];
        let p2_sym = param_sym(p2).ok_or_else(|| outside(&file_str, "param 2 binding"))?;
        if !param_type_is_ns_generic_of(p2, cell_alias, tp_s) {
            return Err(outside(&file_str, "param 2 must be `Cell.<Type><S>`"));
        }

        // Parameter 3: `apply: (state: S, items: Array<A>) => S`
        let p3 = &arrow.params.items[3];
        let p3_sym = param_sym(p3).ok_or_else(|| outside(&file_str, "param 3 binding"))?;
        if !param_type_is_apply_fn(p3, tp_s, tp_a) {
            return Err(outside(&file_str, "param 3 must be `(state: S, items: Array<A>) => S`"));
        }

        // Body: `update(ref, (state) => apply(state, <snap_arg>))`
        let Some(body_expr) = arrow_single_expr(arrow) else {
            return Err(outside(&file_str, "helper body must be a single expression"));
        };
        let Expression::CallExpression(outer_call) = unwrap_parens(body_expr) else {
            return Err(outside(&file_str, "helper body must call `update`"));
        };
        if !is_ident_sym(&outer_call.callee, p1_sym, semantic) || outer_call.arguments.len() != 2 {
            return Err(outside(&file_str, "helper must call `update(ref, cb)`"));
        }
        let Some(arg_ref) = outer_call.arguments[0].as_expression() else {
            return Err(outside(&file_str, "missing ref argument"));
        };
        if !is_ident_sym(arg_ref, p2_sym, semantic) {
            return Err(outside(&file_str, "first arg to update must be `ref`"));
        }
        let Some(arg_cb) = outer_call.arguments[1].as_expression() else {
            return Err(outside(&file_str, "missing callback argument"));
        };
        let Expression::ArrowFunctionExpression(inner_cb) = unwrap_parens(arg_cb) else {
            return Err(outside(&file_str, "second arg to update must be `(state) => apply(state, ...)`"));
        };
        if inner_cb.r#async || inner_cb.params.rest.is_some() || inner_cb.params.items.len() != 1 {
            return Err(outside(&file_str, "inner callback must be synchronous 1-param arrow"));
        }
        let state_sym = param_sym(&inner_cb.params.items[0]).ok_or_else(|| outside(&file_str, "inner state param"))?;
        let Some(inner_expr) = arrow_single_expr(inner_cb) else {
            return Err(outside(&file_str, "inner callback body must be single expression"));
        };
        let Expression::CallExpression(apply_call) = unwrap_parens(inner_expr) else {
            return Err(outside(&file_str, "inner callback must call `apply`"));
        };
        if !is_ident_sym(&apply_call.callee, p3_sym, semantic) || apply_call.arguments.len() != 2 {
            return Err(outside(&file_str, "inner callback must call `apply(state, snapshot)`"));
        }
        let Some(apply_state) = apply_call.arguments[0].as_expression() else {
            return Err(outside(&file_str, "missing state arg to apply"));
        };
        if !is_ident_sym(apply_state, state_sym, semantic) {
            return Err(outside(&file_str, "first arg to apply must be inner `state`"));
        }
        let Some(apply_snap) = apply_call.arguments[1].as_expression() else {
            return Err(outside(&file_str, "missing snapshot arg to apply"));
        };
        let transform = classify_helper_snap_arg(apply_snap, p0_sym, semantic)
            .ok_or_else(|| outside(&file_str, "unsupported operand transformation in helper apply()"))?;

        Ok(ParsedHelperLeaf { helper_name, cell_rel_spec: cell_rel_spec.to_string(), update_member, transform })
    });

    res.ok_or(RetrySnapshotProofError::ParseFailed(file_str))?
}

fn outside(file: &str, reason: &str) -> RetrySnapshotProofError {
    RetrySnapshotProofError::OutsideHelperGrammar { file: file.to_string(), reason: reason.to_string() }
}

fn classify_helper_snap_arg(expr: &Expression<'_>, snap_sym: SymbolId, semantic: &Semantic<'_>) -> Option<HelperSliceTransform> {
    let e = unwrap_parens(expr);
    // 1. `snapshot` -> Identity
    if is_ident_sym(e, snap_sym, semantic) {
        return Some(HelperSliceTransform::Identity);
    }
    let Expression::CallExpression(call) = e else {
        return None;
    };
    let Expression::StaticMemberExpression(mem) = unwrap_parens(&call.callee) else {
        return None;
    };
    // 2. `snapshot.slice(1)` -> DropFirst
    if mem.property.name.as_str() == "slice"
        && is_ident_sym(&mem.object, snap_sym, semantic)
        && call.arguments.len() == 1
        && let Some(arg0) = call.arguments[0].as_expression()
        && let Expression::NumericLiteral(num) = unwrap_parens(arg0)
        && (num.value - 1.0).abs() < f64::EPSILON
    {
        return Some(HelperSliceTransform::DropFirst);
    }
    // 3. `snapshot.slice().reverse()` -> Reverse
    if mem.property.name.as_str() == "reverse"
        && call.arguments.is_empty()
        && let Expression::CallExpression(slice_call) = unwrap_parens(&mem.object)
        && slice_call.arguments.is_empty()
        && let Expression::StaticMemberExpression(slice_mem) = unwrap_parens(&slice_call.callee)
        && slice_mem.property.name.as_str() == "slice"
        && is_ident_sym(&slice_mem.object, snap_sym, semantic)
    {
        return Some(HelperSliceTransform::Reverse);
    }
    None
}

fn verify_modified_caller(
    caller_path: &RepoPath,
    before_text: &str,
    after_text: &str,
    helper_path: &RepoPath,
    helper: &ParsedHelperLeaf,
    expected_cell_path: &RepoPath,
    program: &Program,
) -> Result<(usize, usize, Vec<RetrySnapshotSiteKind>), RetrySnapshotProofError> {
    let file_str = caller_path.as_str().to_string();

    // Re-parse original file from scratch.
    let (before_facts, before_converters, before_ns_imports) = with_semantic(caller_path, before_text, |ast, sem| {
        let facts = extract_from_ast(sem, before_text);
        let converters = collect_same_file_converters(ast, before_text);
        let ns_imports = collect_raw_ns_imports(ast);
        (facts, converters, ns_imports)
    })
    .ok_or_else(|| RetrySnapshotProofError::ParseFailed(file_str.clone()))?;

    if before_facts.has_hazard {
        return Err(RetrySnapshotProofError::CallerHazard { file: file_str });
    }
    if before_facts.lazy_sites > 0 {
        return Err(RetrySnapshotProofError::OriginalHasLazySite { file: file_str, count: before_facts.lazy_sites });
    }

    // Re-parse rewritten file from scratch.
    let (after_arrows, after_helper_import_spans) = with_semantic(caller_path, after_text, |ast, sem| {
        let arrows = collect_all_arrows(sem, after_text);
        let helper_imports = collect_helper_import_spans(ast, caller_path, helper_path, &helper.helper_name);
        (arrows, helper_imports)
    })
    .ok_or_else(|| RetrySnapshotProofError::ParseFailed(file_str.clone()))?;

    let mut restored = after_text.to_string();
    let mut site_kinds = Vec::new();
    let mut ctors_verified = 0usize;
    let mut batches_verified = 0usize;
    let mut used_helper = false;
    let caller_dir = parent_dir(caller_path.as_str());

    // Verify every constructor site.
    for c in &before_facts.constructors {
        let Some(ref expected_conv) = c.delegate_converter else { continue };
        let matching: Vec<&RawArrowInfo> = after_arrows.iter().filter(|a| a.sig_prefix == c.sig_prefix).collect();
        if matching.len() != 1 {
            return Err(RetrySnapshotProofError::SiteMismatch {
                file: file_str.clone(),
                reason: format!("expected unique rewritten constructor arrow for `{}`", c.sig_prefix),
            });
        }
        let after_arrow = matching[0];
        verify_delegated_ctor(&file_str, c, after_arrow, expected_conv, &before_converters)?;

        let orig_raw = before_text
            .get(c.arrow_span.0 as usize..c.arrow_span.1 as usize)
            .ok_or_else(|| RetrySnapshotProofError::OriginalRecoveryMismatch { file: file_str.clone() })?;
        if restored.matches(after_arrow.raw.as_str()).count() != 1 {
            return Err(RetrySnapshotProofError::OriginalRecoveryMismatch { file: file_str.clone() });
        }
        restored = restored.replacen(after_arrow.raw.as_str(), orig_raw, 1);
        ctors_verified += 1;
        site_kinds.push(RetrySnapshotSiteKind::Allocate);
    }

    // Verify every batch-update site.
    for b in &before_facts.batch_updates {
        if b.local_var_uses_in_body != 1 {
            continue;
        }
        let matching: Vec<&RawArrowInfo> = after_arrows.iter().filter(|a| a.sig_prefix == b.sig_prefix).collect();
        if matching.len() != 1 {
            return Err(RetrySnapshotProofError::SiteMismatch {
                file: file_str.clone(),
                reason: format!("expected unique rewritten batch-update arrow for `{}`", b.sig_prefix),
            });
        }
        let after_arrow = matching[0];
        let orig_raw = before_text
            .get(b.arrow_span.0 as usize..b.arrow_span.1 as usize)
            .ok_or_else(|| RetrySnapshotProofError::OriginalRecoveryMismatch { file: file_str.clone() })?;

        verify_helper_batch_call(&file_str, caller_dir, orig_raw, b, after_arrow, helper, &before_ns_imports, expected_cell_path, program)?;

        if restored.matches(after_arrow.raw.as_str()).count() != 1 {
            return Err(RetrySnapshotProofError::OriginalRecoveryMismatch { file: file_str.clone() });
        }
        restored = restored.replacen(after_arrow.raw.as_str(), orig_raw, 1);
        used_helper = true;
        batches_verified += 1;
        site_kinds.push(b.site_kind());
    }

    // If batch updates were rewritten, verify and strip the exact added helper import line.
    if used_helper {
        if after_helper_import_spans.len() != 1 {
            return Err(RetrySnapshotProofError::MissingHelperImport { file: file_str.clone(), helper: helper.helper_name.clone() });
        }
        let imp_span = after_helper_import_spans[0];
        let imp_raw = after_text
            .get(imp_span.start as usize..imp_span.end as usize)
            .ok_or_else(|| RetrySnapshotProofError::OriginalRecoveryMismatch { file: file_str.clone() })?;
        let with_lf = format!("{imp_raw}\n");
        let with_crlf = format!("{imp_raw}\r\n");
        if restored.contains(&with_crlf) {
            restored = restored.replacen(&with_crlf, "", 1);
        } else if restored.contains(&with_lf) {
            restored = restored.replacen(&with_lf, "", 1);
        } else {
            return Err(RetrySnapshotProofError::OriginalRecoveryMismatch { file: file_str.clone() });
        }
    }

    // Exact byte-for-byte original recovery check!
    if restored != before_text {
        return Err(RetrySnapshotProofError::OriginalRecoveryMismatch { file: file_str });
    }

    Ok((ctors_verified, batches_verified, site_kinds))
}

#[derive(Clone, Debug)]
struct RawArrowInfo {
    sig_prefix: String,
    raw: String,
    body_expr_raw: Option<String>,
}

fn collect_all_arrows(semantic: &Semantic<'_>, source: &str) -> Vec<RawArrowInfo> {
    let mut out = Vec::new();
    for node in semantic.nodes().iter() {
        let AstKind::ArrowFunctionExpression(arrow) = node.kind() else { continue };
        if let Some(sig_prefix) = extract_arrow_sig_prefix(source, arrow) {
            let raw = source.get(arrow.span.start as usize..arrow.span.end as usize).unwrap_or("").to_string();
            let body_expr_raw =
                arrow_single_expr(arrow).and_then(|e| source.get(e.span().start as usize..e.span().end as usize)).map(str::to_string);
            out.push(RawArrowInfo { sig_prefix, raw, body_expr_raw });
        }
    }
    out
}

fn verify_delegated_ctor(
    file: &str,
    orig: &RetryCtorSite,
    after: &RawArrowInfo,
    expected_conv: &str,
    converters: &[SameFileConverter],
) -> Result<(), RetrySnapshotProofError> {
    let body_raw = after.body_expr_raw.as_deref().ok_or_else(|| RetrySnapshotProofError::SiteMismatch {
        file: file.to_string(),
        reason: "delegated constructor must be expression arrow".to_string(),
    })?;
    let body_compact = compact_ws(body_raw);
    let expected_prefix = format!("{expected_conv}(");
    let Some(inner) = body_compact.strip_prefix(&expected_prefix).and_then(|s| s.strip_suffix(')')) else {
        return Err(RetrySnapshotProofError::SiteMismatch {
            file: file.to_string(),
            reason: format!("expected `{expected_conv}(...)`, got `{body_compact}`"),
        });
    };
    if inner != compact_ws(&orig.prep_expr) {
        return Err(RetrySnapshotProofError::SiteMismatch {
            file: file.to_string(),
            reason: format!("constructor argument `{inner}` != original `{}`", orig.prep_expr),
        });
    }
    // Re-verify alpha-equivalence of the same-file converter independently.
    let tail_alpha = alpha_normalize_expr(&orig.tail_expr, &orig.local_var);
    let matching_convs: Vec<&SameFileConverter> = converters.iter().filter(|c| c.name == expected_conv).collect();
    if matching_convs.len() != 1 || matching_convs[0].body_alpha != tail_alpha {
        return Err(RetrySnapshotProofError::SiteMismatch {
            file: file.to_string(),
            reason: format!("converter `{expected_conv}` body is not alpha-equivalent to original suspended body"),
        });
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn verify_helper_batch_call(
    file: &str,
    caller_dir: &str,
    orig_arrow_raw: &str,
    orig: &RetryBatchUpdateSite,
    after: &RawArrowInfo,
    helper: &ParsedHelperLeaf,
    before_ns_imports: &BTreeMap<String, String>,
    expected_cell_path: &RepoPath,
    program: &Program,
) -> Result<(), RetrySnapshotProofError> {
    let body_raw = after.body_expr_raw.as_deref().ok_or_else(|| RetrySnapshotProofError::SiteMismatch {
        file: file.to_string(),
        reason: "rewritten batch update must be expression arrow".to_string(),
    })?;

    // Parse the single rewritten call expression cleanly with Oxc so nested parentheses/commas are exact!
    let expr_src = format!("const __check = {body_raw}\n");
    let synthetic_path = RepoPath::new(file.to_string());
    let parsed_call = with_semantic(&synthetic_path, &expr_src, |ast, _| {
        let Statement::VariableDeclaration(vd) = ast.body.first()? else { return None };
        let init = vd.declarations.first()?.init.as_ref()?;
        let Expression::CallExpression(call) = unwrap_parens(init) else { return None };
        let Expression::Identifier(callee) = unwrap_parens(&call.callee) else { return None };
        if call.arguments.len() != 4 {
            return None;
        }
        let a0 = call.arguments[0].as_expression()?;
        let a1 = call.arguments[1].as_expression()?;
        let a2 = call.arguments[2].as_expression()?;
        let a3 = call.arguments[3].as_expression()?;
        let Expression::StaticMemberExpression(upd_mem) = unwrap_parens(a1) else { return None };
        let Expression::Identifier(upd_ns) = unwrap_parens(&upd_mem.object) else { return None };
        let Expression::ArrowFunctionExpression(step_cb) = unwrap_parens(a3) else { return None };
        if step_cb.r#async || step_cb.params.rest.is_some() || step_cb.params.items.len() != 2 {
            return None;
        }
        let s_name = step_cb.params.items[0].pattern.get_binding_identifier()?.name.to_string();
        let b_name = step_cb.params.items[1].pattern.get_binding_identifier()?.name.to_string();
        let step_body = arrow_single_expr(step_cb)?;
        Some((
            callee.name.to_string(),
            expr_src.get(a0.span().start as usize..a0.span().end as usize)?.to_string(),
            upd_ns.name.to_string(),
            upd_mem.property.name.to_string(),
            expr_src.get(a2.span().start as usize..a2.span().end as usize)?.to_string(),
            s_name,
            b_name,
            expr_src.get(step_body.span().start as usize..step_body.span().end as usize)?.to_string(),
        ))
    })
    .flatten()
    .ok_or_else(|| RetrySnapshotProofError::SiteMismatch {
        file: file.to_string(),
        reason: "rewritten batch call does not match helper(prep, ns.update, ref, (state, batch) => body)".to_string(),
    })?;

    let (callee_name, prep_got, upd_ns, upd_member, ref_got, state_got, batch_got, step_body) = parsed_call;

    if callee_name != helper.helper_name {
        return Err(RetrySnapshotProofError::SiteMismatch {
            file: file.to_string(),
            reason: format!("expected helper `{}`, found `{callee_name}`", helper.helper_name),
        });
    }
    if compact_ws(&prep_got) != compact_ws(&orig.prep_expr) {
        return Err(RetrySnapshotProofError::SiteMismatch {
            file: file.to_string(),
            reason: format!("preparation `{prep_got}` != original `{}`", orig.prep_expr),
        });
    }
    if upd_member != helper.update_member || upd_ns != orig.update_ns {
        return Err(RetrySnapshotProofError::SiteMismatch {
            file: file.to_string(),
            reason: format!("update function `{upd_ns}.{upd_member}` != `{}.{}`", orig.update_ns, helper.update_member),
        });
    }
    // Verify namespace import in original file points to the exact same cell module as helper's type-only import.
    let orig_spec = before_ns_imports.get(&upd_ns).ok_or_else(|| RetrySnapshotProofError::SiteMismatch {
        file: file.to_string(),
        reason: format!("missing namespace import for `{upd_ns}`"),
    })?;
    let resolved_orig_cell = resolve_relative_in_dir(program, caller_dir, orig_spec);
    if resolved_orig_cell.as_ref() != Some(expected_cell_path) {
        return Err(RetrySnapshotProofError::SiteMismatch {
            file: file.to_string(),
            reason: format!("update namespace `{upd_ns}` does not point to `{}`", expected_cell_path.as_str()),
        });
    }
    if compact_ws(&ref_got) != compact_ws(&orig.ref_expr) {
        return Err(RetrySnapshotProofError::SiteMismatch {
            file: file.to_string(),
            reason: format!("ref argument `{ref_got}` != original `{}`", orig.ref_expr),
        });
    }
    if state_got != orig.state_param || state_got == batch_got {
        return Err(RetrySnapshotProofError::SiteMismatch {
            file: file.to_string(),
            reason: format!("invalid step parameters `({state_got}, {batch_got})`"),
        });
    }
    // Capture avoidance: the new batch parameter must not appear anywhere in the original arrow.
    if contains_ident(orig_arrow_raw, &batch_got) {
        return Err(RetrySnapshotProofError::SiteMismatch {
            file: file.to_string(),
            reason: format!("batch parameter `{batch_got}` captures an existing name"),
        });
    }
    if count_ident_token(&step_body, &batch_got) != 1 {
        return Err(RetrySnapshotProofError::SiteMismatch {
            file: file.to_string(),
            reason: format!("batch parameter `{batch_got}` must occur exactly once in step body"),
        });
    }
    // Substituting `<batch_got> -> <orig.local_var>` must reproduce the exact original callback body!
    let restored_body = replace_ident_token(&step_body, &batch_got, &orig.local_var);
    if compact_ws(&restored_body) != compact_ws(&orig.callback_body) {
        return Err(RetrySnapshotProofError::SiteMismatch {
            file: file.to_string(),
            reason: format!("substituted body `{restored_body}` != original `{}`", orig.callback_body),
        });
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// AST / Path / Package Helpers
// ---------------------------------------------------------------------------

fn collect_raw_ns_imports(ast: &AstProgram<'_>) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for stmt in &ast.body {
        let Statement::ImportDeclaration(decl) = stmt else { continue };
        if decl.import_kind == ImportOrExportKind::Type {
            continue;
        }
        let Some(spec) = decl.source.value.as_str() else { continue };
        let Some(specifiers) = decl.specifiers.as_ref() else { continue };
        for s in specifiers {
            if let ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) = s {
                out.insert(ns.local.name.to_string(), spec.to_string());
            }
        }
    }
    out
}

fn collect_helper_import_spans(ast: &AstProgram<'_>, caller_path: &RepoPath, helper_path: &RepoPath, helper_name: &str) -> Vec<Span> {
    let caller_dir = parent_dir(caller_path.as_str());
    let mut spans = Vec::new();
    for stmt in &ast.body {
        let Statement::ImportDeclaration(decl) = stmt else { continue };
        if decl.import_kind == ImportOrExportKind::Type {
            continue;
        }
        let Some(spec) = decl.source.value.as_str() else { continue };
        if !spec_matches_path(caller_dir, spec, helper_path) {
            continue;
        }
        let Some(specifiers) = decl.specifiers.as_ref() else { continue };
        if specifiers.len() == 1
            && let ImportDeclarationSpecifier::ImportSpecifier(named) = &specifiers[0]
            && named.imported.name().as_str() == helper_name
            && named.local.name.as_str() == helper_name
        {
            spans.push(decl.span);
        }
    }
    spans
}

fn spec_matches_path(base_dir: &str, spec: &str, target: &RepoPath) -> bool {
    let Some(rel) = spec.strip_prefix("./") else { return false };
    let joined = if base_dir.is_empty() { rel.to_string() } else { format!("{base_dir}/{rel}") };
    if joined == target.as_str() {
        return true;
    }
    let target_stem = strip_ts_ext(target.as_str());
    let joined_stem = strip_ts_ext(&joined);
    target_stem == joined_stem
}

fn strip_ts_ext(path: &str) -> &str {
    for ext in [".tsx", ".ts", ".mts", ".cts", ".jsx", ".js", ".mjs", ".cjs"] {
        if let Some(stem) = path.strip_suffix(ext) {
            return stem;
        }
    }
    path
}

fn parent_dir(path: &str) -> &str {
    path.rsplit_once('/').map_or("", |(dir, _)| dir)
}

fn extension_of(path: &str) -> &str {
    path.rsplit_once('.').map_or("ts", |(_, ext)| ext)
}

fn resolve_relative_in_dir(program: &Program, dir: &str, spec: &str) -> Option<RepoPath> {
    let rel = spec.strip_prefix("./")?;
    let base = if dir.is_empty() { rel.to_string() } else { format!("{dir}/{rel}") };
    let direct = RepoPath::new(base.clone());
    if program.snapshot.text(&direct).is_some() {
        return Some(direct);
    }
    let stem = strip_ts_ext(&base);
    for ext in ["ts", "tsx", "mts", "js", "mjs"] {
        let cand = RepoPath::new(format!("{stem}.{ext}"));
        if program.snapshot.text(&cand).is_some() {
            return Some(cand);
        }
    }
    None
}

fn choose_fresh_helper_path(program: &Program, dir: &str, sub: &str, base: &str, ext: &str) -> Option<RepoPath> {
    let mk = |name: &str| {
        if dir.is_empty() { RepoPath::new(format!("{sub}/{name}.{ext}")) } else { RepoPath::new(format!("{dir}/{sub}/{name}.{ext}")) }
    };
    let first = mk(base);
    if program.snapshot.text(&first).is_none() {
        return Some(first);
    }
    for n in 2..=99 {
        let cand = mk(&format!("{base}{n}"));
        if program.snapshot.text(&cand).is_none() {
            return Some(cand);
        }
    }
    None
}

fn choose_fresh_ident_across(texts: &[&str], base: &str) -> Option<String> {
    if texts.iter().all(|t| !contains_ident(t, base)) {
        return Some(base.to_string());
    }
    for n in 2..=99 {
        let cand = format!("{base}{n}");
        if texts.iter().all(|t| !contains_ident(t, &cand)) {
            return Some(cand);
        }
    }
    None
}

fn has_semicolons(text: &str) -> bool {
    text.lines().any(|l| {
        let t = l.trim();
        (t.starts_with("import ") || t.starts_with("export ") || t.starts_with("const ") || t.starts_with("return ")) && t.ends_with(';')
    })
}

fn compute_import_insert(path: &RepoPath, source: &str, import_line: &str, nl: &str) -> Option<(u32, String)> {
    let last_import_end = with_semantic(path, source, |ast, _| {
        ast.body
            .iter()
            .filter_map(|stmt| match stmt {
                Statement::ImportDeclaration(d) => Some(d.span.end as usize),
                _ => None,
            })
            .max()
    })?;
    let insert_at = match last_import_end {
        Some(end) => {
            let rest = source.get(end..)?;
            if let Some(pos) = rest.find('\n') { end + pos + 1 } else { source.len() }
        }
        None => 0,
    };
    let prefix = if insert_at > 0 && !source[..insert_at].ends_with('\n') { nl } else { "" };
    Some((insert_at as u32, format!("{prefix}{import_line}{nl}")))
}

/// Checks whether `<sub_dir>/*` is private (excluded from public package exports) when `package.json`
/// defines `exports` or `publishConfig.exports`.
fn private_internal_dir_allowed(program: &Program, package_dir: &str, sub_dir: &str) -> bool {
    let pkg_path =
        if package_dir.is_empty() { RepoPath::new("package.json") } else { RepoPath::new(format!("{package_dir}/package.json")) };
    let Some(raw) = program.snapshot.text(&pkg_path) else {
        return true;
    };
    let Ok(manifest) = serde_json::from_str::<Value>(raw) else {
        return true;
    };
    let priv_key = format!("./{sub_dir}/*");
    for exports in [manifest.get("exports"), manifest.get("publishConfig").and_then(|pc| pc.get("exports"))].into_iter().flatten() {
        let Some(map) = exports.as_object() else { continue };
        if let Some(val) = map.get(&priv_key) {
            if !val.is_null() {
                return false;
            }
        } else if map.contains_key("./*") {
            // Wildcard `./*` would expose `internal/*` unless explicitly nulled out!
            return false;
        }
    }
    true
}

fn unwrap_parens<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    while let Expression::ParenthesizedExpression(p) = expr {
        expr = &p.expression;
    }
    expr
}

fn arrow_single_expr<'a>(arrow: &'a ArrowFunctionExpression<'a>) -> Option<&'a Expression<'a>> {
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

fn param_sym(param: &oxc_ast::ast::FormalParameter<'_>) -> Option<SymbolId> {
    param.pattern.get_binding_identifier()?.symbol_id.get()
}

fn is_ident_sym(expr: &Expression<'_>, sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    let Expression::Identifier(id) = unwrap_parens(expr) else {
        return false;
    };
    id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id()) == Some(sym)
}

fn param_type_is_array_of(param: &oxc_ast::ast::FormalParameter<'_>, tp_name: &str) -> bool {
    param.type_annotation.as_ref().is_some_and(|a| ts_type_is_array_of(&a.type_annotation, tp_name))
}

fn ts_type_is_array_of(ty: &TSType<'_>, tp_name: &str) -> bool {
    match ty {
        TSType::TSParenthesizedType(p) => ts_type_is_array_of(&p.type_annotation, tp_name),
        TSType::TSTypeReference(tr) => {
            matches!(&tr.type_name, TSTypeName::IdentifierReference(id) if id.name.as_str() == "Array")
                && tr.type_arguments.as_ref().is_some_and(|args| args.params.len() == 1 && ts_type_is_ident(&args.params[0], tp_name))
        }
        _ => false,
    }
}

fn ts_type_is_ident(ty: &TSType<'_>, name: &str) -> bool {
    match ty {
        TSType::TSParenthesizedType(p) => ts_type_is_ident(&p.type_annotation, name),
        TSType::TSTypeReference(tr) => {
            tr.type_arguments.is_none() && matches!(&tr.type_name, TSTypeName::IdentifierReference(id) if id.name.as_str() == name)
        }
        _ => false,
    }
}

fn param_type_typeof_member(param: &oxc_ast::ast::FormalParameter<'_>, ns_alias: &str) -> Option<String> {
    let ty = &param.type_annotation.as_ref()?.type_annotation;
    let TSType::TSTypeQuery(q) = ty else { return None };
    let oxc_ast::ast::TSTypeQueryExprName::QualifiedName(qn) = &q.expr_name else { return None };
    let TSTypeName::IdentifierReference(left) = &qn.left else { return None };
    if left.name.as_str() != ns_alias {
        return None;
    }
    Some(qn.right.name.to_string())
}

fn param_type_is_ns_generic_of(param: &oxc_ast::ast::FormalParameter<'_>, ns_alias: &str, tp_name: &str) -> bool {
    let Some(ann) = param.type_annotation.as_ref() else { return false };
    let TSType::TSTypeReference(tr) = &ann.type_annotation else { return false };
    let TSTypeName::QualifiedName(qn) = &tr.type_name else { return false };
    let TSTypeName::IdentifierReference(left) = &qn.left else { return false };
    if left.name.as_str() != ns_alias {
        return false;
    }
    tr.type_arguments.as_ref().is_some_and(|args| args.params.len() == 1 && ts_type_is_ident(&args.params[0], tp_name))
}

fn param_type_is_apply_fn(param: &oxc_ast::ast::FormalParameter<'_>, tp_s: &str, tp_a: &str) -> bool {
    let Some(ann) = param.type_annotation.as_ref() else { return false };
    let TSType::TSFunctionType(ft) = &ann.type_annotation else { return false };
    if ft.params.rest.is_some() || ft.params.items.len() != 2 {
        return false;
    }
    let p0_ok = ft.params.items[0].type_annotation.as_ref().is_some_and(|a| ts_type_is_ident(&a.type_annotation, tp_s));
    let p1_ok = ft.params.items[1].type_annotation.as_ref().is_some_and(|a| ts_type_is_array_of(&a.type_annotation, tp_a));
    let ret_ok = ts_type_is_ident(&ft.return_type.type_annotation, tp_s);
    p0_ok && p1_ok && ret_ok
}
