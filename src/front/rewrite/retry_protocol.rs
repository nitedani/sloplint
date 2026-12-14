//! Multi-file AST synthesizer for consolidating duplicated storage write-retry protocols
//! (`duplicate-retry-protocol`) into one private parameterized `writeCycle` kernel.
//!
//! Preserves:
//! - Exact `committed: true` vs `committed: false` and `pushed: true` vs `pushed: false` outcomes
//!   (including owed pushes when `changed === false`),
//! - Exact retry bounds, attempt counters, conditional rollback, and terminal non-retry exits,
//! - Exact receiver bindings (`() => r.git(...)` vs `() => git(...)`, bare runner inside shared helper),
//! - Zero extra `async () => await ...` microtask wrappers and zero public barrel leakage.

use super::{
    RewriteCandidate, TextReplacement, fresh_ident, header_insert_offset, newline, statement_deletion_bounds, valid_after_edits,
    with_semantic,
};
use crate::model::{
    AheadCountParse, AheadInitKind, FileId, Program, RemoteInitKind, RepoPath, Resolution, RetryEnclosingKind, RetryLoopFact,
    ReturnFieldVal, ReturnObjShape, TerminalOutcomeKind,
};
use crate::rules::retry_protocol::RetryProtocolGroup;
use oxc_ast::ast::{Declaration, Function, ImportDeclarationSpecifier, ImportOrExportKind, ModuleExportName, Statement};
use oxc_span::GetSpan;
use std::collections::{BTreeMap, BTreeSet};

struct SharedHelperSig {
    name: String,
    dir_type: String,
    msg_param: String,
    msg_type: String,
    op_param: String,
    op_type: String,
    runner_type: String,
}

struct VariantSpec<'a> {
    tag: String,
    file: FileId,
    lp: &'a RetryLoopFact,
    has_denied: bool,
    has_terminal_err: bool,
}

/// Synthesize one atomic multi-file `RewriteCandidate` consolidating `group` into `writeCycle`.
pub fn synthesize_retry_protocol(program: &Program, group: &RetryProtocolGroup) -> Option<RewriteCandidate> {
    if group.members.len() < 2 {
        return None;
    }
    let host_file = group.host_file;
    let host_path = &program.files[host_file].path;
    let host_text = program.snapshot.text(host_path)?;
    let is_ts = is_ts_path(host_path);
    let nl = newline(host_text);

    // Collect combined text across participating files for collision-free identifier generation.
    let mut all_text = String::new();
    let mut file_set: BTreeSet<FileId> = BTreeSet::new();
    file_set.insert(host_file);
    for m in &group.members {
        file_set.insert(m.file);
    }
    for &f in &file_set {
        if let Some(t) = program.snapshot.text(&program.files[f].path) {
            all_text.push_str(t);
            all_text.push('\n');
        }
    }

    let used = BTreeSet::new();
    let kernel_name = fresh_ident(&used, &all_text, "writeCycle");
    let mut used2 = BTreeSet::new();
    used2.insert(kernel_name.clone());
    let site_type_name = fresh_ident(&used2, &all_text, "WriteCycleSite");
    used2.insert(site_type_name.clone());
    let failure_helper_name = fresh_ident(&used2, &all_text, "resolvePushFailure");

    // Check whether all members share a 4-arg commit helper defined in `host_file`.
    let shared_sig = group
        .shared_commit_helper
        .as_ref()
        .filter(|h| h.file == host_file)
        .and_then(|h| extract_shared_helper_sig(host_path, host_text, &h.name, is_ts));

    // Build per-member variant specs with clean, deterministic discriminant tags.
    let mut used_tags: BTreeSet<String> = BTreeSet::new();
    let mut variants: Vec<VariantSpec<'_>> = Vec::with_capacity(group.members.len());
    for (idx, m) in group.members.iter().enumerate() {
        let lp = &program.files[m.file].retry_protocol.loops[m.loop_index];
        let base_tag = derive_variant_tag(program, m.file, lp, group.members.iter().all(|x| x.file == m.file), idx);
        let tag = unique_tag(&base_tag, &mut used_tags);
        let has_denied = lp.push.terminal_guards.iter().any(|g| matches!(g.outcome, TerminalOutcomeKind::SavedNotPushed));
        let has_terminal_err = lp.push.terminal_guards.iter().any(|g| matches!(g.outcome, TerminalOutcomeKind::FailedCommitted { .. }));
        variants.push(VariantSpec { tag, file: m.file, lp, has_denied, has_terminal_err });
    }

    // Resolve TypeScript return type (inner `R` and `Promise<R>`).
    let (inner_ret_type, promise_ret_type) = resolve_return_types(host_path, host_text, &variants, is_ts);

    // Render `WriteCycleSite` union, `resolvePushFailure`, and `writeCycle`.
    let kernel_code = render_kernel(
        &variants,
        group,
        shared_sig.as_ref(),
        &kernel_name,
        &site_type_name,
        &failure_helper_name,
        &inner_ret_type,
        &promise_ret_type,
        is_ts,
        nl,
    )?;

    let mut edits: Vec<TextReplacement> = Vec::new();
    let mut host_decl_replaced = false;

    // Rewrite every participating loop site.
    for v in &variants {
        let file = v.file;
        let text = program.snapshot.text(&program.files[file].path)?;
        let call_text = render_call_site(v, &variants, &kernel_name, shared_sig.as_ref(), nl)?;

        match &v.lp.enclosing {
            RetryEnclosingKind::StandaloneHelper { fn_decl_start, fn_decl_end, async_kw_span, body_start, body_end, single_call } => {
                if let Some(sc) = single_call
                    && sc.args_match_params
                {
                    // Inline `writeCycle(...)` directly at the single call site and replace/remove helper.
                    edits.push(TextReplacement { file, start: sc.call_start, end: sc.call_end, text: call_text });
                    if file == host_file && !host_decl_replaced {
                        edits.push(TextReplacement { file, start: *fn_decl_start, end: *fn_decl_end, text: kernel_code.clone() });
                        host_decl_replaced = true;
                    } else {
                        let (ds, de) = statement_deletion_bounds(text, *fn_decl_start as usize, *fn_decl_end as usize);
                        edits.push(TextReplacement { file, start: ds as u32, end: de as u32, text: String::new() });
                    }
                } else {
                    // Keep function signature, drop `async`, and return `writeCycle(...)` directly (0 extra microtasks).
                    if let Some((as_s, as_e)) = async_kw_span {
                        edits.push(TextReplacement { file, start: *as_s, end: *as_e, text: String::new() });
                    }
                    edits.push(TextReplacement {
                        file,
                        start: *body_start,
                        end: *body_end,
                        text: format!("{{{nl}  return {call_text};{nl}}}"),
                    });
                }
            }
            RetryEnclosingKind::InlineCallback { arrow_start, arrow_end, params_text } => {
                // Non-async arrow returning `writeCycle(...)` directly (0 extra microtasks).
                edits.push(TextReplacement { file, start: *arrow_start, end: *arrow_end, text: format!("{params_text} => {call_text}") });
            }
            RetryEnclosingKind::DirectFn { async_kw_span, body_start, body_end, has_prelude } => {
                if !has_prelude {
                    if let Some((as_s, as_e)) = async_kw_span {
                        edits.push(TextReplacement { file, start: *as_s, end: *as_e, text: String::new() });
                    }
                    edits.push(TextReplacement {
                        file,
                        start: *body_start,
                        end: *body_end,
                        text: format!("{{{nl}  return {call_text};{nl}}}"),
                    });
                } else {
                    // Replace only the trailing `try { ... } catch { ... }` inside the function body.
                    let try_span = find_trailing_try_span(&program.files[file].path, text, *body_start, *body_end)?;
                    edits.push(TextReplacement { file, start: try_span.0, end: try_span.1, text: format!("return {call_text};") });
                }
            }
        }
    }

    // If `host_file` did not have a replaced standalone helper declaration, append `writeCycle` cleanly.
    if !host_decl_replaced {
        let insert_at = host_text.len() as u32;
        let lead = if host_text.ends_with('\n') { nl.to_string() } else { format!("{nl}{nl}") };
        edits.push(TextReplacement { file: host_file, start: insert_at, end: insert_at, text: format!("{lead}{kernel_code}{nl}") });
    }

    // Add `writeCycle` import in every non-host participating file (and drop unused `commitChange` if factored).
    let caller_files: BTreeSet<FileId> = variants.iter().map(|v| v.file).filter(|&f| f != host_file).collect();
    let mut dropped_helper_files: BTreeSet<FileId> = BTreeSet::new();
    for &caller_file in &caller_files {
        let caller_path = &program.files[caller_file].path;
        let caller_text = program.snapshot.text(caller_path)?;
        let drop_helper_name = shared_sig.as_ref().and_then(|sig| {
            let all_unused = variants
                .iter()
                .filter(|v| v.file == caller_file)
                .all(|v| v.lp.commit.helper.as_ref().is_some_and(|h| !h.used_elsewhere_in_file));
            all_unused.then_some(sig.name.as_str())
        });
        if drop_helper_name.is_some() {
            dropped_helper_files.insert(caller_file);
        }
        let imp_edit = synthesize_import_edit(program, caller_file, caller_text, host_file, &kernel_name, drop_helper_name)?;
        edits.push(imp_edit);
    }

    // If factoring the shared commit helper removed every external importer of it, drop its `export ` keyword
    // so the helper becomes module-private and does not trigger `unused-export`.
    if let Some(sig) = &shared_sig
        && !dropped_helper_files.is_empty()
        && let Some((exp_start, exp_end)) =
            unused_shared_helper_export_span(program, host_file, host_text, &sig.name, &dropped_helper_files)
    {
        edits.push(TextReplacement { file: host_file, start: exp_start, end: exp_end, text: String::new() });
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

    let step = format!(
        "consolidate {} duplicated {}-attempt write-retry loops into private `{kernel_name}` in `{}`",
        variants.len(),
        group.max_attempts,
        host_path.as_str()
    );
    Some(RewriteCandidate { strategy: "consolidate-retry-protocol", step, edits, text: Some(kernel_code), cascading: false })
}

#[allow(clippy::too_many_arguments)]
fn render_kernel(
    variants: &[VariantSpec<'_>],
    group: &RetryProtocolGroup,
    shared_sig: Option<&SharedHelperSig>,
    kernel_name: &str,
    site_type_name: &str,
    failure_helper_name: &str,
    inner_ret_type: &str,
    promise_ret_type: &str,
    is_ts: bool,
    nl: &str,
) -> Option<String> {
    let first = variants[0].lp;
    let has_ensure = !first.ensure_exprs.is_empty();
    let multi_ensure = variants.iter().any(|v| v.lp.ensure_exprs.len() > 1);
    let has_remote = first.remote.is_some();
    let has_sync = first.sync.is_some();
    let has_before = first.before.is_some();
    let before_trim = first.before.as_ref().is_some_and(|b| b.trim);
    let has_ahead = first.ahead.is_some();
    let multi_push = variants.iter().any(|v| v.lp.push.push_exprs.len() > 1);
    let has_rollback = !first.push.rollback_exprs.is_empty();
    let rollback_guarded = first.push.rollback_guarded_by_changed;
    let rollback_uses_before = first.push.rollback_uses_before;
    let multi_rollback = variants.iter().any(|v| v.lp.push.rollback_exprs.len() > 1);
    let has_cleanup = variants.iter().any(|v| !v.lp.outer_catch.cleanup_exprs.is_empty());
    let multi_cleanup = variants.iter().any(|v| v.lp.outer_catch.cleanup_exprs.len() != 1);
    let has_pre_commit = shared_sig.is_none() && variants.iter().any(|v| !v.lp.commit.pre_commit_await_exprs.is_empty());

    let all_remote_direct =
        has_remote && variants.iter().all(|v| matches!(v.lp.remote.as_ref().map(|r| &r.kind), Some(RemoteInitKind::DirectAwait { .. })));
    let all_remote_sync =
        has_remote && variants.iter().all(|v| matches!(v.lp.remote.as_ref().map(|r| &r.kind), Some(RemoteInitKind::SyncExpr { .. })));
    let any_remote_sync =
        has_remote && variants.iter().any(|v| matches!(v.lp.remote.as_ref().map(|r| &r.kind), Some(RemoteInitKind::SyncExpr { .. })));
    let needs_is_remote = has_remote && !all_remote_direct && !all_remote_sync;

    let any_sync_unconditional = has_sync && variants.iter().any(|v| v.lp.sync.as_ref().is_some_and(|s| !s.conditional_on_remote));
    let all_sync_unconditional = has_sync && variants.iter().all(|v| v.lp.sync.as_ref().is_some_and(|s| !s.conditional_on_remote));

    let any_terminal = variants.iter().any(|v| v.has_denied || v.has_terminal_err);
    let last_attempt = group.max_attempts.checked_sub(1)?;

    let mut out = String::new();
    let exp_kw = if group.needs_export { "export " } else { "" };

    // 1. Discriminated site union type (TypeScript only).
    if is_ts {
        out.push_str(&format!("{exp_kw}type {site_type_name} ="));
        for v in variants {
            out.push_str(nl);
            out.push_str("  | {");
            out.push_str(nl);
            out.push_str(&format!("      kind: '{}';{nl}", v.tag));
            if let Some(sig) = shared_sig {
                out.push_str(&format!("      dir: {};{nl}", sig.dir_type));
                out.push_str(&format!("      runner: {};{nl}", sig.runner_type));
            } else {
                if has_pre_commit {
                    out.push_str(&format!("      preCommit: {};{nl}", render_thunk_tuple_type(v.lp.commit.pre_commit_await_exprs.len())));
                }
                out.push_str(&format!("      commit: () => Promise<boolean>;{nl}"));
            }
            if has_ensure {
                if multi_ensure {
                    out.push_str(&format!("      ensure: {};{nl}", render_thunk_tuple_type(v.lp.ensure_exprs.len())));
                } else {
                    out.push_str(&format!("      ensure: () => Promise<unknown>;{nl}"));
                }
            }
            if let Some(rem) = &v.lp.remote {
                match &rem.kind {
                    RemoteInitKind::DirectAwait { .. } => {
                        out.push_str(&format!("      remote: () => Promise<boolean>;{nl}"));
                    }
                    RemoteInitKind::SyncExpr { .. } => {
                        out.push_str(&format!("      remote: () => boolean;{nl}"));
                    }
                    RemoteInitKind::AwaitNotUndefined { .. } | RemoteInitKind::AwaitNotNull { .. } | RemoteInitKind::AwaitTruthy { .. } => {
                        out.push_str(&format!("      remote: () => Promise<unknown>;{nl}"));
                    }
                }
                if needs_is_remote {
                    out.push_str(&format!("      isRemote: (value: unknown) => boolean;{nl}"));
                }
            }
            if has_sync {
                out.push_str(&format!("      sync: () => Promise<unknown>;{nl}"));
            }
            if has_before {
                out.push_str(&format!("      before: () => Promise<string>;{nl}"));
            }
            if let Some(ah) = &v.lp.ahead {
                match &ah.kind {
                    AheadInitKind::GuardedRefAndCount { .. } => {
                        out.push_str(&format!("      refExists: () => Promise<boolean>;{nl}"));
                        out.push_str(&format!("      countAhead: () => Promise<string>;{nl}"));
                        out.push_str(&format!("      parseAhead: (out: string) => boolean;{nl}"));
                    }
                    AheadInitKind::DirectAwait { .. } => {
                        out.push_str(&format!("      checkAhead: () => Promise<boolean>;{nl}"));
                    }
                    AheadInitKind::AwaitParsed { .. } => {
                        out.push_str(&format!("      countAhead: () => Promise<string>;{nl}"));
                        out.push_str(&format!("      parseAhead: (out: string) => boolean;{nl}"));
                    }
                    AheadInitKind::SyncExpr { .. } => {
                        out.push_str(&format!("      checkAhead: () => boolean;{nl}"));
                    }
                }
            }
            if multi_push {
                out.push_str(&format!("      push: {};{nl}", render_thunk_tuple_type(v.lp.push.push_exprs.len())));
            } else {
                out.push_str(&format!("      push: () => Promise<unknown>;{nl}"));
            }
            if v.has_denied {
                out.push_str(&format!("      denied: (err: unknown) => boolean;{nl}"));
            }
            if v.has_terminal_err {
                out.push_str(&format!("      terminalError: (err: unknown) => string | undefined;{nl}"));
            }
            out.push_str(&format!("      pushError: (err: unknown) => string;{nl}"));
            if has_rollback {
                match (rollback_uses_before, multi_rollback) {
                    (true, false) => out.push_str(&format!("      rollback: (before: string) => Promise<unknown>;{nl}")),
                    (false, false) => out.push_str(&format!("      rollback: () => Promise<unknown>;{nl}")),
                    (true, true) => {
                        out.push_str(&format!(
                            "      rollback: (before: string) => {};{nl}",
                            render_thunk_tuple_type(v.lp.push.rollback_exprs.len())
                        ));
                    }
                    (false, true) => {
                        out.push_str(&format!("      rollback: {};{nl}", render_thunk_tuple_type(v.lp.push.rollback_exprs.len())));
                    }
                }
            }
            if has_cleanup {
                if multi_cleanup {
                    out.push_str(&format!("      cleanup: {};{nl}", render_thunk_tuple_type(v.lp.outer_catch.cleanup_exprs.len())));
                } else {
                    out.push_str(&format!("      cleanup: () => Promise<unknown>;{nl}"));
                }
            }
            out.push_str(&format!("      failError: (err: unknown) => string;{nl}"));
            out.push_str("    }");
        }
        out.push(';');
        out.push_str(nl);
        out.push_str(nl);
    }

    // 2. Synchronous `resolvePushFailure` helper (keeps `writeCycle` cognitive complexity low with 0 extra microtasks).
    let final_refusal_obj = render_return_obj(&first.push.final_refusal_return, "changed", "site.pushError(err)");
    let saved_not_pushed_obj = variants
        .iter()
        .find_map(|v| {
            v.lp.push.terminal_guards.iter().find(|g| matches!(g.outcome, TerminalOutcomeKind::SavedNotPushed)).map(|g| &g.return_shape)
        })
        .map(|s| render_return_obj(s, "changed", "''"));
    let term_failed_shape = variants.iter().find_map(|v| {
        v.lp.push.terminal_guards.iter().find(|g| matches!(g.outcome, TerminalOutcomeKind::FailedCommitted { .. })).map(|g| &g.return_shape)
    });

    if is_ts {
        out.push_str(&format!(
            "function {failure_helper_name}(site: {site_type_name}, err: unknown, changed: boolean, attempt: number): {inner_ret_type} | undefined {{{nl}"
        ));
    } else {
        out.push_str(&format!("function {failure_helper_name}(site, err, changed, attempt) {{{nl}"));
    }
    if any_terminal {
        for v in variants {
            if v.has_denied
                && let Some(ref saved_obj) = saved_not_pushed_obj
            {
                out.push_str(&format!("  if (site.kind === '{}' && site.denied(err)) return {saved_obj};{nl}", v.tag));
            }
            if v.has_terminal_err
                && let Some(shape) = term_failed_shape
            {
                let term_obj = render_return_obj(shape, "changed", "termErr");
                out.push_str(&format!("  if (site.kind === '{}') {{{nl}", v.tag));
                out.push_str(&format!("    const termErr = site.terminalError(err);{nl}"));
                out.push_str(&format!("    if (termErr !== undefined) return {term_obj};{nl}"));
                out.push_str(&format!("  }}{nl}"));
            }
        }
    }
    out.push_str(&format!("  if (attempt >= {last_attempt}) return {final_refusal_obj};{nl}"));
    out.push_str(&format!("  return undefined;{nl}}}{nl}{nl}"));

    // 3. `writeCycle` kernel function.
    if let Some(sig) = shared_sig {
        if is_ts {
            out.push_str(&format!(
                "{exp_kw}async function {kernel_name}(site: {site_type_name}, {}: {}, {}: {}): {promise_ret_type} {{{nl}",
                sig.msg_param, sig.msg_type, sig.op_param, sig.op_type
            ));
        } else {
            out.push_str(&format!("{exp_kw}async function {kernel_name}(site, {}, {}) {{{nl}", sig.msg_param, sig.op_param));
        }
    } else if is_ts {
        out.push_str(&format!("{exp_kw}async function {kernel_name}(site: {site_type_name}): {promise_ret_type} {{{nl}"));
    } else {
        out.push_str(&format!("{exp_kw}async function {kernel_name}(site) {{{nl}"));
    }

    out.push_str(&format!("  try {{{nl}"));

    // Ensure step
    if has_ensure {
        if multi_ensure {
            render_tuple_awaits(&mut out, "    ", "site.ensure", variants, |v| v.lp.ensure_exprs.len(), nl);
        } else {
            out.push_str(&format!("    await site.ensure();{nl}"));
        }
    }

    // Remote check + hoisted `!remote` fast path (exact microtasks + keeps loop cognitive complexity <= 20!).
    let commit_rhs = match shared_sig {
        Some(sig) => format!("await {}(site.dir, {}, {}, site.runner)", sig.name, sig.msg_param, sig.op_param),
        None => "await site.commit()".to_string(),
    };
    if has_remote {
        if all_remote_direct {
            out.push_str(&format!("    const remote = await site.remote();{nl}"));
        } else if all_remote_sync {
            out.push_str(&format!("    const remote = site.remote();{nl}"));
        } else if any_remote_sync {
            // Mix of sync and async remote checks: branch by `kind` so sync remote adds 0 awaits.
            let sync_cond = variants
                .iter()
                .filter(|v| matches!(v.lp.remote.as_ref().map(|r| &r.kind), Some(RemoteInitKind::SyncExpr { .. })))
                .map(|v| format!("site.kind === '{}'", v.tag))
                .collect::<Vec<_>>()
                .join(" || ");
            out.push_str(&format!("    const remote = ({sync_cond}) ? site.remote() : site.isRemote(await site.remote());{nl}"));
        } else {
            out.push_str(&format!("    const remote = site.isRemote(await site.remote());{nl}"));
        }

        let no_remote_obj = render_return_obj(&first.remote.as_ref()?.no_remote_return, "changed", "''");
        out.push_str(&format!("    if (!remote) {{{nl}"));
        if has_sync {
            if all_sync_unconditional {
                out.push_str(&format!("      await site.sync();{nl}"));
            } else if any_sync_unconditional {
                let cond = variants
                    .iter()
                    .filter(|v| v.lp.sync.as_ref().is_some_and(|s| !s.conditional_on_remote))
                    .map(|v| format!("site.kind === '{}'", v.tag))
                    .collect::<Vec<_>>()
                    .join(" || ");
                out.push_str(&format!("      if ({cond}) await site.sync();{nl}"));
            }
        }
        if has_before {
            out.push_str(&format!("      await site.before();{nl}"));
        }
        if has_pre_commit {
            render_tuple_awaits(&mut out, "      ", "site.preCommit", variants, |v| v.lp.commit.pre_commit_await_exprs.len(), nl);
        }
        out.push_str(&format!("      const changed = {commit_rhs};{nl}"));
        out.push_str(&format!("      return {no_remote_obj};{nl}"));
        out.push_str(&format!("    }}{nl}"));
    }

    // Retry loop (inside loop, `remote` is guaranteed true if `has_remote`!).
    out.push_str(&format!("    for (let attempt = 0; ; attempt++) {{{nl}"));
    if has_sync {
        out.push_str(&format!("      await site.sync();{nl}"));
    }
    if has_before {
        if before_trim {
            out.push_str(&format!("      const before = (await site.before()).trim();{nl}"));
        } else {
            out.push_str(&format!("      const before = await site.before();{nl}"));
        }
    }
    if has_pre_commit {
        render_tuple_awaits(&mut out, "      ", "site.preCommit", variants, |v| v.lp.commit.pre_commit_await_exprs.len(), nl);
    }
    out.push_str(&format!("      const changed = {commit_rhs};{nl}"));

    // Owed-push (`ahead`) check, preserving exact await count per variant without nested ternary.
    if has_ahead {
        render_ahead_check(&mut out, variants, nl)?;
        let not_ahead_obj = render_return_obj(&first.ahead.as_ref()?.not_ahead_return, "changed", "''");
        out.push_str(&format!("      if (!ahead) return {not_ahead_obj};{nl}"));
    }

    // Push try / catch
    let success_obj = render_return_obj(&first.push.success_return, "changed", "''");
    out.push_str(&format!("      try {{{nl}"));
    if multi_push {
        render_tuple_awaits(&mut out, "        ", "site.push", variants, |v| v.lp.push.push_exprs.len(), nl);
    } else {
        out.push_str(&format!("        await site.push();{nl}"));
    }
    out.push_str(&format!("        return {success_obj};{nl}"));
    out.push_str(&format!("      }} catch (err) {{{nl}"));
    out.push_str(&format!("        const failed = {failure_helper_name}(site, err, changed, attempt);{nl}"));
    out.push_str(&format!("        if (failed) return failed;{nl}"));
    if has_rollback {
        if !multi_rollback {
            let rb_stmt = if rollback_uses_before { "await site.rollback(before);" } else { "await site.rollback();" };
            if rollback_guarded {
                out.push_str(&format!("        if (changed) {rb_stmt}{nl}"));
            } else {
                out.push_str(&format!("        {rb_stmt}{nl}"));
            }
        } else {
            let inner_indent = if rollback_guarded { "          " } else { "        " };
            if rollback_guarded {
                out.push_str(&format!("        if (changed) {{{nl}"));
            }
            if rollback_uses_before {
                render_fn_tuple_awaits(&mut out, inner_indent, "site.rollback(before)", variants, |v| v.lp.push.rollback_exprs.len(), nl);
            } else {
                render_tuple_awaits(&mut out, inner_indent, "site.rollback", variants, |v| v.lp.push.rollback_exprs.len(), nl);
            }
            if rollback_guarded {
                out.push_str(&format!("        }}{nl}"));
            }
        }
    }
    out.push_str(&format!("      }}{nl}"));
    out.push_str(&format!("    }}{nl}"));

    // Outer catch (non-push cleanup + committed: false return).
    let outer_fail_obj = render_return_obj(&first.outer_catch.failure_return, "changed", "site.failError(err)");
    out.push_str(&format!("  }} catch (err) {{{nl}"));
    if has_cleanup {
        if multi_cleanup {
            render_tuple_awaits(&mut out, "    ", "site.cleanup", variants, |v| v.lp.outer_catch.cleanup_exprs.len(), nl);
        } else {
            out.push_str(&format!("    await site.cleanup();{nl}"));
        }
    }
    out.push_str(&format!("    return {outer_fail_obj};{nl}"));
    out.push_str(&format!("  }}{nl}}}"));

    Some(out)
}

fn render_thunk_tuple_type(len: usize) -> String {
    let elems = vec!["() => Promise<unknown>"; len].join(", ");
    format!("readonly [{elems}]")
}

fn render_tuple_awaits(
    out: &mut String,
    indent: &str,
    field: &str,
    variants: &[VariantSpec<'_>],
    len_of: impl Fn(&VariantSpec<'_>) -> usize,
    nl: &str,
) {
    let min_len = variants.iter().map(&len_of).min().unwrap_or(0);
    for j in 0..min_len {
        out.push_str(&format!("{indent}await {field}[{j}]();{nl}"));
    }
    let mut first = true;
    for v in variants {
        let n = len_of(v);
        if n <= min_len {
            continue;
        }
        let kw = if first { "if" } else { "else if" };
        first = false;
        if n == min_len + 1 {
            out.push_str(&format!("{indent}{kw} (site.kind === '{}') await {field}[{min_len}]();{nl}", v.tag));
        } else {
            out.push_str(&format!("{indent}{kw} (site.kind === '{}') {{{nl}", v.tag));
            for j in min_len..n {
                out.push_str(&format!("{indent}  await {field}[{j}]();{nl}"));
            }
            out.push_str(&format!("{indent}}}{nl}"));
        }
    }
}

fn render_fn_tuple_awaits(
    out: &mut String,
    indent: &str,
    call_expr: &str,
    variants: &[VariantSpec<'_>],
    len_of: impl Fn(&VariantSpec<'_>) -> usize,
    nl: &str,
) {
    let mut first = true;
    for v in variants {
        let n = len_of(v);
        if n == 0 {
            continue;
        }
        let kw = if first { "if" } else { "else if" };
        first = false;
        out.push_str(&format!("{indent}{kw} (site.kind === '{}') {{{nl}", v.tag));
        out.push_str(&format!("{indent}  const steps = {call_expr};{nl}"));
        for j in 0..n {
            out.push_str(&format!("{indent}  await steps[{j}]();{nl}"));
        }
        out.push_str(&format!("{indent}}}{nl}"));
    }
}

fn render_ahead_check(out: &mut String, variants: &[VariantSpec<'_>], nl: &str) -> Option<()> {
    let all_direct = variants.iter().all(|v| matches!(v.lp.ahead.as_ref().map(|a| &a.kind), Some(AheadInitKind::DirectAwait { .. })));
    if all_direct {
        out.push_str(&format!("      const ahead = await site.checkAhead();{nl}"));
        return Some(());
    }
    let all_parsed = variants.iter().all(|v| matches!(v.lp.ahead.as_ref().map(|a| &a.kind), Some(AheadInitKind::AwaitParsed { .. })));
    if all_parsed {
        out.push_str(&format!("      const ahead = site.parseAhead(await site.countAhead());{nl}"));
        return Some(());
    }
    let all_sync = variants.iter().all(|v| matches!(v.lp.ahead.as_ref().map(|a| &a.kind), Some(AheadInitKind::SyncExpr { .. })));
    if all_sync {
        out.push_str(&format!("      const ahead = site.checkAhead();{nl}"));
        return Some(());
    }

    // Mixed modes across discriminated variants: emit clean `if / else if` with ZERO nested ternary and exact await count!
    // Check whether all `GuardedRefAndCount` variants have `fallback_value == true` (the canonical owed-push default).
    let guarded_fallback = variants.iter().find_map(|v| match v.lp.ahead.as_ref().map(|a| &a.kind) {
        Some(AheadInitKind::GuardedRefAndCount { fallback_value, .. }) => Some(*fallback_value),
        _ => None,
    });
    let default_init = guarded_fallback.unwrap_or(true);
    out.push_str(&format!("      let ahead = {default_init};{nl}"));

    // Group non-guarded variants first so a single trailing guarded variant can use `else if (await site.refExists())`
    // without an extra `&&` (TypeScript narrows `site` automatically to that guarded variant).
    let mut non_guarded: Vec<&VariantSpec<'_>> = Vec::new();
    let mut guarded: Vec<&VariantSpec<'_>> = Vec::new();
    for v in variants {
        if matches!(v.lp.ahead.as_ref().map(|a| &a.kind), Some(AheadInitKind::GuardedRefAndCount { .. })) {
            guarded.push(v);
        } else {
            non_guarded.push(v);
        }
    }

    let mut first_branch = true;
    for v in &non_guarded {
        let Some(ah) = &v.lp.ahead else { return None };
        let kw = if first_branch { "if" } else { "else if" };
        first_branch = false;
        match &ah.kind {
            AheadInitKind::DirectAwait { .. } => {
                out.push_str(&format!("      {kw} (site.kind === '{}') ahead = await site.checkAhead();{nl}", v.tag));
            }
            AheadInitKind::AwaitParsed { .. } => {
                out.push_str(&format!("      {kw} (site.kind === '{}') ahead = site.parseAhead(await site.countAhead());{nl}", v.tag));
            }
            AheadInitKind::SyncExpr { .. } => {
                out.push_str(&format!("      {kw} (site.kind === '{}') ahead = site.checkAhead();{nl}", v.tag));
            }
            AheadInitKind::GuardedRefAndCount { .. } => unreachable!(),
        }
    }

    let single_trailing_guarded = guarded.len() == 1 && !non_guarded.is_empty();
    for v in &guarded {
        let Some(AheadInitKind::GuardedRefAndCount { fallback_value, .. }) = v.lp.ahead.as_ref().map(|a| &a.kind) else {
            return None;
        };
        let kw = if first_branch { "if" } else { "else if" };
        first_branch = false;
        if single_trailing_guarded && *fallback_value == default_init {
            out.push_str(&format!("      {kw} (await site.refExists()) ahead = site.parseAhead(await site.countAhead());{nl}"));
        } else if *fallback_value == default_init {
            out.push_str(&format!(
                "      {kw} (site.kind === '{}' && (await site.refExists())) ahead = site.parseAhead(await site.countAhead());{nl}",
                v.tag
            ));
        } else {
            out.push_str(&format!(
                "      {kw} (site.kind === '{}') ahead = (await site.refExists()) ? site.parseAhead(await site.countAhead()) : {fallback_value};{nl}",
                v.tag
            ));
        }
    }
    Some(())
}

fn render_call_site(
    v: &VariantSpec<'_>,
    all_variants: &[VariantSpec<'_>],
    kernel_name: &str,
    shared_sig: Option<&SharedHelperSig>,
    nl: &str,
) -> Option<String> {
    let lp = v.lp;
    let first = all_variants[0].lp;
    let has_ensure = !first.ensure_exprs.is_empty();
    let multi_ensure = all_variants.iter().any(|x| x.lp.ensure_exprs.len() > 1);
    let has_remote = first.remote.is_some();
    let all_remote_direct = has_remote
        && all_variants.iter().all(|x| matches!(x.lp.remote.as_ref().map(|r| &r.kind), Some(RemoteInitKind::DirectAwait { .. })));
    let all_remote_sync =
        has_remote && all_variants.iter().all(|x| matches!(x.lp.remote.as_ref().map(|r| &r.kind), Some(RemoteInitKind::SyncExpr { .. })));
    let needs_is_remote = has_remote && !all_remote_direct && !all_remote_sync;

    let multi_push = all_variants.iter().any(|x| x.lp.push.push_exprs.len() > 1);
    let has_rollback = !first.push.rollback_exprs.is_empty();
    let rollback_uses_before = first.push.rollback_uses_before;
    let multi_rollback = all_variants.iter().any(|x| x.lp.push.rollback_exprs.len() > 1);
    let has_cleanup = all_variants.iter().any(|x| !x.lp.outer_catch.cleanup_exprs.is_empty());
    let multi_cleanup = all_variants.iter().any(|x| x.lp.outer_catch.cleanup_exprs.len() != 1);
    let has_pre_commit = shared_sig.is_none() && all_variants.iter().any(|x| !x.lp.commit.pre_commit_await_exprs.is_empty());

    let mut fields: Vec<String> = Vec::new();
    fields.push(format!("kind: '{}'", v.tag));

    let extra_args: Option<(String, String)> = if shared_sig.is_some() {
        let helper = lp.commit.helper.as_ref()?;
        if helper.args.len() != 4 {
            return None;
        }
        fields.push(format!("dir: {}", helper.args[0]));
        fields.push(format!("runner: {}", helper.args[3]));
        Some((helper.args[1].clone(), helper.args[2].clone()))
    } else {
        if has_pre_commit {
            let items = lp.commit.pre_commit_await_exprs.iter().map(|e| format!("() => {e}")).collect::<Vec<_>>().join(", ");
            fields.push(format!("preCommit: [{items}]"));
        }
        fields.push(format!("commit: () => {}", lp.commit.call_expr));
        None
    };

    if has_ensure {
        if multi_ensure {
            let items = lp.ensure_exprs.iter().map(|e| format!("() => {e}")).collect::<Vec<_>>().join(", ");
            fields.push(format!("ensure: [{items}]"));
        } else {
            fields.push(format!("ensure: () => {}", lp.ensure_exprs[0]));
        }
    }

    if let Some(rem) = &lp.remote {
        match &rem.kind {
            RemoteInitKind::DirectAwait { awaited_expr } => {
                fields.push(format!("remote: () => {awaited_expr}"));
                if needs_is_remote {
                    fields.push("isRemote: Boolean".to_string());
                }
            }
            RemoteInitKind::AwaitNotUndefined { awaited_expr } => {
                fields.push(format!("remote: () => {awaited_expr}"));
                if needs_is_remote {
                    fields.push("isRemote: value => value !== undefined".to_string());
                }
            }
            RemoteInitKind::AwaitNotNull { awaited_expr } => {
                fields.push(format!("remote: () => {awaited_expr}"));
                if needs_is_remote {
                    fields.push("isRemote: value => value !== null".to_string());
                }
            }
            RemoteInitKind::AwaitTruthy { awaited_expr } => {
                fields.push(format!("remote: () => {awaited_expr}"));
                if needs_is_remote {
                    fields.push("isRemote: Boolean".to_string());
                }
            }
            RemoteInitKind::SyncExpr { expr } => {
                fields.push(format!("remote: () => {expr}"));
                if needs_is_remote {
                    fields.push("isRemote: Boolean".to_string());
                }
            }
        }
    }

    if let Some(sync) = &lp.sync {
        fields.push(format!("sync: () => {}", sync.awaited_expr));
    }
    if let Some(bef) = &lp.before {
        fields.push(format!("before: () => {}", bef.awaited_expr));
    }
    if let Some(ah) = &lp.ahead {
        match &ah.kind {
            AheadInitKind::GuardedRefAndCount { guard_await_expr, count_await_expr, parse_mode, .. } => {
                fields.push(format!("refExists: () => {guard_await_expr}"));
                fields.push(format!("countAhead: () => {count_await_expr}"));
                fields.push(format!("parseAhead: {}", render_parse_ahead(*parse_mode)));
            }
            AheadInitKind::DirectAwait { awaited_expr } => {
                fields.push(format!("checkAhead: () => {awaited_expr}"));
            }
            AheadInitKind::AwaitParsed { awaited_expr, parse_mode } => {
                fields.push(format!("countAhead: () => {awaited_expr}"));
                fields.push(format!("parseAhead: {}", render_parse_ahead(*parse_mode)));
            }
            AheadInitKind::SyncExpr { expr } => {
                fields.push(format!("checkAhead: () => {expr}"));
            }
        }
    }

    if multi_push {
        let items = lp.push.push_exprs.iter().map(|e| format!("() => {e}")).collect::<Vec<_>>().join(", ");
        fields.push(format!("push: [{items}]"));
    } else {
        fields.push(format!("push: () => {}", lp.push.push_exprs[0]));
    }

    let push_err_param = &lp.push.catch_param;
    if v.has_denied {
        let conds = lp
            .push
            .terminal_guards
            .iter()
            .filter(|g| matches!(g.outcome, TerminalOutcomeKind::SavedNotPushed))
            .map(|g| format!("({})", g.cond_expr))
            .collect::<Vec<_>>()
            .join(" || ");
        fields.push(format!("denied: {push_err_param} => {conds}"));
    }
    if v.has_terminal_err {
        let mut body = String::new();
        for g in &lp.push.terminal_guards {
            if let TerminalOutcomeKind::FailedCommitted { error_expr } = &g.outcome {
                body.push_str(&format!("if ({}) return {error_expr}; ", g.cond_expr));
            }
        }
        body.push_str("return undefined;");
        fields.push(format!("terminalError: {push_err_param} => {{ {body} }}"));
    }

    fields.push(format!("pushError: {push_err_param} => {}", lp.push.final_refusal_error_expr));

    if has_rollback {
        let bvar = lp.before.as_ref().map_or("before", |b| b.var_name.as_str());
        match (rollback_uses_before, multi_rollback) {
            (true, false) => fields.push(format!("rollback: {bvar} => {}", lp.push.rollback_exprs[0])),
            (false, false) => fields.push(format!("rollback: () => {}", lp.push.rollback_exprs[0])),
            (true, true) => {
                let items = lp.push.rollback_exprs.iter().map(|e| format!("() => {e}")).collect::<Vec<_>>().join(", ");
                fields.push(format!("rollback: {bvar} => [{items}]"));
            }
            (false, true) => {
                let items = lp.push.rollback_exprs.iter().map(|e| format!("() => {e}")).collect::<Vec<_>>().join(", ");
                fields.push(format!("rollback: [{items}]"));
            }
        }
    }

    if has_cleanup {
        if multi_cleanup {
            let items = lp.outer_catch.cleanup_exprs.iter().map(|e| format!("() => {e}")).collect::<Vec<_>>().join(", ");
            fields.push(format!("cleanup: [{items}]"));
        } else {
            fields.push(format!("cleanup: () => {}", lp.outer_catch.cleanup_exprs[0]));
        }
    }

    let outer_err_param = &lp.outer_catch.catch_param;
    fields.push(format!("failError: {outer_err_param} => {}", lp.outer_catch.error_expr));

    let joined = fields.join(&format!(",{nl}    "));
    let obj = format!("{{{nl}    {joined},{nl}  }}");
    Some(match extra_args {
        Some((msg, op)) => format!("{kernel_name}({obj}, {msg}, {op})"),
        None => format!("{kernel_name}({obj})"),
    })
}

fn render_parse_ahead(mode: AheadCountParse) -> &'static str {
    match mode {
        AheadCountParse::TrimNotZero => "out => out.trim() !== '0'",
        AheadCountParse::NumberGreaterThanZero => "out => Number(out.trim()) > 0",
        AheadCountParse::Truthy => "Boolean",
    }
}

fn render_return_obj(shape: &ReturnObjShape, changed_expr: &str, err_expr: &str) -> String {
    let parts: Vec<String> = shape
        .fields
        .iter()
        .map(|(k, v)| match v {
            ReturnFieldVal::Bool(b) => format!("{k}: {b}"),
            ReturnFieldVal::ChangedVar => {
                if k == changed_expr {
                    k.clone()
                } else {
                    format!("{k}: {changed_expr}")
                }
            }
            ReturnFieldVal::ErrorExpr => format!("{k}: {err_expr}"),
            ReturnFieldVal::Other(raw) => format!("{k}: {raw}"),
        })
        .collect();
    format!("{{ {} }}", parts.join(", "))
}

fn resolve_return_types(host_path: &RepoPath, host_text: &str, variants: &[VariantSpec<'_>], is_ts: bool) -> (String, String) {
    if !is_ts {
        return (String::new(), String::new());
    }
    let first_ret = variants[0].lp.return_type_text.as_deref();
    if let Some(rt) = first_ret
        && variants.iter().all(|v| v.lp.return_type_text.as_deref() == Some(rt))
        && let Some(inner) = strip_promise_wrapper(rt)
        && type_is_in_scope(host_path, host_text, inner)
    {
        return (inner.to_string(), rt.to_string());
    }
    let succ = render_return_obj_type(&variants[0].lp.push.success_return);
    let fail = render_return_obj_type(&variants[0].lp.push.final_refusal_return);
    let inner = format!("{succ} | {fail}");
    let prom = format!("Promise<{inner}>");
    (inner, prom)
}

fn strip_promise_wrapper(ty: &str) -> Option<&str> {
    let inner = ty.trim().strip_prefix("Promise<")?.strip_suffix('>')?.trim();
    (!inner.is_empty()).then_some(inner)
}

fn type_is_in_scope(path: &RepoPath, text: &str, type_name: &str) -> bool {
    if !type_name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'$') {
        return false;
    }
    with_semantic(path, text, |ast, _| {
        ast.body.iter().any(|stmt| match stmt {
            Statement::TSTypeAliasDeclaration(t) => t.id.name.as_str() == type_name,
            Statement::TSInterfaceDeclaration(i) => i.id.name.as_str() == type_name,
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::TSTypeAliasDeclaration(t) => t.id.name.as_str() == type_name,
                Declaration::TSInterfaceDeclaration(i) => i.id.name.as_str() == type_name,
                _ => false,
            },
            Statement::ImportDeclaration(imp) => imp.specifiers.as_ref().is_some_and(|specs| {
                specs.iter().any(|s| match s {
                    ImportDeclarationSpecifier::ImportSpecifier(sp) => sp.local.name.as_str() == type_name,
                    ImportDeclarationSpecifier::ImportDefaultSpecifier(sp) => sp.local.name.as_str() == type_name,
                    _ => false,
                })
            }),
            _ => false,
        })
    })
    .unwrap_or(false)
}

fn render_return_obj_type(shape: &ReturnObjShape) -> String {
    let parts: Vec<String> = shape
        .fields
        .iter()
        .map(|(k, v)| match v {
            ReturnFieldVal::Bool(b) if k == "ok" => format!("{k}: {b}"),
            ReturnFieldVal::Bool(_) | ReturnFieldVal::ChangedVar => format!("{k}: boolean"),
            ReturnFieldVal::ErrorExpr => format!("{k}: string"),
            ReturnFieldVal::Other(_) => format!("{k}: unknown"),
        })
        .collect();
    format!("{{ {} }}", parts.join("; "))
}

/// If `helper_name` is exported from `host_file` and every external referrer is in `dropped_files`
/// (with `host_file` not an entry root), return the byte span of `export ` to make it private.
fn unused_shared_helper_export_span(
    program: &Program,
    host_file: FileId,
    host_text: &str,
    helper_name: &str,
    dropped_files: &BTreeSet<FileId>,
) -> Option<(u32, u32)> {
    if program.roots.contains(&host_file) {
        return None;
    }
    let facts = &program.files[host_file];
    let exp_idx = facts.exports.iter().position(|e| !e.type_only && e.name == helper_name)?;
    let refs = program.referrers.get(&(host_file, exp_idx))?;
    if refs.is_empty() || refs.iter().any(|r| r.interface || !dropped_files.contains(&r.file)) {
        return None;
    }
    with_semantic(&facts.path, host_text, |ast, _| {
        for stmt in &ast.body {
            let Statement::ExportDeclaration(e) = stmt else { continue };
            let Declaration::FunctionDeclaration(f) = &e.declaration else { continue };
            if f.id.as_ref().map(|id| id.name.as_str()) != Some(helper_name) {
                continue;
            }
            let start = e.span.start;
            let mut end = start + 6;
            let bytes = host_text.as_bytes();
            if host_text.get(start as usize..end as usize) != Some("export") {
                return None;
            }
            while (end as usize) < bytes.len() && bytes[end as usize].is_ascii_whitespace() {
                end += 1;
            }
            return Some((start, end));
        }
        None
    })?
}

fn extract_shared_helper_sig(path: &RepoPath, text: &str, helper_name: &str, is_ts: bool) -> Option<SharedHelperSig> {
    with_semantic(path, text, |ast, _| {
        for stmt in &ast.body {
            let f: &Function<'_> = match stmt {
                Statement::FunctionDeclaration(f) => f,
                Statement::ExportDeclaration(e) => match &e.declaration {
                    Declaration::FunctionDeclaration(f) => f,
                    _ => continue,
                },
                _ => continue,
            };
            if f.id.as_ref().map(|id| id.name.as_str()) != Some(helper_name) || f.params.items.len() != 4 {
                continue;
            }
            let p1 = f.params.items[1].pattern.get_binding_identifier()?.name.to_string();
            let p2 = f.params.items[2].pattern.get_binding_identifier()?.name.to_string();
            if !is_ts {
                return Some(SharedHelperSig {
                    name: helper_name.to_string(),
                    dir_type: String::new(),
                    msg_param: p1,
                    msg_type: String::new(),
                    op_param: p2,
                    op_type: String::new(),
                    runner_type: String::new(),
                });
            }
            let t0 = f.params.items[0].type_annotation.as_ref()?.type_annotation.span();
            let t1 = f.params.items[1].type_annotation.as_ref()?.type_annotation.span();
            let t2 = f.params.items[2].type_annotation.as_ref()?.type_annotation.span();
            let t3 = f.params.items[3].type_annotation.as_ref()?.type_annotation.span();
            return Some(SharedHelperSig {
                name: helper_name.to_string(),
                dir_type: text.get(t0.start as usize..t0.end as usize)?.trim().to_string(),
                msg_param: p1,
                msg_type: text.get(t1.start as usize..t1.end as usize)?.trim().to_string(),
                op_param: p2,
                op_type: text.get(t2.start as usize..t2.end as usize)?.trim().to_string(),
                runner_type: text.get(t3.start as usize..t3.end as usize)?.trim().to_string(),
            });
        }
        None
    })?
}

fn find_trailing_try_span(path: &RepoPath, text: &str, body_start: u32, body_end: u32) -> Option<(u32, u32)> {
    with_semantic(path, text, |_, sem| {
        for node in sem.nodes() {
            if let oxc_ast::AstKind::FunctionBody(body) = node.kind()
                && body.span.start == body_start
                && body.span.end == body_end
                && let Some(Statement::TryStatement(t)) = body.statements.last()
            {
                return Some((t.span.start, t.span.end));
            }
        }
        None
    })?
}

fn synthesize_import_edit(
    program: &Program,
    caller_file: FileId,
    caller_text: &str,
    host_file: FileId,
    kernel_name: &str,
    drop_helper_name: Option<&str>,
) -> Option<TextReplacement> {
    let caller_path = &program.files[caller_file].path;
    let host_path = &program.files[host_file].path;
    let nl = newline(caller_text);

    // Check if caller already has a static value import declaration targeting `host_file`.
    let existing = with_semantic(caller_path, caller_text, |ast, _| {
        for stmt in &ast.body {
            let Statement::ImportDeclaration(decl) = stmt else { continue };
            if decl.import_kind == ImportOrExportKind::Type {
                continue;
            }
            let Some(spec_str) = decl.source.value.as_str() else { continue };
            if resolve_specifier(program, caller_file, spec_str) != Some(host_file) {
                continue;
            }
            let Some(specs) = &decl.specifiers else { continue };
            let mut named: Vec<String> = Vec::new();
            let mut has_default_or_ns = false;
            for sp in specs {
                match sp {
                    ImportDeclarationSpecifier::ImportSpecifier(s) => {
                        let imported = module_export_name(&s.imported)?;
                        if drop_helper_name == Some(imported.as_str()) && s.import_kind != ImportOrExportKind::Type {
                            continue;
                        }
                        let raw = caller_text.get(s.span.start as usize..s.span.end as usize)?.trim().to_string();
                        named.push(raw);
                    }
                    _ => has_default_or_ns = true,
                }
            }
            if has_default_or_ns {
                continue;
            }
            named.insert(0, kernel_name.to_string());
            let quote = caller_text.get(decl.source.span.start as usize..decl.source.span.start as usize + 1).unwrap_or("'");
            let semi =
                if caller_text.get(decl.span.start as usize..decl.span.end as usize).is_some_and(|s| s.ends_with(';')) { ";" } else { "" };
            let rebuilt = format!("import {{ {} }} from {quote}{spec_str}{quote}{semi}", named.join(", "));
            return Some((decl.span.start, decl.span.end, rebuilt));
        }
        None
    })
    .flatten();

    if let Some((start, end, text)) = existing {
        return Some(TextReplacement { file: caller_file, start, end, text });
    }

    let rel = relative_specifier(program, caller_file, caller_path, host_path);
    let insert_at = header_insert_offset(caller_text) as u32;
    let stmt = format!("import {{ {kernel_name} }} from '{rel}';{nl}");
    Some(TextReplacement { file: caller_file, start: insert_at, end: insert_at, text: stmt })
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

fn relative_specifier(program: &Program, caller_file: FileId, from: &RepoPath, to: &RepoPath) -> String {
    let uses_js_ext = program.files[caller_file]
        .imports
        .iter()
        .any(|i| i.specifier.starts_with('.') && (i.specifier.ends_with(".js") || i.specifier.ends_with(".mjs")));
    let uses_ts_ext = program.files[caller_file]
        .imports
        .iter()
        .any(|i| i.specifier.starts_with('.') && (i.specifier.ends_with(".ts") || i.specifier.ends_with(".mts")));

    let from_parts: Vec<&str> = from.as_str().split('/').collect();
    let to_parts: Vec<&str> = to.as_str().split('/').collect();
    let from_dir = &from_parts[..from_parts.len().saturating_sub(1)];
    let to_dir = &to_parts[..to_parts.len().saturating_sub(1)];
    let to_file = to_parts.last().copied().unwrap_or("");

    let mut common = 0usize;
    while common < from_dir.len() && common < to_dir.len() && from_dir[common] == to_dir[common] {
        common += 1;
    }
    let mut segs: Vec<&str> = vec![".."; from_dir.len() - common];
    segs.extend_from_slice(&to_dir[common..]);
    let stem = strip_source_ext(to_file);
    let final_name = if uses_js_ext {
        format!("{stem}.js")
    } else if uses_ts_ext {
        to_file.to_string()
    } else {
        stem.to_string()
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

fn derive_variant_tag(program: &Program, file: FileId, lp: &RetryLoopFact, same_file: bool, idx: usize) -> String {
    let raw = if same_file {
        lp.fn_name.as_deref().unwrap_or(lp.anchor.as_str())
    } else {
        strip_source_ext(program.files[file].path.file_name())
    };
    let clean: String = raw.chars().map(|c| if c.is_ascii_alphanumeric() || c == '-' || c == '_' { c } else { '-' }).collect();
    if clean.is_empty() { format!("site{idx}") } else { clean }
}

fn unique_tag(base: &str, used: &mut BTreeSet<String>) -> String {
    if used.insert(base.to_string()) {
        return base.to_string();
    }
    for n in 2..=999 {
        let cand = format!("{base}-{n}");
        if used.insert(cand.clone()) {
            return cand;
        }
    }
    format!("{base}-variant")
}

fn is_ts_path(path: &RepoPath) -> bool {
    matches!(path.as_str().rsplit('.').next(), Some("ts" | "tsx" | "mts" | "cts"))
}
