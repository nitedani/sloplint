//! Multi-file AST synthesizer for `duplicate-listener-dispatch`.
//!
//! Consolidates `>= 3` proven-compatible synchronous listener-dispatch loops into a shared
//! synchronous `visit` (and optional `deliver`) helper in a cycle-free module while preserving:
//! - exact completion-point timing (immediate vs `Promise.all(pending).finally(done)`),
//! - exact synchronous abort behavior (skipping post-loop continuations),
//! - exact per-listener byte-view ownership (in-`try` copies and index-aware transforms),
//! - fresh `.catch(...)` closures and late `this` field reads,
//! - clean import pruning so zero unused-import regressions occur under `Judge::judge`.

use super::{
    RewriteCandidate, TextReplacement, contains_ident, fresh_ident, header_insert_offset, line_indent, newline, statement_deletion_bounds,
    valid_after_edits, with_semantic,
};
use crate::model::{CompletionAfterLoop, ErrorAbortMode, FileId, ImportKind, ListenerDispatchLoop, Program, RepoPath, Resolution, Uses};
use crate::rules::listener_dispatch::{DeliverTransform, DispatchCluster, DispatchSite, HelperPlacement, ResolvedPromisePredicate};
use oxc_allocator::Allocator;
use oxc_ast::ast::{Declaration, ImportDeclaration, ImportDeclarationSpecifier, ImportOrExportKind, ModuleExportName, Statement};
use oxc_span::GetSpan;
use std::collections::{BTreeMap, BTreeSet};

/// Output of `synthesize_cluster`: edits to existing files plus an optional newly created sibling module.
#[derive(Clone, Debug)]
pub struct ListenerDispatchPlan {
    pub candidate: RewriteCandidate,
    pub created_file: Option<(RepoPath, String)>,
}

type SpanEdit = (u32, u32, String);

struct HostImport {
    file: FileId,
    export_name: String,
    local_name: String,
}

struct PreparedPredicate {
    call_name: Option<String>,
    import: Option<HostImport>,
    inline_helper: Option<String>,
}

struct PreparedTransform {
    call_name: Option<String>,
    import: Option<HostImport>,
}

struct FileImportEdits {
    edits: Vec<SpanEdit>,
    pruned_host_exports: BTreeSet<String>,
}

/// Synthesize an atomic multi-file refactor consolidating `cluster` into `visit` (and `deliver`).
pub fn synthesize_cluster(program: &Program, cluster: &DispatchCluster) -> Option<ListenerDispatchPlan> {
    let host_path = match &cluster.placement {
        HelperPlacement::Same(f) | HelperPlacement::Existing(f) => program.files[*f].path.clone(),
        HelperPlacement::NewSibling(p) => p.clone(),
    };
    let host_file_id = match &cluster.placement {
        HelperPlacement::Same(f) | HelperPlacement::Existing(f) => Some(*f),
        HelperPlacement::NewSibling(_) => None,
    };
    let is_ts = is_ts_path(&host_path);
    let export_helpers = !matches!(cluster.placement, HelperPlacement::Same(_));

    // Gather text of all involved files to pick collision-free helper names and detect style.
    let mut all_files: BTreeSet<FileId> = cluster.sites.iter().map(|s| s.file).collect();
    if let Some(hf) = host_file_id {
        all_files.insert(hf);
    }
    let mut combined_text = String::new();
    for &f in &all_files {
        let txt = program.snapshot.text(&program.files[f].path)?;
        combined_text.push_str(txt);
        combined_text.push('\n');
    }

    let style_source = host_file_id
        .and_then(|hf| program.snapshot.text(&program.files[hf].path))
        .or_else(|| program.snapshot.text(&program.files[cluster.primary.file].path))?;
    let style = FileStyle::detect(style_source, program, host_file_id.unwrap_or(cluster.primary.file), &all_files);

    let mut reserved = BTreeSet::new();
    let visit_name = fresh_ident(&reserved, &combined_text, "visit");
    reserved.insert(visit_name.clone());
    let emit_deliver = cluster.deliver_count >= 2;
    let deliver_name = if emit_deliver {
        let name = fresh_ident(&reserved, &combined_text, "deliver");
        reserved.insert(name.clone());
        Some(name)
    } else {
        None
    };

    // Determine exact signature requirements for `visit` so zero unused params/results are emitted.
    let any_pending = cluster.sites.iter().any(|&s| loop_of(program, s).has_pending_wait);
    let any_non_pending = cluster.sites.iter().any(|&s| !loop_of(program, s).has_pending_wait);
    let wait_mode = match (any_pending, any_non_pending) {
        (true, true) => WaitMode::Optional,
        (true, false) => WaitMode::Required,
        (false, _) => WaitMode::None,
    };

    let uses_index = (emit_deliver && cluster.shared_deliver_transform.is_some())
        || cluster.sites.iter().any(|&s| loop_of(program, s).index_var.is_some());

    let any_visit_caller_checks_return = cluster.aborts_sync
        && (emit_deliver
            || cluster.sites.iter().any(|&s| {
                let lp = loop_of(program, s);
                lp.error_abort != ErrorAbortMode::Never && (lp.has_post_loop_continuation || lp.has_pending_wait)
            }));

    // Resolve predicate call name and optional import required in the host module.
    let pred = prepare_predicate(program, cluster, host_file_id, &combined_text, &mut reserved)?;

    // Resolve optional transform import required by `deliver` in the host module.
    let tf = prepare_transform(program, cluster.shared_deliver_transform.as_ref(), host_file_id)?;

    // Render `visit` (and optional `deliver`) helper source.
    let helpers_code = render_helpers(
        &HelperSpec {
            is_ts,
            export_helpers,
            visit_name: &visit_name,
            deliver_name: deliver_name.as_deref(),
            handles_promises: cluster.handles_promises,
            pred_call_name: pred.call_name.as_deref(),
            predicate_kind: &cluster.promise_predicate,
            aborts_sync: cluster.aborts_sync,
            visit_returns_bool: any_visit_caller_checks_return,
            wait_mode,
            uses_index,
            shared_transform: cluster.shared_deliver_transform.as_ref(),
            tf_call_name: tf.call_name.as_deref(),
            inline_thenable_helper: pred.inline_helper.as_deref(),
        },
        &style,
    );

    // Group matched sites by file and generate call-site replacements.
    let mut sites_by_file: BTreeMap<FileId, Vec<DispatchSite>> = BTreeMap::new();
    for &s in &cluster.sites {
        sites_by_file.entry(s.file).or_default().push(s);
    }

    let mut edits: Vec<TextReplacement> = Vec::new();
    let mut host_imports_to_add: Vec<HostImport> = Vec::new();
    if let Some(imp) = pred.import {
        host_imports_to_add.push(imp);
    }
    if let Some(imp) = tf.import {
        host_imports_to_add.push(imp);
    }

    // Track per-file rewritten spans & replacement snippets for clean unused-import pruning.
    let mut file_call_edits: BTreeMap<FileId, Vec<SpanEdit>> = BTreeMap::new();
    let mut file_needed_helpers: BTreeMap<FileId, BTreeSet<String>> = BTreeMap::new();

    for (&file, file_sites) in &sites_by_file {
        let text = program.snapshot.text(&program.files[file].path)?;
        let f_style = FileStyle::detect(text, program, file, &all_files);
        let mut needed = BTreeSet::new();
        let mut local_edits = Vec::new();

        for &site in file_sites {
            let lp = loop_of(program, site);
            let indent = line_indent(text, lp.replace_span.start as usize);
            let (site_edits, helper_used) = render_call_site(
                lp,
                &visit_name,
                deliver_name.as_deref(),
                cluster.shared_deliver_transform.as_ref(),
                cluster.aborts_sync,
                any_visit_caller_checks_return,
                indent,
                &f_style,
            )?;
            needed.insert(helper_used);
            local_edits.extend(site_edits);
        }

        file_call_edits.insert(file, local_edits);
        file_needed_helpers.insert(file, needed);
    }

    // Emit edits for every dispatcher file (call replacements + import updates/pruning).
    let mut pruned_from_host_by_file: BTreeMap<FileId, BTreeSet<String>> = BTreeMap::new();
    for (&file, call_edits) in &file_call_edits {
        let facts = &program.files[file];
        let text = program.snapshot.text(&facts.path)?;
        let f_style = FileStyle::detect(text, program, file, &all_files);

        let mut kept_texts: Vec<&str> = call_edits.iter().map(|(_, _, t)| t.as_str()).collect();
        if host_file_id == Some(file) {
            kept_texts.push(helpers_code.as_str());
        }

        let replaced_ranges: Vec<(u32, u32)> = call_edits.iter().map(|(s, e, _)| (*s, *e)).collect();
        let needed_from_host: Vec<String> = if host_file_id == Some(file) {
            Vec::new()
        } else {
            file_needed_helpers.get(&file).map(|s| s.iter().cloned().collect()).unwrap_or_default()
        };

        let FileImportEdits { edits: import_edits, pruned_host_exports } = synthesize_file_import_edits(
            program,
            file,
            text,
            &host_path,
            host_file_id,
            &needed_from_host,
            &replaced_ranges,
            &kept_texts,
            &f_style,
        )?;
        if !pruned_host_exports.is_empty() {
            pruned_from_host_by_file.insert(file, pruned_host_exports);
        }

        for (s, e, t) in import_edits {
            edits.push(TextReplacement { file, start: s, end: e, text: t });
        }
        for (s, e, t) in call_edits {
            edits.push(TextReplacement { file, start: *s, end: *e, text: t.clone() });
        }
    }

    // Emit host file edits or create new sibling file.
    let mut created_file = None;
    match &cluster.placement {
        HelperPlacement::Same(hf) => {
            let text = program.snapshot.text(&program.files[*hf].path)?;
            let nl = newline(text);
            let eof = text.len() as u32;
            let prefix = if text.ends_with("\n\n") || text.ends_with("\r\n\r\n") {
                String::new()
            } else if text.ends_with('\n') {
                nl.to_string()
            } else {
                format!("{nl}{nl}")
            };
            edits.push(TextReplacement { file: *hf, start: eof, end: eof, text: format!("{prefix}{helpers_code}{nl}") });
        }
        HelperPlacement::Existing(hf) => {
            let text = program.snapshot.text(&program.files[*hf].path)?;
            let h_style = FileStyle::detect(text, program, *hf, &all_files);
            let nl = h_style.nl;
            for imp in &host_imports_to_add {
                let imp_edit = insert_import_in_existing_file(program, *hf, text, imp.file, &imp.export_name, &imp.local_name, &h_style)?;
                edits.push(TextReplacement { file: *hf, start: imp_edit.0, end: imp_edit.1, text: imp_edit.2 });
            }
            // If consolidating into `hf` removed the last external importer of a helper (e.g. `forListener`),
            // demote its now-local export so `unused-export` does not regress.
            if !program.roots.contains(hf) {
                let all_pruned: BTreeSet<String> = pruned_from_host_by_file.values().flatten().cloned().collect();
                for pruned_name in all_pruned {
                    if !export_still_used_externally(program, *hf, &pruned_name, &pruned_from_host_by_file)
                        && let Some((ds, de, dt)) = demote_local_export(program, *hf, text, &pruned_name, &h_style)
                    {
                        edits.push(TextReplacement { file: *hf, start: ds, end: de, text: dt });
                    }
                }
            }
            let eof = text.len() as u32;
            let prefix = if text.ends_with("\n\n") || text.ends_with("\r\n\r\n") {
                String::new()
            } else if text.ends_with('\n') {
                nl.to_string()
            } else {
                format!("{nl}{nl}")
            };
            edits.push(TextReplacement { file: *hf, start: eof, end: eof, text: format!("{prefix}{helpers_code}{nl}") });
        }
        HelperPlacement::NewSibling(new_path) => {
            let mut content = String::new();
            let nl = style.nl;
            for imp in &host_imports_to_add {
                let spec = relative_specifier(new_path, &program.files[imp.file].path, &style.ext_sample);
                let binding = if imp.export_name == imp.local_name {
                    imp.export_name.clone()
                } else {
                    format!("{} as {}", imp.export_name, imp.local_name)
                };
                content.push_str(&format!("import {{ {binding} }} from {q}{spec}{q}{semi}{nl}", q = style.quote, semi = style.semi));
            }
            if !content.is_empty() {
                content.push_str(nl);
            }
            content.push_str(&helpers_code);
            content.push_str(nl);

            // Validate newly synthesized file parses cleanly with Oxc.
            let alloc = Allocator::default();
            if !crate::front::parse(&alloc, new_path, &content).diagnostics.is_empty() {
                return None;
            }
            created_file = Some((new_path.clone(), content));
        }
    }

    // Validate every edited existing file parses cleanly with 0 Oxc diagnostics.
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

    let helper_summary = match &deliver_name {
        Some(d) => format!("`{visit_name}` and `{d}`"),
        None => format!("`{visit_name}`"),
    };
    let step = format!(
        "consolidate {} listener-dispatch loops via shared {helper_summary} in `{}` while preserving completion timing, sync abort, and byte ownership",
        cluster.sites.len(),
        host_path.as_str(),
    );

    let candidate = RewriteCandidate { strategy: "consolidate-listener-dispatch", step, edits, text: Some(helpers_code), cascading: false };

    Some(ListenerDispatchPlan { candidate, created_file })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum WaitMode {
    None,
    Required,
    Optional,
}

struct FileStyle {
    nl: &'static str,
    semi: &'static str,
    quote: char,
    ext_sample: String,
}

impl FileStyle {
    fn detect(text: &str, program: &Program, file: FileId, fallback_files: &BTreeSet<FileId>) -> Self {
        let nl = newline(text);
        let semi = if text.lines().any(|l| {
            let t = l.trim();
            (t.starts_with("import ") || t.starts_with("export ") || t.starts_with("return ")) && t.ends_with(';')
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
            .unwrap_or_else(|| "./x.js".to_string());
        Self { nl, semi, quote, ext_sample }
    }
}

fn prepare_predicate(
    program: &Program,
    cluster: &DispatchCluster,
    host_file: Option<FileId>,
    combined_text: &str,
    reserved: &mut BTreeSet<String>,
) -> Option<PreparedPredicate> {
    if !cluster.handles_promises {
        return Some(PreparedPredicate { call_name: None, import: None, inline_helper: None });
    }
    match &cluster.promise_predicate {
        ResolvedPromisePredicate::None | ResolvedPromisePredicate::InlineInstanceOf => {
            Some(PreparedPredicate { call_name: None, import: None, inline_helper: None })
        }
        ResolvedPromisePredicate::InlineThenable => {
            let helper_name = fresh_ident(reserved, combined_text, "isThenable");
            reserved.insert(helper_name.clone());
            Some(PreparedPredicate { call_name: Some(helper_name.clone()), import: None, inline_helper: Some(helper_name) })
        }
        ResolvedPromisePredicate::LocalSameFile { name, .. } => {
            Some(PreparedPredicate { call_name: Some(name.clone()), import: None, inline_helper: None })
        }
        ResolvedPromisePredicate::Imported { file: pred_file, export_name } => {
            if host_file == Some(*pred_file) {
                return Some(PreparedPredicate { call_name: Some(export_name.clone()), import: None, inline_helper: None });
            }
            // Check if host already imports `(pred_file, export_name)` under some local name.
            if let Some(hf) = host_file
                && let Some(existing_local) = find_existing_import_local(program, hf, *pred_file, export_name)
            {
                return Some(PreparedPredicate { call_name: Some(existing_local), import: None, inline_helper: None });
            }
            let local = if let Some(hf) = host_file {
                let h_txt = program.snapshot.text(&program.files[hf].path)?;
                if contains_ident(h_txt, export_name) { fresh_ident(reserved, h_txt, export_name) } else { export_name.clone() }
            } else {
                export_name.clone()
            };
            reserved.insert(local.clone());
            Some(PreparedPredicate {
                call_name: Some(local.clone()),
                import: Some(HostImport { file: *pred_file, export_name: export_name.clone(), local_name: local }),
                inline_helper: None,
            })
        }
    }
}

fn prepare_transform(program: &Program, shared_tf: Option<&DeliverTransform>, host_file: Option<FileId>) -> Option<PreparedTransform> {
    let Some(tf) = shared_tf else {
        return Some(PreparedTransform { call_name: None, import: None });
    };
    if host_file == Some(tf.file) {
        return Some(PreparedTransform { call_name: Some(tf.export_name.clone()), import: None });
    }
    if let Some(hf) = host_file
        && let Some(existing_local) = find_existing_import_local(program, hf, tf.file, &tf.export_name)
    {
        return Some(PreparedTransform { call_name: Some(existing_local), import: None });
    }
    Some(PreparedTransform {
        call_name: Some(tf.export_name.clone()),
        import: Some(HostImport { file: tf.file, export_name: tf.export_name.clone(), local_name: tf.export_name.clone() }),
    })
}

struct HelperSpec<'a> {
    is_ts: bool,
    export_helpers: bool,
    visit_name: &'a str,
    deliver_name: Option<&'a str>,
    handles_promises: bool,
    pred_call_name: Option<&'a str>,
    predicate_kind: &'a ResolvedPromisePredicate,
    aborts_sync: bool,
    visit_returns_bool: bool,
    wait_mode: WaitMode,
    uses_index: bool,
    shared_transform: Option<&'a DeliverTransform>,
    tf_call_name: Option<&'a str>,
    inline_thenable_helper: Option<&'a str>,
}

fn render_helpers(spec: &HelperSpec<'_>, style: &FileStyle) -> String {
    let nl = style.nl;
    let semi = style.semi;
    let exp = if spec.export_helpers { "export " } else { "" };
    let mut blocks = Vec::new();

    if let Some(th_name) = spec.inline_thenable_helper {
        if spec.is_ts {
            blocks.push(format!(
                "function {th_name}(value: unknown): value is Promise<unknown> {{{nl}  return typeof value === 'object' && value !== null && 'then' in value && typeof value.then === 'function'{semi}{nl}}}"
            ));
        } else {
            blocks.push(format!(
                "function {th_name}(value) {{{nl}  return typeof value === 'object' && value !== null && 'then' in value && typeof value.then === 'function'{semi}{nl}}}"
            ));
        }
    }

    // Build `visit` signature & body.
    let invoke_sig = if spec.is_ts {
        if spec.uses_index { "invoke: (cb: F, i: number) => unknown" } else { "invoke: (cb: F) => unknown" }
    } else {
        "invoke"
    };
    let fail_sig =
        if spec.is_ts { if spec.aborts_sync { "fail: (err: unknown) => boolean" } else { "fail: (err: unknown) => void" } } else { "fail" };
    let list_sig = if spec.is_ts { "list: readonly F[]" } else { "list" };
    let wait_sig = match (spec.wait_mode, spec.is_ts) {
        (WaitMode::None, _) => None,
        (WaitMode::Required, true) => Some("wait: Promise<unknown>[]"),
        (WaitMode::Optional, true) => Some("wait?: Promise<unknown>[]"),
        (_, false) => Some("wait"),
    };
    let mut visit_params = vec![list_sig, invoke_sig, fail_sig];
    if let Some(w) = wait_sig {
        visit_params.push(w);
    }
    let visit_tp = if spec.is_ts { "<F>" } else { "" };
    let visit_ret = if spec.is_ts { if spec.visit_returns_bool { ": boolean" } else { ": void" } } else { "" };
    let err_param = if spec.is_ts { "(err: unknown)" } else { "(err)" };

    let mut visit_lines = Vec::new();
    visit_lines.push(format!("{exp}function {}{visit_tp}({}){visit_ret} {{", spec.visit_name, visit_params.join(", ")));
    if spec.uses_index {
        visit_lines.push(format!("  let i = 0{semi}"));
    }
    visit_lines.push("  for (const cb of list) {".to_string());
    visit_lines.push("    try {".to_string());
    let invoke_call = if spec.uses_index { "invoke(cb, i++)" } else { "invoke(cb)" };
    if spec.handles_promises {
        visit_lines.push(format!("      const result = {invoke_call}{semi}"));
        let cond = match spec.predicate_kind {
            ResolvedPromisePredicate::InlineInstanceOf => "result instanceof Promise".to_string(),
            _ => format!("{}(result)", spec.pred_call_name.unwrap_or("isPromise")),
        };
        visit_lines.push(format!("      if ({cond}) {{"));
        match spec.wait_mode {
            WaitMode::None => {
                visit_lines.push(format!("        void result.catch({err_param} => {{{nl}          fail(err){semi}{nl}        }}){semi}"));
            }
            WaitMode::Required => {
                visit_lines
                    .push(format!("        wait.push(result.catch({err_param} => {{{nl}          fail(err){semi}{nl}        }})){semi}"));
            }
            WaitMode::Optional => {
                visit_lines
                    .push(format!("        const task = result.catch({err_param} => {{{nl}          fail(err){semi}{nl}        }}){semi}"));
                visit_lines.push(format!("        if (wait) wait.push(task){semi}"));
            }
        }
        visit_lines.push("      }".to_string());
    } else {
        visit_lines.push(format!("      {invoke_call}{semi}"));
    }
    visit_lines.push("    } catch (err) {".to_string());
    if spec.aborts_sync {
        if spec.visit_returns_bool {
            visit_lines.push(format!("      if (fail(err)) return false{semi}"));
        } else {
            visit_lines.push(format!("      if (fail(err)) return{semi}"));
        }
    } else {
        visit_lines.push(format!("      fail(err){semi}"));
    }
    visit_lines.push("    }".to_string());
    visit_lines.push("  }".to_string());
    if spec.visit_returns_bool {
        visit_lines.push(format!("  return true{semi}"));
    }
    visit_lines.push("}".to_string());
    blocks.push(visit_lines.join(nl));

    // Build `deliver` when >= 2 loops share `Promise.all(pending).finally(done)`.
    if let Some(d_name) = spec.deliver_name {
        let mut d_lines = Vec::new();
        let pending_decl =
            if spec.is_ts { format!("  const pending: Promise<unknown>[] = []{semi}") } else { format!("  const pending = []{semi}") };
        if let (Some(tf), Some(tf_fn)) = (spec.shared_transform, spec.tf_call_name) {
            let header = if spec.is_ts {
                format!(
                    "{exp}function {d_name}<T>(listeners: {{ {}(): readonly ((value: T) => unknown)[] }}, value: T, {fail_sig}, done: () => void): void {{",
                    tf.receiver_method
                )
            } else {
                format!("{exp}function {d_name}(listeners, value, fail, done) {{")
            };
            d_lines.push(header);
            d_lines.push(pending_decl);
            d_lines.push(format!("  const list = listeners.{}(){semi}", tf.receiver_method));
            let call = format!("{}(list, (cb, i) => cb({tf_fn}(value, list, i)), fail, pending)", spec.visit_name);
            if spec.visit_returns_bool {
                d_lines.push(format!("  if (!{call}) return{semi}"));
            } else {
                d_lines.push(format!("  {call}{semi}"));
            }
        } else {
            let header = if spec.is_ts {
                format!("{exp}function {d_name}<F>({list_sig}, {invoke_sig}, {fail_sig}, done: () => void): void {{")
            } else {
                format!("{exp}function {d_name}(list, invoke, fail, done) {{")
            };
            d_lines.push(header);
            d_lines.push(pending_decl);
            let call = format!("{}(list, invoke, fail, pending)", spec.visit_name);
            if spec.visit_returns_bool {
                d_lines.push(format!("  if (!{call}) return{semi}"));
            } else {
                d_lines.push(format!("  {call}{semi}"));
            }
        }
        d_lines.push("  if (pending.length > 0) {".to_string());
        d_lines.push(format!("    void Promise.all(pending).finally(done){semi}"));
        d_lines.push("  } else {".to_string());
        d_lines.push(format!("    done(){semi}"));
        d_lines.push("  }".to_string());
        d_lines.push("}".to_string());
        blocks.push(d_lines.join(nl));
    }

    blocks.join(&format!("{nl}{nl}"))
}

#[allow(clippy::too_many_arguments)]
fn render_call_site(
    lp: &ListenerDispatchLoop,
    visit_name: &str,
    deliver_name: Option<&str>,
    shared_transform: Option<&DeliverTransform>,
    aborts_sync: bool,
    visit_returns_bool: bool,
    _indent: &str,
    style: &FileStyle,
) -> Option<(Vec<SpanEdit>, String)> {
    let semi = style.semi;
    let fail_arg = match lp.error_abort {
        ErrorAbortMode::Conditional => format!("({}) => {}", lp.err_var, lp.fail_expr),
        ErrorAbortMode::Always => {
            if aborts_sync {
                format!("({}) => {{ {}{semi} return true{semi} }}", lp.err_var, lp.fail_expr)
            } else {
                format!("({}) => {{ {}{semi} }}", lp.err_var, lp.fail_expr)
            }
        }
        ErrorAbortMode::Never => format!("({}) => {{ {}{semi} }}", lp.err_var, lp.fail_expr),
    };

    let invoke_arg = match &lp.index_var {
        Some(iv) => format!("({}, {iv}) => {}", lp.cb_var, lp.invoke_expr),
        None => format!("({}) => {}", lp.cb_var, lp.invoke_expr),
    };

    // Case 1: `PromiseAllFinally` with shared `deliver` helper.
    if lp.completion_after_loop == CompletionAfterLoop::PromiseAllFinally
        && let Some(d_name) = deliver_name
    {
        let done_raw = lp.done_expr.as_deref()?;
        let done_arg = if lp.done_is_callable { done_raw.to_string() } else { format!("() => {done_raw}") };

        if shared_transform.is_some()
            && let Some(ref tf) = lp.index_transform
            && let Some((ref recv, _)) = lp.list_receiver_call
        {
            let call = format!("{d_name}({recv}, {}, {fail_arg}, {done_arg}){semi}", tf.value_expr);
            return Some((vec![(lp.replace_span.start, lp.replace_span.end, call)], d_name.to_string()));
        }

        // Generic `deliver(list, invoke, fail, done)` when no single uniform transform is shared.
        if let Some(ref pl) = lp.prefix_list
            && pl.used_in_invoke
        {
            // Keep `const list = ...;` declaration intact; emit `deliver(list, ...)` after it.
            let list_stmt = format!("const {} = {}{semi}", pl.var_name, pl.init_expr);
            let call = format!("{list_stmt}{} {d_name}({}, {invoke_arg}, {fail_arg}, {done_arg}){semi}", "", pl.var_name);
            return Some((vec![(lp.replace_span.start, lp.replace_span.end, call)], d_name.to_string()));
        }

        let call = format!("{d_name}({}, {invoke_arg}, {fail_arg}, {done_arg}){semi}", lp.list_expr);
        return Some((vec![(lp.replace_span.start, lp.replace_span.end, call)], d_name.to_string()));
    }

    // Case 2: Single `PromiseAllFinally` site in a cluster without `deliver` (keep `pending` + trailing `if`).
    if lp.completion_after_loop == CompletionAfterLoop::PromiseAllFinally {
        let pend_var = lp.pending_var.as_deref().unwrap_or("pending");
        let (start, list_arg) = match &lp.prefix_list {
            Some(pl) if !pl.used_in_invoke => (pl.span.start, lp.list_expr.as_str()),
            Some(pl) => (lp.span.start, pl.var_name.as_str()),
            None => (lp.span.start, lp.list_expr.as_str()),
        };
        let call = if visit_returns_bool && lp.error_abort != ErrorAbortMode::Never {
            format!("if (!{visit_name}({list_arg}, {invoke_arg}, {fail_arg}, {pend_var})) return{semi}")
        } else {
            format!("{visit_name}({list_arg}, {invoke_arg}, {fail_arg}, {pend_var}){semi}")
        };
        return Some((vec![(start, lp.span.end, call)], visit_name.to_string()));
    }

    // Case 3: Immediate / ConditionalPostLoop -> `visit(...)` (preserving exact post-loop continuation untouched!).
    let list_arg = match &lp.prefix_list {
        Some(pl) if pl.used_in_invoke => pl.var_name.as_str(),
        _ => lp.list_expr.as_str(),
    };
    let stmt = if visit_returns_bool && lp.error_abort != ErrorAbortMode::Never && lp.has_post_loop_continuation {
        format!("if (!{visit_name}({list_arg}, {invoke_arg}, {fail_arg})) return{semi}")
    } else {
        format!("{visit_name}({list_arg}, {invoke_arg}, {fail_arg}){semi}")
    };
    Some((vec![(lp.replace_span.start, lp.replace_span.end, stmt)], visit_name.to_string()))
}

#[allow(clippy::too_many_arguments)]
fn synthesize_file_import_edits(
    program: &Program,
    file: FileId,
    text: &str,
    host_path: &RepoPath,
    host_file_id: Option<FileId>,
    needed_from_host: &[String],
    replaced_ranges: &[(u32, u32)],
    kept_texts: &[&str],
    style: &FileStyle,
) -> Option<FileImportEdits> {
    let path = &program.files[file].path;
    let nl = style.nl;
    let semi = style.semi;
    let q = style.quote;

    with_semantic(path, text, |ast, sem| {
        let mut edits: Vec<SpanEdit> = Vec::new();
        let mut pruned_host_exports: BTreeSet<String> = BTreeSet::new();
        let mut host_import_updated = needed_from_host.is_empty();
        let mut last_surviving_import_end: Option<u32> = None;
        let mut deleted_import_slot: Option<usize> = None;

        for stmt in &ast.body {
            let Statement::ImportDeclaration(decl) = stmt else { continue };
            if decl.import_kind == ImportOrExportKind::Type {
                last_surviving_import_end = Some(decl.span.end);
                continue;
            }
            let Some(src_spec) = decl.source.value.as_str() else {
                last_surviving_import_end = Some(decl.span.end);
                continue;
            };
            let target = resolve_specifier(program, file, src_spec);
            let is_host_import = host_file_id.is_some() && target == host_file_id;
            let Some(specs) = &decl.specifiers else {
                last_surviving_import_end = Some(decl.span.end);
                continue;
            };

            // Only modify/prune named import declarations (`import { ... } from '...'`).
            let all_named = specs.iter().all(|s| matches!(s, ImportDeclarationSpecifier::ImportSpecifier(_)));
            if !all_named {
                last_surviving_import_end = Some(decl.span.end);
                continue;
            }

            let mut surviving: Vec<String> = Vec::new();
            let mut surviving_names: BTreeSet<String> = BTreeSet::new();
            let mut pruned_any = false;

            for spec in specs {
                let ImportDeclarationSpecifier::ImportSpecifier(s) = spec else { continue };
                let local = s.local.name.as_str();
                let is_dead = s.import_kind != ImportOrExportKind::Type
                    && s.local.symbol_id.get().is_some_and(|sym| {
                        let refs: Vec<_> = sem.scoping().get_resolved_references(sym).collect();
                        !refs.is_empty()
                            && refs.iter().all(|r| {
                                let sp = sem.nodes().get_node(r.node_id()).kind().span();
                                replaced_ranges.iter().any(|&(rs, re)| rs <= sp.start && sp.end <= re)
                            })
                            && !kept_texts.iter().any(|t| contains_ident(t, local))
                    });
                if is_dead {
                    pruned_any = true;
                    if is_host_import && let Some(exported) = module_export_name(&s.imported) {
                        pruned_host_exports.insert(exported);
                    }
                } else {
                    surviving.push(text[s.span.start as usize..s.span.end as usize].trim().to_string());
                    surviving_names.insert(local.to_string());
                }
            }

            if is_host_import && !host_import_updated {
                for name in needed_from_host {
                    if !surviving_names.contains(name) {
                        surviving.push(name.clone());
                        surviving_names.insert(name.clone());
                    }
                }
                let updated = format!("import {{ {} }} from {q}{src_spec}{q}{semi}", surviving.join(", "));
                edits.push((decl.span.start, decl.span.end, updated));
                last_surviving_import_end = Some(decl.span.end);
                host_import_updated = true;
            } else if pruned_any {
                if surviving.is_empty() {
                    let (ds, de) = statement_deletion_bounds(text, decl.span.start as usize, decl.span.end as usize);
                    if deleted_import_slot.is_none() {
                        deleted_import_slot = Some(edits.len());
                    }
                    edits.push((ds as u32, de as u32, String::new()));
                } else {
                    let updated = format!("import {{ {} }} from {q}{src_spec}{q}{semi}", surviving.join(", "));
                    edits.push((decl.span.start, decl.span.end, updated));
                    last_surviving_import_end = Some(decl.span.end);
                }
            } else {
                last_surviving_import_end = Some(decl.span.end);
            }
        }

        if !host_import_updated {
            let spec = relative_specifier(path, host_path, &style.ext_sample);
            let line = format!("import {{ {} }} from {q}{spec}{q}{semi}", needed_from_host.join(", "));
            if let Some(slot) = deleted_import_slot {
                // Reuse the first deleted import statement slot cleanly without overlapping any edit.
                let (_, _, ref mut repl) = edits[slot];
                *repl = format!("{line}{nl}");
            } else if let Some(end) = last_surviving_import_end {
                edits.push((end, end, format!("{nl}{line}")));
            } else {
                let at = header_insert_offset(text) as u32;
                edits.push((at, at, format!("{line}{nl}")));
            }
        }

        FileImportEdits { edits, pruned_host_exports }
    })
}

fn export_still_used_externally(
    program: &Program,
    host_file: FileId,
    export_name: &str,
    pruned_by_file: &BTreeMap<FileId, BTreeSet<String>>,
) -> bool {
    for other in 0..program.files.len() {
        if other == host_file {
            continue;
        }
        let was_pruned = pruned_by_file.get(&other).is_some_and(|s| s.contains(export_name));
        for (imp_idx, target, _) in program.imports.of(other) {
            if target != host_file {
                continue;
            }
            let imp = &program.files[other].imports[imp_idx];
            match &imp.uses {
                Uses::All { .. } => return true,
                Uses::Names(names) => {
                    if names.iter().any(|n| n.name == export_name) && !was_pruned {
                        return true;
                    }
                }
                Uses::Nothing => {
                    if imp.kind == ImportKind::ReExport {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn demote_local_export(
    program: &Program,
    host_file: FileId,
    text: &str,
    export_name: &str,
    style: &FileStyle,
) -> Option<(u32, u32, String)> {
    let path = &program.files[host_file].path;
    let semi = style.semi;
    with_semantic(path, text, |ast, _| {
        for stmt in &ast.body {
            match stmt {
                Statement::ExportDeclaration(e) => {
                    let matches = match &e.declaration {
                        Declaration::FunctionDeclaration(f) => f.id.as_ref().is_some_and(|id| id.name.as_str() == export_name),
                        Declaration::VariableDeclaration(v) => {
                            v.declarations.len() == 1
                                && v.declarations[0].id.get_binding_identifier().is_some_and(|id| id.name.as_str() == export_name)
                        }
                        _ => false,
                    };
                    if matches {
                        return Some((e.span.start, e.declaration.span().start, String::new()));
                    }
                }
                Statement::ExportNamedDeclaration(e) => {
                    let mut kept = Vec::new();
                    let mut found = false;
                    for spec in &e.specifiers {
                        if module_export_name(&spec.exported).as_deref() == Some(export_name) {
                            found = true;
                        } else {
                            kept.push(text[spec.span.start as usize..spec.span.end as usize].trim().to_string());
                        }
                    }
                    if found {
                        if kept.is_empty() {
                            let (ds, de) = statement_deletion_bounds(text, e.span.start as usize, e.span.end as usize);
                            return Some((ds as u32, de as u32, String::new()));
                        }
                        return Some((e.span.start, e.span.end, format!("export {{ {} }}{semi}", kept.join(", "))));
                    }
                }
                _ => {}
            }
        }
        None
    })?
}

fn insert_import_in_existing_file(
    program: &Program,
    host_file: FileId,
    text: &str,
    dep_file: FileId,
    export_name: &str,
    local_name: &str,
    style: &FileStyle,
) -> Option<(u32, u32, String)> {
    let host_path = &program.files[host_file].path;
    let dep_path = &program.files[dep_file].path;
    let nl = style.nl;
    let semi = style.semi;
    let q = style.quote;
    let binding = if export_name == local_name { export_name.to_string() } else { format!("{export_name} as {local_name}") };

    with_semantic(host_path, text, |ast, _| {
        let mut last_import_end: Option<u32> = None;
        for stmt in &ast.body {
            let Statement::ImportDeclaration(decl) = stmt else { continue };
            last_import_end = Some(decl.span.end);
            if decl.import_kind == ImportOrExportKind::Type {
                continue;
            }
            if let Some(spec) = decl.source.value.as_str()
                && resolve_specifier(program, host_file, spec) == Some(dep_file)
                && let Some(specs) = &decl.specifiers
                && specs.iter().all(|s| matches!(s, ImportDeclarationSpecifier::ImportSpecifier(_)))
            {
                let mut items: Vec<String> =
                    specs.iter().map(|s| text[s.span().start as usize..s.span().end as usize].trim().to_string()).collect();
                if !items.iter().any(|it| it == &binding || it == export_name) {
                    items.push(binding.clone());
                }
                return (decl.span.start, decl.span.end, format!("import {{ {} }} from {q}{spec}{q}{semi}", items.join(", ")));
            }
        }
        let spec = relative_specifier(host_path, dep_path, &style.ext_sample);
        let line = format!("import {{ {binding} }} from {q}{spec}{q}{semi}");
        if let Some(end) = last_import_end {
            (end, end, format!("{nl}{line}"))
        } else {
            let at = header_insert_offset(text) as u32;
            (at, at, format!("{line}{nl}"))
        }
    })
}

fn find_existing_import_local(program: &Program, file: FileId, dep_file: FileId, export_name: &str) -> Option<String> {
    let path = &program.files[file].path;
    let text = program.snapshot.text(path)?;
    with_semantic(path, text, |ast, _| {
        for stmt in &ast.body {
            let Statement::ImportDeclaration(decl) = stmt else { continue };
            if decl.import_kind == ImportOrExportKind::Type {
                continue;
            }
            let Some(spec) = decl.source.value.as_str() else { continue };
            if resolve_specifier(program, file, spec) != Some(dep_file) {
                continue;
            }
            if let Some(local) = find_named_in_import(decl, export_name) {
                return Some(local);
            }
        }
        None
    })?
}

fn find_named_in_import(decl: &ImportDeclaration<'_>, export_name: &str) -> Option<String> {
    for spec in decl.specifiers.as_ref()? {
        if let ImportDeclarationSpecifier::ImportSpecifier(s) = spec
            && s.import_kind != ImportOrExportKind::Type
            && module_export_name(&s.imported).as_deref() == Some(export_name)
        {
            return Some(s.local.name.to_string());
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

fn resolve_specifier(program: &Program, from_file: FileId, specifier: &str) -> Option<FileId> {
    let facts = &program.files[from_file];
    for (idx, imp) in facts.imports.iter().enumerate() {
        if imp.kind == ImportKind::Static
            && imp.specifier == specifier
            && let Resolution::File(path) = &program.resolutions[from_file][idx]
        {
            return program.file(path);
        }
    }
    None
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

fn loop_of(program: &Program, site: DispatchSite) -> &ListenerDispatchLoop {
    &program.files[site.file].listener_dispatch.loops[site.loop_index]
}

fn is_ts_path(path: &RepoPath) -> bool {
    matches!(path.as_str().rsplit('.').next(), Some("ts" | "tsx" | "mts" | "cts"))
}
