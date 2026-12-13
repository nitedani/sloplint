//! `repair-async`: S7 semantic async & promise repair generator (+ N06 + N15).
//!
//! Consumes `IntentMap`, `Program.summaries`, `CallGraph`, `Frontier`, `Demand`, and
//! `crate::front::rewrite::async_ops` to synthesize ranked, intention-aware `Move`s verified
//! end-to-end by `Judge::judge`.

use super::intent::{ErrorStyle, FunctionRole, IntentMap};
use super::{Generator, Move, MoveKind, PlanCx, semantic_move};
use crate::front::rewrite::FileRewriteCx;
use crate::front::rewrite::async_ops::{
    self, CallerSite, FloatingContext, LoopSafetyInfo, MutatingCallSite, SequentialConflict, SyncifyTarget,
};
use crate::model::{Effects, FileId, FileKind, FunctionId, MutationKind, Owner, Program, RepoPath};
use std::collections::{BTreeMap, BTreeSet};

pub struct RepairAsync;

const IO_CALL_NAMES: &[&str] =
    &["fetch", "readFile", "writeFile", "appendFile", "copyFile", "readdir", "unlink", "exec", "execFile", "spawn", "query", "request"];

impl Generator for RepairAsync {
    fn seeds(&self, cx: &PlanCx) -> Vec<Move> {
        let program = cx.program;
        let intent = IntentMap::build(program);
        let mut moves = Vec::new();

        // Group relevant findings by file for locality.
        let mut unawaited_assertions: BTreeMap<FileId, Vec<(usize, u32, u32)>> = BTreeMap::new();
        let mut need_syncify_graph = false;
        let mut dropped_by_line: BTreeMap<(FileId, u32), Vec<usize>> = BTreeMap::new();
        let mut handled_dropped: BTreeSet<usize> = BTreeSet::new();

        for (aim, rep) in cx.reported.iter().enumerate() {
            let rule = rep.finding.rule.name();
            if let Some(file) = program.file(&rep.finding.path) {
                match rule {
                    "async-without-await" | "await-non-promise" => need_syncify_graph = true,
                    "unawaited-async-assertion" => {
                        unawaited_assertions.entry(file).or_default().push((aim, rep.finding.span.start, rep.finding.span.end));
                    }
                    "dropped-callback-promise" => {
                        dropped_by_line.entry((file, rep.finding.span.line)).or_default().push(aim);
                    }
                    _ => {}
                }
            }
        }

        // Build whole-program file views & sync-ification call graph lazily when needed.
        let (all_fcx, sync_targets, callers_of) =
            if need_syncify_graph { build_syncify_graph(program, &intent) } else { (BTreeMap::new(), BTreeMap::new(), BTreeMap::new()) };

        // 9. unawaited-async-assertion (grouped per file / enclosing sync test callback)
        for (file, items) in unawaited_assertions {
            let Some(fcx) = file_cx(program, file) else { continue };
            for (aims, cand) in async_ops::fix_unawaited_async_assertions(&fcx, &items) {
                if let Some(mv) = semantic_move(program, MoveKind::RepairAsync, aims, cand) {
                    moves.push(mv);
                }
            }
        }

        // Per-finding dispatch for all async & promise rules
        for (aim, rep) in cx.reported.iter().enumerate() {
            let rule = rep.finding.rule.name();
            let Some(file) = program.file(&rep.finding.path) else { continue };
            let Some(fcx) = file_cx(program, file) else { continue };
            let span = (rep.finding.span.start, rep.finding.span.end);

            match rule {
                "floating-promise" => {
                    let (fctx, extra_files) = floating_context(program, &intent, file, rep.finding.span);
                    for cand in async_ops::fix_floating_promise(&fcx, span, &fctx, &extra_files) {
                        if let Some(mv) = semantic_move(program, MoveKind::RepairAsync, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                }
                "async-without-await" => {
                    let Some((fn_id, fn_intent)) = intent.function_at(program, file, rep.finding.span) else { continue };
                    let func = program.function(fn_id);
                    if !fn_intent.closed && is_public_api_fn(program, &intent, file, func) {
                        continue;
                    }
                    let root_key = (file, func.span.start, func.span.end);
                    let empty_stripped = BTreeMap::new();
                    for cand in async_ops::fix_async_without_await_cascade(
                        root_key,
                        &all_fcx,
                        &sync_targets,
                        &callers_of,
                        &empty_stripped,
                        Vec::new(),
                    ) {
                        // Collect any additional `async-without-await` aims whose function header is edited by the cascade.
                        let aims = collect_cascade_aims(cx, program, aim, &cand.edits);
                        if let Some(mv) = semantic_move(program, MoveKind::RepairAsync, aims, cand) {
                            moves.push(mv);
                        }
                    }
                }
                "misused-promise" => {
                    let (fctx, extra_files) = floating_context(program, &intent, file, rep.finding.span);
                    let pcounts = callback_param_counts(program, file);
                    let mut aims = vec![aim];
                    if let Some(dropped_aims) = dropped_by_line.get(&(file, rep.finding.span.line)) {
                        for &d in dropped_aims {
                            if !aims.contains(&d) {
                                aims.push(d);
                                handled_dropped.insert(d);
                            }
                        }
                    }
                    for cand in async_ops::fix_misused_promise(&fcx, span, &fctx, &extra_files, &pcounts) {
                        if let Some(mv) = semantic_move(program, MoveKind::RepairAsync, aims.clone(), cand) {
                            moves.push(mv);
                        }
                    }
                }
                "dropped-callback-promise" => {
                    if handled_dropped.contains(&aim) {
                        continue;
                    }
                    let pcounts = callback_param_counts(program, file);
                    for cand in async_ops::fix_dropped_callback_promise(&fcx, span, &pcounts) {
                        if let Some(mv) = semantic_move(program, MoveKind::RepairAsync, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                }
                "await-in-loop" => {
                    let info = loop_safety_info(program, file, rep.finding.span);
                    for cand in async_ops::fix_await_in_loop(&fcx, span, &info) {
                        if let Some(mv) = semantic_move(program, MoveKind::RepairAsync, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                }
                "sequential-await" => {
                    let conflicts = sequential_conflicts(program, file, rep.finding.span);
                    for cand in async_ops::fix_sequential_await(&fcx, span, &conflicts) {
                        if let Some(mv) = semantic_move(program, MoveKind::RepairAsync, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                }
                "await-non-promise" => {
                    for cand in async_ops::fix_await_non_promise(&fcx, span, &all_fcx, &sync_targets, &callers_of) {
                        let aims = collect_cascade_aims(cx, program, aim, &cand.edits);
                        if let Some(mv) = semantic_move(program, MoveKind::RepairAsync, aims, cand) {
                            moves.push(mv);
                        }
                    }
                }
                "then-chain" => {
                    for cand in async_ops::fix_then_chain(&fcx, span) {
                        if let Some(mv) = semantic_move(program, MoveKind::RepairAsync, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                }
                "unawaited-return-in-try" => {
                    for cand in async_ops::fix_unawaited_return_in_try(&fcx, span) {
                        if let Some(mv) = semantic_move(program, MoveKind::RepairAsync, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                }
                "await-inside-promise-combinator" => {
                    for cand in async_ops::fix_await_inside_promise_combinator(&fcx, span) {
                        if let Some(mv) = semantic_move(program, MoveKind::RepairAsync, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                }
                "delayed-rejection" => {
                    let conflicts = sequential_conflicts(program, file, rep.finding.span);
                    for cand in async_ops::fix_delayed_rejection(&fcx, span, &conflicts) {
                        if let Some(mv) = semantic_move(program, MoveKind::RepairAsync, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                }
                "unbounded-concurrency" => {
                    for cand in async_ops::fix_unbounded_concurrency(&fcx, span) {
                        if let Some(mv) = semantic_move(program, MoveKind::RepairAsync, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                }
                "sync-io-in-async-handler" => {
                    for cand in async_ops::fix_sync_io_in_async_handler(&fcx, span) {
                        if let Some(mv) = semantic_move(program, MoveKind::RepairAsync, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                }
                "async-promise-executor" => {
                    for cand in async_ops::fix_async_promise_executor(&fcx, span) {
                        if let Some(mv) = semantic_move(program, MoveKind::RepairAsync, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                }
                "promise-constructor-antipattern" => {
                    for cand in async_ops::fix_promise_constructor_antipattern(&fcx, span) {
                        if let Some(mv) = semantic_move(program, MoveKind::RepairAsync, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                }
                "promise-executor-return" => {
                    for cand in async_ops::fix_promise_executor_return(&fcx, span) {
                        if let Some(mv) = semantic_move(program, MoveKind::RepairAsync, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                }
                "promise-finally-return-value" => {
                    for cand in async_ops::fix_promise_finally_return_value(&fcx, span) {
                        if let Some(mv) = semantic_move(program, MoveKind::RepairAsync, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                }
                "invalid-promise-combinator-args" => {
                    for cand in async_ops::fix_invalid_promise_combinator_args(&fcx, span) {
                        if let Some(mv) = semantic_move(program, MoveKind::RepairAsync, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                }
                "duplicate-settlement" => {
                    for cand in async_ops::fix_duplicate_settlement(&fcx, span) {
                        if let Some(mv) = semantic_move(program, MoveKind::RepairAsync, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                }
                "reject-non-error" => {
                    for cand in async_ops::fix_reject_non_error(&fcx, span) {
                        if let Some(mv) = semantic_move(program, MoveKind::RepairAsync, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                }
                _ => {}
            }
        }

        // 16. N15: async-read-before-await-ordering (summary-backed mutable context read before mutating await)
        emit_read_before_await_moves(cx, program, &mut moves);

        moves
    }
}

fn file_cx(program: &Program, file: FileId) -> Option<FileRewriteCx<'_>> {
    let facts = &program.files[file];
    let text = program.snapshot.text(&facts.path)?;
    Some(FileRewriteCx { file, path: &facts.path, text, facts })
}

fn is_public_api_fn(program: &Program, intent: &IntentMap, file: FileId, func: &crate::model::Function) -> bool {
    let mod_intent = intent.module(file);
    let exported = !func.exported_as.is_empty();
    let explicit_promise = func.returns.as_deref().is_some_and(|r| r.starts_with("Promise<"));
    (exported && (mod_intent.is_root || explicit_promise)) || (func.class.is_some() && !program.frontier.closed.is_empty() && exported)
}

fn floating_context<'a>(
    program: &'a Program,
    intent: &IntentMap,
    file: FileId,
    span: crate::finding::Span,
) -> (FloatingContext, BTreeMap<FileId, (&'a RepoPath, &'a str)>) {
    let mut extra_files = BTreeMap::new();
    let mod_intent = intent.module(file);
    let Some((fn_id, fi)) = intent.function_at(program, file, span) else {
        return (FloatingContext { is_test: mod_intent.is_test, ..Default::default() }, extra_files);
    };
    let func = program.function(fn_id);
    let mut async_caller_sites = Vec::new();
    if fi.closed && fi.all_callers_async {
        for &(caller_id, call_idx) in &program.demand.callers[fn_id] {
            let (cfile, _) = program.calls.functions[caller_id];
            if let Some(call) = program.function(caller_id).calls.get(call_idx)
                && let Some(ctext) = program.snapshot.text(&program.files[cfile].path)
            {
                extra_files.insert(cfile, (&program.files[cfile].path, ctext.as_ref()));
                async_caller_sites.push((cfile, call.span.start, call.span.end));
            }
        }
    }
    let fctx = FloatingContext {
        is_async: fi.is_async,
        is_event_or_void_handler: matches!(fi.role, FunctionRole::EventHandler),
        is_test: matches!(fi.role, FunctionRole::TestCase) || mod_intent.is_test,
        is_component_or_hook: matches!(fi.role, FunctionRole::ReactComponent | FunctionRole::ReactHook),
        is_constructor: matches!(fi.role, FunctionRole::Constructor),
        returns_explicit_void: func.returns.as_deref() == Some("void"),
        logs_errors: matches!(fi.error_style, ErrorStyle::Logs),
        can_upgrade_to_async: fi.closed
            && !func.used_as_value
            && func.exported_as.is_empty()
            && func.class.is_none()
            && (fi.all_callers_async || fi.caller_count == 0),
        async_caller_sites,
    };
    (fctx, extra_files)
}

#[allow(clippy::type_complexity, reason = "internal graph tuple passed straight to async_ops")]
fn build_syncify_graph<'a>(
    program: &'a Program,
    intent: &IntentMap,
) -> (BTreeMap<FileId, FileRewriteCx<'a>>, BTreeMap<(FileId, u32, u32), SyncifyTarget>, BTreeMap<(FileId, u32, u32), Vec<CallerSite>>) {
    let mut all_fcx = BTreeMap::new();
    for file in 0..program.files.len() {
        if let Some(fcx) = file_cx(program, file) {
            all_fcx.insert(file, fcx);
        }
    }
    let mut targets = BTreeMap::new();
    let mut callers_of: BTreeMap<(FileId, u32, u32), Vec<CallerSite>> = BTreeMap::new();

    for fn_id in 0..program.calls.functions.len() {
        let (file, _) = program.calls.functions[fn_id];
        let func = program.function(fn_id);
        let fi = intent.function(fn_id);
        let key = (file, func.span.start, func.span.end);
        let public_api = !fi.closed && is_public_api_fn(program, intent, file, func);
        targets.insert(key, SyncifyTarget { closed: fi.closed, is_public_api: public_api });

        if let Some(callers) = program.demand.callers.get(fn_id) {
            for &(caller_id, call_idx) in callers {
                let (cfile, _) = program.calls.functions[caller_id];
                let cfn = program.function(caller_id);
                let cfi = intent.function(caller_id);
                let Some(call) = cfn.calls.get(call_idx) else { continue };
                let cpublic = !cfi.closed && is_public_api_fn(program, intent, cfile, cfn);
                callers_of.entry(key).or_default().push(CallerSite {
                    file: cfile,
                    call_span: (call.span.start, call.span.end),
                    caller_fn_span: (cfn.span.start, cfn.span.end),
                    caller_closed: cfi.closed,
                    caller_is_async: cfi.is_async,
                    caller_is_public_api: cpublic,
                });
            }
        }
    }
    (all_fcx, targets, callers_of)
}

fn collect_cascade_aims(
    cx: &PlanCx,
    program: &Program,
    primary_aim: usize,
    edits: &[crate::front::rewrite::TextReplacement],
) -> Vec<usize> {
    let mut aims = vec![primary_aim];
    for (idx, rep) in cx.reported.iter().enumerate() {
        if idx == primary_aim {
            continue;
        }
        if !matches!(rep.finding.rule.name(), "async-without-await" | "await-non-promise") {
            continue;
        }
        let Some(f) = program.file(&rep.finding.path) else { continue };
        let fspan = rep.finding.span;
        let overlaps = edits.iter().any(|e| e.file == f && e.start <= fspan.end && fspan.start <= e.end);
        if overlaps {
            aims.push(idx);
        }
    }
    aims
}

/// Resolve parameter counts for function references passed as callbacks inside `file`.
fn callback_param_counts(program: &Program, file: FileId) -> BTreeMap<(u32, u32), usize> {
    let mut counts = BTreeMap::new();
    let facts = &program.files[file];
    let mut by_name: BTreeMap<&str, usize> = BTreeMap::new();
    for f in &facts.functions {
        if let Some(name) = f.name.as_deref() {
            by_name.insert(name, f.params.len());
        }
    }
    // Also map imported functions via `program.resolutions`
    for (imp_idx, imp) in facts.imports.iter().enumerate() {
        if let Some(crate::model::Resolution::File(target_path)) = program.resolutions[file].get(imp_idx)
            && let Some(target_file) = program.file(target_path)
            && let crate::model::Uses::Names(names) = &imp.uses
        {
            let target_facts = &program.files[target_file];
            for nu in names {
                if let Some(tf) = target_facts
                    .functions
                    .iter()
                    .find(|f| f.exported_as.iter().any(|e| e == &nu.name) || f.name.as_deref() == Some(nu.name.as_str()))
                {
                    by_name.insert(nu.name.as_str(), tf.params.len());
                }
            }
        }
    }
    // Associate known function spans and call-arg identifier spans via source lookup
    let Some(text) = program.snapshot.text(&facts.path) else {
        return counts;
    };
    for fn_id in program.functions_of(file) {
        let func = program.function(fn_id);
        for call in &func.calls {
            let Some(slice) = text.get(call.span.start as usize..call.span.end as usize) else { continue };
            for (name, &arity) in &by_name {
                for (rel, _) in slice.match_indices(name) {
                    let abs_start = call.span.start as usize + rel;
                    let abs_end = abs_start + name.len();
                    let left_ok = abs_start == 0
                        || !text.as_bytes()[abs_start - 1].is_ascii_alphanumeric()
                            && text.as_bytes()[abs_start - 1] != b'_'
                            && text.as_bytes()[abs_start - 1] != b'$';
                    let right_ok = abs_end == text.len()
                        || !text.as_bytes()[abs_end].is_ascii_alphanumeric()
                            && text.as_bytes()[abs_end] != b'_'
                            && text.as_bytes()[abs_end] != b'$';
                    if left_ok && right_ok {
                        counts.insert((abs_start as u32, abs_end as u32), arity);
                    }
                }
            }
        }
    }
    counts
}

fn sequential_conflicts(program: &Program, file: FileId, span: crate::finding::Span) -> SequentialConflict {
    let mut conflicts = SequentialConflict::default();
    let Some(fn_id) = program.function_at(&program.files[file].path, span) else {
        return conflicts;
    };
    let func = program.function(fn_id);
    for (idx, call) in func.calls.iter().enumerate() {
        if let Some(target_id) = program.calls.targets[fn_id].get(idx).copied().flatten() {
            let summary = &program.summaries[target_id];
            let writes_outer = summary.effects.has(Effects::WRITES_OUTER);
            let mutates_param = summary.params.iter().any(|p| p.mutates.kind != MutationKind::None);
            if writes_outer || mutates_param {
                conflicts.mutating_call_spans.insert((call.span.start, call.span.end));
            }
        }
    }
    conflicts
}

fn loop_safety_info(program: &Program, file: FileId, span: crate::finding::Span) -> LoopSafetyInfo {
    let mut info = LoopSafetyInfo::default();
    let Some(fn_id) = program.function_at(&program.files[file].path, span) else {
        return info;
    };
    let func = program.function(fn_id);
    for (idx, call) in func.calls.iter().enumerate() {
        // Check calls near/at the awaited statement
        if IO_CALL_NAMES.contains(&call.name.as_str()) {
            info.has_io_call = true;
        }
        if let Some(target_id) = program.calls.targets[fn_id].get(idx).copied().flatten() {
            let summary = &program.summaries[target_id];
            if summary.effects.has(Effects::IO) {
                info.has_io_call = true;
            }
            if summary.effects.has(Effects::WRITES_OUTER) && span.contains(call.span) {
                info.has_outer_write_call = true;
            }
        }
    }
    info
}

fn emit_read_before_await_moves(cx: &PlanCx, program: &Program, moves: &mut Vec<Move>) {
    for file in 0..program.files.len() {
        let facts = &program.files[file];
        if facts.kind != FileKind::Source {
            continue;
        }
        let mut mutating_calls = Vec::new();
        for fn_id in program.functions_of(file) {
            let func = program.function(fn_id);
            if !func.is_async {
                continue;
            }
            for (call_idx, call) in func.calls.iter().enumerate() {
                let Some(target_id) = program.calls.targets[fn_id].get(call_idx).copied().flatten() else {
                    continue;
                };
                if let Some(site) = mutating_call_site(program, call.span, target_id) {
                    mutating_calls.push(site);
                }
            }
        }
        if mutating_calls.is_empty() {
            continue;
        }
        let Some(fcx) = file_cx(program, file) else { continue };
        for ((read_start, read_end), cand) in async_ops::detect_and_fix_read_before_await(&fcx, &mutating_calls) {
            // Attach any matching finding on this span (e.g. `async-read-before-await-ordering` or `stale-check-after-await`).
            let aims: Vec<usize> = cx
                .reported
                .iter()
                .enumerate()
                .filter_map(|(i, r)| {
                    (program.file(&r.finding.path) == Some(file)
                        && matches!(
                            r.finding.rule.name(),
                            "async-read-before-await" | "async-read-before-await-ordering" | "stale-check-after-await"
                        )
                        && r.finding.span.start <= read_end
                        && read_start <= r.finding.span.end)
                        .then_some(i)
                })
                .collect();
            if let Some(mv) = semantic_move(program, MoveKind::RepairAsync, aims, cand) {
                moves.push(mv);
            }
        }
    }
}

fn mutating_call_site(program: &Program, call_span: crate::finding::Span, target_id: FunctionId) -> Option<MutatingCallSite> {
    let summary = program.summaries.get(target_id)?;
    let target_fn = program.function(target_id);
    let mut mutated_args = Vec::new();

    for (p_idx, pf) in summary.params.iter().enumerate() {
        if pf.mutates.kind != MutationKind::None {
            let mut paths = pf.mutates.path.clone();
            if paths.is_empty()
                && let Some(pname) = target_fn.params.get(p_idx).and_then(|p| p.name.as_deref())
            {
                let prefix = format!("{pname}.");
                for w in &target_fn.writes {
                    if w.target == Owner::Param
                        && let Some(rest) = w.text.strip_prefix(&prefix)
                        && let Some(prop) = rest.split('.').next()
                        && !prop.is_empty()
                    {
                        paths.push(prop.to_string());
                    }
                }
            }
            mutated_args.push((p_idx, paths));
        }
    }

    // Also inspect `target_fn.writes` directly for param mutations even when summary is conservative.
    for (p_idx, param) in target_fn.params.iter().enumerate() {
        if mutated_args.iter().any(|(i, _)| *i == p_idx) {
            continue;
        }
        let Some(pname) = param.name.as_deref() else { continue };
        let prefix = format!("{pname}.");
        let mut paths = Vec::new();
        for w in &target_fn.writes {
            if w.target == Owner::Param
                && let Some(rest) = w.text.strip_prefix(&prefix)
                && let Some(prop) = rest.split('.').next()
                && !prop.is_empty()
            {
                paths.push(prop.to_string());
            }
        }
        if !paths.is_empty() {
            mutated_args.push((p_idx, paths));
        }
    }

    let mutates_this = summary.this.mutates.kind != MutationKind::None || target_fn.writes.iter().any(|w| w.target == Owner::This);

    if mutated_args.is_empty() && !mutates_this {
        return None;
    }
    Some(MutatingCallSite { call_span: (call_span.start, call_span.end), mutated_args, mutates_this })
}

#[cfg(test)]
mod tests {
    use super::RepairAsync;
    use crate::config::{Filters, Policy};
    use crate::plan::{Edit, Generator, Move, MoveKind, PlanCx, Proof};
    use crate::snapshot::Snapshot;
    use crate::targets::Targets;

    fn seed_moves(files: &[(&str, &str)]) -> (crate::model::Program, Vec<crate::diff::Reported>, Vec<Move>) {
        let mut all = vec![("package.json", r#"{ "name": "app", "private": true }"#)];
        all.extend_from_slice(files);
        let snapshot = Snapshot::from_texts(&all);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let analysis = crate::program::analyze(&snapshot, &policy).unwrap();
        let reported = crate::diff::full_scan(&analysis.program, analysis.findings, &policy);
        let targets = Targets { list: Vec::new(), of: vec![None; reported.len()], health: None };
        let cx = PlanCx {
            program: &analysis.program,
            policy: &policy,
            reported: &reported,
            targets: &targets,
            budget: crate::plan::Budget::unlimited(),
        };
        let moves = RepairAsync.seeds(&cx);
        (analysis.program, reported, moves)
    }

    fn apply_single_file(program: &crate::model::Program, mv: &Move, path: &str) -> String {
        let file = program.file(&crate::model::RepoPath::new(path)).unwrap();
        let src = program.snapshot.text(&program.files[file].path).unwrap();
        let mut reps: Vec<(usize, usize, &str)> = mv
            .edits
            .iter()
            .filter_map(|e| match e {
                Edit::Rewrite { file: f, span, text } if *f == file => Some((span.start as usize, span.end as usize, text.as_str())),
                _ => None,
            })
            .collect();
        reps.sort_by_key(|&(s, e, _)| (s, e));
        let mut out = String::new();
        let mut cur = 0;
        for (s, e, t) in reps {
            assert!(s >= cur, "overlapping edits: {s} < {cur}");
            out.push_str(&src[cur..s]);
            out.push_str(t);
            cur = e;
        }
        out.push_str(&src[cur..]);
        out
    }

    #[test]
    fn floating_promise_produces_semantic_tournament() {
        let code = "declare function save(): Promise<void>\n\
            export async function run() {\n\
              save()\n\
            }\n";
        let (program, reported, moves) = seed_moves(&[("tsconfig.json", r#"{"compilerOptions":{"strict":true}}"#), ("src/a.ts", code)]);
        let rules: Vec<&str> = reported.iter().map(|r| r.finding.rule.name()).collect();
        assert!(rules.contains(&"floating-promise"), "reported: {rules:?}");
        let fp_moves: Vec<&Move> =
            moves.iter().filter(|m| m.kind == MoveKind::RepairAsync && matches!(m.proof, Proof::Semantic { .. })).collect();
        assert!(fp_moves.len() >= 2, "expected tournament variants, got {fp_moves:?}");
        let applied: Vec<String> = fp_moves.iter().map(|m| apply_single_file(&program, m, "src/a.ts")).collect();
        assert!(applied.iter().any(|s| s.contains("await save()")), "{applied:?}");
        assert!(applied.iter().any(|s| s.contains("return save()")), "{applied:?}");
    }

    #[test]
    fn transitive_sync_cascade_strips_async_and_caller_awaits() {
        let code = "async function leaf(): Promise<number> {\n\
              return 42\n\
            }\n\
            async function middle(): Promise<number> {\n\
              return await leaf()\n\
            }\n\
            export async function entry() {\n\
              const x = await middle()\n\
              await Promise.resolve()\n\
              return x\n\
            }\n";
        let (program, reported, moves) = seed_moves(&[("tsconfig.json", r#"{"compilerOptions":{"strict":true}}"#), ("src/a.ts", code)]);
        let rules: Vec<&str> = reported.iter().map(|r| r.finding.rule.name()).collect();
        assert!(rules.contains(&"async-without-await"), "reported: {rules:?}");
        let cascade = moves
            .iter()
            .find(|m| matches!(m.proof, Proof::Semantic { strategy: "transitive-sync-cascade", cascading: true }))
            .expect("expected transitive-sync-cascade move");
        let after = apply_single_file(&program, cascade, "src/a.ts");
        assert!(after.contains("function leaf(): number"), "{after}");
        assert!(after.contains("function middle(): number"), "{after}");
        assert!(after.contains("return leaf()"), "{after}");
        assert!(after.contains("const x = middle()"), "{after}");
    }

    #[test]
    fn sequential_await_combines_independent_calls() {
        let code = "declare function fetchA(): Promise<number>\n\
            declare function fetchB(): Promise<string>\n\
            export async function load() {\n\
              const a = await fetchA();\n\
              const b = await fetchB();\n\
              return { a, b };\n\
            }\n";
        let (program, reported, moves) = seed_moves(&[("src/a.ts", code)]);
        assert!(reported.iter().any(|r| r.finding.rule.name() == "sequential-await"));
        let mv = moves
            .iter()
            .find(|m| matches!(m.proof, Proof::Semantic { strategy: "sequential-await-promise-all", .. }))
            .expect("expected sequential-await move");
        let after = apply_single_file(&program, mv, "src/a.ts");
        assert!(after.contains("const [a, b] = await Promise.all([fetchA(), fetchB()]);"), "{after}");
    }

    #[test]
    fn n15_reorders_mutable_context_read_after_mutating_await() {
        let code = "interface Ctx { title: string }\n\
            async function runHooks(ctx: Ctx) {\n\
              await Promise.resolve()\n\
              ctx.title = 'updated'\n\
            }\n\
            export async function render(ctx: Ctx) {\n\
              const title = ctx.title;\n\
              await runHooks(ctx);\n\
              return title;\n\
            }\n";
        let (program, _, moves) = seed_moves(&[("src/a.ts", code)]);
        let mv = moves
            .iter()
            .find(|m| matches!(m.proof, Proof::Semantic { strategy: "async-read-before-await-reorder", .. }))
            .expect("expected N15 read-before-await reorder move");
        let after = apply_single_file(&program, mv, "src/a.ts");
        let await_pos = after.find("await runHooks(ctx);").unwrap();
        let read_pos = after.find("const title = ctx.title;").unwrap();
        let return_pos = after.find("return title;").unwrap();
        assert!(await_pos < read_pos && read_pos < return_pos, "expected read moved after await:\n{after}");
    }
}
