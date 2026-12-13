//! `refactor-signature`, `protect-mutation`, `flatten-control-flow`: S4 + S6 + S10 generator (+ N04 + N17).

use super::intent::IntentMap;
use super::{Generator, Move, MoveKind, PlanCx, semantic_move};
use crate::front::rewrite::FileRewriteCx;
use crate::front::rewrite::sig_flow::{self, CallSite, ClumpFn, FileSlice, RuntimeCaps};
use crate::model::{ArgShape, FileId, FunctionId, Program, RepoPath, TypeDecl, TypeKind, TypeRef};
use std::collections::{BTreeMap, BTreeSet};

type FieldLeakKey = (FileId, usize, String);
type FieldLeakSite = (usize, FileId, (u32, u32));

pub struct RefactorSigMutationFlow;

impl Generator for RefactorSigMutationFlow {
    fn seeds(&self, cx: &PlanCx) -> Vec<Move> {
        let program = cx.program;
        let intent = IntentMap::build(program);
        let mut moves = Vec::new();

        // Grouped cross-finding collectors (so multiple callsites/reads of one symbol produce one atomic move).
        let mut bool_args_by_fn: BTreeMap<FunctionId, Vec<usize>> = BTreeMap::new();
        let mut field_leaks: BTreeMap<FieldLeakKey, Vec<FieldLeakSite>> = BTreeMap::new();
        let mut seen_fn_sig: BTreeSet<(FunctionId, &'static str)> = BTreeSet::new();
        let mut seen_complexity: BTreeSet<(FileId, u32, u32)> = BTreeSet::new();

        for (aim, reported) in cx.reported.iter().enumerate() {
            let finding = &reported.finding;
            let Some(file) = program.file(&finding.path) else { continue };
            let Some(file_cx) = make_file_cx(program, file) else { continue };
            let caps = runtime_caps(program, &intent, file);
            let span = (finding.span.start, finding.span.end);

            match finding.rule.name() {
                // ============================================================
                // PART A — S4: RefactorSignature (11 rules + N04)
                // ============================================================
                "too-many-positional" => {
                    let Some((fn_id, _)) = intent.function_at(program, file, finding.span) else { continue };
                    let func = program.function(fn_id);
                    // N04: closed class constructor positional params -> options object
                    if func.name.as_deref() == Some("constructor")
                        && let Some(class_name) = func.class.as_deref()
                    {
                        if is_closed_class(program, &intent, file, class_name) {
                            let user_files = class_user_files(program, &intent, file);
                            if let Some(cand) = sig_flow::refactor_constructor_to_options(&file_cx, span, class_name, &user_files)
                                && let Some(mv) = semantic_move(program, MoveKind::RefactorSignature, vec![aim], cand)
                            {
                                moves.push(mv);
                            }
                        }
                        continue;
                    }
                    if is_closed_rewritable(program, &intent, fn_id)
                        && seen_fn_sig.insert((fn_id, "opts"))
                        && let Some(callsites) = collect_callsites(program, fn_id)
                        && let Some(cand) = sig_flow::refactor_positional_to_options(
                            &file_cx,
                            (func.span.start, func.span.end),
                            &callsites,
                            0,
                            "too-many-positional-to-options",
                            "refactor",
                        )
                        && let Some(mv) = semantic_move(program, MoveKind::RefactorSignature, vec![aim], cand)
                    {
                        moves.push(mv);
                    }
                }
                "mixed-positional-options" => {
                    let Some((fn_id, _)) = intent.function_at(program, file, finding.span) else { continue };
                    if is_closed_rewritable(program, &intent, fn_id) && seen_fn_sig.insert((fn_id, "mixed")) {
                        let func = program.function(fn_id);
                        if let Some(callsites) = collect_callsites(program, fn_id)
                            && let Some(cand) =
                                sig_flow::refactor_mixed_positional_options(&file_cx, (func.span.start, func.span.end), &callsites)
                            && let Some(mv) = semantic_move(program, MoveKind::RefactorSignature, vec![aim], cand)
                        {
                            moves.push(mv);
                        }
                    }
                }
                "boolean-positional-args" => {
                    if let Some(target_fn) = resolve_call_target_at(program, file, finding.span) {
                        bool_args_by_fn.entry(target_fn).or_default().push(aim);
                    }
                }
                "stringly-typed-params" => {
                    let Some((fn_id, _)) = intent.function_at(program, file, finding.span) else { continue };
                    if is_closed_rewritable(program, &intent, fn_id) && seen_fn_sig.insert((fn_id, "opts")) {
                        let func = program.function(fn_id);
                        let start_idx = first_stringly_run_start(func).unwrap_or(0);
                        if let Some(callsites) = collect_callsites(program, fn_id)
                            && let Some(cand) = sig_flow::refactor_positional_to_options(
                                &file_cx,
                                (func.span.start, func.span.end),
                                &callsites,
                                start_idx,
                                "stringly-typed-to-options",
                                "convert stringly-typed parameters of",
                            )
                            && let Some(mv) = semantic_move(program, MoveKind::RefactorSignature, vec![aim], cand)
                        {
                            moves.push(mv);
                        }
                    }
                }
                "bolted-on-parameter" => {
                    let Some((fn_id, _)) = intent.function_at(program, file, finding.span) else { continue };
                    if is_closed_rewritable(program, &intent, fn_id) && seen_fn_sig.insert((fn_id, "opts")) {
                        let func = program.function(fn_id);
                        if let Some(callsites) = collect_callsites(program, fn_id)
                            && let Some(cand) = sig_flow::refactor_positional_to_options(
                                &file_cx,
                                (func.span.start, func.span.end),
                                &callsites,
                                0,
                                "bolted-on-to-options",
                                "group parameters of",
                            )
                            && let Some(mv) = semantic_move(program, MoveKind::RefactorSignature, vec![aim], cand)
                        {
                            moves.push(mv);
                        }
                    }
                }
                "data-clump" => {
                    if let Some(mv) = handle_data_clump(program, &intent, aim, file, finding) {
                        moves.push(mv);
                    }
                }
                "swapped-arguments" => {
                    if let Some(target_fn) = resolve_call_target_at(program, file, finding.span) {
                        let param_names: Vec<Option<String>> =
                            program.function(target_fn).params.iter().filter(|p| !p.rest).map(|p| p.name.clone()).collect();
                        if let Some(cand) = sig_flow::fix_swapped_arguments(&file_cx, span, &param_names)
                            && let Some(mv) = semantic_move(program, MoveKind::RefactorSignature, vec![aim], cand)
                        {
                            moves.push(mv);
                        }
                    }
                }
                "unused-result" => {
                    let Some((fn_id, fn_intent)) = intent.function_at(program, file, finding.span) else { continue };
                    if fn_intent.closed && fn_intent.all_callers_discard_return {
                        let func = program.function(fn_id);
                        if let Some(cand) = sig_flow::fix_unused_result(&file_cx, (func.span.start, func.span.end))
                            && let Some(mv) = semantic_move(program, MoveKind::RefactorSignature, vec![aim], cand)
                        {
                            moves.push(mv);
                        }
                    }
                }
                "flag-parameter" => {
                    let Some((fn_id, _)) = intent.function_at(program, file, finding.span) else { continue };
                    if is_closed_rewritable(program, &intent, fn_id) {
                        let func = program.function(fn_id);
                        if let Some(callsites) = collect_callsites(program, fn_id)
                            && !callsites.is_empty()
                        {
                            let caller_files = caller_file_slices(program, &callsites);
                            if let Some(cand) =
                                sig_flow::split_flag_parameter(&file_cx, (func.span.start, func.span.end), span, &callsites, &caller_files)
                                && let Some(mv) = semantic_move(program, MoveKind::RefactorSignature, vec![aim], cand)
                            {
                                moves.push(mv);
                            }
                        }
                    }
                }
                "deps-bag" => {
                    let Some((fn_id, fn_intent)) = intent.function_at(program, file, finding.span) else { continue };
                    let (_, fn_idx) = program.calls.functions[fn_id];
                    let Some(param_name) =
                        program.files[file].seams.deps_bags.iter().find(|b| b.function == fn_idx).map(|b| b.param.clone())
                    else {
                        continue;
                    };
                    let func = program.function(fn_id);
                    let (never_passed, all_pass) = analyze_deps_bag_callers(program, fn_id, fn_intent.closed, &param_name);
                    // Avoid `optionality-regression` on exported functions by only dropping `?`/`= {}` on private closed functions.
                    let can_require = all_pass && func.exported_as.is_empty();
                    if let Some(cand) =
                        sig_flow::fix_deps_bag(&file_cx, (func.span.start, func.span.end), &param_name, &never_passed, can_require)
                        && let Some(mv) = semantic_move(program, MoveKind::RefactorSignature, vec![aim], cand)
                    {
                        moves.push(mv);
                    }
                }
                "dto-strip" => {
                    if let Some(strip) = program.files[file].seams.dto_strips.iter().find(|s| s.span == finding.span) {
                        let kept: Vec<String> = strip
                            .source
                            .as_ref()
                            .and_then(|source_ref| resolve_type_ref(program, file, source_ref))
                            .map(|type_decl| {
                                type_decl.fields.iter().filter(|f| !strip.dropped.contains(&f.name)).map(|f| f.name.clone()).collect()
                            })
                            .unwrap_or_default();
                        let known_types = known_type_fields_in_scope(program, file);
                        if let Some(cand) = sig_flow::fix_dto_strip(&file_cx, span, &strip.dropped, &kept, &known_types)
                            && let Some(mv) = semantic_move(program, MoveKind::RefactorSignature, vec![aim], cand)
                        {
                            moves.push(mv);
                        }
                    }
                }

                // ============================================================
                // PART B — S6: ProtectMutation (9 rules + N17)
                // ============================================================
                "param-mutation" | "aliased-input-mutation" => {
                    let is_aliased = finding.rule.name() == "aliased-input-mutation";
                    let Some((fn_id, _)) = intent.function_at(program, file, finding.span) else { continue };
                    let func = program.function(fn_id);
                    let param_idx =
                        program.summaries.get(fn_id).and_then(|s| s.params.iter().position(|p| p.mutates.span == Some(finding.span)));
                    let fn_sp = (func.span.start, func.span.end);
                    for cand in sig_flow::fix_param_mutation(&file_cx, fn_sp, span, param_idx, caps, is_aliased) {
                        if let Some(mv) = semantic_move(program, MoveKind::ProtectMutation, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                    // N17: also check for shallow `{ ...meta }` snapshots mutated at nested depth in this function.
                    for cand in sig_flow::fix_nested_mutable_snapshot(&file_cx, fn_sp, caps) {
                        if let Some(mv) = semantic_move(program, MoveKind::ProtectMutation, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                }
                "unbound-method" => {
                    for cand in sig_flow::fix_unbound_method(&file_cx, span) {
                        if let Some(mv) = semantic_move(program, MoveKind::ProtectMutation, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                }
                "field-leak" => {
                    let facts = &program.files[file];
                    if let Some((idx, read)) = facts.member_reads.iter().enumerate().find(|(_, r)| r.span == finding.span)
                        && let Some((decl_file, type_idx)) = program.receiver_types[file][idx]
                        && matches!(program.files[decl_file].types[type_idx].kind, TypeKind::Class { .. })
                    {
                        field_leaks.entry((decl_file, type_idx, read.name.clone())).or_default().push((aim, file, span));
                    }
                }
                "imported-state-mutation" => {
                    if let Some((owner_file, specifier)) = resolve_imported_mutation_owner(program, file, finding)
                        && let Some(owner_cx) = make_file_cx(program, owner_file)
                    {
                        let sole_importer = !intent.module(owner_file).is_root && intent.module(owner_file).importers == [file];
                        if let Some(cand) = sig_flow::fix_imported_state_mutation(&file_cx, &owner_cx, span, &specifier, sole_importer)
                            && let Some(mv) = semantic_move(program, MoveKind::ProtectMutation, vec![aim], cand)
                        {
                            moves.push(mv);
                        }
                    }
                }
                "direct-state-or-prop-mutation" => {
                    let setter_span = finding
                        .trace
                        .iter()
                        .rev()
                        .find(|s| s.path == finding.path && s.note.contains("gets the same object"))
                        .map(|s| (s.span.start, s.span.end));
                    for cand in sig_flow::fix_direct_state_mutation(&file_cx, span, setter_span, caps) {
                        if let Some(mv) = semantic_move(program, MoveKind::ProtectMutation, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                }
                "shared-constant-mutation" => {
                    let const_span = finding
                        .trace
                        .iter()
                        .find(|s| s.path == finding.path && s.note.contains("shared literal"))
                        .map(|s| (s.span.start, s.span.end))
                        .or_else(|| {
                            finding
                                .witness
                                .iter()
                                .find(|w| w.path == finding.path && w.note.contains("shared literal"))
                                .map(|w| (w.span.start, w.span.end))
                        });
                    for cand in sig_flow::fix_shared_constant_mutation(&file_cx, span, const_span, caps) {
                        if let Some(mv) = semantic_move(program, MoveKind::ProtectMutation, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                }
                "leaky-seam" => {
                    if let Some(binding) =
                        program.files[file].seams.mutable_returns.iter().find(|r| r.span == finding.span).map(|r| r.binding.as_str())
                    {
                        let mut spans = vec![span];
                        for w in &finding.witness {
                            if w.path == finding.path && w.note.starts_with("also returns") {
                                spans.push((w.span.start, w.span.end));
                            }
                        }
                        if let Some(cand) = sig_flow::fix_leaky_seam(&file_cx, &spans, binding, caps)
                            && let Some(mv) = semantic_move(program, MoveKind::ProtectMutation, vec![aim], cand)
                        {
                            moves.push(mv);
                        }
                    }
                }
                "mutable-esm-export" => {
                    if !intent.module(file).is_root
                        && let Some(var_name) = program.files[file].exports.iter().find(|e| e.span == finding.span).map(|e| e.name.as_str())
                    {
                        let importers = importer_file_slices(program, &intent, file);
                        if !importers.is_empty()
                            && let Some(cand) = sig_flow::fix_mutable_esm_export(&file_cx, span, var_name, &importers)
                            && let Some(mv) = semantic_move(program, MoveKind::ProtectMutation, vec![aim], cand)
                        {
                            moves.push(mv);
                        }
                    }
                }

                // ============================================================
                // PART C — S10: FlattenControlFlow (7 rules)
                // ============================================================
                "callback-pyramid" => {
                    let enclosing_closed = intent.function_at(program, file, finding.span).is_some_and(|(_, fi)| fi.closed);
                    for cand in sig_flow::flatten_callback_pyramid(&file_cx, span, enclosing_closed) {
                        if let Some(mv) = semantic_move(program, MoveKind::FlattenControlFlow, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                }
                "cognitive-complexity" | "deep-nesting" | "complexity-regression" => {
                    let fn_span = intent
                        .function_at(program, file, finding.span)
                        .map(|(id, _)| {
                            let f = program.function(id);
                            (f.span.start, f.span.end)
                        })
                        .unwrap_or(span);
                    if seen_complexity.insert((file, fn_span.0, fn_span.1)) {
                        let strategy = match finding.rule.name() {
                            "deep-nesting" => "guard-clause-flatten-nesting",
                            "complexity-regression" => "guard-clause-flatten-regression",
                            _ => "guard-clause-flatten-complexity",
                        };
                        // Aim at all complexity/nesting findings on this same function.
                        let aims = collect_same_fn_flow_aims(cx, program, file, fn_span, aim);
                        for cand in sig_flow::flatten_complexity_or_nesting(&file_cx, fn_span, strategy) {
                            if let Some(mv) = semantic_move(program, MoveKind::FlattenControlFlow, aims.clone(), cand) {
                                moves.push(mv);
                            }
                        }
                    }
                }
                "long-condition" => {
                    for cand in sig_flow::split_long_condition(&file_cx, span) {
                        if let Some(mv) = semantic_move(program, MoveKind::FlattenControlFlow, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                }
                "control-flow-as-table" => {
                    for cand in sig_flow::convert_control_flow_to_table(&file_cx, span, caps) {
                        if let Some(mv) = semantic_move(program, MoveKind::FlattenControlFlow, vec![aim], cand) {
                            moves.push(mv);
                        }
                    }
                }
                "hotspot-function" => {
                    let aims = collect_same_fn_flow_aims(cx, program, file, span, aim);
                    for cand in sig_flow::flatten_hotspot_function(&file_cx, span, caps) {
                        if let Some(mv) = semantic_move(program, MoveKind::FlattenControlFlow, aims.clone(), cand) {
                            moves.push(mv);
                        }
                    }
                }
                _ => {}
            }
        }

        // Emit grouped `boolean-positional-args` signature refactors across all closed callsites.
        for (fn_id, aims) in bool_args_by_fn {
            if !is_closed_rewritable(program, &intent, fn_id) || !seen_fn_sig.insert((fn_id, "opts")) {
                continue;
            }
            let (def_file, _) = program.calls.functions[fn_id];
            let Some(def_cx) = make_file_cx(program, def_file) else { continue };
            let func = program.function(fn_id);
            let first_bool = func
                .params
                .iter()
                .position(|p| p.type_text.as_deref() == Some("boolean"))
                .filter(|&idx| func.params.len().saturating_sub(idx) >= 2)
                .unwrap_or(0);
            if let Some(callsites) = collect_callsites(program, fn_id)
                && let Some(cand) = sig_flow::refactor_positional_to_options(
                    &def_cx,
                    (func.span.start, func.span.end),
                    &callsites,
                    first_bool,
                    "boolean-positional-to-options",
                    "replace boolean positional parameters of",
                )
                && let Some(mv) = semantic_move(program, MoveKind::RefactorSignature, aims, cand)
            {
                moves.push(mv);
            }
        }

        // Emit grouped `field-leak` public getter + external read refactors.
        for ((decl_file, type_idx, member_name), items) in field_leaks {
            let Some(owner_cx) = make_file_cx(program, decl_file) else { continue };
            let class_decl = &program.files[decl_file].types[type_idx];
            let aims: Vec<usize> = items.iter().map(|(a, _, _)| *a).collect();
            let mut reads = Vec::with_capacity(items.len());
            let mut ok = true;
            for &(_, rfile, rspan) in &items {
                let path = &program.files[rfile].path;
                let Some(text) = program.snapshot.text(path) else {
                    ok = false;
                    break;
                };
                reads.push(CallSite { file: rfile, path, text, span: rspan });
            }
            if ok
                && let Some(cand) = sig_flow::fix_field_leak(&owner_cx, &member_name, (class_decl.span.start, class_decl.span.end), &reads)
                && let Some(mv) = semantic_move(program, MoveKind::ProtectMutation, aims, cand)
            {
                moves.push(mv);
            }
        }

        moves
    }
}

// ============================================================================
// Whole-program semantic query helpers (pure data, zero parser dependencies)
// ============================================================================

fn make_file_cx(program: &Program, file: FileId) -> Option<FileRewriteCx<'_>> {
    let facts = &program.files[file];
    let text = program.snapshot.text(&facts.path)?;
    Some(FileRewriteCx { file, path: &facts.path, text, facts })
}

/// Compute safe runtime capabilities intersecting `package.json` engines with `tsconfig.json` `lib`/`target`
/// so emitted edits never violate the environment blunder gate.
fn runtime_caps(program: &Program, intent: &IntentMap, file: FileId) -> RuntimeCaps {
    let rt = &intent.module(file).runtime;
    let ts_ed = tsconfig_edition(program, file);
    RuntimeCaps {
        es2023_array: rt.supports_es2023_immutable_array && ts_ed.is_none_or(|y| y >= 2023),
        structured_clone: rt.supports_structured_clone,
        object_has_own: rt.supports_object_has_own && ts_ed.is_none_or(|y| y >= 2022),
    }
}

fn tsconfig_edition(program: &Program, file: FileId) -> Option<u16> {
    let pkg = program.workspace.package_of(&program.files[file].path)?;
    let path = if pkg.dir.is_empty() { RepoPath::new("tsconfig.json") } else { RepoPath::new(format!("{}/tsconfig.json", pkg.dir)) };
    let options = program.snapshot.configs.options.get(&path)?;
    let parse_year = |name: &str| -> Option<u16> {
        let lower = name.to_ascii_lowercase();
        let ed = lower.split('.').next()?.strip_prefix("es")?;
        match ed {
            "next" => Some(u16::MAX),
            "3" | "5" => Some(2009),
            "6" => Some(2015),
            other => other.parse().ok(),
        }
    };
    let libs = options.get("lib").as_array().into_iter().flatten().filter_map(|l| l.as_str().and_then(parse_year));
    libs.max().or_else(|| options.get("target").as_str().and_then(parse_year))
}

/// True when a function's signature can be rewritten safely across the entire program:
/// closed frontier, never passed as a first-class value, not a JSX component, not a class method,
/// and every call site has zero spread arguments.
fn is_closed_rewritable(program: &Program, intent: &IntentMap, fn_id: FunctionId) -> bool {
    let fi = intent.function(fn_id);
    if !fi.closed {
        return false;
    }
    let func = program.function(fn_id);
    if func.used_as_value || func.class.is_some() || !program.demand.renders[fn_id].is_empty() {
        return false;
    }
    let callers = program.demand.callers.get(fn_id).map_or(&[][..], Vec::as_slice);
    callers.iter().all(|&(caller_id, call_idx)| program.function(caller_id).calls.get(call_idx).is_some_and(|c| !c.spreads))
}

fn collect_callsites(program: &Program, fn_id: FunctionId) -> Option<Vec<CallSite<'_>>> {
    let callers = program.demand.callers.get(fn_id)?;
    let mut out = Vec::with_capacity(callers.len());
    for &(caller_id, call_idx) in callers {
        let (file, _) = program.calls.functions[caller_id];
        let call = program.function(caller_id).calls.get(call_idx)?;
        if call.spreads {
            return None;
        }
        let path = &program.files[file].path;
        let text = program.snapshot.text(path)?;
        out.push(CallSite { file, path, text, span: (call.span.start, call.span.end) });
    }
    Some(out)
}

fn caller_file_slices<'a>(program: &'a Program, callsites: &[CallSite<'a>]) -> Vec<FileSlice<'a>> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for cs in callsites {
        if seen.insert(cs.file)
            && let Some(text) = program.snapshot.text(&program.files[cs.file].path)
        {
            out.push(FileSlice { file: cs.file, path: &program.files[cs.file].path, text });
        }
    }
    out
}

fn is_closed_class(program: &Program, intent: &IntentMap, file: FileId, class_name: &str) -> bool {
    let facts = &program.files[file];
    let Some((type_idx, ty)) =
        facts.types.iter().enumerate().find(|(_, t)| t.name == class_name && matches!(t.kind, TypeKind::Class { .. }))
    else {
        return false;
    };
    if !ty.extends.is_empty() || program.implementers.get(&(file, type_idx)).is_some_and(|v| !v.is_empty()) {
        return false;
    }
    if ty.exported_as.is_empty() {
        return true;
    }
    if intent.module(file).is_root {
        return false;
    }
    // Check no importer re-exports from a root.
    !intent
        .module(file)
        .importers
        .iter()
        .any(|&imp| intent.module(imp).is_root && program.files[imp].exports.iter().any(|e| e.name == class_name))
}

fn class_user_files<'a>(program: &'a Program, intent: &IntentMap, file: FileId) -> Vec<FileSlice<'a>> {
    let mut out = Vec::new();
    if let Some(text) = program.snapshot.text(&program.files[file].path) {
        out.push(FileSlice { file, path: &program.files[file].path, text });
    }
    for &imp in &intent.module(file).importers {
        if let Some(text) = program.snapshot.text(&program.files[imp].path) {
            out.push(FileSlice { file: imp, path: &program.files[imp].path, text });
        }
    }
    out
}

fn importer_file_slices<'a>(program: &'a Program, intent: &IntentMap, file: FileId) -> Vec<FileSlice<'a>> {
    intent
        .module(file)
        .importers
        .iter()
        .filter_map(|&imp| {
            let path = &program.files[imp].path;
            let text = program.snapshot.text(path)?;
            Some(FileSlice { file: imp, path, text })
        })
        .collect()
}

fn resolve_call_target_at(program: &Program, file: FileId, call_span: crate::finding::Span) -> Option<FunctionId> {
    let caller_id = program.function_at(&program.files[file].path, call_span)?;
    let caller = program.function(caller_id);
    let call_idx = caller.calls.iter().position(|c| c.span == call_span)?;
    program.calls.targets[caller_id][call_idx]
}

fn first_stringly_run_start(func: &crate::model::Function) -> Option<usize> {
    let kinds: Vec<Option<&str>> = func
        .params
        .iter()
        .map(|p| {
            if p.optional || p.rest || p.name.is_none() {
                return None;
            }
            match p.type_text.as_deref() {
                Some("string") => Some("string"),
                Some("number") => Some("number"),
                _ => None,
            }
        })
        .collect();
    (0..kinds.len().saturating_sub(2)).find(|&i| kinds[i].is_some() && kinds[i] == kinds[i + 1] && kinds[i] == kinds[i + 2])
}

fn handle_data_clump(
    program: &Program,
    intent: &IntentMap,
    aim: usize,
    first_file: FileId,
    finding: &crate::finding::Finding,
) -> Option<Move> {
    // Parse the three backtick-quoted parameter names from the rule's message: `` `a`, `b`, `c` travel together ... ``
    let head = finding.message.split(" travel together").next()?;
    let param_names: Vec<&str> = head.split(", ").map(|s| s.trim().trim_matches('`')).filter(|s| !s.is_empty()).collect();
    if param_names.len() != 3 {
        return None;
    }
    let mut fn_ids = Vec::new();
    let first_id = program.function_at(&program.files[first_file].path, finding.span)?;
    fn_ids.push(first_id);
    for w in &finding.witness {
        if let Some(id) = program.function_at(&w.path, w.span)
            && !fn_ids.contains(&id)
        {
            fn_ids.push(id);
        }
    }
    if fn_ids.len() < 3 || !fn_ids.iter().all(|&id| is_closed_rewritable(program, intent, id)) {
        return None;
    }
    let owner_path = &program.files[first_file].path;
    let mut members = Vec::with_capacity(fn_ids.len());
    for id in fn_ids {
        let (file, _) = program.calls.functions[id];
        let func = program.function(id);
        let path = &program.files[file].path;
        let text = program.snapshot.text(path)?;
        let callsites = collect_callsites(program, id)?;
        let import_from_owner = (file != first_file).then(|| intent.relative_import(program, file, owner_path));
        members.push(ClumpFn { file, path, text, fn_span: (func.span.start, func.span.end), callsites, import_from_owner });
    }
    let cand = sig_flow::refactor_data_clump(&members, &param_names)?;
    semantic_move(program, MoveKind::RefactorSignature, vec![aim], cand)
}

fn analyze_deps_bag_callers(program: &Program, fn_id: FunctionId, closed: bool, param_name: &str) -> (Vec<String>, bool) {
    if !closed {
        return (Vec::new(), false);
    }
    let func = program.function(fn_id);
    let Some(param_idx) =
        func.params.iter().position(|p| if param_name.starts_with('{') { p.name.is_none() } else { p.name.as_deref() == Some(param_name) })
    else {
        return (Vec::new(), false);
    };
    let callers = program.demand.callers.get(fn_id).map_or(&[][..], Vec::as_slice);
    if callers.is_empty() {
        return (Vec::new(), false);
    }
    let all_pass = callers.iter().all(|&(cid, cidx)| {
        let c = &program.function(cid).calls[cidx];
        !c.spreads && c.shapes.get(param_idx).is_some_and(|s| !matches!(s, ArgShape::Undefined))
    });

    // Collect all member keys passed across closed callers (only when every caller passes a closed object literal or omits).
    let (file, fn_idx) = program.calls.functions[fn_id];
    let bag_members: BTreeSet<String> = program.files[file]
        .seams
        .deps_bags
        .iter()
        .filter(|b| b.function == fn_idx && b.param == param_name)
        .map(|b| b.member.clone())
        .collect();
    let mut passed_keys: BTreeSet<String> = BTreeSet::new();
    let mut all_known = true;
    for &(cid, cidx) in callers {
        let c = &program.function(cid).calls[cidx];
        if c.spreads {
            all_known = false;
            break;
        }
        match c.shapes.get(param_idx) {
            None | Some(ArgShape::Undefined) => {}
            Some(ArgShape::Object { keys, open }) if !open => {
                passed_keys.extend(keys.iter().cloned());
            }
            _ => {
                all_known = false;
                break;
            }
        }
    }
    let never_passed = if all_known { bag_members.into_iter().filter(|m| !passed_keys.contains(m)).collect() } else { Vec::new() };
    (never_passed, all_pass)
}

fn resolve_type_ref<'a>(program: &'a Program, file: FileId, tref: &TypeRef) -> Option<&'a TypeDecl> {
    if let Some((imp_idx, exported_name)) = &tref.import {
        let target_file = program.imports.target(file, *imp_idx)?;
        return program.files[target_file].types.iter().find(|t| t.name == *exported_name || t.exported_as.contains(exported_name));
    }
    program.files[file].types.iter().find(|t| t.name == tref.name)
}

fn known_type_fields_in_scope(program: &Program, file: FileId) -> BTreeMap<String, Vec<String>> {
    let mut map = BTreeMap::new();
    for td in &program.files[file].types {
        if !td.fields.is_empty() {
            map.insert(td.name.clone(), td.fields.iter().map(|f| f.name.clone()).collect());
        }
    }
    for (imp_idx, target, _) in program.imports.of(file) {
        let imp = &program.files[file].imports[imp_idx];
        if let crate::model::Uses::Names(names) = &imp.uses {
            for u in names {
                if let Some(td) = program.files[target].types.iter().find(|t| t.name == u.name || t.exported_as.contains(&u.name))
                    && !td.fields.is_empty()
                {
                    map.entry(u.name.clone()).or_insert_with(|| td.fields.iter().map(|f| f.name.clone()).collect());
                }
            }
        }
    }
    map
}

fn resolve_imported_mutation_owner(program: &Program, file: FileId, finding: &crate::finding::Finding) -> Option<(FileId, String)> {
    // Message format: "this changes `<binding>`, which `<source>` owns"
    let after_which = finding.message.split("which `").nth(1)?;
    let specifier = after_which.split("` owns").next()?;
    let imp_idx = program.files[file].imports.iter().position(|i| i.specifier == specifier)?;
    let owner_file = program.imports.target(file, imp_idx)?;
    Some((owner_file, specifier.to_string()))
}

fn collect_same_fn_flow_aims(cx: &PlanCx, program: &Program, file: FileId, fn_span: (u32, u32), primary_aim: usize) -> Vec<usize> {
    let path = &program.files[file].path;
    let mut aims = BTreeSet::from([primary_aim]);
    for (i, r) in cx.reported.iter().enumerate() {
        if r.finding.path != *path {
            continue;
        }
        let s = r.finding.span;
        if s.start >= fn_span.0
            && s.end <= fn_span.1
            && matches!(
                r.finding.rule.name(),
                "cognitive-complexity"
                    | "deep-nesting"
                    | "complexity-regression"
                    | "long-condition"
                    | "control-flow-as-table"
                    | "callback-pyramid"
                    | "hotspot-function"
            )
        {
            aims.insert(i);
        }
    }
    aims.into_iter().collect()
}

#[cfg(test)]
mod tests {
    use super::RefactorSigMutationFlow;
    use crate::config::{Filters, Policy};
    use crate::plan::{Budget, Generator, MoveKind, PlanCx};
    use crate::snapshot::Snapshot;
    use crate::targets::Targets;

    const APP: (&str, &str) = ("package.json", r#"{ "name": "app", "private": true, "main": "src/main.ts", "type": "module" }"#);

    fn seed_moves(files: &[(&str, &str)]) -> (Vec<String>, Vec<crate::plan::Move>) {
        let mut all = vec![APP];
        all.extend_from_slice(files);
        let snapshot = Snapshot::from_texts(&all);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let analysis = crate::program::analyze(&snapshot, &policy).unwrap();
        let reported = crate::diff::full_scan(&analysis.program, analysis.findings, &policy);
        let targets = Targets { list: Vec::new(), of: vec![None; reported.len()], health: None };
        let cx =
            PlanCx { program: &analysis.program, policy: &policy, reported: &reported, targets: &targets, budget: Budget::unlimited() };
        let moves = RefactorSigMutationFlow.seeds(&cx);
        let rules = reported.iter().map(|r| r.finding.rule.name().to_string()).collect();
        (rules, moves)
    }

    #[test]
    fn seeds_signature_mutation_and_control_flow_moves() {
        let main = ("src/main.ts", "import { formatBox } from './helper'\nexport const run = () => formatBox('a', 'b', 'c', 'd', 'e')\n");
        let helper = (
            "src/helper.ts",
            "export function formatBox(a: string, b: string, c: string, d: string, e: string) {\n  return `${a}-${b}-${c}-${d}-${e}`\n}\n",
        );
        let (rules, moves) = seed_moves(&[main, helper]);
        assert!(rules.contains(&"too-many-positional".to_string()), "{rules:?}");
        assert!(moves.iter().any(|m| m.kind == MoveKind::RefactorSignature), "{moves:?}");
    }

    #[test]
    fn seeds_long_condition_and_control_flow_table_moves() {
        let main = (
            "src/main.ts",
            "export function check(a: boolean, b: boolean, c: boolean, d: boolean, e: boolean) {\n\
               if (a && b && c && d && e) {\n\
                 return 1\n\
               }\n\
               return 0\n\
             }\n\
             export function label(code: string): string {\n\
               if (code === 'a') return 'alpha'\n\
               else if (code === 'b') return 'beta'\n\
               else if (code === 'c') return 'gamma'\n\
               else if (code === 'd') return 'delta'\n\
               else if (code === 'e') return 'epsilon'\n\
               else if (code === 'f') return 'zeta'\n\
               else return 'other'\n\
             }\n",
        );
        let (rules, moves) = seed_moves(&[main]);
        assert!(rules.contains(&"long-condition".to_string()), "{rules:?}");
        assert!(rules.contains(&"control-flow-as-table".to_string()), "{rules:?}");
        assert!(moves.iter().filter(|m| m.kind == MoveKind::FlattenControlFlow).count() >= 2, "{moves:?}");
    }
}
