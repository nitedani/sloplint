//! Absent-consumer TypeScript regression synthesis (`--study consumers`).
//!
//! Compares exported public signatures between `base` and `head`, synthesizes minimal
//! downstream TypeScript consumers in increasing syntax size, checks them in batches
//! against the native type checker, and replays each winning witness in isolation.

use crate::front::oracle::consumer::{
    AssignabilityCheck, ConsumerDiagnostic, ExportedApi, SignatureInfo, check_bidirectional_assignability, check_virtual_consumers,
    check_virtual_consumers_with_paths, extract_exported_apis, is_import_or_env_error, is_semantic_type_error, relative_import_specifier,
};
use crate::model::{Liveness, Program, RepoPath};
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use xxhash_rust::xxh3::xxh3_128;

const MAX_CHANGED_EXPORTS: usize = 16;
const MAX_CANDIDATES_PER_EXPORT: usize = 128;
const BATCH_SIZE: usize = 32;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CandidateKind {
    DirectCall,
    ParamType,
    ReturnType,
    Wrapper,
    CallbackRef,
    ValueType,
}

#[derive(Debug, Clone)]
struct Candidate {
    id: String,
    kind: CandidateKind,
    label: String,
    cost: u32,
    param_index: Option<usize>,
    literal: Option<String>,
    code: String,
}

#[derive(Debug, Clone)]
struct Evaluated {
    candidate: Candidate,
    base_diags: Vec<ConsumerDiagnostic>,
    head_diags: Vec<ConsumerDiagnostic>,
}

impl Evaluated {
    fn base_ok(&self) -> bool {
        self.base_diags.is_empty()
    }

    fn head_ok(&self) -> bool {
        self.head_diags.is_empty()
    }

    fn has_invalid_head_error(&self) -> bool {
        self.head_diags.iter().any(|d| is_import_or_env_error(d.code))
    }

    fn is_regression(&self) -> bool {
        self.base_ok()
            && !self.head_ok()
            && !self.has_invalid_head_error()
            && self.head_diags.iter().any(|d| is_semantic_type_error(d.code))
    }

    fn primary_head_diag(&self) -> Option<&ConsumerDiagnostic> {
        self.head_diags.iter().find(|d| is_semantic_type_error(d.code)).or_else(|| self.head_diags.first())
    }
}

struct ChangedExport {
    id: String,
    base: ExportedApi,
    head: ExportedApi,
    import_specifier: String,
    extra_paths: Vec<(String, String)>,
}

/// Runs the Invisible Customer study comparing `base` and `head`.
/// Returns an empty list when `base` is absent (non-diff scan).
pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let Some(base) = base else { return Vec::new() };
    let changed = discover_changed_exports(base, head);
    if changed.is_empty() {
        return Vec::new();
    }

    let assign_inputs: Vec<(String, String, String)> = changed
        .iter()
        .map(|item| (item.id.clone(), relative_import_specifier(&item.head.entry_path), item.head.export_name.clone()))
        .collect();
    let assignability = check_bidirectional_assignability(base, head, &assign_inputs).unwrap_or_default();

    let mut cases = Vec::new();
    for item in &changed {
        let assign = assignability.get(&item.id).copied();
        if let Some(case) = synthesize_for_export(base, head, item, assign) {
            cases.push(case);
        }
    }
    cases
}

struct RankedExportPair {
    priority: u8,
    depth: usize,
    tie: String,
    base: ExportedApi,
    head: ExportedApi,
}

fn discover_changed_exports(base: &Program, head: &Program) -> Vec<ChangedExport> {
    let base_apis = extract_exported_apis(base);
    let head_apis = extract_exported_apis(head);

    // Group changed exports by canonical declaration `(decl_path, decl_name)` to avoid duplicates
    // across barrel files while preferring the most public entry specifier.
    let mut by_decl: BTreeMap<(RepoPath, String), RankedExportPair> = BTreeMap::new();
    for (key, head_api) in &head_apis {
        let Some(base_api) = base_apis.get(key) else { continue };
        if signatures_equal(&base_api.signatures, &head_api.signatures) {
            continue;
        }
        // Only exports exposed on a package entrypoint (or in a repo with no declared roots) can
        // break an absent downstream consumer; closed internal modules have all callers in-repo.
        if !head.roots.is_empty() && head_api.package_specifier.is_none() {
            let Some(entry_file) = head.file(&head_api.entry_path) else { continue };
            if !head.roots.contains(&entry_file) && !head.templated[entry_file] && head.liveness[entry_file] != Liveness::Unknown {
                continue;
            }
        }
        let decl_key = (head_api.decl_path.clone(), head_api.decl_name.clone());
        let priority = entry_priority(head_api);
        let depth = head_api.entry_path.as_str().matches('/').count();
        let tie = format!("{}:{}", head_api.entry_path, head_api.export_name);
        let replace = match by_decl.get(&decl_key) {
            None => true,
            Some(prev) => (priority, depth, &tie) < (prev.priority, prev.depth, &prev.tie),
        };
        if replace {
            by_decl.insert(decl_key, RankedExportPair { priority, depth, tie, base: base_api.clone(), head: head_api.clone() });
        }
    }

    let mut changed: Vec<ChangedExport> = by_decl
        .into_values()
        .map(|RankedExportPair { base: base_api, head: head_api, .. }| {
            let rel_import = relative_import_specifier(&head_api.entry_path);
            let (import_specifier, extra_paths) = match &head_api.package_specifier {
                Some(pkg_spec) => (pkg_spec.clone(), vec![(pkg_spec.clone(), head_api.entry_path.as_str().to_owned())]),
                None => (format!("./{rel_import}"), Vec::new()),
            };
            let id = format!("consumer:{}:{}", display_module(&head_api), head_api.export_name);
            ChangedExport { id, base: base_api, head: head_api, import_specifier, extra_paths }
        })
        .collect();
    changed.sort_by(|a, b| a.id.cmp(&b.id));
    changed.truncate(MAX_CHANGED_EXPORTS);
    changed
}

fn signatures_equal(a: &[SignatureInfo], b: &[SignatureInfo]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.text == y.text)
}

fn entry_priority(api: &ExportedApi) -> u8 {
    if api.package_specifier.is_some() {
        0
    } else if api.entry_path != api.decl_path {
        let name = api.entry_path.file_name();
        if name.starts_with("index.") { 1 } else { 2 }
    } else {
        3
    }
}

fn display_module(api: &ExportedApi) -> String {
    api.package_specifier.clone().unwrap_or_else(|| api.entry_path.as_str().to_owned())
}

fn synthesize_for_export(base: &Program, head: &Program, item: &ChangedExport, assign: Option<AssignabilityCheck>) -> Option<StudyCase> {
    let candidates = generate_candidates(item);
    if candidates.is_empty() {
        return None;
    }

    let mut evaluated = Vec::with_capacity(candidates.len());
    let mut batches = 0usize;
    for chunk in candidates.chunks(BATCH_SIZE) {
        batches += 1;
        let virtuals: Vec<(String, String)> =
            chunk.iter().enumerate().map(|(i, c)| (format!("__slopzero_consumer_{i}.ts"), c.code.clone())).collect();
        let base_res = run_consumer_check(base, &virtuals, &item.extra_paths).ok()?;
        let head_res = run_consumer_check(head, &virtuals, &item.extra_paths).ok()?;
        for (i, candidate) in chunk.iter().enumerate() {
            let key = format!("__slopzero_consumer_{i}.ts");
            evaluated.push(Evaluated {
                candidate: candidate.clone(),
                base_diags: base_res.get(&key).cloned().unwrap_or_default(),
                head_diags: head_res.get(&key).cloned().unwrap_or_default(),
            });
        }
    }

    let winner_idx = evaluated
        .iter()
        .enumerate()
        .filter(|(_, ev)| ev.is_regression())
        .min_by_key(|(idx, ev)| (ev.candidate.cost, *idx))
        .map(|(idx, _)| idx)?;

    // Replay the winning consumer alone to confirm isolation against both snapshots.
    let winner = &evaluated[winner_idx];
    let replay_file = vec![("__slopzero_replay.ts".to_string(), winner.candidate.code.clone())];
    let replay_base = run_consumer_check(base, &replay_file, &item.extra_paths).ok()?;
    let replay_head = run_consumer_check(head, &replay_file, &item.extra_paths).ok()?;
    let replay_ev = Evaluated {
        candidate: winner.candidate.clone(),
        base_diags: replay_base.get("__slopzero_replay.ts").cloned().unwrap_or_default(),
        head_diags: replay_head.get("__slopzero_replay.ts").cloned().unwrap_or_default(),
    };
    if !replay_ev.is_regression() {
        return None;
    }

    Some(build_study_case(base, head, item, assign, &evaluated, &replay_ev, batches))
}

fn run_consumer_check(
    program: &Program,
    virtuals: &[(String, String)],
    extra_paths: &[(String, String)],
) -> Result<BTreeMap<String, Vec<ConsumerDiagnostic>>, String> {
    if extra_paths.is_empty() {
        check_virtual_consumers(program, virtuals)
    } else {
        check_virtual_consumers_with_paths(program, virtuals, extra_paths)
    }
}

fn generate_candidates(item: &ChangedExport) -> Vec<Candidate> {
    let mut out = Vec::new();
    let mut seen_code = BTreeSet::new();
    let mut push = |candidate: Candidate| {
        if out.len() < MAX_CANDIDATES_PER_EXPORT && seen_code.insert(candidate.code.clone()) {
            out.push(candidate);
        }
    };

    let (import_line, binding) = consumer_import(&item.head.export_name, &item.head.decl_name, &item.import_specifier);

    if !item.base.is_callable && !item.head.is_callable {
        let mut literals = Vec::new();
        for sig in item.base.signatures.iter().chain(&item.head.signatures) {
            for lit in &sig.return_literals {
                push_unique(&mut literals, lit.clone());
            }
        }
        for (i, lit) in literals.into_iter().enumerate() {
            let code = format!("{import_line}\nconst _v: typeof {binding} = {lit}\n");
            push(Candidate {
                id: format!("value-{i}"),
                kind: CandidateKind::ValueType,
                label: format!("Assign {lit}"),
                cost: 20,
                param_index: None,
                literal: Some(lit),
                code,
            });
        }
        return out;
    }

    let param_samples = collect_param_samples(&item.base.signatures, &item.head.signatures);
    let tuple_samples = collect_tuple_samples(&item.base.signatures, &item.head.signatures);
    let (min_req, max_arity) = arity_bounds(&item.base.signatures, &item.head.signatures);

    // 1. Direct call checks (cost 10..15).
    if min_req == 0 {
        let code = format!("{import_line}\n{binding}()\n");
        push(Candidate {
            id: "direct-0".into(),
            kind: CandidateKind::DirectCall,
            label: "Call directly".into(),
            cost: 10,
            param_index: None,
            literal: None,
            code,
        });
    }
    if let Some(p0_lits) = param_samples.first()
        && let Some(tail_args) = required_tail_args(min_req, &param_samples)
    {
        for (i, lit) in p0_lits.iter().enumerate() {
            let args = join_call_args(lit, &tail_args);
            let code = format!("{import_line}\n{binding}({args})\n");
            push(Candidate {
                id: format!("direct-p0-{i}"),
                kind: CandidateKind::DirectCall,
                label: "Call directly".into(),
                cost: 10,
                param_index: Some(0),
                literal: Some(lit.clone()),
                code,
            });
        }
    }
    if max_arity >= 2
        && let (Some(p0_first), Some(p1_lits)) = (param_samples.first().and_then(|s| s.first()), param_samples.get(1))
    {
        for (i, lit1) in p1_lits.iter().take(6).enumerate() {
            let code = format!("{import_line}\n{binding}({p0_first}, {lit1})\n");
            push(Candidate {
                id: format!("direct-p1-{i}"),
                kind: CandidateKind::DirectCall,
                label: "Call directly (2 args)".into(),
                cost: 12,
                param_index: Some(1),
                literal: Some(lit1.clone()),
                code,
            });
        }
    }

    // 2. Parameter type projections `Parameters<typeof fn>[i]` (cost 20..25).
    for (p_idx, lits) in param_samples.iter().enumerate().take(2) {
        for (i, lit) in lits.iter().enumerate() {
            let code = format!("{import_line}\nconst _p{p_idx}: Parameters<typeof {binding}>[{p_idx}] = {lit}\n");
            push(Candidate {
                id: format!("param-{p_idx}-{i}"),
                kind: CandidateKind::ParamType,
                label: format!("Parameters<typeof {binding}>[{p_idx}]"),
                cost: 20 + p_idx as u32,
                param_index: Some(p_idx),
                literal: Some(lit.clone()),
                code,
            });
        }
    }
    for (elem_idx, elem_lits) in tuple_samples.iter().enumerate().take(3) {
        for (i, lit) in elem_lits.iter().take(4).enumerate() {
            let code = format!("{import_line}\nconst _t{elem_idx}: Parameters<typeof {binding}>[0][{elem_idx}] = {lit}\n");
            push(Candidate {
                id: format!("tuple-0-{elem_idx}-{i}"),
                kind: CandidateKind::ParamType,
                label: format!("Parameters<typeof {binding}>[0][{elem_idx}]"),
                cost: 24,
                param_index: Some(0),
                literal: Some(lit.clone()),
                code,
            });
        }
    }

    // 3. ReturnType consumers (cost 30..35).
    let mut return_lits = Vec::new();
    for sig in item.base.signatures.iter().chain(&item.head.signatures) {
        for lit in &sig.return_literals {
            push_unique(&mut return_lits, lit.clone());
        }
    }
    for (i, lit) in return_lits.into_iter().take(6).enumerate() {
        let code = format!("{import_line}\nconst _r: ReturnType<typeof {binding}> = {lit}\n");
        push(Candidate {
            id: format!("ret-lit-{i}"),
            kind: CandidateKind::ReturnType,
            label: format!("ReturnType<typeof {binding}>"),
            cost: 30,
            param_index: None,
            literal: Some(lit),
            code,
        });
    }
    if let Some(base_ret) = item.base.signatures.last().and_then(|s| s.return_type.as_deref())
        && is_builtin_self_contained_type(base_ret)
    {
        let code = format!("{import_line}\ndeclare const _ret: ReturnType<typeof {binding}>\nconst _expected: {base_ret} = _ret\n");
        push(Candidate {
            id: "ret-assign".into(),
            kind: CandidateKind::ReturnType,
            label: format!("ReturnType<typeof {binding}> assignability"),
            cost: 32,
            param_index: None,
            literal: None,
            code,
        });
    }

    // 4. Contextual wrapper consumers forwarding `Parameters<typeof fn>` (cost 40).
    if let Some(p0_lits) = param_samples.first()
        && let Some(tail_args) = required_tail_args(min_req, &param_samples)
    {
        for (i, lit) in p0_lits.iter().take(8).enumerate() {
            let args = join_call_args(lit, &tail_args);
            let code =
                format!("{import_line}\nconst _wrap = (...args: Parameters<typeof {binding}>) => {binding}(...args)\n_wrap({args})\n");
            push(Candidate {
                id: format!("wrap-{i}"),
                kind: CandidateKind::Wrapper,
                label: "Wrap this function".into(),
                cost: 40,
                param_index: Some(0),
                literal: Some(lit.clone()),
                code,
            });
        }
    }

    // 5. Contextual function-reference / callback consumers (cost 50).
    if let Some(p0_lits) = param_samples.first() {
        for (i, lit) in p0_lits.iter().take(6).enumerate() {
            let code = format!("{import_line}\nconst _ref: (arg: {lit}) => ReturnType<typeof {binding}> = {binding}\n");
            push(Candidate {
                id: format!("callback-ref-{i}"),
                kind: CandidateKind::CallbackRef,
                label: "Function callback reference".into(),
                cost: 50,
                param_index: Some(0),
                literal: Some(lit.clone()),
                code,
            });
        }
    }

    out
}

fn consumer_import(export_name: &str, decl_name: &str, specifier: &str) -> (String, String) {
    if export_name == "default" {
        let local = if is_safe_ident(decl_name) && decl_name != "default" { decl_name.to_owned() } else { "targetFn".to_owned() };
        (format!("import {local} from \"{specifier}\""), local)
    } else if is_safe_ident(export_name) {
        (format!("import {{ {export_name} }} from \"{specifier}\""), export_name.to_owned())
    } else {
        (format!("import {{ {export_name} as targetFn }} from \"{specifier}\""), "targetFn".to_owned())
    }
}

fn is_safe_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else { return false };
    if !(first.is_ascii_alphabetic() || first == '_' || first == '$') {
        return false;
    }
    if !chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$') {
        return false;
    }
    !matches!(
        s,
        "default" | "function" | "const" | "let" | "var" | "return" | "class" | "import" | "export" | "type" | "new" | "void" | "delete"
    )
}

fn is_builtin_self_contained_type(ty: &str) -> bool {
    let trimmed = ty.trim();
    if trimmed.is_empty() || trimmed.len() > 80 {
        return false;
    }
    trimmed.split('|').all(|part| {
        let p = part.trim();
        matches!(p, "string" | "number" | "boolean" | "void" | "null" | "undefined" | "never" | "unknown" | "Error" | "bigint" | "symbol")
            || (p.starts_with('"') && p.ends_with('"') && p.len() >= 2)
            || (p.starts_with('\'') && p.ends_with('\'') && p.len() >= 2)
            || p.parse::<i64>().is_ok()
    })
}

fn collect_param_samples(base_sigs: &[SignatureInfo], head_sigs: &[SignatureInfo]) -> Vec<Vec<String>> {
    let max_params = base_sigs.iter().chain(head_sigs).map(|s| s.params.len()).max().unwrap_or(0);
    let mut per_pos: Vec<Vec<String>> = vec![Vec::new(); max_params];
    for sig in base_sigs.iter().chain(head_sigs) {
        for (i, param) in sig.params.iter().enumerate() {
            for lit in &param.sample_literals {
                push_unique(&mut per_pos[i], lit.clone());
            }
        }
    }
    per_pos
}

fn collect_tuple_samples(base_sigs: &[SignatureInfo], head_sigs: &[SignatureInfo]) -> Vec<Vec<String>> {
    let max_elems = base_sigs.iter().chain(head_sigs).filter_map(|s| s.params.first()).map(|p| p.tuple_elements.len()).max().unwrap_or(0);
    let mut per_elem: Vec<Vec<String>> = vec![Vec::new(); max_elems];
    for sig in base_sigs.iter().chain(head_sigs) {
        if let Some(p0) = sig.params.first() {
            for (i, elems) in p0.tuple_elements.iter().enumerate() {
                for lit in elems {
                    push_unique(&mut per_elem[i], lit.clone());
                }
            }
        }
    }
    per_elem
}

fn arity_bounds(base_sigs: &[SignatureInfo], head_sigs: &[SignatureInfo]) -> (usize, usize) {
    let mut min_req = usize::MAX;
    let mut max_arity = 0usize;
    for sig in base_sigs.iter().chain(head_sigs) {
        let req = sig.params.iter().filter(|p| !p.optional && !p.rest).count();
        min_req = min_req.min(req);
        max_arity = max_arity.max(sig.params.len());
    }
    if min_req == usize::MAX {
        min_req = 0;
    }
    (min_req, max_arity)
}

fn push_unique(out: &mut Vec<String>, val: String) {
    if !out.contains(&val) {
        out.push(val);
    }
}

fn required_tail_args(min_req: usize, param_samples: &[Vec<String>]) -> Option<Vec<String>> {
    if min_req <= 1 {
        return Some(Vec::new());
    }
    let tail: Vec<String> = (1..min_req).filter_map(|i| param_samples.get(i).and_then(|s| s.first()).cloned()).collect();
    (tail.len() == min_req - 1).then_some(tail)
}

fn join_call_args(first: &str, tail: &[String]) -> String {
    if tail.is_empty() {
        first.to_owned()
    } else {
        std::iter::once(first).chain(tail.iter().map(String::as_str)).collect::<Vec<_>>().join(", ")
    }
}

fn build_study_case(
    base: &Program,
    head: &Program,
    item: &ChangedExport,
    assign: Option<AssignabilityCheck>,
    evaluated: &[Evaluated],
    winner: &Evaluated,
    batches: usize,
) -> StudyCase {
    let primary_diag = winner.primary_head_diag().expect("regression has at least one semantic diagnostic");
    let diag_code = format!("TS{}", primary_diag.code);
    let consumer_lines = winner.candidate.code.lines().count();
    let mutually_assignable = assign.and_then(AssignabilityCheck::mutually_assignable);

    let direct_evals: Vec<&Evaluated> = evaluated.iter().filter(|e| e.candidate.kind == CandidateKind::DirectCall).collect();
    let direct_total = direct_evals.len();
    let direct_unchanged = direct_evals.iter().filter(|e| e.base_ok() && e.head_ok()).count();

    let headline = match mutually_assignable {
        Some(true) => format!(
            "Synthesized a {consumer_lines}-line consumer that fails on head ({diag_code}) even though old and new `{}` are mutually assignable",
            item.head.export_name
        ),
        Some(false) => format!(
            "Synthesized a {consumer_lines}-line consumer that fails on head ({diag_code}); old and new `{}` are not mutually assignable",
            item.head.export_name
        ),
        None => format!("Synthesized a {consumer_lines}-line consumer that fails on head ({diag_code}) for `{}`", item.head.export_name),
    };

    let assign_label = match mutually_assignable {
        Some(true) => "yes",
        Some(false) => "no",
        None => "unknown",
    };

    let mut summary_metrics = vec![
        ("Mutually assignable".to_string(), assign_label.to_string()),
        ("Direct calls unchanged".to_string(), format!("{direct_unchanged}/{direct_total}")),
        ("Breaking consumer".to_string(), diag_code.clone()),
    ];

    let mut observations = Vec::new();
    match mutually_assignable {
        Some(true) => observations.push(format!("Old and new `{}` assign to each other in both directions.", item.head.export_name)),
        Some(false) => observations.push(format!("Direct assignability between old and new `{}` also fails.", item.head.export_name)),
        None => {}
    }
    if direct_total > 0 {
        observations.push(format!("{direct_unchanged}/{direct_total} sampled direct calls compile cleanly on both base and head."));
    }

    // Summarize lost/gained values for `Parameters<typeof fn>[0]` when probed.
    let p0_evals: Vec<&Evaluated> =
        evaluated.iter().filter(|e| e.candidate.kind == CandidateKind::ParamType && e.candidate.param_index == Some(0)).collect();
    let lost_p0: Vec<&str> = p0_evals.iter().filter(|e| e.is_regression()).filter_map(|e| e.candidate.literal.as_deref()).collect();
    let gained_p0: Vec<&str> =
        p0_evals.iter().filter(|e| !e.base_ok() && e.head_ok()).filter_map(|e| e.candidate.literal.as_deref()).collect();
    if !lost_p0.is_empty() {
        let mut msg = format!("Parameters<typeof {}>[0] lost: {}", item.head.export_name, lost_p0.join(", "));
        if !gained_p0.is_empty() {
            msg.push_str(&format!("; gained in sample: {}", gained_p0.join(", ")));
        }
        msg.push('.');
        observations.push(msg);
        summary_metrics.push(("Lost parameter literals".to_string(), lost_p0.join(" ")));
    }
    observations.push(format!("Head fails with {diag_code}: {}", primary_diag.message));

    // Build interactive scenarios (matching `studyOps.buildConsumersLab` in `src/output/report.js`)
    // and matching `StudyAlternative` entries for text rendering.
    let mut scenarios_json = Vec::new();
    let mut alternatives = Vec::new();

    // Scenario 1: Passing direct call (if one exists on the same literal as the winner, prefer it!).
    let matching_direct = direct_evals
        .iter()
        .copied()
        .find(|e| e.base_ok() && e.head_ok() && e.candidate.literal == winner.candidate.literal)
        .or_else(|| direct_evals.iter().copied().find(|e| e.base_ok() && e.head_ok()));
    if let Some(dir) = matching_direct {
        scenarios_json.push(scenario_json(
            "direct-call",
            "Call directly",
            false,
            dir,
            "Direct call compiles cleanly on both base and head.",
        ));
        alternatives.push(StudyAlternative {
            id: "direct-call".into(),
            label: "Call directly".into(),
            summary: "Compiles cleanly on both base and head".into(),
            outcome: vec!["Base: OK".into(), "Head: OK".into()],
            code: Some(dir.candidate.code.trim_end().to_owned()),
            highlight: None,
            breaks: false,
        });
    }

    // Scenario 2: Winning minimal breaking consumer (selected by default!).
    let winner_note = if mutually_assignable == Some(true) {
        "Passes on base and fails on head despite mutual assignability of the exported signatures."
    } else {
        "Passes on base and fails on head under strict TypeScript checking."
    };
    scenarios_json.push(scenario_json(&winner.candidate.id, &winner.candidate.label, true, winner, winner_note));
    alternatives.push(StudyAlternative {
        id: winner.candidate.id.clone(),
        label: winner.candidate.label.clone(),
        summary: format!("Base OK, head fails with {diag_code}"),
        outcome: vec!["Base: OK".into(), format!("Head: {diag_code}: {}", primary_diag.message)],
        code: Some(winner.candidate.code.trim_end().to_owned()),
        highlight: Some(diag_code.clone()),
        breaks: true,
    });

    // Scenario 3: Wrapper consumer (`Wrap this function`) when distinct from the winner.
    if winner.candidate.kind != CandidateKind::Wrapper {
        let wrap = evaluated
            .iter()
            .find(|e| e.candidate.kind == CandidateKind::Wrapper && e.is_regression() && e.candidate.literal == winner.candidate.literal)
            .or_else(|| evaluated.iter().find(|e| e.candidate.kind == CandidateKind::Wrapper && e.is_regression()));
        if let Some(w) = wrap {
            let w_diag = w.primary_head_diag();
            let w_code = w_diag.map_or_else(|| diag_code.clone(), |d| format!("TS{}", d.code));
            scenarios_json.push(scenario_json(
                "wrap-fn",
                "Wrap this function",
                false,
                w,
                "A forwarding wrapper using Parameters<typeof fn> breaks on head with the same argument.",
            ));
            alternatives.push(StudyAlternative {
                id: "wrap-fn".into(),
                label: "Wrap this function".into(),
                summary: format!("Base OK, head fails with {w_code}"),
                outcome: vec![
                    "Base: OK".into(),
                    w_diag.map_or_else(|| format!("Head: {w_code}"), |d| format!("Head: TS{}: {}", d.code, d.message)),
                ],
                code: Some(w.candidate.code.trim_end().to_owned()),
                highlight: Some(w_code),
                breaks: true,
            });
        }
    }

    let mut sites = vec![StudySite {
        path: item.head.decl_path.as_str().to_owned(),
        line: item.head.line,
        column: item.head.column,
        label: format!("declared `{}`", item.head.decl_name),
        excerpt: item.head.decl_excerpt.clone(),
    }];
    if item.head.entry_path != item.head.decl_path {
        let (reexport_excerpt, _) = consumer_import(&item.head.export_name, &item.head.decl_name, &item.import_specifier);
        sites.push(StudySite {
            path: item.head.entry_path.as_str().to_owned(),
            line: 1,
            column: 1,
            label: format!("re-exported as `{}`", item.head.export_name),
            excerpt: reexport_excerpt,
        });
    }

    let mut source_digests = Vec::new();
    let push_digest = |list: &mut Vec<(String, String)>, path: &RepoPath| {
        let base_h = base.snapshot.text(path).map_or(0, |t| xxh3_128(t.as_bytes()));
        let head_h = head.snapshot.text(path).map_or(0, |t| xxh3_128(t.as_bytes()));
        list.push((path.as_str().to_owned(), format!("xxh3:{base_h:032x}->{head_h:032x}")));
    };
    push_digest(&mut source_digests, &item.head.decl_path);
    if item.head.entry_path != item.head.decl_path {
        push_digest(&mut source_digests, &item.head.entry_path);
    }

    let interactive = json!({
        "kind": "consumers",
        "base_label": format!("Base ({})", item.base.decl_path),
        "head_label": format!("Head ({})", item.head.decl_path),
        "base_code": item.base.decl_excerpt,
        "head_code": item.head.decl_excerpt,
        "scenarios": scenarios_json,
    });

    StudyCase {
        study: "consumers".into(),
        id: item.id.clone(),
        title: format!("{} · {}", display_module(&item.head), item.head.export_name),
        headline,
        status: StudyStatus::Witness,
        scope: "source declarations · strict native TypeScript 7.1 checker".into(),
        assumptions: vec![
            "Strict TypeScript compilation against snapshot declarations and bundled lib.".into(),
            "Possible downstream consumer; count of affected real callers is unknown.".into(),
        ],
        source_digests,
        sites,
        summary_metrics,
        input: winner.candidate.code.trim_end().to_owned(),
        observations,
        alternatives,
        interactive: Some(interactive),
        coverage: format!(
            "checked {} synthesized consumers across {} {}; isolated replay confirmed",
            evaluated.len(),
            batches,
            if batches == 1 { "batch" } else { "batches" }
        ),
        unknown_reason: None,
    }
}

fn scenario_json(id: &str, label: &str, is_default: bool, ev: &Evaluated, note: &str) -> serde_json::Value {
    let base_ok = ev.base_ok();
    let head_ok = ev.head_ok();
    let base_status =
        if base_ok { "OK".to_string() } else { ev.base_diags.first().map_or_else(|| "ERR".into(), |d| format!("TS{}", d.code)) };
    let head_diag = ev.primary_head_diag();
    let head_status = if head_ok { "OK".to_string() } else { head_diag.map_or_else(|| "ERR".into(), |d| format!("TS{}", d.code)) };
    let diagnostic = if head_ok { String::new() } else { head_diag.map_or_else(String::new, |d| format!("TS{}: {}", d.code, d.message)) };
    json!({
        "id": id,
        "label": label,
        "default": is_default,
        "base_ok": base_ok,
        "head_ok": head_ok,
        "base_status": base_status,
        "head_status": head_status,
        "diagnostic": diagnostic,
        "note": note,
        "consumer_code": ev.candidate.code.trim_end(),
    })
}
