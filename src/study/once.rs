//! Pure Rust Explicit-Stack Reentrant One-Shot Callback Prover (`--study once`).
//!
//! Operates 100% on the parser-free `OnceProgramIr` extracted by `src/front/study_once.rs`.
//! For each one-shot watcher/listener wrapper joined to its reactive effect/scheduler loop,
//! explores the exact finite bounded history space using an explicit call stack:
//! - Initial reactive value `0`; first external write in `{1, 2}` (`2` choices)
//! - Outer callback executes `0..=4` synchronous writes over `{0, 1, 2}` (`1 + 3 + 9 + 27 + 81 = 121` scripts)
//! - Outer callback completes normally or throws (`x 2` -> `484` histories total), followed by a
//!   post-unwind external write guaranteed to differ from the latest store value
//! - Explicit stack tracks `claimed`, `active`, `oldValue`, `storeValue`, pending `finally` frames,
//!   and invocation count (`<= 2` nested entries, `<= 4` internal writes, `<= 2,048` distinct states).

use crate::front::study_once::{self, CleanupTiming, OnceCandidateIr, OnceSite, PreCalloutClaim};
use crate::model::Program;
use crate::study::{StudyCase, StudySite, StudyStatus};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_NESTED_ENTRIES: usize = 2;
pub const MAX_INNER_WRITES: usize = 4;
pub const VALUE_DOMAIN: u8 = 3;
/// Exact history count: 2 first writes * (1 + 3 + 9 + 27 + 81) scripts * 2 completion modes = 484.
pub const TOTAL_HISTORIES: usize = 484;
pub const MAX_STATES: usize = 2_048;
const MAX_CASES: usize = 64;

// ---------------------------------------------------------------------------
// Pure Rust Explicit-Stack Reentrancy Prover
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompletionMode {
    Normal,
    Throw,
}

impl CompletionMode {
    pub fn label(self) -> &'static str {
        match self {
            Self::Normal => "normal return",
            Self::Throw => "throw",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OnceWitness {
    pub first_write: u8,
    pub inner_writes: Vec<u8>,
    pub completion: CompletionMode,
    pub trace_values: Vec<u8>,
    pub invocations: usize,
    pub post_cleanup_fired: bool,
    pub leaked_active_on_throw: bool,
    pub steps: Vec<String>,
}

impl OnceWitness {
    pub fn value_arrow_chain(&self) -> String {
        self.trace_values.iter().map(u8::to_string).collect::<Vec<_>>().join(" -> ")
    }

    pub fn summary_line(&self) -> String {
        if self.invocations > 1 {
            let first_inner = self.inner_writes.iter().copied().find(|&w| w != self.first_write).unwrap_or(0);
            format!(
                "write {} -> enter callback #1 -> inner write {} -> reenter callback #2 (before finally cleanup; completion: {}; trace: {})",
                self.first_write,
                first_inner,
                self.completion.label(),
                self.value_arrow_chain(),
            )
        } else if self.post_cleanup_fired {
            format!(
                "write {} -> callback #1 ({}) -> cleanup skipped -> post-unwind write re-fires callback #2 (trace: {})",
                self.first_write,
                self.completion.label(),
                self.value_arrow_chain(),
            )
        } else {
            format!(
                "write {} -> callback #1 ({}) -> active flag leaked after unwind (trace: {})",
                self.first_write,
                self.completion.label(),
                self.value_arrow_chain(),
            )
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OnceProof {
    pub total_histories: usize,
    pub duplicate_total: usize,
    pub duplicate_normal: usize,
    pub duplicate_throwing: usize,
    pub controls_total: usize,
    pub controls_clean: usize,
    pub post_cleanup_fires: usize,
    pub cleanup_leaks_on_throw: usize,
    pub states_explored: usize,
    pub shortest_witness: Option<OnceWitness>,
    pub shortest_throwing_witness: Option<OnceWitness>,
}

impl OnceProof {
    pub fn has_bug(&self) -> bool {
        self.duplicate_total > 0 || self.post_cleanup_fires > 0 || self.cleanup_leaks_on_throw > 0
    }
}

#[derive(Debug, Clone, Copy)]
struct OnceModel {
    cleanup_timing: CleanupTiming,
    pre_callout_claims: bool,
    has_change_comparison: bool,
    updates_old_value_before_callout: bool,
    scheduler_blocks_reentrancy: bool,
}

impl OnceModel {
    fn from_candidate(cand: &OnceCandidateIr) -> Result<Self, String> {
        if !cand.blocking_reasons.is_empty() {
            return Err(cand.blocking_reasons.join("; "));
        }
        if let PreCalloutClaim::Opaque { ref flag_name, ref reason } = cand.pre_callout_claim {
            return Err(format!("opaque pre-callout claim `{flag_name}`: {reason}"));
        }
        if !cand.scheduler_route.is_sync_enabled() {
            return Err(cand.scheduler_route.label());
        }
        let pre_callout_claims = matches!(cand.pre_callout_claim, PreCalloutClaim::SetsBlockingAndChecked { .. });
        let scheduler_blocks_reentrancy = cand.effect_holds_scheduler_reentrancy_lock
            || !cand.running_guard_cleared_before_callout
            || !cand.notified_guard_cleared_before_trigger;
        Ok(Self {
            cleanup_timing: cand.cleanup_timing,
            pre_callout_claims,
            has_change_comparison: cand.has_change_comparison,
            updates_old_value_before_callout: cand.updates_old_value_before_callout,
            scheduler_blocks_reentrancy,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct StackStateKey {
    store_value: u8,
    old_value: u8,
    active: bool,
    claimed: bool,
    depth: usize,
    pending_finally: usize,
    remaining_writes: usize,
}

#[derive(Debug, Clone, Copy)]
enum StackFrame {
    ExternalWrite(u8),
    OuterBoundary,
    ExitCall { post_old_value: Option<u8> },
    FinallyStop,
    NormalOnlyStop,
    Throw,
    Write(u8),
}

#[derive(Debug, Clone)]
struct HistoryOutcome {
    invocations: usize,
    post_cleanup_fired: bool,
    leaked_active_on_throw: bool,
    trace_values: Vec<u8>,
    steps: Vec<String>,
}

pub fn prove_candidate(cand: &OnceCandidateIr) -> Result<OnceProof, String> {
    let model = OnceModel::from_candidate(cand)?;
    let mut visited_states: BTreeSet<StackStateKey> = BTreeSet::new();

    let mut total_histories = 0usize;
    let mut duplicate_normal = 0usize;
    let mut duplicate_throwing = 0usize;
    let mut controls_total = 0usize;
    let mut controls_clean = 0usize;
    let mut post_cleanup_fires = 0usize;
    let mut cleanup_leaks_on_throw = 0usize;
    let mut shortest_witness: Option<OnceWitness> = None;
    let mut shortest_throwing_witness: Option<OnceWitness> = None;

    for len in 0..=MAX_INNER_WRITES {
        let num_scripts = usize::from(VALUE_DOMAIN).pow(len as u32);
        for first in 1..VALUE_DOMAIN {
            for code in 0..num_scripts {
                let script = decode_script(code, len);
                let is_control = script.iter().all(|&w| w == first);
                for completion in [CompletionMode::Normal, CompletionMode::Throw] {
                    let outcome = simulate_history(&model, first, &script, completion, &mut visited_states)?;
                    total_histories += 1;

                    let has_duplicate = outcome.invocations > 1;
                    let is_failure = has_duplicate || outcome.post_cleanup_fired || outcome.leaked_active_on_throw;

                    if is_control {
                        controls_total += 1;
                        if !is_failure {
                            controls_clean += 1;
                        }
                    }
                    if has_duplicate {
                        match completion {
                            CompletionMode::Normal => duplicate_normal += 1,
                            CompletionMode::Throw => duplicate_throwing += 1,
                        }
                    }
                    if outcome.post_cleanup_fired {
                        post_cleanup_fires += 1;
                    }
                    if outcome.leaked_active_on_throw {
                        cleanup_leaks_on_throw += 1;
                    }

                    if is_failure {
                        let make_witness = || OnceWitness {
                            first_write: first,
                            inner_writes: script.clone(),
                            completion,
                            trace_values: outcome.trace_values.clone(),
                            invocations: outcome.invocations,
                            post_cleanup_fired: outcome.post_cleanup_fired,
                            leaked_active_on_throw: outcome.leaked_active_on_throw,
                            steps: outcome.steps.clone(),
                        };
                        if shortest_witness.is_none() {
                            shortest_witness = Some(make_witness());
                        }
                        if completion == CompletionMode::Throw && shortest_throwing_witness.is_none() {
                            shortest_throwing_witness = Some(make_witness());
                        }
                    }
                }
            }
        }
    }

    Ok(OnceProof {
        total_histories,
        duplicate_total: duplicate_normal + duplicate_throwing,
        duplicate_normal,
        duplicate_throwing,
        controls_total,
        controls_clean,
        post_cleanup_fires,
        cleanup_leaks_on_throw,
        states_explored: visited_states.len(),
        shortest_witness,
        shortest_throwing_witness,
    })
}

fn decode_script(code: usize, len: usize) -> Vec<u8> {
    let base = usize::from(VALUE_DOMAIN);
    let mut script = Vec::with_capacity(len);
    for j in (0..len).rev() {
        let digit = (code / base.pow(j as u32)) % base;
        script.push(digit as u8);
    }
    script
}

fn simulate_history(
    model: &OnceModel,
    first: u8,
    script: &[u8],
    completion: CompletionMode,
    visited: &mut BTreeSet<StackStateKey>,
) -> Result<HistoryOutcome, String> {
    let mut store_value: u8 = 0;
    let mut old_value: u8 = 0;
    let mut active = true;
    let mut claimed = false;
    let mut invocations = 0usize;
    let mut depth = 0usize;
    let mut pending_finally = 0usize;
    let mut remaining_writes = script.len();
    let mut post_cleanup_fired = false;

    let mut trace_values = vec![0u8];
    let mut steps = vec!["init: store=0, oldValue=0, active=true, claimed=false".to_string()];

    let post_write = (script.last().copied().unwrap_or(first) + 1) % VALUE_DOMAIN;
    let mut stack = vec![StackFrame::ExternalWrite(post_write), StackFrame::OuterBoundary, StackFrame::Write(first)];

    while let Some(frame) = stack.pop() {
        let key = StackStateKey { store_value, old_value, active, claimed, depth, pending_finally, remaining_writes };
        visited.insert(key);
        if visited.len() > MAX_STATES {
            return Err(format!("explicit-stack exploration exceeded {MAX_STATES} state bound"));
        }

        match frame {
            StackFrame::Write(v) | StackFrame::ExternalWrite(v) => {
                let is_external = matches!(frame, StackFrame::ExternalWrite(_));
                let source_changed = store_value != v;
                store_value = v;
                if !is_external {
                    trace_values.push(v);
                    if invocations >= 1 && remaining_writes > 0 {
                        remaining_writes -= 1;
                    }
                }

                let comparison_changed = if model.has_change_comparison { v != old_value } else { true };
                let triggers = source_changed && comparison_changed;
                let blocked_by_scheduler_lock = model.scheduler_blocks_reentrancy && depth > 0;

                if triggers && active && !claimed && !blocked_by_scheduler_lock && depth < MAX_NESTED_ENTRIES {
                    if is_external {
                        post_cleanup_fired = true;
                        invocations += 1;
                        steps.push(format!("post-unwind external write {v}: fired callback #{invocations} (active still true)"));
                        continue;
                    }

                    if model.updates_old_value_before_callout {
                        old_value = v;
                    }
                    if model.pre_callout_claims {
                        claimed = true;
                    }
                    if model.cleanup_timing == CleanupTiming::PreCalloutStop {
                        active = false;
                    }

                    invocations += 1;
                    depth += 1;
                    let kind = if invocations == 1 { "enter" } else { "reenter" };
                    steps.push(format!(
                        "write {v} -> {kind} callback #{invocations} (oldValue={old_value}, active={active}, claimed={claimed}, pending_finally={pending_finally})"
                    ));

                    let post_old = (!model.updates_old_value_before_callout).then_some(v);
                    stack.push(StackFrame::ExitCall { post_old_value: post_old });
                    match model.cleanup_timing {
                        CleanupTiming::PostCalloutFinally => {
                            stack.push(StackFrame::FinallyStop);
                            pending_finally += 1;
                        }
                        CleanupTiming::PostCalloutUnprotected => {
                            stack.push(StackFrame::NormalOnlyStop);
                        }
                        CleanupTiming::PreCalloutStop => {}
                    }

                    if invocations == 1 {
                        if completion == CompletionMode::Throw {
                            stack.push(StackFrame::Throw);
                        }
                        for &item in script.iter().rev() {
                            stack.push(StackFrame::Write(item));
                        }
                    }
                } else if !is_external {
                    steps.push(format!("write {v}: no entry (changed={triggers}, active={active}, claimed={claimed}, depth={depth})"));
                }
            }
            StackFrame::Throw => {
                steps.push("outer callback throws -> unwinding stack".to_string());
                while let Some(top) = stack.pop() {
                    match top {
                        StackFrame::FinallyStop => {
                            active = false;
                            pending_finally = pending_finally.saturating_sub(1);
                            steps.push("finally cleanup ran during unwind: active=false".to_string());
                        }
                        StackFrame::NormalOnlyStop => {
                            steps.push("unprotected post-callout cleanup skipped on throw".to_string());
                        }
                        StackFrame::ExitCall { .. } => {
                            depth = depth.saturating_sub(1);
                        }
                        StackFrame::OuterBoundary => break,
                        _ => {}
                    }
                }
            }
            StackFrame::FinallyStop => {
                active = false;
                pending_finally = pending_finally.saturating_sub(1);
                steps.push(format!("finally cleanup ran: active=false (pending_finally={pending_finally})"));
            }
            StackFrame::NormalOnlyStop => {
                active = false;
                steps.push("post-callout cleanup ran: active=false".to_string());
            }
            StackFrame::ExitCall { post_old_value } => {
                if let Some(ov) = post_old_value {
                    old_value = ov;
                }
                depth = depth.saturating_sub(1);
            }
            StackFrame::OuterBoundary => {}
        }
    }

    let leaked_active_on_throw = completion == CompletionMode::Throw && active;
    Ok(HistoryOutcome { invocations, post_cleanup_fired, leaked_active_on_throw, trace_values, steps })
}

fn replay_witness(cand: &OnceCandidateIr, witness: &OnceWitness) -> Option<HistoryOutcome> {
    let model = OnceModel::from_candidate(cand).ok()?;
    let mut visited = BTreeSet::new();
    simulate_history(&model, witness.first_write, &witness.inner_writes, witness.completion, &mut visited).ok()
}

// ---------------------------------------------------------------------------
// Top-Level Study Entry Point & `--diff` Contrast
// ---------------------------------------------------------------------------

type BaseCandEntry<'a> = (&'a OnceCandidateIr, Result<OnceProof, String>);

pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let head_ir = study_once::extract_program(head);
    let base_ir = base.map(study_once::extract_program);

    let mut base_by_full: BTreeMap<(String, String, String, String), BaseCandEntry<'_>> = BTreeMap::new();
    let mut base_by_reg: BTreeMap<(String, String), BaseCandEntry<'_>> = BTreeMap::new();
    let mut base_by_names: BTreeMap<(String, String), BaseCandEntry<'_>> = BTreeMap::new();
    let mut single_base: Option<BaseCandEntry<'_>> = None;

    if let Some(ref b_ir) = base_ir {
        for bc in &b_ir.candidates {
            let res = prove_candidate(bc);
            base_by_full.insert(
                (bc.wrapper_path.clone(), bc.registration_name.clone(), bc.effect_path.clone(), bc.effect_class_name.clone()),
                (bc, res.clone()),
            );
            base_by_reg.entry((bc.wrapper_path.clone(), bc.registration_name.clone())).or_insert((bc, res.clone()));
            base_by_names.entry((bc.registration_name.clone(), bc.effect_class_name.clone())).or_insert((bc, res.clone()));
            if b_ir.candidates.len() == 1 {
                single_base = Some((bc, res));
            }
        }
    }

    let mut used_ids = BTreeSet::new();
    let mut cases = Vec::new();
    for cand in head_ir.candidates.iter().take(MAX_CASES) {
        let fallback_single = if head_ir.candidates.len() == 1 { single_base.as_ref() } else { None };
        let base_match = base_by_full
            .get(&(cand.wrapper_path.clone(), cand.registration_name.clone(), cand.effect_path.clone(), cand.effect_class_name.clone()))
            .or_else(|| base_by_reg.get(&(cand.wrapper_path.clone(), cand.registration_name.clone())))
            .or_else(|| base_by_names.get(&(cand.registration_name.clone(), cand.effect_class_name.clone())))
            .or(fallback_single);
        cases.push(build_case(cand, base.is_some(), base_match, &mut used_ids));
    }

    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

fn build_case(
    cand: &OnceCandidateIr,
    has_base: bool,
    base_match: Option<&BaseCandEntry<'_>>,
    used_ids: &mut BTreeSet<String>,
) -> StudyCase {
    let base_id = format!("once:{}:{}:{}", cand.wrapper_path, cand.registration_name, cand.wrapper_cb_name);
    let mut id = base_id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{base_id}-{suffix}");
        suffix += 1;
    }

    let title = format!("Reentrant one-shot callback: `{}` -> `{}` (`{}`)", cand.registration_name, cand.job_name, cand.effect_class_name);
    let sites = collect_sites(&cand.sites);

    match prove_candidate(cand) {
        Err(reason) => build_unknown_case(id, title, cand, reason, sites),
        Ok(proof) => build_proved_case(id, title, cand, &proof, has_base, base_match, sites),
    }
}

fn build_proved_case(
    id: String,
    title: String,
    cand: &OnceCandidateIr,
    proof: &OnceProof,
    has_base: bool,
    base_match: Option<&BaseCandEntry<'_>>,
    sites: Vec<StudySite>,
) -> StudyCase {
    let status = if proof.has_bug() { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };
    let (diff_note, replay_notes) = compute_diff_contrast(has_base, base_match, cand, proof);

    let headline = if proof.has_bug() {
        let w_desc = proof
            .shortest_witness
            .as_ref()
            .map_or_else(|| "reentrant duplicate invocation".to_string(), |w| format!("change {}", w.value_arrow_chain()));
        format!(
            "`{}` allows {}/{} duplicate one-shot invocations ({} normal + {} throwing; {}/{} controls clean, {} post-cleanup fires; shortest witness: {}).",
            cand.registration_name,
            proof.duplicate_total,
            proof.total_histories,
            proof.duplicate_normal,
            proof.duplicate_throwing,
            proof.controls_clean,
            proof.controls_total,
            proof.post_cleanup_fires,
            w_desc,
        )
    } else {
        format!(
            "`{}` enforces at-most-one callback invocation across all {}/{} histories (0 normal, 0 throwing duplicates; {}/{} controls clean, 0 post-cleanup fires).",
            cand.registration_name, proof.total_histories, proof.total_histories, proof.controls_clean, proof.controls_total,
        )
    };

    let mut summary_metrics = vec![
        ("Duplicate invocations".to_string(), format!("{}/{}", proof.duplicate_total, proof.total_histories)),
        ("Normal / throwing duplicates".to_string(), format!("{} / {}", proof.duplicate_normal, proof.duplicate_throwing)),
        ("Controls clean".to_string(), format!("{}/{}", proof.controls_clean, proof.controls_total)),
        ("Post-cleanup fires".to_string(), proof.post_cleanup_fires.to_string()),
        ("Protection".to_string(), cand.protection_summary()),
        ("Scheduler route".to_string(), cand.scheduler_route.label()),
        ("States explored".to_string(), format!("{}/{}", proof.states_explored, MAX_STATES)),
    ];
    if proof.cleanup_leaks_on_throw > 0 {
        summary_metrics.push(("Cleanup leaks on throw".to_string(), proof.cleanup_leaks_on_throw.to_string()));
    }
    if let Some(ref note) = diff_note {
        summary_metrics.push(("Diff contrast".to_string(), note.clone()));
    }

    let input = proof.shortest_witness.as_ref().map_or_else(
        || {
            format!(
                "all {TOTAL_HISTORIES} histories (first write in {{1, 2}}, 0..={MAX_INNER_WRITES} inner writes over {{0, 1, 2}}, normal & throwing completion + post-unwind write)"
            )
        },
        OnceWitness::summary_line,
    );

    let mut observations = Vec::new();
    if let Some(ref w) = proof.shortest_witness {
        observations.push(format!("Shortest witness: {}.", w.summary_line()));
        observations.push(format!("Explicit stack trace: {}.", w.steps.join(" | ")));
    }
    if let Some(ref tw) = proof.shortest_throwing_witness
        && proof.shortest_witness.as_ref().is_none_or(|w| w.completion != CompletionMode::Throw)
    {
        observations.push(format!("Shortest throwing witness: {}.", tw.summary_line()));
    }
    observations.push(format!(
        "History breakdown ({} total = 2 first writes x 121 inner scripts x 2 completions): {} duplicates ({} normal + {} throwing), {}/{} controls clean, {} post-cleanup fires, {} cleanup leaks on throw, {}/{MAX_STATES} states explored.",
        proof.total_histories,
        proof.duplicate_total,
        proof.duplicate_normal,
        proof.duplicate_throwing,
        proof.controls_clean,
        proof.controls_total,
        proof.post_cleanup_fires,
        proof.cleanup_leaks_on_throw,
        proof.states_explored,
    ));
    observations.push(format!(
        "Joined one-shot pipeline: `{}` wraps `{}` -> `{}` via `{}` ({}); protection: {}; old-value updated before callout: {}; active checked on reentry: {}.",
        cand.registration_name,
        cand.saved_cb_name,
        cand.job_name,
        cand.effect_class_name,
        cand.scheduler_route.label(),
        cand.protection_summary(),
        cand.updates_old_value_before_callout,
        cand.active_checked_on_reentry,
    ));
    if let Some(ref note) = diff_note {
        observations.push(format!("Diff contrast vs base: {note}."));
    }
    observations.extend(replay_notes);

    let assumptions = vec![
        "Single reactive scalar source initialized to 0 with value domain {0, 1, 2}; first external write is in {1, 2}."
            .to_string(),
        "Outer one-shot callback performs 0..=4 synchronous writes over {0, 1, 2} and then returns normally or throws; nested callbacks return immediately."
            .to_string(),
        "Default synchronous scheduler route is active; running/notified effect flags are cleared prior to user callout as extracted from the effect module."
            .to_string(),
    ];

    let coverage = format!(
        "exhaustive explicit-stack exploration across {} histories (<= {MAX_NESTED_ENTRIES} nested entries, <= {MAX_INNER_WRITES} inner writes, {}/{MAX_STATES} states)",
        proof.total_histories, proof.states_explored
    );

    StudyCase {
        study: "once".to_string(),
        id,
        title,
        headline,
        status,
        scope: format!(
            "<= {MAX_NESTED_ENTRIES} nested entries · <= {MAX_INNER_WRITES} inner writes over {{0, 1, 2}} · {TOTAL_HISTORIES} histories · <= {MAX_STATES} states"
        ),
        assumptions,
        source_digests: cand.source_digests.clone(),
        sites,
        summary_metrics,
        input,
        observations,
        alternatives: Vec::new(),
        interactive: None,
        coverage,
        unknown_reason: None,
    }
}

fn build_unknown_case(id: String, title: String, cand: &OnceCandidateIr, reason: String, sites: Vec<StudySite>) -> StudyCase {
    StudyCase {
        study: "once".to_string(),
        id,
        title,
        headline: format!("Reentrant one-shot callback proof for `{}` is unknown: {reason}.", cand.registration_name),
        status: StudyStatus::Unknown,
        scope: format!(
            "<= {MAX_NESTED_ENTRIES} nested entries · <= {MAX_INNER_WRITES} inner writes over {{0, 1, 2}} · {TOTAL_HISTORIES} histories · <= {MAX_STATES} states"
        ),
        assumptions: vec![
            "Soundness requires a resolved synchronous scheduler/feedback edge, statically evaluable claim/cleanup logic, no async cleanup, and no dynamic handler replacement."
                .to_string(),
        ],
        source_digests: cand.source_digests.clone(),
        sites,
        summary_metrics: vec![
            ("Status".to_string(), "unknown".to_string()),
            ("Protection".to_string(), cand.protection_summary()),
            ("Scheduler route".to_string(), cand.scheduler_route.label()),
        ],
        input: String::new(),
        observations: vec![format!("Reentrant one-shot callback proof blocked: {reason}.")],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "unknown (soundness precondition unsatisfied)".to_string(),
        unknown_reason: Some(reason),
    }
}

fn compute_diff_contrast(
    has_base: bool,
    base_match: Option<&BaseCandEntry<'_>>,
    head_cand: &OnceCandidateIr,
    head_proof: &OnceProof,
) -> (Option<String>, Vec<String>) {
    if !has_base {
        return (None, Vec::new());
    }
    let Some((base_cand, base_res)) = base_match else {
        return (
            Some(format!(
                "new in head ({}/{} duplicates: {} normal + {} throwing)",
                head_proof.duplicate_total, head_proof.total_histories, head_proof.duplicate_normal, head_proof.duplicate_throwing,
            )),
            Vec::new(),
        );
    };
    let Ok(base_proof) = base_res else {
        return (
            Some(format!(
                "base unknown -> head ({}/{} duplicates: {} normal + {} throwing)",
                head_proof.duplicate_total, head_proof.total_histories, head_proof.duplicate_normal, head_proof.duplicate_throwing,
            )),
            Vec::new(),
        );
    };

    let mut replays = Vec::new();
    match (base_proof.has_bug(), head_proof.has_bug()) {
        (true, false) => {
            let note = format!(
                "resolved: {}/{} -> 0/{} duplicate invocations ({} normal + {} throwing -> 0)",
                base_proof.duplicate_total,
                base_proof.total_histories,
                head_proof.total_histories,
                base_proof.duplicate_normal,
                base_proof.duplicate_throwing,
            );
            if let Some(ref bw) = base_proof.shortest_witness
                && let Some(head_outcome) = replay_witness(head_cand, bw)
            {
                replays.push(format!(
                    "Witness replay on trace {} ({}): base invoked {}x, head invoked {}x (post-cleanup fired: {}).",
                    bw.value_arrow_chain(),
                    bw.completion.label(),
                    bw.invocations,
                    head_outcome.invocations,
                    head_outcome.post_cleanup_fired,
                ));
            }
            (Some(note), replays)
        }
        (false, true) => {
            let note = format!(
                "regression: 0/{} -> {}/{} duplicate invocations ({} normal + {} throwing)",
                base_proof.total_histories,
                head_proof.duplicate_total,
                head_proof.total_histories,
                head_proof.duplicate_normal,
                head_proof.duplicate_throwing,
            );
            if let Some(ref hw) = head_proof.shortest_witness
                && let Some(base_outcome) = replay_witness(base_cand, hw)
            {
                replays.push(format!(
                    "Witness replay on trace {} ({}): base invoked {}x, head invoked {}x (post-cleanup fired: {}).",
                    hw.value_arrow_chain(),
                    hw.completion.label(),
                    base_outcome.invocations,
                    hw.invocations,
                    hw.post_cleanup_fired,
                ));
            }
            (Some(note), replays)
        }
        (true, true) => (
            Some(format!(
                "still broken: {}/{} -> {}/{} duplicate invocations",
                base_proof.duplicate_total, base_proof.total_histories, head_proof.duplicate_total, head_proof.total_histories,
            )),
            replays,
        ),
        (false, false) => (Some(format!("clean in both base and head (0/{} duplicates)", head_proof.total_histories)), replays),
    }
}

fn collect_sites(raw: &[OnceSite]) -> Vec<StudySite> {
    let mut out = Vec::with_capacity(raw.len());
    let mut seen = BTreeSet::new();
    for s in raw {
        let key = (s.path.clone(), s.line, s.column, s.label.clone());
        if seen.insert(key) {
            out.push(StudySite {
                path: s.path.clone(),
                line: s.line,
                column: s.column,
                label: s.label.clone(),
                excerpt: s.excerpt.clone(),
            });
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Unit Tests (Pure Rust Explicit-Stack Prover Oracles)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::front::study_once::{ClaimCheckLocation, SchedulerRoute};

    fn base_candidate(cleanup_timing: CleanupTiming, pre_callout_claim: PreCalloutClaim) -> OnceCandidateIr {
        OnceCandidateIr {
            wrapper_path: "src/watch.ts".to_string(),
            effect_path: "src/effect.ts".to_string(),
            registration_name: "watch".to_string(),
            wrapper_cb_name: "cb".to_string(),
            saved_cb_name: "_cb".to_string(),
            effect_var_name: "effect".to_string(),
            effect_class_name: "ReactiveEffect".to_string(),
            job_name: "job".to_string(),
            cleanup_timing,
            pre_callout_claim,
            scheduler_route: SchedulerRoute::SyncDefaultBranch,
            has_change_comparison: true,
            updates_old_value_before_callout: true,
            running_guard_cleared_before_callout: true,
            notified_guard_cleared_before_trigger: true,
            effect_holds_scheduler_reentrancy_lock: false,
            active_checked_on_reentry: true,
            blocking_reasons: Vec::new(),
            sites: Vec::new(),
            source_digests: Vec::new(),
        }
    }

    #[test]
    fn post_callout_finally_only_proves_exact_464_of_484_duplicates() {
        let cand = base_candidate(CleanupTiming::PostCalloutFinally, PreCalloutClaim::None);
        let proof = prove_candidate(&cand).expect("must prove");
        assert_eq!(proof.total_histories, 484);
        assert_eq!(proof.duplicate_total, 464);
        assert_eq!(proof.duplicate_normal, 232);
        assert_eq!(proof.duplicate_throwing, 232);
        assert_eq!(proof.controls_total, 20);
        assert_eq!(proof.controls_clean, 20);
        assert_eq!(proof.post_cleanup_fires, 0);
        assert_eq!(proof.cleanup_leaks_on_throw, 0);
        assert!(proof.states_explored <= MAX_STATES);

        let w = proof.shortest_witness.as_ref().expect("shortest witness");
        assert_eq!(w.first_write, 1);
        assert_eq!(w.inner_writes, vec![0]);
        assert_eq!(w.trace_values, vec![0, 1, 0]);
        assert_eq!(w.invocations, 2);
        assert_eq!(w.completion, CompletionMode::Normal);
    }

    #[test]
    fn pre_callout_claim_and_pre_callout_stop_prove_zero_duplicates() {
        let claim_cand = base_candidate(
            CleanupTiming::PostCalloutFinally,
            PreCalloutClaim::SetsBlockingAndChecked {
                flag_name: "onceCallbackInvoked".to_string(),
                checked_at: ClaimCheckLocation::JobEntrance,
            },
        );
        let claim_proof = prove_candidate(&claim_cand).expect("must prove");
        assert_eq!(claim_proof.total_histories, 484);
        assert_eq!(claim_proof.duplicate_total, 0);
        assert_eq!(claim_proof.duplicate_normal, 0);
        assert_eq!(claim_proof.duplicate_throwing, 0);
        assert_eq!(claim_proof.controls_clean, 20);
        assert_eq!(claim_proof.post_cleanup_fires, 0);
        assert!(!claim_proof.has_bug());

        let stop_cand = base_candidate(CleanupTiming::PreCalloutStop, PreCalloutClaim::None);
        let stop_proof = prove_candidate(&stop_cand).expect("must prove");
        assert_eq!(stop_proof.duplicate_total, 0);
        assert_eq!(stop_proof.controls_clean, 20);
        assert!(!stop_proof.has_bug());
    }

    #[test]
    fn broken_claim_mutation_restores_exact_464_of_484() {
        let broken = base_candidate(
            CleanupTiming::PostCalloutFinally,
            PreCalloutClaim::SetsNonBlockingBroken { flag_name: "onceCallbackInvoked".to_string(), assigned_expr: "false".to_string() },
        );
        let proof = prove_candidate(&broken).expect("must prove");
        assert_eq!(proof.duplicate_total, 464);
        assert_eq!(proof.duplicate_normal, 232);
        assert_eq!(proof.duplicate_throwing, 232);
    }

    #[test]
    fn unprotected_post_callout_stop_leaks_on_throw_and_fires_post_unwind() {
        let unprotected = base_candidate(CleanupTiming::PostCalloutUnprotected, PreCalloutClaim::None);
        let proof = prove_candidate(&unprotected).expect("must prove");
        assert_eq!(proof.duplicate_normal, 232);
        // 232 reentrant throwing histories + 10 throwing controls whose skipped stop() fires on post-unwind write.
        assert_eq!(proof.duplicate_throwing, 242);
        assert_eq!(proof.post_cleanup_fires, 10);
        assert_eq!(proof.cleanup_leaks_on_throw, 10);
        assert_eq!(proof.controls_clean, 10);
    }

    #[test]
    fn async_only_scheduler_returns_unknown() {
        let mut cand = base_candidate(CleanupTiming::PostCalloutFinally, PreCalloutClaim::None);
        cand.scheduler_route = SchedulerRoute::AsyncOnly { mechanism: "queueMicrotask".to_string() };
        assert!(prove_candidate(&cand).is_err());
    }
}
