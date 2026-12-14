//! Pure Rust Dual-Machine Concurrent Scope Ownership & Predecessor-Chain Prover
//! (`--study scopes`).
//!
//! Replays all `4! × 4! = 576` out-of-order `(entry_order, exit_order)` schedules across
//! 4 concurrent scopes `{A, B, C, D}` over root parent `P` (plus `24` LIFO controls and
//! a nested re-entry control), registers a synthetic cleanup callback after every exit,
//! stops every scope, and compares actual vs specification disposal ownership.

use crate::front::study_scopes::{self, ExitStrategy, RefCountKind, ScopeProtocolIr, ScopeSite, StorageKind};
use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

const MAX_CASES: usize = 32;
const ROOT_PARENT: usize = 4;
const TOTAL_SCHEDULES: usize = 576;
const TOTAL_STEPS: usize = 2_304;
const TOTAL_LIFO_CONTROLS: usize = 24;

const SCOPE_LABELS: [&str; 5] = ["A", "B", "C", "D", "P"];

const PREDECESSOR_SPLICE_SNIPPET: &str = "if (activeScope === this) {\n  activeScope = this.prevScope\n} else {\n  let current = activeScope\n  while (current) {\n    if (current.prevScope === this) {\n      current.prevScope = this.prevScope\n      break\n    }\n    current = current.prevScope\n  }\n}\nthis.prevScope = undefined";

const ARRAY_SPLICE_SNIPPET: &str = "const idx = scopeStack.lastIndexOf(this)\nif (idx !== -1) {\n  scopeStack.splice(idx, 1)\n}\nactiveScope = scopeStack[scopeStack.length - 1]";

fn scope_name(id: Option<usize>) -> &'static str {
    match id {
        Some(i) if i < SCOPE_LABELS.len() => SCOPE_LABELS[i],
        _ => "undefined",
    }
}

// ---------------------------------------------------------------------------
// Dual-Machine Simulator (Reference Spec vs Extracted Implementation)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct ScopeModel {
    storage: StorageKind,
    strategy: ExitStrategy,
    ref_counted: RefCountKind,
    clears_prev_on_exit: bool,
}

impl ScopeModel {
    fn from_ir(proto: &ScopeProtocolIr) -> Self {
        Self {
            storage: proto.storage,
            strategy: proto.exit_strategy.clone(),
            ref_counted: proto.ref_counted,
            clears_prev_on_exit: proto.clears_prev_on_exit,
        }
    }
}

#[derive(Debug, Clone)]
struct SpecMachine {
    live: Vec<usize>,
    counts: [u32; 5],
}

impl SpecMachine {
    fn new() -> Self {
        let mut counts = [0u32; 5];
        counts[ROOT_PARENT] = 1;
        Self { live: vec![ROOT_PARENT], counts }
    }

    fn enter(&mut self, scope: usize) {
        if self.counts[scope] == 0 {
            self.live.push(scope);
        }
        self.counts[scope] += 1;
    }

    fn exit(&mut self, scope: usize) {
        if self.counts[scope] == 0 {
            return;
        }
        self.counts[scope] -= 1;
        if self.counts[scope] == 0
            && let Some(pos) = self.live.iter().position(|&x| x == scope)
        {
            self.live.remove(pos);
        }
    }

    fn current(&self) -> Option<usize> {
        self.live.last().copied()
    }
}

#[derive(Debug, Clone)]
struct ImplMachine {
    active: Option<usize>,
    prev: [Option<usize>; 5],
    stack: Vec<usize>,
    counts: [u32; 5],
    cleanups: [Vec<usize>; 5],
    orphaned: Vec<usize>,
}

impl ImplMachine {
    fn new() -> Self {
        let mut counts = [0u32; 5];
        counts[ROOT_PARENT] = 1;
        Self {
            active: Some(ROOT_PARENT),
            prev: [None; 5],
            stack: vec![ROOT_PARENT],
            counts,
            cleanups: Default::default(),
            orphaned: Vec::new(),
        }
    }

    fn enter(&mut self, scope: usize, model: &ScopeModel) {
        self.counts[scope] += 1;
        if model.ref_counted == RefCountKind::Guarded && self.counts[scope] > 1 {
            return;
        }
        match model.storage {
            StorageKind::PredecessorChain => {
                self.prev[scope] = self.active;
                self.active = Some(scope);
            }
            StorageKind::ArrayStack => {
                self.stack.push(scope);
                self.active = Some(scope);
            }
        }
    }

    fn exit(&mut self, scope: usize, model: &ScopeModel) {
        if model.ref_counted != RefCountKind::None {
            if self.counts[scope] == 0 {
                return;
            }
            self.counts[scope] -= 1;
            if self.counts[scope] > 0 {
                return;
            }
        }
        match &model.strategy {
            ExitStrategy::UnconditionalRestore => {
                self.active = self.prev[scope];
                if model.clears_prev_on_exit {
                    self.prev[scope] = None;
                }
            }
            ExitStrategy::SplicePredecessorChain => {
                if self.active == Some(scope) {
                    self.active = self.prev[scope];
                } else {
                    let mut cur = self.active;
                    let mut steps = 0usize;
                    while let Some(c) = cur {
                        steps += 1;
                        if steps > 16 {
                            break;
                        }
                        if self.prev[c] == Some(scope) {
                            self.prev[c] = self.prev[scope];
                            break;
                        }
                        cur = self.prev[c];
                    }
                }
                if model.clears_prev_on_exit {
                    self.prev[scope] = None;
                }
            }
            ExitStrategy::StackTopOnlyGuarded => {
                if self.active == Some(scope) {
                    self.active = self.prev[scope];
                    if model.clears_prev_on_exit {
                        self.prev[scope] = None;
                    }
                }
            }
            ExitStrategy::ArrayStackSplice => {
                if let Some(pos) = self.stack.iter().rposition(|&x| x == scope) {
                    self.stack.remove(pos);
                }
                self.active = self.stack.last().copied();
            }
            ExitStrategy::ArrayStackPop => {
                self.stack.pop();
                self.active = self.stack.last().copied();
            }
            ExitStrategy::ArrayStackTopOnlyGuarded => {
                if self.stack.last().copied() == Some(scope) {
                    self.stack.pop();
                }
                self.active = self.stack.last().copied();
            }
            ExitStrategy::Opaque { .. } => {}
        }
    }

    fn register_cleanup(&mut self, cb_id: usize) {
        if let Some(owner) = self.active {
            self.cleanups[owner].push(cb_id);
        } else {
            self.orphaned.push(cb_id);
        }
    }

    fn dispose_all(&self, total_callbacks: usize) -> Vec<Option<usize>> {
        let mut disposed_by = vec![None; total_callbacks];
        for (owner, list) in self.cleanups.iter().enumerate() {
            for &cb_id in list {
                if cb_id < total_callbacks {
                    disposed_by[cb_id] = Some(owner);
                }
            }
        }
        disposed_by
    }

    fn format_chain(&self, model: &ScopeModel) -> String {
        match model.storage {
            StorageKind::ArrayStack => {
                if self.stack.is_empty() {
                    return "[]".to_string();
                }
                let items: Vec<&str> = self.stack.iter().map(|&s| SCOPE_LABELS[s]).collect();
                format!("[{}]", items.join(", "))
            }
            StorageKind::PredecessorChain => {
                let mut nodes = Vec::new();
                let mut cur = self.active;
                let mut seen = [false; 5];
                while let Some(c) = cur {
                    if seen[c] {
                        nodes.push(format!("{}(cycle)", SCOPE_LABELS[c]));
                        break;
                    }
                    seen[c] = true;
                    nodes.push(SCOPE_LABELS[c].to_string());
                    cur = self.prev[c];
                }
                if nodes.is_empty() { "undefined".to_string() } else { nodes.join(" → ") }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Proof Result & Trace Structures
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct TraceStep {
    op: String,
    expected_active: String,
    actual_active: String,
    chain: String,
    cleanup: String,
    mismatch: bool,
}

#[derive(Debug, Clone)]
struct ScenarioTrace {
    id: &'static str,
    label: String,
    breaks: bool,
    quiescence_hidden: bool,
    final_owner: String,
    expected_final: String,
    summary: String,
    steps: Vec<TraceStep>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ReentryOutcome {
    Clean,
    BrokenSelfLink,
    SingleActivationAssumed,
}

impl ReentryOutcome {
    fn label(self) -> &'static str {
        match self {
            Self::Clean => "clean (ref-counted)",
            Self::BrokenSelfLink => "broken (re-entry self-link)",
            Self::SingleActivationAssumed => "clean (sequential single-activation)",
        }
    }
}

#[derive(Debug, Clone)]
pub struct ScopeProof {
    pub total_schedules: usize,
    pub total_steps: usize,
    pub wrong_disposal_schedules: usize,
    pub wrong_intermediate_owners: usize,
    pub wrong_final_owners: usize,
    pub quiescence_hidden_schedules: usize,
    pub lifo_controls_total: usize,
    pub lifo_wrong: usize,
    reentry: ReentryOutcome,
    out_of_order_trace: ScenarioTrace,
    quiescence_trace: ScenarioTrace,
    lifo_trace: ScenarioTrace,
}

impl ScopeProof {
    pub fn has_bug(&self) -> bool {
        self.wrong_disposal_schedules > 0
            || self.wrong_intermediate_owners > 0
            || self.wrong_final_owners > 0
            || self.reentry == ReentryOutcome::BrokenSelfLink
    }
}

fn permutations_4() -> Vec<[usize; 4]> {
    let mut out = Vec::with_capacity(24);
    for a in 0..4 {
        for b in 0..4 {
            if b == a {
                continue;
            }
            for c in 0..4 {
                if c == a || c == b {
                    continue;
                }
                let d = 6 - a - b - c;
                out.push([a, b, c, d]);
            }
        }
    }
    out
}

fn prove_model(model: &ScopeModel, enter_name: &str, exit_name: &str, consumer_name: &str) -> ScopeProof {
    let orders = permutations_4();
    let mut wrong_disposal_schedules = 0usize;
    let mut wrong_intermediate_owners = 0usize;
    let mut wrong_final_owners = 0usize;
    let mut quiescence_hidden_schedules = 0usize;
    let mut lifo_wrong = 0usize;
    let mut first_quiescence_pair: Option<([usize; 4], [usize; 4])> = None;

    for &entry_order in &orders {
        for &exit_order in &orders {
            let is_lifo = exit_order == [entry_order[3], entry_order[2], entry_order[1], entry_order[0]];
            let mut spec = SpecMachine::new();
            let mut imp = ImplMachine::new();

            for &s in &entry_order {
                spec.enter(s);
                imp.enter(s, model);
            }

            let mut expected_owners = [None; 4];
            let mut schedule_wrong_owner = false;
            for (step, &s) in exit_order.iter().enumerate() {
                spec.exit(s);
                imp.exit(s, model);
                let expected = spec.current();
                expected_owners[step] = expected;
                if imp.active != expected {
                    wrong_intermediate_owners += 1;
                    schedule_wrong_owner = true;
                }
                imp.register_cleanup(step);
            }

            let final_matches_p = imp.active == Some(ROOT_PARENT);
            if !final_matches_p {
                wrong_final_owners += 1;
            }

            let disposed_by = imp.dispose_all(4);
            let wrong_disposal = (0..4).any(|cb| disposed_by[cb] != expected_owners[cb]);
            if wrong_disposal {
                wrong_disposal_schedules += 1;
                if final_matches_p {
                    quiescence_hidden_schedules += 1;
                    if first_quiescence_pair.is_none() {
                        first_quiescence_pair = Some((entry_order, exit_order));
                    }
                }
            }
            if is_lifo && (wrong_disposal || schedule_wrong_owner || !final_matches_p) {
                lifo_wrong += 1;
            }
        }
    }

    let reentry = check_reentry_control(model);
    let out_of_order_trace = build_two_scope_trace(
        model,
        "out_of_order",
        format!("Out-of-order (A, B → {exit_name}(A))"),
        &[0, 1],
        &[0, 1],
        enter_name,
        exit_name,
        consumer_name,
    );
    let (q_enter, q_exit) = first_quiescence_pair.unwrap_or(([0, 1, 2, 3], [1, 2, 3, 0]));
    let quiescence_trace = build_schedule_trace(
        model,
        "quiescence_hidden",
        "Quiescence-hidden (ends at P)".to_string(),
        &q_enter,
        &q_exit,
        enter_name,
        exit_name,
        consumer_name,
    );
    let lifo_trace = build_two_scope_trace(
        model,
        "lifo_control",
        format!("LIFO control (A, B → {exit_name}(B), {exit_name}(A))"),
        &[0, 1],
        &[1, 0],
        enter_name,
        exit_name,
        consumer_name,
    );

    ScopeProof {
        total_schedules: TOTAL_SCHEDULES,
        total_steps: TOTAL_STEPS,
        wrong_disposal_schedules,
        wrong_intermediate_owners,
        wrong_final_owners,
        quiescence_hidden_schedules,
        lifo_controls_total: TOTAL_LIFO_CONTROLS,
        lifo_wrong,
        reentry,
        out_of_order_trace,
        quiescence_trace,
        lifo_trace,
    }
}

fn check_reentry_control(model: &ScopeModel) -> ReentryOutcome {
    match model.ref_counted {
        RefCountKind::None => {
            // Sequential re-activation control: Enter P -> A -> Exit A -> Enter A -> Exit A.
            let mut imp = ImplMachine::new();
            imp.enter(0, model);
            imp.exit(0, model);
            imp.enter(0, model);
            imp.exit(0, model);
            if imp.active == Some(ROOT_PARENT) { ReentryOutcome::SingleActivationAssumed } else { ReentryOutcome::BrokenSelfLink }
        }
        RefCountKind::Guarded | RefCountKind::UnguardedReentry => {
            // Nested re-entry control: Enter P -> Enter A -> Enter A -> Exit A (still A) -> Exit A (back to P).
            let mut spec = SpecMachine::new();
            let mut imp = ImplMachine::new();
            spec.enter(0);
            imp.enter(0, model);
            spec.enter(0);
            imp.enter(0, model);
            spec.exit(0);
            imp.exit(0, model);
            let mid_ok = imp.active == spec.current();
            spec.exit(0);
            imp.exit(0, model);
            let end_ok = imp.active == spec.current() && imp.active == Some(ROOT_PARENT);
            if mid_ok && end_ok { ReentryOutcome::Clean } else { ReentryOutcome::BrokenSelfLink }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn build_two_scope_trace(
    model: &ScopeModel,
    id: &'static str,
    label: String,
    enter_order: &[usize],
    exit_order: &[usize],
    enter_name: &str,
    exit_name: &str,
    consumer_name: &str,
) -> ScenarioTrace {
    build_schedule_trace(model, id, label, enter_order, exit_order, enter_name, exit_name, consumer_name)
}

#[allow(clippy::too_many_arguments)]
fn build_schedule_trace(
    model: &ScopeModel,
    id: &'static str,
    label: String,
    enter_order: &[usize],
    exit_order: &[usize],
    enter_name: &str,
    exit_name: &str,
    consumer_name: &str,
) -> ScenarioTrace {
    let mut spec = SpecMachine::new();
    let mut imp = ImplMachine::new();
    let mut steps = Vec::new();

    for &s in enter_order {
        spec.enter(s);
        imp.enter(s, model);
    }
    let entered: Vec<&str> = std::iter::once("P").chain(enter_order.iter().map(|&s| SCOPE_LABELS[s])).collect();
    steps.push(TraceStep {
        op: format!("{enter_name}({})", entered.join(" → ")),
        expected_active: scope_name(spec.current()).to_string(),
        actual_active: scope_name(imp.active).to_string(),
        chain: imp.format_chain(model),
        cleanup: "—".to_string(),
        mismatch: imp.active != spec.current(),
    });

    let mut any_mismatch = false;
    let mut first_bad_desc: Option<String> = None;
    for (idx, &s) in exit_order.iter().enumerate() {
        spec.exit(s);
        imp.exit(s, model);
        let expected = spec.current();
        let actual = imp.active;
        let mismatch = actual != expected;
        if mismatch {
            any_mismatch = true;
            if first_bad_desc.is_none() {
                first_bad_desc = Some(format!(
                    "{exit_name}({}) sets active to {} while {} is still live; cb{} attaches to {} instead of {}",
                    SCOPE_LABELS[s],
                    scope_name(actual),
                    scope_name(expected),
                    idx + 1,
                    scope_name(actual),
                    scope_name(expected),
                ));
            }
        }
        imp.register_cleanup(idx);
        let cleanup = if mismatch {
            format!("cb{} → {} (expected {})", idx + 1, scope_name(actual), scope_name(expected))
        } else {
            format!("cb{} → {} (matches)", idx + 1, scope_name(actual))
        };
        steps.push(TraceStep {
            op: format!("{exit_name}({}) + {consumer_name}(cb{})", SCOPE_LABELS[s], idx + 1),
            expected_active: scope_name(expected).to_string(),
            actual_active: scope_name(actual).to_string(),
            chain: imp.format_chain(model),
            cleanup,
            mismatch,
        });
    }

    let final_owner = scope_name(imp.active).to_string();
    let final_is_p = imp.active == Some(ROOT_PARENT);
    let breaks = any_mismatch || !final_is_p;
    let quiescence_hidden = any_mismatch && final_is_p;

    let summary = if quiescence_hidden {
        format!(
            "Final quiescence still returns to P, hiding intermediate corruption: {}.",
            first_bad_desc.unwrap_or_else(|| "a cleanup attached to the wrong owner".to_string())
        )
    } else if breaks {
        format!(
            "{} Final active scope ends at {} instead of P.",
            first_bad_desc.unwrap_or_else(|| "Active scope diverges from live stack.".to_string()),
            final_owner
        )
    } else {
        format!("Every exit preserves the live owner and returns cleanly to P ({} steps matched).", exit_order.len())
    };

    ScenarioTrace { id, label, breaks, quiescence_hidden, final_owner, expected_final: "P".to_string(), summary, steps }
}

// ---------------------------------------------------------------------------
// Public Study Entry Point
// ---------------------------------------------------------------------------

/// Runs the `--study scopes` prover against `head` (and optional `base` for `--diff`).
pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let head_ir = study_scopes::extract_program(head);
    if head_ir.protocols.is_empty() {
        return Vec::new();
    }

    let base_ir = base.map(study_scopes::extract_program);
    let mut base_by_key: BTreeMap<(String, String, String), (&ScopeProtocolIr, Option<ScopeProof>)> = BTreeMap::new();
    let mut base_by_var: BTreeMap<(String, String), (&ScopeProtocolIr, Option<ScopeProof>)> = BTreeMap::new();
    if let Some(bir) = &base_ir {
        for bp in &bir.protocols {
            let bp_proof = prove_if_known(bp);
            base_by_key.insert((bp.path.clone(), bp.owner_name.clone(), bp.active_var.clone()), (bp, bp_proof.clone()));
            base_by_var.insert((bp.path.clone(), bp.active_var.clone()), (bp, bp_proof));
        }
    }

    let mut used_ids = BTreeSet::new();
    let mut cases = Vec::new();
    for proto in head_ir.protocols.iter().take(MAX_CASES) {
        let proof = prove_if_known(proto);
        let base_match = base_by_key
            .get(&(proto.path.clone(), proto.owner_name.clone(), proto.active_var.clone()))
            .or_else(|| base_by_var.get(&(proto.path.clone(), proto.active_var.clone())));
        cases.push(build_case(proto, proof.as_ref(), base.is_some(), base_match, &mut used_ids));
    }
    cases
}

fn prove_if_known(proto: &ScopeProtocolIr) -> Option<ScopeProof> {
    if matches!(proto.exit_strategy, ExitStrategy::Opaque { .. }) {
        return None;
    }
    let model = ScopeModel::from_ir(proto);
    let consumer = proto.consumer_name.as_deref().unwrap_or("registerCleanup");
    Some(prove_model(&model, &proto.enter_name, &proto.exit_name, consumer))
}

fn build_case(
    proto: &ScopeProtocolIr,
    proof: Option<&ScopeProof>,
    has_base: bool,
    base_match: Option<&(&ScopeProtocolIr, Option<ScopeProof>)>,
    used_ids: &mut BTreeSet<String>,
) -> StudyCase {
    let base_id = format!("scopes:{}:{:05}:{:04}", proto.path, proto.exit_site.line, proto.exit_site.column);
    let mut id = base_id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{base_id}-{suffix}");
        suffix += 1;
    }

    let mut sites = vec![to_study_site(&proto.binding_site), to_study_site(&proto.enter_site), to_study_site(&proto.exit_site)];
    if let Some(cs) = &proto.consumer_site {
        sites.push(to_study_site(cs));
    }
    if let Some(ss) = &proto.stop_site {
        sites.push(to_study_site(ss));
    }
    for ov in &proto.overlap_evidence {
        sites.push(to_study_site(&ov.site));
    }

    let mut digest_map = BTreeMap::new();
    digest_map.insert(proto.path.clone(), proto.source_digest.clone());
    for ov in &proto.overlap_evidence {
        digest_map.insert(ov.path.clone(), ov.digest.clone());
    }
    let source_digests: Vec<(String, String)> = digest_map.into_iter().collect();

    if let ExitStrategy::Opaque { reason } = &proto.exit_strategy {
        return build_unknown_case(id, proto, reason, sites, source_digests);
    }
    let Some(proof) = proof else {
        return build_unknown_case(id, proto, "scope restoration strategy could not be statically resolved", sites, source_digests);
    };

    let status = if proof.has_bug() { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };
    let diff_note = compute_diff_note(has_base, base_match, proof);
    let is_regression = diff_note.as_deref().is_some_and(|n| n.starts_with("regression:"));

    let raw_headline = match &proto.exit_strategy {
        ExitStrategy::UnconditionalRestore if proof.has_bug() => format!(
            "When A finishes before B, the next cleanup attaches to P even though B is active ({}/{} out-of-order schedules misroute disposal, including {} hidden at quiescence)",
            proof.wrong_disposal_schedules, proof.total_schedules, proof.quiescence_hidden_schedules,
        ),
        ExitStrategy::StackTopOnlyGuarded | ExitStrategy::ArrayStackTopOnlyGuarded if proof.has_bug() => format!(
            "When A finishes before B, skipping non-current unlink leaves A in the chain and resurrects A on B's exit ({}/{} schedules misroute disposal)",
            proof.wrong_disposal_schedules, proof.total_schedules,
        ),
        ExitStrategy::ArrayStackPop if proof.has_bug() => format!(
            "When A finishes before B, unconditional pop drops B and attaches the next cleanup to A ({}/{} schedules misroute disposal, {} hidden at quiescence)",
            proof.wrong_disposal_schedules, proof.total_schedules, proof.quiescence_hidden_schedules,
        ),
        _ if proof.reentry == ReentryOutcome::BrokenSelfLink => format!(
            "Repeated activation of A overwrites its predecessor link with itself and traps active ownership on A ({}/{} out-of-order schedules wrong)",
            proof.wrong_disposal_schedules, proof.total_schedules,
        ),
        ExitStrategy::SplicePredecessorChain => format!(
            "Predecessor-chain splice preserves active ownership across all {} out-of-order schedules (0/{} wrong disposals, {}/{} LIFO controls clean)",
            proof.total_schedules,
            proof.total_schedules,
            proof.lifo_controls_total - proof.lifo_wrong,
            proof.lifo_controls_total,
        ),
        ExitStrategy::ArrayStackSplice => format!(
            "Explicit array-stack splice preserves active ownership across all {} out-of-order schedules (0/{} wrong disposals, {}/{} LIFO controls clean)",
            proof.total_schedules,
            proof.total_schedules,
            proof.lifo_controls_total - proof.lifo_wrong,
            proof.lifo_controls_total,
        ),
        _ => format!(
            "Scope ownership verified across all {} schedules ({}/{} wrong disposals)",
            proof.total_schedules, proof.wrong_disposal_schedules, proof.total_schedules,
        ),
    };
    let headline = if is_regression { format!("Regression: {raw_headline}") } else { raw_headline };

    let mut summary_metrics = vec![
        ("Wrong disposal schedules".to_string(), format!("{}/{}", proof.wrong_disposal_schedules, proof.total_schedules)),
        ("Wrong intermediate owners".to_string(), format!("{}/{}", proof.wrong_intermediate_owners, proof.total_steps)),
        ("Wrong final owners".to_string(), format!("{}/{}", proof.wrong_final_owners, proof.total_schedules)),
        ("Quiescence-hidden schedules".to_string(), format!("{}", proof.quiescence_hidden_schedules)),
        ("LIFO controls wrong".to_string(), format!("{}/{}", proof.lifo_wrong, proof.lifo_controls_total)),
        ("Nested re-entry control".to_string(), proof.reentry.label().to_string()),
    ];
    if let Some(note) = &diff_note {
        summary_metrics.push(("Diff contrast".to_string(), note.clone()));
    }

    let input = if proof.has_bug() {
        format!(
            "Enter P → A → B; {}(A) → {}(cb1) → {}(B) → {}(cb2) (and all 4! × 4! = 576 4-scope schedules)",
            proto.exit_name,
            proto.consumer_name.as_deref().unwrap_or("registerCleanup"),
            proto.exit_name,
            proto.consumer_name.as_deref().unwrap_or("registerCleanup"),
        )
    } else {
        "All 4! × 4! = 576 entry × exit permutations over 4 scopes {A, B, C, D} + root P, 24 LIFO controls, and nested re-entry control"
            .to_string()
    };

    let mut observations = vec![
        format!(
            "Protocol: {} manages `{}` via {} ({}, ref-count: {}).",
            proto.owner_name,
            proto.active_var,
            proto.storage.label(),
            proto.exit_strategy.label(),
            proto.ref_counted.label(),
        ),
        format!(
            "576-schedule matrix: {}/{} wrong disposal schedules, {}/{} wrong intermediate owners, {}/{} wrong final owners, {} quiescence-hidden leaks, {}/{} LIFO controls wrong.",
            proof.wrong_disposal_schedules,
            proof.total_schedules,
            proof.wrong_intermediate_owners,
            proof.total_steps,
            proof.wrong_final_owners,
            proof.total_schedules,
            proof.quiescence_hidden_schedules,
            proof.lifo_wrong,
            proof.lifo_controls_total,
        ),
        format!("Shortest out-of-order witness: {}", proof.out_of_order_trace.summary),
    ];
    if proof.quiescence_hidden_schedules > 0 {
        observations
            .push(format!("Quiescence-hidden leak ({} schedules): {}", proof.quiescence_hidden_schedules, proof.quiescence_trace.summary));
    }
    if proto.overlap_evidence.is_empty() {
        observations.push(
            "Async overlap callers: none detected in this repository; out-of-order schedules model legal concurrent calls to the public enter/exit API.".to_string(),
        );
    } else {
        for ov in &proto.overlap_evidence {
            observations.push(format!("Async overlap evidence: {} at {}:{} ({}).", ov.caller_name, ov.path, ov.site.line, ov.mechanism));
        }
    }
    if let Some(note) = &diff_note {
        observations.push(format!("Diff contrast vs base: {note}."));
    }

    let mut assumptions = vec![
        "Specification machine keeps live owners in activation order [P, ...], appends on first activation, removes on final deactivation, and expects active ownership to equal live.last().".to_string(),
        "Each schedule registers a synthetic cleanup callback after every exit step and stops scopes A, B, C, D, P to observe actual vs expected disposal owner.".to_string(),
        "No automatic rewrite is emitted because predecessor-chain unlinking assumes an acyclic chain, a defined re-entry policy, and exclusive mutation rights.".to_string(),
    ];
    if proto.overlap_evidence.is_empty() {
        assumptions.push(
            "Out-of-order schedules are synthetic legal API calls because no async overlapping caller was extracted in the same repository.".to_string(),
        );
    }

    let alternatives = build_alternatives(proto, proof);
    let interactive = build_interactive(proto, proof);

    StudyCase {
        study: "scopes".to_string(),
        id,
        title: format!("{} ({} / {})", proto.owner_name, proto.enter_name, proto.exit_name),
        headline,
        status,
        scope: "All 4! × 4! = 576 (entry, exit) schedules on 4 distinct scopes {A, B, C, D} over root P + 24 LIFO controls + nested re-entry control".to_string(),
        assumptions,
        source_digests,
        sites,
        summary_metrics,
        input,
        observations,
        alternatives,
        interactive: Some(interactive),
        coverage: format!(
            "Exhaustive over all 576 4-scope schedules (2,304 exit steps, 24 LIFO controls, nested re-entry; {}/{} wrong disposals)",
            proof.wrong_disposal_schedules, proof.total_schedules,
        ),
        unknown_reason: None,
    }
}

fn build_unknown_case(
    id: String,
    proto: &ScopeProtocolIr,
    reason: &str,
    sites: Vec<StudySite>,
    source_digests: Vec<(String, String)>,
) -> StudyCase {
    StudyCase {
        study: "scopes".to_string(),
        id,
        title: format!("{} ({} / {})", proto.owner_name, proto.enter_name, proto.exit_name),
        headline: format!("Scope ownership transition cannot be proved statically: {reason}"),
        status: StudyStatus::Unknown,
        scope: "Dual-machine concurrent scope ownership over explicit predecessor chains and array stacks".to_string(),
        assumptions: vec![
            "External helpers, Proxy traps, Reflect operations, or dynamically evaluated code hide the exact active-scope pointer transition.".to_string(),
        ],
        source_digests,
        sites,
        summary_metrics: vec![
            ("Verdict".to_string(), "Unknown (opaque transition)".to_string()),
            ("Ambient binding".to_string(), proto.active_var.clone()),
        ],
        input: format!("Blocked at {}:{}:{}", proto.exit_site.path, proto.exit_site.line, proto.exit_site.column),
        observations: vec![
            format!("Scope protocol: {} ({} / {}) over `{}`.", proto.owner_name, proto.enter_name, proto.exit_name, proto.active_var),
            format!("Blocking construct: {reason}."),
        ],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "Blocked before 576-schedule proof due to opaque restoration semantics".to_string(),
        unknown_reason: Some(reason.to_string()),
    }
}

fn build_alternatives(proto: &ScopeProtocolIr, proof: &ScopeProof) -> Vec<StudyAlternative> {
    let consumer = proto.consumer_name.as_deref().unwrap_or("registerCleanup");
    let mut alts = vec![StudyAlternative {
        id: "current".to_string(),
        label: format!("Current ({})", proto.exit_strategy.label()),
        summary: if proof.has_bug() {
            format!(
                "{}/{} schedules misroute cleanup disposal ({}/{} wrong intermediate owners, {} quiescence-hidden).",
                proof.wrong_disposal_schedules,
                proof.total_schedules,
                proof.wrong_intermediate_owners,
                proof.total_steps,
                proof.quiescence_hidden_schedules,
            )
        } else {
            format!("0/{} wrong disposal schedules across all 576 permutations.", proof.total_schedules)
        },
        outcome: vec![
            format!("Wrong disposal schedules: {}/{}", proof.wrong_disposal_schedules, proof.total_schedules),
            format!("Wrong intermediate owners: {}/{}", proof.wrong_intermediate_owners, proof.total_steps),
            format!("Quiescence-hidden schedules: {}", proof.quiescence_hidden_schedules),
        ],
        code: Some(proto.exit_site.excerpt.clone()),
        highlight: proof.has_bug().then(|| proof.out_of_order_trace.summary.clone()),
        breaks: proof.has_bug(),
    }];

    if proof.has_bug() {
        let (alt_id, alt_label, repaired_model, snippet) = match proto.storage {
            StorageKind::PredecessorChain => (
                "splice-predecessor",
                "Splice non-current scope out of predecessor chain",
                ScopeModel {
                    storage: StorageKind::PredecessorChain,
                    strategy: ExitStrategy::SplicePredecessorChain,
                    ref_counted: if proto.ref_counted == RefCountKind::UnguardedReentry {
                        RefCountKind::Guarded
                    } else {
                        proto.ref_counted
                    },
                    clears_prev_on_exit: true,
                },
                PREDECESSOR_SPLICE_SNIPPET,
            ),
            StorageKind::ArrayStack => (
                "splice-array-stack",
                "Splice scope out of explicit array stack by identity",
                ScopeModel {
                    storage: StorageKind::ArrayStack,
                    strategy: ExitStrategy::ArrayStackSplice,
                    ref_counted: if proto.ref_counted == RefCountKind::UnguardedReentry {
                        RefCountKind::Guarded
                    } else {
                        proto.ref_counted
                    },
                    clears_prev_on_exit: false,
                },
                ARRAY_SPLICE_SNIPPET,
            ),
        };
        let repaired = prove_model(&repaired_model, &proto.enter_name, &proto.exit_name, consumer);
        alts.push(StudyAlternative {
            id: alt_id.to_string(),
            label: alt_label.to_string(),
            summary: format!(
                "Keeps the O(1) top-of-stack fast path while unlinking non-current scopes: {}/{} wrong disposal schedules, {}/{} wrong intermediate owners.",
                repaired.wrong_disposal_schedules,
                repaired.total_schedules,
                repaired.wrong_intermediate_owners,
                repaired.total_steps,
            ),
            outcome: vec![
                format!("Wrong disposal schedules: {}/{}", repaired.wrong_disposal_schedules, repaired.total_schedules),
                format!("Wrong intermediate owners: {}/{}", repaired.wrong_intermediate_owners, repaired.total_steps),
                format!("Quiescence-hidden schedules: {}", repaired.quiescence_hidden_schedules),
            ],
            code: Some(snippet.to_string()),
            highlight: Some("Advisory alternative: verify chain acyclicity and re-entry contract before applying.".to_string()),
            breaks: repaired.has_bug(),
        });
    }

    alts.push(StudyAlternative {
        id: "lifo-control".to_string(),
        label: "Strict LIFO nesting (24 controls)".to_string(),
        summary: format!(
            "All {}/{} strictly nested LIFO schedules pass cleanly, which is why LIFO-only and quiescence-only tests miss {} hidden out-of-order leaks.",
            proof.lifo_controls_total - proof.lifo_wrong,
            proof.lifo_controls_total,
            proof.quiescence_hidden_schedules,
        ),
        outcome: vec![
            format!("LIFO controls wrong: {}/{}", proof.lifo_wrong, proof.lifo_controls_total),
            format!("Final active owner on LIFO: {}", proof.lifo_trace.final_owner),
        ],
        code: None,
        highlight: None,
        breaks: proof.lifo_wrong > 0,
    });

    alts
}

fn build_interactive(proto: &ScopeProtocolIr, proof: &ScopeProof) -> Value {
    let serialize_trace = |tr: &ScenarioTrace| {
        let steps: Vec<Value> = tr
            .steps
            .iter()
            .map(|st| {
                json!({
                    "op": st.op,
                    "expected_active": st.expected_active,
                    "actual_active": st.actual_active,
                    "chain": st.chain,
                    "cleanup": st.cleanup,
                    "mismatch": st.mismatch,
                })
            })
            .collect();
        json!({
            "id": tr.id,
            "label": tr.label,
            "breaks": tr.breaks,
            "quiescence_hidden": tr.quiescence_hidden,
            "final_owner": tr.final_owner,
            "expected_final": tr.expected_final,
            "summary": tr.summary,
            "steps": steps,
        })
    };

    json!({
        "kind": "scopes",
        "scope_name": proto.owner_name,
        "active_var": proto.active_var,
        "exit_strategy": proto.exit_strategy.id(),
        "default_scenario": "out_of_order",
        "scenarios": [
            serialize_trace(&proof.out_of_order_trace),
            serialize_trace(&proof.quiescence_trace),
            serialize_trace(&proof.lifo_trace),
        ],
    })
}

fn compute_diff_note(
    has_base: bool,
    base_match: Option<&(&ScopeProtocolIr, Option<ScopeProof>)>,
    head_proof: &ScopeProof,
) -> Option<String> {
    if !has_base {
        return None;
    }
    let Some((_, Some(base_proof))) = base_match else {
        return Some(if head_proof.has_bug() {
            format!(
                "new scope ownership bug in head: {}/{} wrong disposal schedules ({} quiescence-hidden)",
                head_proof.wrong_disposal_schedules, head_proof.total_schedules, head_proof.quiescence_hidden_schedules,
            )
        } else {
            "new clean scope protocol in head (0/576 wrong disposal schedules)".to_string()
        });
    };
    let b = base_proof.wrong_disposal_schedules;
    let h = head_proof.wrong_disposal_schedules;
    if b == 0 && h > 0 {
        Some(format!("regression: wrong disposal schedules increased from 0/576 to {h}/576"))
    } else if b > 0 && h == 0 {
        Some(format!("resolved: wrong disposal schedules dropped from {b}/576 to 0/576"))
    } else if b != h {
        Some(format!("changed: wrong disposal schedules moved from {b}/576 to {h}/576"))
    } else {
        Some(format!("unchanged: {h}/576 wrong disposal schedules in both base and head"))
    }
}

fn to_study_site(site: &ScopeSite) -> StudySite {
    StudySite { path: site.path.clone(), line: site.line, column: site.column, label: site.label.clone(), excerpt: site.excerpt.clone() }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn model(storage: StorageKind, strategy: ExitStrategy, ref_counted: RefCountKind) -> ScopeModel {
        ScopeModel { storage, strategy, ref_counted, clears_prev_on_exit: true }
    }

    #[test]
    fn unconditional_restore_proves_exact_vue_counts() {
        let proof = prove_model(
            &model(StorageKind::PredecessorChain, ExitStrategy::UnconditionalRestore, RefCountKind::Guarded),
            "on",
            "off",
            "onScopeDispose",
        );
        assert_eq!(proof.total_schedules, 576);
        assert_eq!(proof.total_steps, 2_304);
        assert_eq!(proof.wrong_disposal_schedules, 552);
        assert_eq!(proof.wrong_intermediate_owners, 1_728);
        assert_eq!(proof.wrong_final_owners, 432);
        assert_eq!(proof.quiescence_hidden_schedules, 120);
        assert_eq!(proof.lifo_wrong, 0);
        assert_eq!(proof.reentry, ReentryOutcome::Clean);
        assert!(proof.has_bug());
        assert!(proof.out_of_order_trace.breaks);
        assert_eq!(proof.out_of_order_trace.final_owner, "A");
        assert!(proof.quiescence_trace.quiescence_hidden);
        assert_eq!(proof.quiescence_trace.final_owner, "P");
        assert!(!proof.lifo_trace.breaks);
    }

    #[test]
    fn predecessor_splice_proves_zero_wrong_schedules() {
        let proof = prove_model(
            &model(StorageKind::PredecessorChain, ExitStrategy::SplicePredecessorChain, RefCountKind::Guarded),
            "on",
            "off",
            "onScopeDispose",
        );
        assert_eq!(proof.wrong_disposal_schedules, 0);
        assert_eq!(proof.wrong_intermediate_owners, 0);
        assert_eq!(proof.wrong_final_owners, 0);
        assert_eq!(proof.quiescence_hidden_schedules, 0);
        assert_eq!(proof.lifo_wrong, 0);
        assert_eq!(proof.reentry, ReentryOutcome::Clean);
        assert!(!proof.has_bug());
        assert!(!proof.out_of_order_trace.breaks);
        assert!(!proof.quiescence_trace.breaks);
        assert!(!proof.lifo_trace.breaks);
    }

    #[test]
    fn stack_top_only_guard_resurrects_stale_predecessor() {
        let proof = prove_model(
            &model(StorageKind::PredecessorChain, ExitStrategy::StackTopOnlyGuarded, RefCountKind::Guarded),
            "on",
            "off",
            "onScopeDispose",
        );
        assert!(proof.wrong_disposal_schedules > 0);
        assert_eq!(proof.lifo_wrong, 0);
        assert!(proof.has_bug());
        // Enter P -> A -> B; Exit A skipped (stays B); Exit B pops to stale A!
        assert_eq!(proof.out_of_order_trace.final_owner, "A");
        assert!(proof.out_of_order_trace.breaks);
    }

    #[test]
    fn array_stack_splice_is_clean_while_unconditional_pop_hides_all_leaks_at_quiescence() {
        let splice =
            prove_model(&model(StorageKind::ArrayStack, ExitStrategy::ArrayStackSplice, RefCountKind::None), "enter", "exit", "onCleanup");
        assert_eq!(splice.wrong_disposal_schedules, 0);
        assert_eq!(splice.wrong_intermediate_owners, 0);
        assert_eq!(splice.wrong_final_owners, 0);
        assert_eq!(splice.quiescence_hidden_schedules, 0);
        assert!(!splice.has_bug());

        let pop =
            prove_model(&model(StorageKind::ArrayStack, ExitStrategy::ArrayStackPop, RefCountKind::None), "enter", "exit", "onCleanup");
        assert_eq!(pop.wrong_disposal_schedules, 552);
        assert_eq!(pop.wrong_final_owners, 0);
        assert_eq!(pop.quiescence_hidden_schedules, 552);
        assert_eq!(pop.lifo_wrong, 0);
        assert!(pop.has_bug());
    }

    #[test]
    fn unguarded_reentry_creates_self_link_witness() {
        let proof = prove_model(
            &model(StorageKind::PredecessorChain, ExitStrategy::SplicePredecessorChain, RefCountKind::UnguardedReentry),
            "on",
            "off",
            "onScopeDispose",
        );
        assert_eq!(proof.wrong_disposal_schedules, 0);
        assert_eq!(proof.reentry, ReentryOutcome::BrokenSelfLink);
        assert!(proof.has_bug());
    }
}
