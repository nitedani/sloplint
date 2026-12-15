//! Pure-Rust Exact Finite Setter-Delivery Prover (`namespace-default-substitution`).
//!
//! Explores the exact finite setter-delivery domain:
//! - 1 or 2 setter deliveries with a stable key set per branch,
//! - 11 tagged own-`default` values:
//!   - 7 falsy: `undefined`, `null`, `false`, `+0`, `-0`, `""`, `NaN`
//!   - 4 truthy: `true`, `1`, `"non-empty"`, `DistinctObject`
//! - plus 1 all-absent history per delivery length (`[absent]`, `[absent, absent]`),
//!
//! totaling `11 + 121 + 2 = 134` histories per branch (`268` across a selected + enumerate pair).
//!
//! Executes each branch's exact ordered `SetterOp` sequence (including subsequent property-copy
//! loops that overwrite a provisional `default` slot) and compares the observed slot after every
//! completed setter delivery against the reference contract:
//! `has_own_default ? default_value : namespace`.
//!
//! Exact counts:
//! - `LogicalOr` without restoring copy loop: `7 + (121 - 16) = 112 / 134` failures
//! - `LogicalOr` with restoring copy loop (`skips_default: false`): `0 / 134` failures
//! - `NullishCoalescing` without restoring copy loop: `2 + (121 - 81) = 42 / 134` failures
//! - `InPresenceCheck` / `InverseInPresenceCheck`: `0 / 134` failures
//!
//! Reports:
//! - `StudyStatus::Witness` with the shortest failing history (shortest witness: single delivery
//!   `{ default: undefined }` sets slot to `namespace` instead of `undefined`),
//! - `StudyStatus::ExhaustiveWithinScope` when all histories across all branches satisfy the
//!   reference contract (`0` CLI findings),
//! - `StudyStatus::Unknown` on soundness blockers (`0` CLI findings).

use super::value_flow;
use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum DefaultAssignMode {
    LogicalOr,
    NullishCoalescing,
    InPresenceCheck,
    InverseInPresenceCheck,
    Direct,
}

impl DefaultAssignMode {
    pub const fn label(self) -> &'static str {
        match self {
            Self::LogicalOr => "LogicalOr (mod.default || mod)",
            Self::NullishCoalescing => "NullishCoalescing (mod.default ?? mod)",
            Self::InPresenceCheck => "InPresenceCheck (\"default\" in mod ? mod.default : mod)",
            Self::InverseInPresenceCheck => "InverseInPresenceCheck (!(\"default\" in mod) ? mod : mod.default)",
            Self::Direct => "Direct (mod.default)",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum SetterOp {
    AssignDefault { mode: DefaultAssignMode, fallback_is_namespace: bool },
    ForInCopy { skips_default: bool, copies_own_enumerable: bool },
    OtherWrite,
}

impl SetterOp {
    pub fn describe(&self) -> String {
        match self {
            Self::AssignDefault { mode, fallback_is_namespace } => {
                format!("AssignDefault({}, fallback_is_namespace={fallback_is_namespace})", mode.label())
            }
            Self::ForInCopy { skips_default, copies_own_enumerable } => {
                format!("ForInCopy(skips_default={skips_default}, copies_own_enumerable={copies_own_enumerable})")
            }
            Self::OtherWrite => "OtherWrite".to_string(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum BranchKind {
    Selected,
    Enumerate,
}

impl BranchKind {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Selected => "selected",
            Self::Enumerate => "enumerate",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SetterBranchIr {
    pub kind: BranchKind,
    pub label: String,
    pub ops: Vec<SetterOp>,
    pub site: StudySite,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NamespaceDefaultEmitterIr {
    pub path: String,
    pub name: String,
    pub source_digests: Vec<(String, String)>,
    pub setter_param: String,
    pub branches: Vec<SetterBranchIr>,
    pub sites: Vec<StudySite>,
    pub unknown_reasons: Vec<String>,
}

pub const NUM_PRESENT_VALUES: usize = 11;
pub const MAX_DELIVERIES: usize = 2;
pub const HISTORIES_PER_BRANCH: usize = 134;

// ---------------------------------------------------------------------------
// Finite Tagged Value Domain & Witness Types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum TaggedValue {
    Undefined = 0,
    Null = 1,
    False = 2,
    PosZero = 3,
    NegZero = 4,
    EmptyString = 5,
    NaN = 6,
    True = 7,
    One = 8,
    NonEmptyString = 9,
    DistinctObject = 10,
    Absent = 11,
    Namespace = 12,
}

impl TaggedValue {
    pub const PRESENT_VALUES: [Self; NUM_PRESENT_VALUES] = [
        Self::Undefined,
        Self::Null,
        Self::False,
        Self::PosZero,
        Self::NegZero,
        Self::EmptyString,
        Self::NaN,
        Self::True,
        Self::One,
        Self::NonEmptyString,
        Self::DistinctObject,
    ];

    pub const fn label(self) -> &'static str {
        match self {
            Self::Undefined => "undefined",
            Self::Null => "null",
            Self::False => "false",
            Self::PosZero => "+0",
            Self::NegZero => "-0",
            Self::EmptyString => "\"\"",
            Self::NaN => "NaN",
            Self::True => "true",
            Self::One => "1",
            Self::NonEmptyString => "\"x\"",
            Self::DistinctObject => "{ /* distinct */ }",
            Self::Absent => "<absent>",
            Self::Namespace => "namespace",
        }
    }

    pub const fn is_present(self) -> bool {
        !matches!(self, Self::Absent)
    }

    pub const fn is_truthy(self) -> bool {
        matches!(self, Self::True | Self::One | Self::NonEmptyString | Self::DistinctObject | Self::Namespace)
    }

    pub const fn is_nullish(self) -> bool {
        matches!(self, Self::Undefined | Self::Null | Self::Absent)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NamespaceDefaultWitness {
    pub branch_kind: BranchKind,
    pub branch_label: String,
    pub deliveries: Vec<TaggedValue>,
    pub delivery_index: usize,
    pub expected: TaggedValue,
    pub actual: TaggedValue,
    pub trace: Vec<String>,
}

impl NamespaceDefaultWitness {
    fn sort_key(&self) -> (usize, BranchKind, &[TaggedValue]) {
        (self.deliveries.len(), self.branch_kind, self.deliveries.as_slice())
    }

    pub fn summary_line(&self) -> String {
        let deliveries: Vec<String> = self
            .deliveries
            .iter()
            .map(|v| if v.is_present() { format!("{{ default: {} }}", v.label()) } else { "{ /* no default */ }".to_string() })
            .collect();
        format!(
            "branch={}, deliveries=[{}] -> delivery #{} sets default slot to {} instead of {}",
            self.branch_label,
            deliveries.join(", "),
            self.delivery_index,
            self.actual.label(),
            self.expected.label(),
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BranchProof {
    pub kind: BranchKind,
    pub label: String,
    pub total_histories: usize,
    pub failing_histories: usize,
    pub shortest_witness: Option<NamespaceDefaultWitness>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NamespaceDefaultProof {
    pub total_histories: usize,
    pub failing_histories: usize,
    pub selected_total: usize,
    pub selected_failures: usize,
    pub enumerate_total: usize,
    pub enumerate_failures: usize,
    pub branches: Vec<BranchProof>,
    pub shortest_witness: Option<NamespaceDefaultWitness>,
}

// ---------------------------------------------------------------------------
// Exact Finite Setter-Delivery Executor
// ---------------------------------------------------------------------------

pub fn prove_emitter(emitter: &NamespaceDefaultEmitterIr) -> Result<NamespaceDefaultProof, String> {
    if let Some(reason) = emitter.unknown_reasons.first() {
        return Err(reason.clone());
    }
    if emitter.branches.is_empty() {
        return Err("no System.register default-export setter branches extracted".to_string());
    }

    let mut total_histories = 0usize;
    let mut failing_histories = 0usize;
    let mut selected_total = 0usize;
    let mut selected_failures = 0usize;
    let mut enumerate_total = 0usize;
    let mut enumerate_failures = 0usize;
    let mut branch_proofs = Vec::with_capacity(emitter.branches.len());
    let mut shortest_witness: Option<NamespaceDefaultWitness> = None;

    for branch in &emitter.branches {
        let bp = prove_branch(branch);
        total_histories += bp.total_histories;
        failing_histories += bp.failing_histories;
        match bp.kind {
            BranchKind::Selected => {
                selected_total += bp.total_histories;
                selected_failures += bp.failing_histories;
            }
            BranchKind::Enumerate => {
                enumerate_total += bp.total_histories;
                enumerate_failures += bp.failing_histories;
            }
        }
        if let Some(w) = &bp.shortest_witness {
            let is_better = shortest_witness.as_ref().is_none_or(|cur| w.sort_key() < cur.sort_key());
            if is_better {
                shortest_witness = Some(w.clone());
            }
        }
        branch_proofs.push(bp);
    }

    Ok(NamespaceDefaultProof {
        total_histories,
        failing_histories,
        selected_total,
        selected_failures,
        enumerate_total,
        enumerate_failures,
        branches: branch_proofs,
        shortest_witness,
    })
}

/// Evaluates all `134` finite setter-delivery histories (`11 + 121 + 2`) on a single branch.
pub fn prove_branch(branch: &SetterBranchIr) -> BranchProof {
    let mut total_histories = 0usize;
    let mut failing_histories = 0usize;
    let mut shortest_witness: Option<NamespaceDefaultWitness> = None;

    // Length 1: 11 present-default deliveries + 1 all-absent delivery = 12 histories.
    for &v in &TaggedValue::PRESENT_VALUES {
        let seq = [v];
        evaluate_history(branch, &seq, &mut total_histories, &mut failing_histories, &mut shortest_witness);
    }
    evaluate_history(branch, &[TaggedValue::Absent], &mut total_histories, &mut failing_histories, &mut shortest_witness);

    // Length 2: 11 * 11 = 121 present-default deliveries + 1 all-absent delivery = 122 histories.
    for &v1 in &TaggedValue::PRESENT_VALUES {
        for &v2 in &TaggedValue::PRESENT_VALUES {
            let seq = [v1, v2];
            evaluate_history(branch, &seq, &mut total_histories, &mut failing_histories, &mut shortest_witness);
        }
    }
    evaluate_history(
        branch,
        &[TaggedValue::Absent, TaggedValue::Absent],
        &mut total_histories,
        &mut failing_histories,
        &mut shortest_witness,
    );

    debug_assert_eq!(total_histories, HISTORIES_PER_BRANCH);

    BranchProof { kind: branch.kind, label: branch.label.clone(), total_histories, failing_histories, shortest_witness }
}

fn evaluate_history(
    branch: &SetterBranchIr,
    deliveries: &[TaggedValue],
    total_histories: &mut usize,
    failing_histories: &mut usize,
    shortest_witness: &mut Option<NamespaceDefaultWitness>,
) {
    *total_histories += 1;
    if let Some((delivery_index, expected, actual)) = simulate_history(&branch.ops, deliveries) {
        *failing_histories += 1;
        let candidate_key = (deliveries.len(), branch.kind, deliveries);
        let is_better = shortest_witness.as_ref().is_none_or(|cur| candidate_key < cur.sort_key());
        if is_better {
            let trace = replay_witness_trace(&branch.ops, deliveries);
            *shortest_witness = Some(NamespaceDefaultWitness {
                branch_kind: branch.kind,
                branch_label: branch.label.clone(),
                deliveries: deliveries.to_vec(),
                delivery_index,
                expected,
                actual,
                trace,
            });
        }
    }
}

/// Runs a delivery sequence through `ops` in order, observing the `default` slot after each
/// completed setter delivery against `expected = has_own_default ? default_value : namespace`.
fn simulate_history(ops: &[SetterOp], deliveries: &[TaggedValue]) -> Option<(usize, TaggedValue, TaggedValue)> {
    let mut slot: Option<TaggedValue> = None;

    for (idx, &delivered) in deliveries.iter().enumerate() {
        let present = delivered.is_present();
        for op in ops {
            match *op {
                SetterOp::AssignDefault { mode, fallback_is_namespace } => {
                    if fallback_is_namespace {
                        let use_default = match mode {
                            DefaultAssignMode::LogicalOr => delivered.is_truthy(),
                            DefaultAssignMode::NullishCoalescing => present && !delivered.is_nullish(),
                            DefaultAssignMode::InPresenceCheck | DefaultAssignMode::InverseInPresenceCheck => present,
                            DefaultAssignMode::Direct => true,
                        };
                        slot = Some(if use_default {
                            if present { delivered } else { TaggedValue::Undefined }
                        } else {
                            TaggedValue::Namespace
                        });
                    } else if mode == DefaultAssignMode::Direct {
                        slot = Some(if present { delivered } else { TaggedValue::Undefined });
                    }
                }
                SetterOp::ForInCopy { skips_default, copies_own_enumerable } => {
                    if copies_own_enumerable && !skips_default && present {
                        slot = Some(delivered);
                    }
                }
                SetterOp::OtherWrite => {}
            }
        }

        let expected = if present { delivered } else { TaggedValue::Namespace };
        let actual = slot.unwrap_or(TaggedValue::Undefined);
        if actual != expected {
            return Some((idx + 1, expected, actual));
        }
    }

    None
}

fn replay_witness_trace(ops: &[SetterOp], deliveries: &[TaggedValue]) -> Vec<String> {
    let mut trace = Vec::new();
    let mut slot: Option<TaggedValue> = None;

    for (idx, &delivered) in deliveries.iter().enumerate() {
        let step = idx + 1;
        let present = delivered.is_present();
        let ns_desc =
            if present { format!("own {{ default: {} }}", delivered.label()) } else { "namespace without own `default`".to_string() };
        trace.push(format!("Delivery #{step}: setter receives {ns_desc}"));

        for op in ops {
            match *op {
                SetterOp::AssignDefault { mode, fallback_is_namespace } => {
                    if fallback_is_namespace {
                        let use_default = match mode {
                            DefaultAssignMode::LogicalOr => delivered.is_truthy(),
                            DefaultAssignMode::NullishCoalescing => present && !delivered.is_nullish(),
                            DefaultAssignMode::InPresenceCheck | DefaultAssignMode::InverseInPresenceCheck => present,
                            DefaultAssignMode::Direct => true,
                        };
                        let next =
                            if use_default { if present { delivered } else { TaggedValue::Undefined } } else { TaggedValue::Namespace };
                        slot = Some(next);
                        trace.push(format!("  {} -> provisional slot = {}", mode.label(), next.label()));
                    } else if mode == DefaultAssignMode::Direct {
                        let next = if present { delivered } else { TaggedValue::Undefined };
                        slot = Some(next);
                        trace.push(format!("  {} -> slot = {}", mode.label(), next.label()));
                    }
                }
                SetterOp::ForInCopy { skips_default, copies_own_enumerable } => {
                    if copies_own_enumerable && !skips_default && present {
                        slot = Some(delivered);
                        trace.push(format!("  property-copy loop restores own `default` -> slot = {}", delivered.label()));
                    } else {
                        trace
                            .push(format!("  property-copy loop leaves slot unchanged (skips_default={skips_default}, present={present})"));
                    }
                }
                SetterOp::OtherWrite => {}
            }
        }

        let expected = if present { delivered } else { TaggedValue::Namespace };
        let actual = slot.unwrap_or(TaggedValue::Undefined);
        if actual != expected {
            trace.push(format!("  Mismatch after delivery #{step}: observed slot = {}, expected {}", actual.label(), expected.label(),));
            break;
        }
    }

    trace
}

// ---------------------------------------------------------------------------
// StudyCase Builder & `--diff` Contrast
// ---------------------------------------------------------------------------

type Cache = BTreeMap<Vec<(BranchKind, Vec<SetterOp>)>, Result<NamespaceDefaultProof, String>>;

fn cached(cache: &mut Cache, emitter: &NamespaceDefaultEmitterIr) -> Result<NamespaceDefaultProof, String> {
    if !emitter.unknown_reasons.is_empty() {
        return prove_emitter(emitter);
    }
    let key = emitter.branches.iter().map(|b| (b.kind, b.ops.clone())).collect();
    cache.entry(key).or_insert_with(|| prove_emitter(emitter)).clone()
}

fn build_case(
    cache: &mut Cache,
    emitter: &NamespaceDefaultEmitterIr,
    base_emitter: Option<&NamespaceDefaultEmitterIr>,
    id: String,
) -> StudyCase {
    let scope = format!(
        "1 or 2 setter deliveries over {NUM_PRESENT_VALUES} own-default values (7 falsy: undefined, null, false, +0, -0, \"\", NaN; 4 truthy: true, 1, \"x\", distinct object) plus 1 all-absent history per length = {HISTORIES_PER_BRANCH} histories per branch",
    );
    let assumptions = vec![
        "System.register delivers an ordinary own-property namespace object with a stable key set and no custom getters or Proxy traps"
            .to_string(),
        "reference contract preserves own `default` values (including falsy and nullish values) and falls back to the namespace object only when `default` is absent"
            .to_string(),
        "subsequent property-copy loops execute to completion before consumers observe the imported binding".to_string(),
    ];

    let base_proof = base_emitter.and_then(|be| cached(cache, be).ok());

    match cached(cache, emitter) {
        Err(reason) => {
            let sites: Vec<StudySite> = emitter.sites.clone();
            let interactive = serde_json::json!({
                "status": "unknown",
                "setter_param": emitter.setter_param,
                "unknown_reason": reason,
            });
            StudyCase {
                study: "namespace-default".to_string(),
                id,
                title: format!("{} ({})", emitter.name, emitter.path),
                headline: format!("`{}` could not be proved within scope: {reason}", emitter.name),
                status: StudyStatus::Unknown,
                scope,
                assumptions,
                source_digests: emitter.source_digests.clone(),
                sites,
                summary_metrics: vec![("status".to_string(), "unknown".to_string())],
                input: String::new(),
                observations: vec![format!("Soundness blocker: {reason}")],
                alternatives: Vec::new(),
                interactive: Some(interactive),
                coverage: "0 histories evaluated (soundness blocker)".to_string(),
                unknown_reason: Some(reason),
            }
        }
        Ok(proof) => {
            let mut sites: Vec<StudySite> = Vec::new();
            // Put the first failing branch's site first so the CLI Finding points at the exact buggy line.
            if let Some(first_fail_idx) = proof.branches.iter().position(|b| b.failing_histories > 0) {
                sites.push(emitter.branches[first_fail_idx].site.clone());
            }
            for s in &emitter.sites {
                let candidate = s.clone();
                if !sites.iter().any(|existing| {
                    existing.path == candidate.path
                        && existing.line == candidate.line
                        && existing.column == candidate.column
                        && existing.label == candidate.label
                }) {
                    sites.push(candidate);
                }
            }

            let mut summary_metrics = vec![
                ("histories".to_string(), proof.total_histories.to_string()),
                ("failing_histories".to_string(), proof.failing_histories.to_string()),
                ("selected_failures".to_string(), format!("{} / {}", proof.selected_failures, proof.selected_total)),
                ("enumerate_failures".to_string(), format!("{} / {}", proof.enumerate_failures, proof.enumerate_total)),
            ];

            let branch_json: Vec<serde_json::Value> = emitter
                .branches
                .iter()
                .zip(proof.branches.iter())
                .map(|(ir, bp)| {
                    serde_json::json!({
                        "kind": bp.kind.label(),
                        "label": bp.label,
                        "total_histories": bp.total_histories,
                        "failing_histories": bp.failing_histories,
                        "ops": ir.ops.iter().map(SetterOp::describe).collect::<Vec<_>>(),
                    })
                })
                .collect();

            let mut observations = Vec::new();
            let diff_contrast = base_proof.as_ref().map(|bp| {
                let text = format!(
                    "diff contrast vs base: {} / {} -> {} / {} failing histories (selected {} -> {}, enumerate {} -> {})",
                    bp.failing_histories,
                    bp.total_histories,
                    proof.failing_histories,
                    proof.total_histories,
                    bp.selected_failures,
                    proof.selected_failures,
                    bp.enumerate_failures,
                    proof.enumerate_failures,
                );
                summary_metrics.push(("base_failing_histories".to_string(), format!("{} / {}", bp.failing_histories, bp.total_histories)));
                serde_json::json!({
                    "base_failing": bp.failing_histories,
                    "head_failing": proof.failing_histories,
                    "base_total": bp.total_histories,
                    "head_total": proof.total_histories,
                    "base_selected_failures": bp.selected_failures,
                    "head_selected_failures": proof.selected_failures,
                    "base_enumerate_failures": bp.enumerate_failures,
                    "head_enumerate_failures": proof.enumerate_failures,
                    "summary": text,
                })
            });

            if let Some(w) = &proof.shortest_witness {
                let input = w.summary_line();
                let branch_breakdown = if proof.selected_total > 0 && proof.enumerate_total > 0 {
                    format!(
                        "selected {}/{}, enumerate {}/{}",
                        proof.selected_failures, proof.selected_total, proof.enumerate_failures, proof.enumerate_total
                    )
                } else if proof.selected_total > 0 {
                    format!("selected {}/{}", proof.selected_failures, proof.selected_total)
                } else {
                    format!("enumerate {}/{}", proof.enumerate_failures, proof.enumerate_total)
                };
                let headline = format!(
                    "`{}` substitutes the namespace object for an explicit own falsy/nullish `default` export ({} / {} histories: {branch_breakdown})",
                    emitter.name, proof.failing_histories, proof.total_histories,
                );
                if let Some(dc) = &diff_contrast
                    && let Some(s) = dc["summary"].as_str()
                {
                    observations.push(s.to_string());
                }
                observations.push(w.trace.join(" -> "));

                let param = &emitter.setter_param;
                let alternatives = vec![
                    StudyAlternative {
                        id: "current".to_string(),
                        label: "Current truthiness/nullishness fallback".to_string(),
                        summary: format!(
                            "{} / {} histories substitute namespace for own `default`",
                            proof.failing_histories, proof.total_histories
                        ),
                        outcome: vec![input.clone()],
                        code: None,
                        highlight: None,
                        breaks: true,
                    },
                    StudyAlternative {
                        id: "in-presence-check".to_string(),
                        label: format!("Check property presence (`\"default\" in {param} ? {param}[\"default\"] : {param}`)"),
                        summary: format!(
                            "0 / {} failures: tests property presence separately from value truthiness/nullishness",
                            proof.total_histories
                        ),
                        outcome: vec![format!(
                            "own {{ default: {} }} preserves {}; absent `default` falls back to namespace",
                            w.expected.label(),
                            w.expected.label(),
                        )],
                        code: None,
                        highlight: None,
                        breaks: false,
                    },
                ];

                let delivery_labels: Vec<&str> = w.deliveries.iter().map(|v| v.label()).collect();
                let mut interactive = serde_json::json!({
                    "status": "witness",
                    "setter_param": emitter.setter_param,
                    "total_histories": proof.total_histories,
                    "failing_histories": proof.failing_histories,
                    "selected_total": proof.selected_total,
                    "selected_failures": proof.selected_failures,
                    "enumerate_total": proof.enumerate_total,
                    "enumerate_failures": proof.enumerate_failures,
                    "branches": branch_json,
                    "witness": {
                        "branch": w.branch_label,
                        "deliveries": delivery_labels,
                        "delivery_index": w.delivery_index,
                        "expected": w.expected.label(),
                        "actual": w.actual.label(),
                        "trace": w.trace,
                    },
                });
                if let Some(dc) = diff_contrast {
                    interactive["diff_contrast"] = dc;
                }

                StudyCase {
                    study: "namespace-default".to_string(),
                    id,
                    title: format!("{} ({})", emitter.name, emitter.path),
                    headline,
                    status: StudyStatus::Witness,
                    scope,
                    assumptions,
                    source_digests: emitter.source_digests.clone(),
                    sites,
                    summary_metrics,
                    input,
                    observations,
                    alternatives,
                    interactive: Some(interactive),
                    coverage: format!("{} / {} histories fail ({branch_breakdown})", proof.failing_histories, proof.total_histories),
                    unknown_reason: None,
                }
            } else {
                if let Some(dc) = &diff_contrast
                    && let Some(s) = dc["summary"].as_str()
                {
                    observations.push(s.to_string());
                }
                observations.push(format!(
                    "All {} setter-delivery histories preserve own `default` exports and fall back to namespace only when absent",
                    proof.total_histories
                ));

                let mut interactive = serde_json::json!({
                    "status": "exhaustive_within_scope",
                    "setter_param": emitter.setter_param,
                    "total_histories": proof.total_histories,
                    "failing_histories": 0usize,
                    "selected_total": proof.selected_total,
                    "selected_failures": 0usize,
                    "enumerate_total": proof.enumerate_total,
                    "enumerate_failures": 0usize,
                    "branches": branch_json,
                });
                if let Some(dc) = diff_contrast {
                    interactive["diff_contrast"] = dc;
                }

                StudyCase {
                    study: "namespace-default".to_string(),
                    id,
                    title: format!("{} ({})", emitter.name, emitter.path),
                    headline: format!(
                        "`{}` preserves explicit own falsy/nullish `default` exports across all {} histories (0 substitutions)",
                        emitter.name, proof.total_histories,
                    ),
                    status: StudyStatus::ExhaustiveWithinScope,
                    scope,
                    assumptions,
                    source_digests: emitter.source_digests.clone(),
                    sites,
                    summary_metrics,
                    input: String::new(),
                    observations,
                    alternatives: Vec::new(),
                    interactive: Some(interactive),
                    coverage: format!("0 / {} histories fail", proof.total_histories),
                    unknown_reason: None,
                }
            }
        }
    }
}

/// Runs the exact finite setter-delivery prover over `program` (with optional `before` program
/// for `--diff` contrast).
pub fn run(program: &Program, before: Option<&Program>) -> Vec<StudyCase> {
    let head_ir = value_flow::setters(program);
    let base_map: BTreeMap<(String, String), NamespaceDefaultEmitterIr> = before
        .map(value_flow::setters)
        .map(|ir| ir.into_iter().map(|e| ((e.path.clone(), e.name.clone()), e)).collect())
        .unwrap_or_default();

    let mut id_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut cases = Vec::new();

    let mut cache = Cache::new();
    for emitter in &head_ir {
        let base_id = format!("namespace-default:{}:{}", emitter.path, emitter.name);
        let count = id_counts.entry(base_id.clone()).or_insert(0);
        *count += 1;
        let id = if *count == 1 {
            base_id
        } else {
            let line = emitter.sites.first().map_or(1, |s| s.line);
            format!("{base_id}:L{line}")
        };
        let base_emitter = base_map.get(&(emitter.path.clone(), emitter.name.clone()));
        cases.push(build_case(&mut cache, emitter, base_emitter, id));
    }

    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

// These are the words emitted by the generator. Quoted strings stay distinct from bindings.
fn words(mut code: &str) -> Vec<&str> {
    let mut out = vec![];
    while !code.is_empty() {
        code = code.trim_start();
        let Some(ch) = code.chars().next() else { break };
        if let Some(comment) = code.strip_prefix("//") {
            code = comment.split_once('\n').map_or("", |(_, rest)| rest);
            continue;
        }
        if let Some(comment) = code.strip_prefix("/*") {
            code = comment.split_once("*/").map_or("", |(_, rest)| rest);
            continue;
        }
        let len = if ch.is_alphanumeric() || matches!(ch, '_' | '$') {
            code.find(|c: char| !c.is_alphanumeric() && !matches!(c, '_' | '$')).unwrap_or(code.len())
        } else if matches!(ch, '\'' | '"') {
            let Some(end) = code[1..].find(ch) else { break };
            end + 2
        } else {
            ["!==", "===", "!=", "==", "||", "??", "=>"].iter().find(|op| code.starts_with(**op)).map_or(ch.len_utf8(), |op| op.len())
        };
        let (word, rest) = code.split_at(len);
        code = rest;
        out.push(match word {
            "'default'" => "\"default\"",
            _ => word,
        });
        if out.ends_with(&["[", "\"default\"", "]"]) {
            out.truncate(out.len() - 3);
            out.extend([".", "default"]);
        }
    }
    out
}

fn has(tokens: &[&str], pattern: &[&str]) -> bool {
    tokens.windows(pattern.len()).any(|w| w == pattern)
}

fn setter_mode(rhs: &[&str], param: &str) -> Option<DefaultAssignMode> {
    use DefaultAssignMode::*;
    let rhs: Vec<_> = rhs.iter().copied().filter(|s| !matches!(*s, "(" | ")")).collect();
    match rhs.as_slice() {
        [a, ".", "default", op, b] if *a == param && *b == param => match *op {
            "||" => Some(LogicalOr),
            "??" => Some(NullishCoalescing),
            _ => None,
        },
        ["\"default\"", "in", a, "?", b, ".", "default", ":", c] if [*a, *b, *c] == [param; 3] => Some(InPresenceCheck),
        ["!", "\"default\"", "in", a, "?", b, ":", c, ".", "default"] if [*a, *b, *c] == [param; 3] => Some(InverseInPresenceCheck),
        [a, ".", "default", "?", b, ".", "default", ":", c] | ["!", a, ".", "default", "?", c, ":", b, ".", "default"]
            if [*a, *b, *c] == [param; 3] =>
        {
            Some(LogicalOr)
        }
        [a, ".", "default", "!=", "null", "?", b, ".", "default", ":", c]
        | [a, ".", "default", "==", "null", "?", c, ":", b, ".", "default"]
            if [*a, *b, *c] == [param; 3] =>
        {
            Some(NullishCoalescing)
        }
        [a, ".", "default"] if *a == param => Some(Direct),
        _ => None,
    }
}

fn copy_after(body: &[&str], target: &str, param: &str) -> Option<SetterOp> {
    let (i, key) = body.windows(9).enumerate().find_map(|(i, w)| match w {
        [dst, "[", k, "]", "=", src, "[", j, "]"] if *dst == target && *src == param && k == j => Some((i, *k)),
        _ => None,
    })?;
    let prefix = &body[..i];
    if !(has(prefix, &["Object", ".", "keys", "(", param, ")"]) || has(prefix, &[key, "in", param])) {
        return None;
    }
    let skips_default = has(prefix, &[key, "!==", "\"default\""])
        || has(prefix, &[key, "!=", "\"default\""])
        || has(prefix, &[key, "===", "\"default\"", ")", "return"])
        || has(prefix, &[key, "===", "\"default\"", ")", "continue"]);
    Some(SetterOp::ForInCopy { skips_default, copies_own_enumerable: true })
}

pub(super) fn generated(code: &str, site: &StudySite) -> Result<(String, Vec<SetterBranchIr>), String> {
    let tokens = words(code);
    let Some(register) = tokens.windows(4).position(|w| w == ["System", ".", "register", "("]) else {
        return Err("unverified register wiring".into());
    };
    let tokens = &tokens[register..];
    if has(tokens, &["new", "Proxy"]) || has(tokens, &["Object", ".", "defineProperty"]) && has(tokens, &["\"default\"", ",", "{", "get"]) {
        return Err("custom Proxy or default getter".into());
    }
    let Some(start) = tokens.windows(3).position(|w| w == ["setters", ":", "["]) else { return Err("no wired setters array".into()) };
    let mut rest = &tokens[start + 3..];
    let mut branches = vec![];
    let mut parameter = None;
    while let ["function", "(", param, ")", "{", tail @ ..] | ["(", param, ")", "=>", "{", tail @ ..] | [param, "=>", "{", tail @ ..] = rest
    {
        parameter.get_or_insert(*param);
        let mut depth = 1;
        let end = tail
            .iter()
            .position(|&t| {
                match t {
                    "{" => depth += 1,
                    "}" => depth -= 1,
                    _ => {}
                }
                depth == 0
            })
            .ok_or("incomplete setter body")?;
        let body = &tail[..end];
        let mut targets = BTreeMap::<&str, Vec<SetterOp>>::new();
        for i in 0..body.len() {
            let rhs = match &body[i + 1..] {
                [".", "default", "=", rhs @ ..] => rhs,
                ["=", rhs @ ..] if i == 0 || matches!(body[i - 1], ";" | "{") => rhs,
                _ => continue,
            };
            let end = rhs.iter().position(|&w| w == ";").unwrap_or(rhs.len());
            let Some(mode) = setter_mode(&rhs[..end], param) else {
                if body[i + 1] == "." {
                    return Err("unresolved default expression".into());
                }
                continue;
            };
            let ops = targets.entry(body[i]).or_default();
            ops.push(SetterOp::AssignDefault { mode, fallback_is_namespace: mode != DefaultAssignMode::Direct });
            let next = &rhs[end..];
            let until = next.windows(3).position(|w| w == [".", "default", "="]).unwrap_or(next.len());
            if let Some(copy) = copy_after(&next[..until], body[i], param) {
                ops.push(copy);
            }
        }
        for ops in targets.into_values() {
            let kind =
                if ops.iter().any(|op| matches!(op, SetterOp::ForInCopy { .. })) { BranchKind::Enumerate } else { BranchKind::Selected };
            branches.push(SetterBranchIr { kind, label: kind.label().into(), ops, site: site.clone() });
        }
        rest = &tail[end + 1..];
        if rest.first() == Some(&",") {
            rest = &rest[1..];
        }
    }
    if branches.is_empty() {
        return Err("no verified default assignment in the registered setters".into());
    }
    branches.sort_by_key(|b| b.kind);
    Ok((parameter.unwrap().into(), branches))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dummy_site() -> StudySite {
        StudySite { path: "src/emitter.js".to_string(), line: 1, column: 1, label: "test".to_string(), excerpt: String::new() }
    }

    #[test]
    fn exact_counts_match_logical_or_nullish_presence_and_restoring_copy_loop() {
        let selected_or = SetterBranchIr {
            kind: BranchKind::Selected,
            label: "selected".to_string(),
            ops: vec![SetterOp::AssignDefault { mode: DefaultAssignMode::LogicalOr, fallback_is_namespace: true }],
            site: dummy_site(),
        };
        let enumerate_or_restored = SetterBranchIr {
            kind: BranchKind::Enumerate,
            label: "enumerate".to_string(),
            ops: vec![
                SetterOp::AssignDefault { mode: DefaultAssignMode::LogicalOr, fallback_is_namespace: true },
                SetterOp::ForInCopy { skips_default: false, copies_own_enumerable: true },
            ],
            site: dummy_site(),
        };

        let p_sel = prove_branch(&selected_or);
        assert_eq!(p_sel.total_histories, 134);
        assert_eq!(p_sel.failing_histories, 112);
        let w = p_sel.shortest_witness.as_ref().unwrap();
        assert_eq!(w.deliveries, vec![TaggedValue::Undefined]);
        assert_eq!(w.expected, TaggedValue::Undefined);
        assert_eq!(w.actual, TaggedValue::Namespace);

        let p_enum = prove_branch(&enumerate_or_restored);
        assert_eq!(p_enum.total_histories, 134);
        assert_eq!(p_enum.failing_histories, 0);
        assert!(p_enum.shortest_witness.is_none());

        // Nullish coalescing without restoring copy loop: 2 + (121 - 81) = 42 / 134.
        let selected_nullish = SetterBranchIr {
            kind: BranchKind::Selected,
            label: "selected".to_string(),
            ops: vec![SetterOp::AssignDefault { mode: DefaultAssignMode::NullishCoalescing, fallback_is_namespace: true }],
            site: dummy_site(),
        };
        let p_nullish = prove_branch(&selected_nullish);
        assert_eq!(p_nullish.total_histories, 134);
        assert_eq!(p_nullish.failing_histories, 42);
        let wn = p_nullish.shortest_witness.as_ref().unwrap();
        assert_eq!(wn.deliveries, vec![TaggedValue::Undefined]);
        assert_eq!(wn.actual, TaggedValue::Namespace);

        // Presence check and inverse presence check: 0 / 134.
        for mode in [DefaultAssignMode::InPresenceCheck, DefaultAssignMode::InverseInPresenceCheck] {
            let safe = SetterBranchIr {
                kind: BranchKind::Selected,
                label: "selected".to_string(),
                ops: vec![SetterOp::AssignDefault { mode, fallback_is_namespace: true }],
                site: dummy_site(),
            };
            let p_safe = prove_branch(&safe);
            assert_eq!(p_safe.total_histories, 134);
            assert_eq!(p_safe.failing_histories, 0);
            assert!(p_safe.shortest_witness.is_none());
        }

        // Copy loop that skips `default` still fails 112 / 134.
        let skipped_loop = SetterBranchIr {
            kind: BranchKind::Enumerate,
            label: "enumerate".to_string(),
            ops: vec![
                SetterOp::AssignDefault { mode: DefaultAssignMode::LogicalOr, fallback_is_namespace: true },
                SetterOp::ForInCopy { skips_default: true, copies_own_enumerable: true },
            ],
            site: dummy_site(),
        };
        let p_skipped = prove_branch(&skipped_loop);
        assert_eq!(p_skipped.total_histories, 134);
        assert_eq!(p_skipped.failing_histories, 112);
    }
}
