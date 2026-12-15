//! Pure Rust Finite Acceptance-Boundary Prover for `--study schema`.
//!
//! Evaluates declarative `allOf` schema importers, runtime intersection validators, and reachable
//! JSON Schema exporters across the exact finite 3-key universe `{a, b, c}`:
//! `8` closed key sets × `8` open key sets × `2` operand orders × `8` object inputs = `1,024`
//! object cases (`432` valid where `input ⊆ closed`, `592` invalid where `input ⊄ closed`), plus
//! `384` wrong-kind controls (`null`, number, array across all `128` schemas) and `576` control
//! pairs (`512` open/open + `64` symmetric closed/closed).

use super::word_flow;
use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ObjectPolicySupport {
    /// Importer constructs both closed (`additionalProperties: false`) and open object schemas.
    ClosedAndOpen,
    /// Importer only constructs open objects (never enforces `additionalProperties: false`).
    OpenOnly,
    /// Importer only constructs closed/strict objects (no open object branch).
    ClosedOnly,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum IntersectionIssuePolicy {
    /// Preserves every member's rejections (`L OR R`), including `unrecognized_keys`.
    IndependentConjunction,
    /// Filters `unrecognized_keys` to keys rejected by both branches (`L AND R`), or suppresses
    /// `unrecognized_keys` when the sibling branch accepts the key / has no key rejection.
    IntersectUnrecognizedKeys,
    /// Conditional `L AND R` filter guarded by an independence flag; `flag_enabled_by_importer`
    /// records whether the linked `allOf` importer satisfies that guard.
    IntersectUnlessIndependent { flag_enabled_by_importer: bool },
    /// Merges both branches' allowed key sets into one shape before validating extra keys.
    MergedAllowedKeys,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ExporterPolicy {
    /// No reachable schema exporter found.
    None,
    /// Emits `{ allOf: [export(left), export(right)] }` preserving each member's closed/open policy.
    PreserveAllOf,
    /// Emits `allOf` but strips/omits `additionalProperties: false` on intersection members.
    StripMemberClosedInAllOf,
    /// Flattens intersection objects into a single merged object whose `additionalProperties` is open
    /// whenever either operand is open.
    FlattenOpenObject,
    /// Flattens intersection objects into a single closed object with merged `properties`
    /// (`K_closed ∪ K_open`, `additionalProperties: false`).
    FlattenClosedMergedProperties,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SchemaOpaqueBlocker {
    pub site: StudySite,
    pub detail: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SchemaCompositionIr {
    pub id_key: String,
    pub importer_path: String,
    pub importer_name: String,
    pub importer_digest: String,
    pub validator_path: String,
    pub validator_name: String,
    pub validator_digest: String,
    pub exporter_path: Option<String>,
    pub exporter_name: Option<String>,
    pub exporter_digest: Option<String>,

    pub dialect: String,
    pub object_policy: ObjectPolicySupport,
    pub importer_sets_independent: bool,
    pub importer_flag_detail: Option<String>,
    pub validator_policy: IntersectionIssuePolicy,
    pub validator_rejects_wrong_kind: bool,
    pub validator_detail: String,
    pub exporter_policy: ExporterPolicy,
    pub exporter_detail: Option<String>,

    pub importer_site: StudySite,
    pub allof_fold_site: StudySite,
    pub validator_site: StudySite,
    pub issue_merge_site: Option<StudySite>,
    pub exporter_site: Option<StudySite>,
    pub opaque_blocker: Option<SchemaOpaqueBlocker>,
}

const KEY_NAMES: [&str; 3] = ["a", "b", "c"];
const KEY_SUBSETS: u8 = 8; // 2^3 subsets over {a, b, c}

const INDEPENDENT_FIX_SNIPPET: &str = "\
// Mark imported JSON Schema allOf intersections independent (L OR R)
// without changing the ordinary intersection operator for other callers.
const combined = intersection(left, right, { independent: true });
// In validator: if (def.independent) return { value, issues: [...left.issues, ...right.issues] };
// In exporter:  if (def.independent) return { allOf: [exportSchema(left), exportSchema(right)] };";

// ---------------------------------------------------------------------------
// Finite 3-Key Schema Semantics
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum MemberSchema {
    ClosedObject { keys: u8 },
    OpenObject { keys: u8 },
}

impl MemberSchema {
    fn keys(self) -> u8 {
        match self {
            Self::ClosedObject { keys } | Self::OpenObject { keys } => keys,
        }
    }

    fn is_closed(self) -> bool {
        matches!(self, Self::ClosedObject { .. })
    }

    fn describe(self) -> String {
        match self {
            Self::ClosedObject { keys } => format!("closed {} (additionalProperties: false)", format_key_set(keys)),
            Self::OpenObject { keys } => format!("open {} (additionalProperties: true)", format_key_set(keys)),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum InputValue {
    Object { keys: u8 },
    Null,
    Number,
    Array,
}

impl InputValue {
    const WRONG_KINDS: [Self; 3] = [Self::Null, Self::Number, Self::Array];

    fn describe(self) -> String {
        match self {
            Self::Object { keys } => format_object_literal(keys),
            Self::Null => "null".to_string(),
            Self::Number => "1".to_string(),
            Self::Array => "[]".to_string(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct MemberOutcome {
    wrong_kind: bool,
    unrecognized_keys: u8,
}

impl MemberOutcome {
    fn accepts(self) -> bool {
        !self.wrong_kind && self.unrecognized_keys == 0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum EffectiveValidatorPolicy {
    IndependentConjunction,
    IntersectUnrecognizedKeys,
    MergedAllowedKeys,
}

impl EffectiveValidatorPolicy {
    fn from_ir(policy: IntersectionIssuePolicy) -> Self {
        match policy {
            IntersectionIssuePolicy::IndependentConjunction => Self::IndependentConjunction,
            IntersectionIssuePolicy::IntersectUnrecognizedKeys => Self::IntersectUnrecognizedKeys,
            IntersectionIssuePolicy::IntersectUnlessIndependent { flag_enabled_by_importer } => {
                if flag_enabled_by_importer {
                    Self::IndependentConjunction
                } else {
                    Self::IntersectUnrecognizedKeys
                }
            }
            IntersectionIssuePolicy::MergedAllowedKeys => Self::MergedAllowedKeys,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ExportedSchema {
    AllOf(MemberSchema, MemberSchema),
    Single(MemberSchema),
}

fn eval_member(schema: MemberSchema, input: InputValue) -> MemberOutcome {
    match input {
        InputValue::Null | InputValue::Number | InputValue::Array => MemberOutcome { wrong_kind: true, unrecognized_keys: 0 },
        InputValue::Object { keys } => match schema {
            MemberSchema::ClosedObject { keys: allowed } => MemberOutcome { wrong_kind: false, unrecognized_keys: keys & !allowed },
            MemberSchema::OpenObject { .. } => MemberOutcome { wrong_kind: false, unrecognized_keys: 0 },
        },
    }
}

fn eval_spec_allof(left: MemberSchema, right: MemberSchema, input: InputValue) -> bool {
    eval_member(left, input).accepts() && eval_member(right, input).accepts()
}

fn eval_composite(
    policy: EffectiveValidatorPolicy,
    rejects_wrong_kind: bool,
    left: MemberSchema,
    right: MemberSchema,
    input: InputValue,
) -> bool {
    let l = eval_member(left, input);
    let r = eval_member(right, input);
    if rejects_wrong_kind && (l.wrong_kind || r.wrong_kind) {
        return false;
    }
    match policy {
        EffectiveValidatorPolicy::IndependentConjunction => (l.unrecognized_keys | r.unrecognized_keys) == 0,
        EffectiveValidatorPolicy::IntersectUnrecognizedKeys => (l.unrecognized_keys & r.unrecognized_keys) == 0,
        EffectiveValidatorPolicy::MergedAllowedKeys => match input {
            InputValue::Object { keys } => {
                if !left.is_closed() || !right.is_closed() {
                    true
                } else {
                    (keys & !(left.keys() | right.keys())) == 0
                }
            }
            _ => !rejects_wrong_kind,
        },
    }
}

fn export_intersection(policy: ExporterPolicy, left: MemberSchema, right: MemberSchema) -> Option<ExportedSchema> {
    match policy {
        ExporterPolicy::None => None,
        ExporterPolicy::PreserveAllOf => Some(ExportedSchema::AllOf(left, right)),
        ExporterPolicy::StripMemberClosedInAllOf => {
            Some(ExportedSchema::AllOf(MemberSchema::OpenObject { keys: left.keys() }, MemberSchema::OpenObject { keys: right.keys() }))
        }
        ExporterPolicy::FlattenOpenObject => {
            let merged_keys = left.keys() | right.keys();
            if left.is_closed() && right.is_closed() {
                Some(ExportedSchema::Single(MemberSchema::ClosedObject { keys: merged_keys }))
            } else {
                Some(ExportedSchema::Single(MemberSchema::OpenObject { keys: merged_keys }))
            }
        }
        ExporterPolicy::FlattenClosedMergedProperties => {
            let merged_keys = left.keys() | right.keys();
            if left.is_closed() || right.is_closed() {
                Some(ExportedSchema::Single(MemberSchema::ClosedObject { keys: merged_keys }))
            } else {
                Some(ExportedSchema::Single(MemberSchema::OpenObject { keys: merged_keys }))
            }
        }
    }
}

fn eval_exported_independent(exported: ExportedSchema, input: InputValue) -> bool {
    match exported {
        ExportedSchema::AllOf(l, r) => eval_spec_allof(l, r, input),
        ExportedSchema::Single(m) => eval_member(m, input).accepts(),
    }
}

fn eval_reimport(exported: ExportedSchema, policy: EffectiveValidatorPolicy, rejects_wrong_kind: bool, input: InputValue) -> bool {
    match exported {
        ExportedSchema::AllOf(l, r) => eval_composite(policy, rejects_wrong_kind, l, r, input),
        ExportedSchema::Single(m) => eval_member(m, input).accepts(),
    }
}

// ---------------------------------------------------------------------------
// Exhaustive Matrix Proof
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryWitness {
    pub closed_keys: u8,
    pub open_keys: u8,
    pub closed_first: bool,
    pub input_keys: u8,
    pub member1_accepts: bool,
    pub member2_accepts: bool,
    pub spec_accepts: bool,
    pub composite_accepts: bool,
    pub exported_accepts: Option<bool>,
    pub reimport_accepts: Option<bool>,
}

impl BoundaryWitness {
    fn rank(&self) -> (u32, bool, u32, u32, u8, u8, u8, u8) {
        (
            self.input_keys.count_ones(),
            self.closed_keys == 0,
            self.closed_keys.count_ones(),
            self.open_keys.count_ones(),
            u8::from(!self.closed_first),
            self.closed_keys,
            self.open_keys,
            self.input_keys,
        )
    }

    fn left_member(&self) -> MemberSchema {
        if self.closed_first {
            MemberSchema::ClosedObject { keys: self.closed_keys }
        } else {
            MemberSchema::OpenObject { keys: self.open_keys }
        }
    }

    fn right_member(&self) -> MemberSchema {
        if self.closed_first {
            MemberSchema::OpenObject { keys: self.open_keys }
        } else {
            MemberSchema::ClosedObject { keys: self.closed_keys }
        }
    }
}

#[derive(Debug, Clone)]
pub struct SchemaProof {
    pub total_object_cases: usize,
    pub valid_total: usize,
    pub valid_composite_agreed: usize,
    pub valid_exported_agreed: Option<usize>,
    pub valid_reimport_agreed: Option<usize>,
    pub invalid_total: usize,
    pub composite_false_accepts: usize,
    pub exported_false_accepts: Option<usize>,
    pub reimport_false_accepts: Option<usize>,
    pub wrong_kind_total: usize,
    pub wrong_kind_rejected: usize,
    pub open_open_total: usize,
    pub open_open_clean: usize,
    pub closed_closed_total: usize,
    pub closed_closed_clean: usize,
    pub shortest_witness: Option<BoundaryWitness>,
}

impl SchemaProof {
    pub fn max_false_accepts(&self) -> usize {
        self.composite_false_accepts.max(self.exported_false_accepts.unwrap_or(0)).max(self.reimport_false_accepts.unwrap_or(0))
    }

    pub fn has_disagreement(&self) -> bool {
        self.max_false_accepts() > 0
            || self.valid_composite_agreed < self.valid_total
            || self.valid_exported_agreed.is_some_and(|v| v < self.valid_total)
            || self.valid_reimport_agreed.is_some_and(|v| v < self.valid_total)
            || self.wrong_kind_rejected < self.wrong_kind_total
    }
}

/// Runs the `--study schema` prover against `head` (and optional `base` for `--diff`).
pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let pipelines = word_flow::schema(head);
    let before = base.map(word_flow::schema).unwrap_or_default();
    let mut proofs = BTreeMap::new();
    for ir in pipelines.iter().chain(&before).filter(|ir| ir.opaque_blocker.is_none()) {
        let proof = proofs.entry(ir.model()).or_insert_with(|| prove_composition(ir));
        if proof.has_disagreement() && ir.object_policy == ObjectPolicySupport::ClosedAndOpen {
            proofs.entry(ir.repaired_model()).or_insert_with(|| {
                let mut fixed = ir.clone();
                (_, fixed.validator_policy, fixed.exporter_policy, _) = ir.repaired_model();
                prove_composition(&fixed)
            });
        }
    }
    let mut by_key = BTreeMap::new();
    let mut by_paths = BTreeMap::new();
    for ir in &before {
        let proof = ir.opaque_blocker.is_none().then(|| &proofs[&ir.model()]);
        by_key.insert(&ir.id_key, proof);
        by_paths.insert((&ir.importer_path, &ir.validator_path), proof);
    }
    let mut used_ids = BTreeSet::new();
    pipelines
        .iter()
        .map(|ir| {
            let old = by_key.get(&ir.id_key).or_else(|| by_paths.get(&(&ir.importer_path, &ir.validator_path)));
            build_case(ir, &proofs, base.is_some(), old.copied(), &mut used_ids)
        })
        .collect()
}

type Model = (ObjectPolicySupport, IntersectionIssuePolicy, ExporterPolicy, bool);

impl SchemaCompositionIr {
    fn model(&self) -> Model {
        (self.object_policy, self.validator_policy, self.exporter_policy, self.validator_rejects_wrong_kind)
    }

    fn repaired_model(&self) -> Model {
        let export = if self.exporter_policy == ExporterPolicy::None { ExporterPolicy::None } else { ExporterPolicy::PreserveAllOf };
        (self.object_policy, IntersectionIssuePolicy::IndependentConjunction, export, self.validator_rejects_wrong_kind)
    }
}

/// Exhaustively proves acceptance-boundary equivalence for a single extracted schema pipeline.
pub fn prove_composition(ir: &SchemaCompositionIr) -> SchemaProof {
    let eff_val = EffectiveValidatorPolicy::from_ir(ir.validator_policy);
    let has_exporter = ir.exporter_policy != ExporterPolicy::None;

    // Control 1: Open/Open (8 x 8 x 8 = 512 cases)
    let mut open_open_total = 0usize;
    let mut open_open_clean = 0usize;
    for k1 in 0..KEY_SUBSETS {
        for k2 in 0..KEY_SUBSETS {
            let l = MemberSchema::OpenObject { keys: k1 };
            let r = MemberSchema::OpenObject { keys: k2 };
            for x in 0..KEY_SUBSETS {
                let input = InputValue::Object { keys: x };
                let spec = eval_spec_allof(l, r, input);
                let comp = eval_composite(eff_val, ir.validator_rejects_wrong_kind, l, r, input);
                open_open_total += 1;
                if spec == comp {
                    open_open_clean += 1;
                }
            }
        }
    }

    // Control 2: Symmetric Closed/Closed (8 x 8 = 64 cases)
    let mut closed_closed_total = 0usize;
    let mut closed_closed_clean = 0usize;
    for k in 0..KEY_SUBSETS {
        let l = MemberSchema::ClosedObject { keys: k };
        let r = MemberSchema::ClosedObject { keys: k };
        for x in 0..KEY_SUBSETS {
            let input = InputValue::Object { keys: x };
            let spec = eval_spec_allof(l, r, input);
            let comp = eval_composite(eff_val, ir.validator_rejects_wrong_kind, l, r, input);
            closed_closed_total += 1;
            if spec == comp {
                closed_closed_clean += 1;
            }
        }
    }

    // If importer only creates open objects or only closed objects (no closed+open composition
    // surface), report the control universe cleanly without blaming closed+open composition.
    if ir.object_policy != ObjectPolicySupport::ClosedAndOpen {
        let (total, clean) = match ir.object_policy {
            ObjectPolicySupport::OpenOnly => (open_open_total, open_open_clean),
            ObjectPolicySupport::ClosedOnly => (closed_closed_total, closed_closed_clean),
            ObjectPolicySupport::ClosedAndOpen => unreachable!(),
        };
        let invalid_total = if ir.object_policy == ObjectPolicySupport::ClosedOnly { total - 27 } else { 0 };
        let valid_total = total - invalid_total;
        return SchemaProof {
            total_object_cases: total,
            valid_total,
            valid_composite_agreed: valid_total,
            valid_exported_agreed: has_exporter.then_some(valid_total),
            valid_reimport_agreed: has_exporter.then_some(valid_total),
            invalid_total,
            composite_false_accepts: total - clean,
            exported_false_accepts: has_exporter.then_some(0),
            reimport_false_accepts: has_exporter.then_some(0),
            wrong_kind_total: 0,
            wrong_kind_rejected: 0,
            open_open_total,
            open_open_clean,
            closed_closed_total,
            closed_closed_clean,
            shortest_witness: None,
        };
    }

    // Primary finite matrix: 8 closed x 8 open x 2 orders x 8 object inputs = 1,024 cases
    // (432 valid, 592 invalid) + 128 x 3 = 384 wrong-kind controls.
    let mut total_object_cases = 0usize;
    let mut valid_total = 0usize;
    let mut valid_composite_agreed = 0usize;
    let mut valid_exported_agreed = 0usize;
    let mut valid_reimport_agreed = 0usize;
    let mut invalid_total = 0usize;
    let mut composite_false_accepts = 0usize;
    let mut exported_false_accepts = 0usize;
    let mut reimport_false_accepts = 0usize;
    let mut wrong_kind_total = 0usize;
    let mut wrong_kind_rejected = 0usize;
    let mut shortest_witness: Option<BoundaryWitness> = None;

    for closed_keys in 0..KEY_SUBSETS {
        for open_keys in 0..KEY_SUBSETS {
            for closed_first in [true, false] {
                let (left, right) = if closed_first {
                    (MemberSchema::ClosedObject { keys: closed_keys }, MemberSchema::OpenObject { keys: open_keys })
                } else {
                    (MemberSchema::OpenObject { keys: open_keys }, MemberSchema::ClosedObject { keys: closed_keys })
                };
                let exported = export_intersection(ir.exporter_policy, left, right);

                for input_keys in 0..KEY_SUBSETS {
                    let input = InputValue::Object { keys: input_keys };
                    let m1 = eval_member(left, input).accepts();
                    let m2 = eval_member(right, input).accepts();
                    let spec = eval_spec_allof(left, right, input);
                    let comp = eval_composite(eff_val, ir.validator_rejects_wrong_kind, left, right, input);
                    let exp_acc = exported.map(|e| eval_exported_independent(e, input));
                    let reimp_acc = exported.map(|e| eval_reimport(e, eff_val, ir.validator_rejects_wrong_kind, input));

                    total_object_cases += 1;
                    if spec {
                        valid_total += 1;
                        if comp {
                            valid_composite_agreed += 1;
                        }
                        if exp_acc == Some(true) {
                            valid_exported_agreed += 1;
                        }
                        if reimp_acc == Some(true) {
                            valid_reimport_agreed += 1;
                        }
                    } else {
                        invalid_total += 1;
                        if comp {
                            composite_false_accepts += 1;
                        }
                        if exp_acc == Some(true) {
                            exported_false_accepts += 1;
                        }
                        if reimp_acc == Some(true) {
                            reimport_false_accepts += 1;
                        }

                        let any_false_accept = comp || exp_acc == Some(true) || reimp_acc == Some(true);
                        if any_false_accept {
                            let cand = BoundaryWitness {
                                closed_keys,
                                open_keys,
                                closed_first,
                                input_keys,
                                member1_accepts: m1,
                                member2_accepts: m2,
                                spec_accepts: spec,
                                composite_accepts: comp,
                                exported_accepts: exp_acc,
                                reimport_accepts: reimp_acc,
                            };
                            if shortest_witness.as_ref().is_none_or(|best| cand.rank() < best.rank()) {
                                shortest_witness = Some(cand);
                            }
                        }
                    }
                }

                for wk in InputValue::WRONG_KINDS {
                    wrong_kind_total += 1;
                    let comp = eval_composite(eff_val, ir.validator_rejects_wrong_kind, left, right, wk);
                    if !comp {
                        wrong_kind_rejected += 1;
                    }
                }
            }
        }
    }

    SchemaProof {
        total_object_cases,
        valid_total,
        valid_composite_agreed,
        valid_exported_agreed: has_exporter.then_some(valid_exported_agreed),
        valid_reimport_agreed: has_exporter.then_some(valid_reimport_agreed),
        invalid_total,
        composite_false_accepts,
        exported_false_accepts: has_exporter.then_some(exported_false_accepts),
        reimport_false_accepts: has_exporter.then_some(reimport_false_accepts),
        wrong_kind_total,
        wrong_kind_rejected,
        open_open_total,
        open_open_clean,
        closed_closed_total,
        closed_closed_clean,
        shortest_witness,
    }
}

// ---------------------------------------------------------------------------
// StudyCase Builder & Diff Contrast
// ---------------------------------------------------------------------------

fn build_case(
    ir: &SchemaCompositionIr,
    proofs: &BTreeMap<Model, SchemaProof>,
    has_base: bool,
    base_match: Option<Option<&SchemaProof>>,
    used_ids: &mut BTreeSet<String>,
) -> StudyCase {
    let base_id = format!("schema:{}:{:05}:{:04}", ir.importer_path, ir.allof_fold_site.line, ir.allof_fold_site.column);
    let mut id = base_id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{base_id}-{suffix}");
        suffix += 1;
    }

    let mut sites = vec![ir.importer_site.clone(), ir.allof_fold_site.clone(), ir.validator_site.clone()];
    if let Some(merge_site) = &ir.issue_merge_site {
        sites.push(merge_site.clone());
    }
    if let Some(exp_site) = &ir.exporter_site {
        sites.push(exp_site.clone());
    }

    let mut digest_map = BTreeMap::new();
    digest_map.insert(ir.importer_path.clone(), ir.importer_digest.clone());
    digest_map.insert(ir.validator_path.clone(), ir.validator_digest.clone());
    if let (Some(ep), Some(ed)) = (&ir.exporter_path, &ir.exporter_digest) {
        digest_map.insert(ep.clone(), ed.clone());
    }
    let source_digests: Vec<(String, String)> = digest_map.into_iter().collect();

    if let Some(blocker) = &ir.opaque_blocker {
        return build_unknown_case(id, ir, blocker, sites, source_digests);
    }
    let proof = &proofs[&ir.model()];

    let has_bug = proof.has_disagreement();
    let status = if has_bug { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };

    let diff_note = compute_diff_note(has_base, base_match, proof);
    let is_regression = diff_note.as_deref().is_some_and(|n| n.starts_with("regression:"));

    let raw_headline = if proof.composite_false_accepts > 0 {
        format!(
            "This object fails the first schema but passes the validator built from both ({}/{} false accepts on imported composite, {}/{} valid agreed)",
            proof.composite_false_accepts, proof.invalid_total, proof.valid_composite_agreed, proof.valid_total,
        )
    } else if let Some(exp_fa) = proof.exported_false_accepts
        && exp_fa > 0
    {
        format!(
            "Imported validator preserves allOf conjunction (0/{}), but the exported schema widens the acceptance boundary ({}/{} false accepts)",
            proof.invalid_total, exp_fa, proof.invalid_total,
        )
    } else if ir.object_policy == ObjectPolicySupport::OpenOnly {
        format!("Importer constructs open objects only: 0/{} disagreements across all open/open combinations", proof.open_open_total,)
    } else if ir.object_policy == ObjectPolicySupport::ClosedOnly {
        format!(
            "Importer constructs closed objects only: 0/{} disagreements across symmetric closed/closed controls",
            proof.closed_closed_total,
        )
    } else {
        format!(
            "Independent allOf conjunction preserved: 0/{} false accepts across {} object cases ({}/{} valid, {}/{} wrong-kind controls)",
            proof.invalid_total,
            proof.total_object_cases,
            proof.valid_composite_agreed,
            proof.valid_total,
            proof.wrong_kind_rejected,
            proof.wrong_kind_total,
        )
    };
    let headline = if is_regression { format!("Regression: {raw_headline}") } else { raw_headline };

    let mut summary_metrics = vec![
        ("Imported composite false accepts".to_string(), format!("{}/{}", proof.composite_false_accepts, proof.invalid_total)),
        (
            "Exported schema false accepts".to_string(),
            proof.exported_false_accepts.map_or_else(|| "n/a".to_string(), |n| format!("{n}/{}", proof.invalid_total)),
        ),
        (
            "Re-imported schema false accepts".to_string(),
            proof.reimport_false_accepts.map_or_else(|| "n/a".to_string(), |n| format!("{n}/{}", proof.invalid_total)),
        ),
        ("Valid inputs agreed".to_string(), format!("{}/{}", proof.valid_composite_agreed, proof.valid_total)),
        ("Wrong-kind controls rejected".to_string(), format!("{}/{}", proof.wrong_kind_rejected, proof.wrong_kind_total)),
        (
            "Control pairs clean".to_string(),
            format!("{}/{}", proof.open_open_clean + proof.closed_closed_clean, proof.open_open_total + proof.closed_closed_total),
        ),
    ];
    if let Some(note) = &diff_note {
        summary_metrics.push(("Diff contrast".to_string(), note.clone()));
    }

    let input = if let Some(w) = &proof.shortest_witness {
        format!(
            "input = {} against allOf: [{}, {}]",
            format_object_literal(w.input_keys),
            w.left_member().describe(),
            w.right_member().describe(),
        )
    } else if ir.object_policy == ObjectPolicySupport::ClosedAndOpen {
        "1,024 closed×open object cases (432 valid, 592 invalid) + 384 wrong-kind controls over {a, b, c}".to_string()
    } else {
        format!("{} control object cases over {{a, b, c}}", proof.total_object_cases)
    };

    let mut observations = vec![
        format!("Schema dialect: {}.", ir.dialect),
        format!("Intersection validator ({}): {}.", ir.validator_name, ir.validator_detail),
    ];
    if let Some(flag_det) = &ir.importer_flag_detail {
        observations.push(format!("Independence guard: {flag_det}."));
    }
    if let Some(exp_det) = &ir.exporter_detail {
        let exp_name = ir.exporter_name.as_deref().unwrap_or("exporter");
        observations.push(format!("Reachable exporter ({exp_name}): {exp_det}."));
    }
    if ir.object_policy == ObjectPolicySupport::ClosedAndOpen {
        observations.push(format!(
            "Finite closed×open matrix (1,024 cases): {}/{} valid inputs accepted, {}/{} invalid inputs falsely accepted by composite validator, {}/{} wrong-kind controls (null, 1, []) rejected.",
            proof.valid_composite_agreed,
            proof.valid_total,
            proof.composite_false_accepts,
            proof.invalid_total,
            proof.wrong_kind_rejected,
            proof.wrong_kind_total,
        ));
        if let (Some(exp_fa), Some(reimp_fa)) = (proof.exported_false_accepts, proof.reimport_false_accepts) {
            observations.push(format!(
                "Export & re-import: {exp_fa}/{} false accepts on independent evaluation of exported schema, {reimp_fa}/{} false accepts after re-import.",
                proof.invalid_total, proof.invalid_total,
            ));
        }
    }
    if let Some(w) = &proof.shortest_witness {
        observations.push(format!(
            "Shortest minimal witness: closed = {}, open = {}, input = {}.",
            format_key_set(w.closed_keys),
            format_key_set(w.open_keys),
            format_object_literal(w.input_keys),
        ));
        observations.push(format!(
            "  Member 1 ({}): {} | Member 2 ({}): {}",
            w.left_member().describe(),
            verdict_word(w.member1_accepts),
            w.right_member().describe(),
            verdict_word(w.member2_accepts),
        ));
        let exp_text = w.exported_accepts.map_or_else(|| "n/a".to_string(), |a| verdict_word(a).to_string());
        observations.push(format!(
            "  Specification (L && R): {} | Conjunction validator: {} | Exported schema: {}",
            verdict_word(w.spec_accepts),
            verdict_word(w.composite_accepts),
            exp_text,
        ));
    }
    observations.push(format!(
        "Controls: {}/{} open/open cases clean, {}/{} identical closed/closed cases clean.",
        proof.open_open_clean, proof.open_open_total, proof.closed_closed_clean, proof.closed_closed_total,
    ));
    if let Some(note) = &diff_note {
        observations.push(format!("Diff contrast vs base: {note}."));
    }

    let alternatives = build_alternatives(ir, proof, proofs);
    let interactive = (ir.object_policy == ObjectPolicySupport::ClosedAndOpen).then(|| build_interactive(ir, proof));

    let scope = if ir.object_policy == ObjectPolicySupport::ClosedAndOpen {
        "8 closed key sets × 8 open key sets × 2 operand orders × 8 object inputs = 1,024 cases (432 valid, 592 invalid) + 384 wrong-kind controls + 576 open/open & closed/closed controls over {a, b, c}".to_string()
    } else {
        format!("{} finite control cases over {{a, b, c}} (no closed+open composition surface)", proof.total_object_cases)
    };

    let title = match &ir.exporter_name {
        Some(exp) => format!("{} → {} → {exp}", ir.importer_name, ir.validator_name),
        None => format!("{} → {}", ir.importer_name, ir.validator_name),
    };

    StudyCase {
        study: "schema".to_string(),
        id,
        title,
        headline,
        status,
        scope,
        assumptions: vec![
            "JSON Schema allOf requires every member schema to accept the same input independently (L(x) ∧ R(x)); an object's additionalProperties: false applies within that member.".to_string(),
            "Every present key in the finite {a, b, c} universe carries the number 1 with no required keys; wrong-kind controls test null, 1, and [].".to_string(),
            "Advisory finding: changing the shared runtime intersection globally would alter intentional key-merging semantics for non-allOf callers; mark imported allOf intersections independent instead.".to_string(),
        ],
        source_digests,
        sites,
        summary_metrics,
        input,
        observations,
        alternatives,
        interactive,
        coverage: format!(
            "Exhaustive over {} object cases and {} wrong-kind controls ({}/{} composite false accepts)",
            proof.total_object_cases, proof.wrong_kind_total, proof.composite_false_accepts, proof.invalid_total,
        ),
        unknown_reason: None,
    }
}

fn build_unknown_case(
    id: String,
    ir: &SchemaCompositionIr,
    blocker: &SchemaOpaqueBlocker,
    mut sites: Vec<StudySite>,
    source_digests: Vec<(String, String)>,
) -> StudyCase {
    sites.push(blocker.site.clone());
    StudyCase {
        study: "schema".to_string(),
        id,
        title: format!("{} → {}", ir.importer_name, ir.validator_name),
        headline: format!("Schema composition boundary cannot be proved statically: {}", blocker.detail),
        status: StudyStatus::Unknown,
        scope: "Finite 3-key acceptance-boundary verification over resolved JSON Schema allOf importers and runtime intersections"
            .to_string(),
        assumptions: vec![
            "Dynamic code generation (Function/eval), opaque user refinements, unsupported dialects, and unresolved external combinators yield Unknown.".to_string(),
        ],
        source_digests,
        sites,
        summary_metrics: vec![
            ("Verdict".to_string(), "Unknown (opaque schema composition)".to_string()),
            ("Dialect".to_string(), ir.dialect.clone()),
        ],
        input: format!("Blocked at {}:{}:{}", blocker.site.path, blocker.site.line, blocker.site.column),
        observations: vec![format!("Schema dialect: {}.", ir.dialect), format!("Blocking construct: {}.", blocker.detail)],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "Blocked before finite acceptance-boundary proof due to opaque or unresolved combinator semantics".to_string(),
        unknown_reason: Some(blocker.detail.clone()),
    }
}

fn build_alternatives(ir: &SchemaCompositionIr, proof: &SchemaProof, proofs: &BTreeMap<Model, SchemaProof>) -> Vec<StudyAlternative> {
    let mut current_outcome = vec![
        format!("Imported composite false accepts: {}/{}", proof.composite_false_accepts, proof.invalid_total),
        format!("Valid inputs agreed: {}/{}", proof.valid_composite_agreed, proof.valid_total),
        format!("Wrong-kind controls rejected: {}/{}", proof.wrong_kind_rejected, proof.wrong_kind_total),
    ];
    if let (Some(exp_fa), Some(reimp_fa)) = (proof.exported_false_accepts, proof.reimport_false_accepts) {
        current_outcome.push(format!("Exported schema false accepts: {exp_fa}/{}", proof.invalid_total));
        current_outcome.push(format!("Re-imported schema false accepts: {reimp_fa}/{}", proof.invalid_total));
    }

    let mut alts = vec![StudyAlternative {
        id: "current".to_string(),
        label: format!("Current ({})", ir.validator_name),
        summary: if proof.has_disagreement() {
            format!(
                "False accepts on up to {}/{} invalid objects across composite/export stages.",
                proof.max_false_accepts(),
                proof.invalid_total,
            )
        } else {
            format!("0/{} false accepts across all evaluated stages.", proof.invalid_total)
        },
        outcome: current_outcome,
        code: Some(ir.allof_fold_site.excerpt.clone()),
        highlight: proof.shortest_witness.as_ref().map(|w| {
            format!(
                "Witness {}: Member 1 {}, Member 2 {}, Conjunction {}",
                format_object_literal(w.input_keys),
                verdict_word(w.member1_accepts),
                verdict_word(w.member2_accepts),
                verdict_word(w.composite_accepts),
            )
        }),
        breaks: proof.has_disagreement(),
    }];

    if proof.has_disagreement() && ir.object_policy == ObjectPolicySupport::ClosedAndOpen {
        let repaired = &proofs[&ir.repaired_model()];
        let mut rep_outcome = vec![
            format!("Imported composite false accepts: {}/{}", repaired.composite_false_accepts, repaired.invalid_total),
            format!("Valid inputs agreed: {}/{}", repaired.valid_composite_agreed, repaired.valid_total),
            format!("Wrong-kind controls rejected: {}/{}", repaired.wrong_kind_rejected, repaired.wrong_kind_total),
        ];
        if let (Some(exp_fa), Some(reimp_fa)) = (repaired.exported_false_accepts, repaired.reimport_false_accepts) {
            rep_outcome.push(format!("Exported schema false accepts: {exp_fa}/{}", repaired.invalid_total));
            rep_outcome.push(format!("Re-imported schema false accepts: {reimp_fa}/{}", repaired.invalid_total));
        }
        alts.push(StudyAlternative {
            id: "independent-allof".to_string(),
            label: "Mark imported allOf intersections independent".to_string(),
            summary: format!(
                "Preserves independent conjunction (L OR R) and per-member allOf export: 0/{} false accepts while keeping normal intersections unchanged.",
                repaired.invalid_total,
            ),
            outcome: rep_outcome,
            code: Some(INDEPENDENT_FIX_SNIPPET.to_string()),
            highlight: Some("Advisory fix: preserves ordinary intersection contract for non-allOf callers.".to_string()),
            breaks: repaired.has_disagreement(),
        });
    }

    alts
}

fn build_interactive(ir: &SchemaCompositionIr, proof: &SchemaProof) -> Value {
    let eff_val = EffectiveValidatorPolicy::from_ir(ir.validator_policy);
    let has_exporter = ir.exporter_policy != ExporterPolicy::None;

    // Pick representative witness parameters: default `closed = {a}, open = {}, invalid = {b: 1}, valid = {a: 1}`.
    let (closed_keys, open_keys, invalid_keys) = match &proof.shortest_witness {
        Some(w) => (w.closed_keys, w.open_keys, w.input_keys),
        None => (0b001u8, 0b000u8, 0b010u8),
    };
    let valid_keys = if closed_keys != 0 { closed_keys } else { 0u8 };

    let input_specs = [
        ("invalid", format!("{} (invalid)", format_object_literal(invalid_keys)), InputValue::Object { keys: invalid_keys }),
        ("valid", format!("{} (valid)", format_object_literal(valid_keys)), InputValue::Object { keys: valid_keys }),
        ("wrong_kind", "null (wrong kind)".to_string(), InputValue::Null),
    ];

    let order_specs = [
        ("closed_first", "closed ∩ open", MemberSchema::ClosedObject { keys: closed_keys }, MemberSchema::OpenObject { keys: open_keys }),
        ("open_first", "open ∩ closed", MemberSchema::OpenObject { keys: open_keys }, MemberSchema::ClosedObject { keys: closed_keys }),
    ];

    let mut cells = Vec::new();
    for (ord_id, _ord_label, left, right) in order_specs {
        let exported = export_intersection(ir.exporter_policy, left, right);
        for (inp_id, _inp_label, inp_val) in &input_specs {
            let m1 = eval_member(left, *inp_val).accepts();
            let m2 = eval_member(right, *inp_val).accepts();
            let spec = eval_spec_allof(left, right, *inp_val);
            let comp = eval_composite(eff_val, ir.validator_rejects_wrong_kind, left, right, *inp_val);
            let exp_acc = exported.map(|e| eval_exported_independent(e, *inp_val));
            let reimp_acc = exported.map(|e| eval_reimport(e, eff_val, ir.validator_rejects_wrong_kind, *inp_val));
            let false_accept = !spec && (comp || exp_acc == Some(true));
            let summary = if false_accept && comp {
                format!(
                    "False accept: {} fails the closed member ({}) but passes the composite validator built from both.",
                    inp_val.describe(),
                    format_key_set(closed_keys),
                )
            } else if false_accept {
                format!(
                    "Export false accept: {} is rejected by the imported validator, but the exported schema falsely accepts it.",
                    inp_val.describe(),
                )
            } else if spec {
                format!("Valid input {}: every stage agrees (accept).", inp_val.describe())
            } else {
                format!("Invalid input {}: every stage agrees (reject).", inp_val.describe())
            };
            cells.push(json!({
                "input": inp_id,
                "order": ord_id,
                "expected": spec,
                "member1": m1,
                "member2": m2,
                "conjunction": comp,
                "exported": exp_acc,
                "reimport": reimp_acc,
                "false_accept": false_accept,
                "summary": summary,
            }));
        }
    }

    let inputs_json: Vec<Value> =
        input_specs.iter().map(|(id, label, val)| json!({ "id": id, "label": label, "value": val.describe() })).collect();
    let orders_json: Vec<Value> = order_specs
        .iter()
        .map(|(id, label, left, right)| {
            json!({
                "id": id,
                "label": label,
                "left_desc": left.describe(),
                "right_desc": right.describe(),
            })
        })
        .collect();

    json!({
        "kind": "schema",
        "importer_name": ir.importer_name,
        "validator_name": ir.validator_name,
        "has_exporter": has_exporter,
        "default_input": "invalid",
        "default_order": "closed_first",
        "inputs": inputs_json,
        "orders": orders_json,
        "cells": cells,
    })
}

fn compute_diff_note(has_base: bool, base_match: Option<Option<&SchemaProof>>, head_proof: &SchemaProof) -> Option<String> {
    if !has_base {
        return None;
    }
    let head_fa = head_proof.max_false_accepts();
    let total = head_proof.invalid_total;
    let Some(base_proof_opt) = base_match else {
        return Some(if head_fa > 0 {
            format!("regression: new schema composition in head with {head_fa}/{total} false accepts")
        } else {
            format!("new clean schema composition in head (0/{total} false accepts)")
        });
    };
    let Some(base_proof) = base_proof_opt else {
        return Some(format!("base was Unknown; head proves {head_fa}/{total} false accepts"));
    };
    let base_fa = base_proof.max_false_accepts();
    if head_fa > base_fa {
        Some(format!("regression: false accepts increased from {base_fa}/{total} to {head_fa}/{total}"))
    } else if head_fa < base_fa {
        Some(format!("resolved: false accepts dropped from {base_fa}/{total} to {head_fa}/{total}"))
    } else {
        Some(format!("unchanged vs base ({head_fa}/{total} false accepts)"))
    }
}

fn verdict_word(accepts: bool) -> &'static str {
    if accepts { "accept" } else { "reject" }
}

fn format_key_set(mask: u8) -> String {
    let mut keys = Vec::new();
    for (bit, name) in KEY_NAMES.iter().enumerate() {
        if (mask & (1 << bit)) != 0 {
            keys.push(*name);
        }
    }
    format!("{{{}}}", keys.join(", "))
}

fn format_object_literal(mask: u8) -> String {
    let mut fields = Vec::new();
    for (bit, name) in KEY_NAMES.iter().enumerate() {
        if (mask & (1 << bit)) != 0 {
            fields.push(format!("{name}: 1"));
        }
    }
    if fields.is_empty() { "{}".to_string() } else { format!("{{ {} }}", fields.join(", ")) }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn synthetic_ir(validator_policy: IntersectionIssuePolicy, exporter_policy: ExporterPolicy) -> SchemaCompositionIr {
        let site =
            StudySite { path: "src/schema.ts".to_string(), line: 1, column: 1, label: "test".to_string(), excerpt: "test".to_string() };
        SchemaCompositionIr {
            id_key: "test".to_string(),
            importer_path: "src/from.ts".to_string(),
            importer_name: "fromJsonSchema".to_string(),
            importer_digest: "xxh3:0".to_string(),
            validator_path: "src/schemas.ts".to_string(),
            validator_name: "intersection".to_string(),
            validator_digest: "xxh3:0".to_string(),
            exporter_path: (exporter_policy != ExporterPolicy::None).then(|| "src/to.ts".to_string()),
            exporter_name: (exporter_policy != ExporterPolicy::None).then(|| "toJsonSchema".to_string()),
            exporter_digest: (exporter_policy != ExporterPolicy::None).then(|| "xxh3:0".to_string()),
            dialect: "JSON Schema 2020-12".to_string(),
            object_policy: ObjectPolicySupport::ClosedAndOpen,
            importer_sets_independent: matches!(
                validator_policy,
                IntersectionIssuePolicy::IntersectUnlessIndependent { flag_enabled_by_importer: true }
            ),
            importer_flag_detail: None,
            validator_policy,
            validator_rejects_wrong_kind: true,
            validator_detail: "test".to_string(),
            exporter_policy,
            exporter_detail: None,
            importer_site: site.clone(),
            allof_fold_site: site.clone(),
            validator_site: site.clone(),
            issue_merge_site: None,
            exporter_site: None,
            opaque_blocker: None,
        }
    }

    #[test]
    fn finite_matrix_matches_exact_zod_counts() {
        // Broken parent: L AND R in validator + stripped/open export -> 592/592 across all 3 stages.
        let broken =
            prove_composition(&synthetic_ir(IntersectionIssuePolicy::IntersectUnrecognizedKeys, ExporterPolicy::StripMemberClosedInAllOf));
        assert_eq!(broken.total_object_cases, 1024);
        assert_eq!(broken.valid_total, 432);
        assert_eq!(broken.invalid_total, 592);
        assert_eq!(broken.valid_composite_agreed, 432);
        assert_eq!(broken.valid_exported_agreed, Some(432));
        assert_eq!(broken.valid_reimport_agreed, Some(432));
        assert_eq!(broken.composite_false_accepts, 592);
        assert_eq!(broken.exported_false_accepts, Some(592));
        assert_eq!(broken.reimport_false_accepts, Some(592));
        assert_eq!(broken.wrong_kind_total, 384);
        assert_eq!(broken.wrong_kind_rejected, 384);
        assert_eq!(broken.open_open_clean, 512);
        assert_eq!(broken.closed_closed_clean, 64);

        let w = broken.shortest_witness.expect("minimal witness");
        assert_eq!(w.closed_keys, 0b001); // {a}
        assert_eq!(w.open_keys, 0b000); // {}
        assert!(w.closed_first);
        assert_eq!(w.input_keys, 0b010); // {b: 1}
        assert!(!w.member1_accepts);
        assert!(w.member2_accepts);
        assert!(!w.spec_accepts);
        assert!(w.composite_accepts);

        // Fixed head: independent conjunction + preserved allOf -> 0/592 across all 3 stages.
        let fixed = prove_composition(&synthetic_ir(
            IntersectionIssuePolicy::IntersectUnlessIndependent { flag_enabled_by_importer: true },
            ExporterPolicy::PreserveAllOf,
        ));
        assert_eq!(fixed.total_object_cases, 1024);
        assert_eq!(fixed.valid_composite_agreed, 432);
        assert_eq!(fixed.composite_false_accepts, 0);
        assert_eq!(fixed.exported_false_accepts, Some(0));
        assert_eq!(fixed.reimport_false_accepts, Some(0));
        assert_eq!(fixed.wrong_kind_rejected, 384);
        assert!(!fixed.has_disagreement());
        assert!(fixed.shortest_witness.is_none());
    }

    #[test]
    fn lossy_flattened_closed_exporter_with_clean_importer_proves_254_false_accepts() {
        let proof = prove_composition(&synthetic_ir(
            IntersectionIssuePolicy::IndependentConjunction,
            ExporterPolicy::FlattenClosedMergedProperties,
        ));
        assert_eq!(proof.composite_false_accepts, 0);
        assert_eq!(proof.exported_false_accepts, Some(254));
        assert_eq!(proof.reimport_false_accepts, Some(254));
        assert!(proof.has_disagreement());
        let w = proof.shortest_witness.expect("export witness");
        assert_eq!(w.closed_keys, 0b001); // {a}
        assert_eq!(w.open_keys, 0b010); // {b}
        assert_eq!(w.input_keys, 0b010); // {b: 1}
        assert!(!w.composite_accepts);
        assert_eq!(w.exported_accepts, Some(true));
    }
}
