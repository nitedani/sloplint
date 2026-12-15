//! Pure Rust Concrete Grid Reactive Array-Length Invalidation Prover (`--study invalidation`).
//!
//! For each reactive Proxy read-trap (`get` -> `track`)
//! joined to write-trap array-length dispatch (`set` -> `Reflect.set` + `trigger`),
//! exhaustively checks every `(L, d, i)` triple for `L = 1..=64`, `0 <= d < L`, `0 <= i < L`
//! (`89,440` triples per right-hand representation x 2 representations = `178,880 <= 200,000`
//! decisions, `O(L^3)` time, constant streaming state).
//!
//! Lowers ECMA-262 `ArraySetLength` to the exact removed own-index set `{ i | d <= i < L }`
//! and survivor set `{ i | 0 <= i < d }`, evaluates JS abstract relational comparison
//! (`IsLessThan`, ECMA-262 §7.2.13) faithfully on `(String(i), String(d))` vs `(String(i), Number(d))`,
//! and computes missed deletions and excess invalidations separately.

use super::value_flow;
use crate::model::Program;
use crate::study::{StudyCase, StudySite, StudyStatus};
use std::collections::{BTreeMap, BTreeSet};

pub const MIN_LENGTH: usize = 1;
pub const MAX_LENGTH: usize = 64;
/// Exact grid cardinality per representation: sum_{L=1}^{64} L^2 = 89,440.
pub const GRID_TRIPLES_PER_REPR: usize = 89_440;
pub const MAX_DECISIONS: usize = 200_000;
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CompareOp {
    Ge,
    Gt,
    Le,
    Lt,
}

impl CompareOp {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Ge => ">=",
            Self::Gt => ">",
            Self::Le => "<=",
            Self::Lt => "<",
        }
    }

    pub fn flip(self) -> Self {
        match self {
            Self::Ge => Self::Le,
            Self::Gt => Self::Lt,
            Self::Le => Self::Ge,
            Self::Lt => Self::Gt,
        }
    }

    pub fn negate(self) -> Self {
        match self {
            Self::Ge => Self::Lt,
            Self::Gt => Self::Le,
            Self::Le => Self::Gt,
            Self::Lt => Self::Ge,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoercionKind {
    /// Raw uncoerced value (including erased TypeScript assertions like `v as number`).
    Raw { has_type_assertion: bool, assertion_excerpt: Option<String> },
    /// Runtime numeric coercion proven equivalent to ECMA-262 ToNumber on canonical decimals `0..64`.
    Numeric { mechanism: String, helper_site: Option<StudySite> },
    /// Unresolved or unmodeled coercion helper/expression — forces `StudyStatus::Unknown`.
    Opaque { reason: String, site: Option<StudySite> },
}

impl CoercionKind {
    pub fn is_numeric(&self) -> bool {
        matches!(self, Self::Numeric { .. })
    }

    pub fn display_label(&self) -> String {
        match self {
            Self::Raw { has_type_assertion: true, assertion_excerpt: Some(ex) } => {
                format!("raw string/value (`{ex}`, TS assertion erased at runtime)")
            }
            Self::Raw { has_type_assertion: true, assertion_excerpt: None } => {
                "raw string/value (TS type assertion erased at runtime)".to_string()
            }
            Self::Raw { has_type_assertion: false, .. } => "raw uncoerced value".to_string(),
            Self::Numeric { mechanism, .. } => format!("numeric ({mechanism})"),
            Self::Opaque { reason, .. } => format!("opaque ({reason})"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InvalidationPipelineIr {
    pub handler_path: String,
    pub trigger_path: String,
    pub getter_name: String,
    pub setter_name: String,
    pub track_name: String,
    pub trigger_name: String,
    pub dep_map_name: String,
    pub compare_op: Option<CompareOp>,
    pub key_coercion: CoercionKind,
    pub length_coercion: CoercionKind,
    pub blocking_reasons: Vec<String>,
    pub sites: Vec<StudySite>,
    pub source_digests: Vec<(String, String)>,
}

// ---------------------------------------------------------------------------
// Pure Rust Concrete Grid Prover
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WriteRepr {
    /// Canonical string decimal length assignment, e.g. `arr.length = "2"`.
    StringDecimal,
    /// Numeric length assignment, e.g. `arr.length = 2`.
    Number,
}

impl WriteRepr {
    pub fn format_length(self, d: usize) -> String {
        match self {
            Self::StringDecimal => format!("\"{d}\""),
            Self::Number => d.to_string(),
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            Self::StringDecimal => "string",
            Self::Number => "numeric",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InvalidationWitness {
    pub old_length: usize,
    pub new_length: usize,
    pub tracked_index: usize,
    pub repr: WriteRepr,
    pub expected_notify: bool,
    pub actual_notify: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReprProofStats {
    pub total_triples: usize,
    pub deleted_reads: usize,
    pub surviving_reads: usize,
    pub missed_deletions: usize,
    pub excess_invalidations: usize,
    pub correct_decisions: usize,
    pub shortest_missed: Option<InvalidationWitness>,
    pub shortest_excess: Option<InvalidationWitness>,
}

impl ReprProofStats {
    pub fn has_error(&self) -> bool {
        self.missed_deletions > 0 || self.excess_invalidations > 0
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InvalidationProof {
    pub total_decisions: usize,
    pub string_stats: ReprProofStats,
    pub numeric_stats: ReprProofStats,
}

impl InvalidationProof {
    pub fn has_bug(&self) -> bool {
        self.string_stats.has_error() || self.numeric_stats.has_error()
    }

    pub fn primary_witness(&self) -> Option<&InvalidationWitness> {
        self.string_stats
            .shortest_missed
            .as_ref()
            .or(self.numeric_stats.shortest_missed.as_ref())
            .or(self.string_stats.shortest_excess.as_ref())
            .or(self.numeric_stats.shortest_excess.as_ref())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct ComparisonSpec {
    pub op: CompareOp,
    pub lhs_numeric: bool,
    pub rhs_numeric: bool,
}

/// Evaluates ECMA-262 relational comparison `lhs <op> rhs` where:
/// - `lhs` is `Number(index)` if `spec.lhs_numeric` else `String(index)` (Proxy string key),
/// - `rhs` is `Number(new_len)` if `spec.rhs_numeric || repr == WriteRepr::Number` else `String(new_len)`.
///
/// Under ECMA-262 §7.2.13 (`IsLessThan`), comparison is lexicographic on UTF-16 code units
/// if and only if both operands are strings; otherwise both convert via `ToNumber`.
pub fn eval_js_comparison(spec: ComparisonSpec, index: (usize, &str), new_len: (usize, &str), repr: WriteRepr) -> bool {
    let compare_numerically = spec.lhs_numeric || spec.rhs_numeric || repr == WriteRepr::Number;
    if compare_numerically {
        match spec.op {
            CompareOp::Ge => index.0 >= new_len.0,
            CompareOp::Gt => index.0 > new_len.0,
            CompareOp::Le => index.0 <= new_len.0,
            CompareOp::Lt => index.0 < new_len.0,
        }
    } else {
        match spec.op {
            CompareOp::Ge => index.1 >= new_len.1,
            CompareOp::Gt => index.1 > new_len.1,
            CompareOp::Le => index.1 <= new_len.1,
            CompareOp::Lt => index.1 < new_len.1,
        }
    }
}

fn comparison(pipe: &InvalidationPipelineIr) -> Result<ComparisonSpec, String> {
    if !pipe.blocking_reasons.is_empty() {
        return Err(pipe.blocking_reasons.join("; "));
    }
    if let CoercionKind::Opaque { ref reason, .. } = pipe.length_coercion {
        return Err(reason.clone());
    }
    if let CoercionKind::Opaque { ref reason, .. } = pipe.key_coercion {
        return Err(reason.clone());
    }
    let Some(op) = pipe.compare_op else {
        return Err("missing lowerable array-length index comparison predicate".to_string());
    };

    Ok(ComparisonSpec { op, lhs_numeric: pipe.key_coercion.is_numeric(), rhs_numeric: pipe.length_coercion.is_numeric() })
}

type Cache = BTreeMap<ComparisonSpec, Result<InvalidationProof, String>>;

fn cached(cache: &mut Cache, pipe: &InvalidationPipelineIr) -> Result<InvalidationProof, String> {
    let spec = comparison(pipe)?;
    cache.entry(spec).or_insert_with(|| prove_pipeline(pipe)).clone()
}

pub fn prove_pipeline(pipe: &InvalidationPipelineIr) -> Result<InvalidationProof, String> {
    let spec = comparison(pipe)?;
    let decimal_strs: Vec<String> = (0..MAX_LENGTH).map(|n| n.to_string()).collect();

    let string_stats = scan_grid_for_repr(spec, WriteRepr::StringDecimal, &decimal_strs);
    let numeric_stats = scan_grid_for_repr(spec, WriteRepr::Number, &decimal_strs);
    let total_decisions = string_stats.total_triples + numeric_stats.total_triples;
    if total_decisions > MAX_DECISIONS {
        return Err(format!("decision budget exceeded ({total_decisions} > {MAX_DECISIONS})"));
    }

    Ok(InvalidationProof { total_decisions, string_stats, numeric_stats })
}

fn scan_grid_for_repr(spec: ComparisonSpec, repr: WriteRepr, decimal_strs: &[String]) -> ReprProofStats {
    let mut total_triples = 0usize;
    let mut deleted_reads = 0usize;
    let mut surviving_reads = 0usize;
    let mut missed_deletions = 0usize;
    let mut excess_invalidations = 0usize;
    let mut correct_decisions = 0usize;
    let mut shortest_missed: Option<InvalidationWitness> = None;
    let mut shortest_excess: Option<InvalidationWitness> = None;

    for old_length in MIN_LENGTH..=MAX_LENGTH {
        for (new_length, new_str) in decimal_strs.iter().enumerate().take(old_length) {
            for (tracked_index, idx_str) in decimal_strs.iter().enumerate().take(old_length) {
                total_triples += 1;
                // ECMA-262 ArraySetLength removes own index properties { i | new_length <= i < old_length }.
                let expected_notify = tracked_index >= new_length;
                if expected_notify {
                    deleted_reads += 1;
                } else {
                    surviving_reads += 1;
                }
                let actual_notify = eval_js_comparison(spec, (tracked_index, idx_str), (new_length, new_str), repr);
                if expected_notify && !actual_notify {
                    missed_deletions += 1;
                    shortest_missed.get_or_insert(InvalidationWitness {
                        old_length,
                        new_length,
                        tracked_index,
                        repr,
                        expected_notify,
                        actual_notify,
                    });
                } else if !expected_notify && actual_notify {
                    excess_invalidations += 1;
                    shortest_excess.get_or_insert(InvalidationWitness {
                        old_length,
                        new_length,
                        tracked_index,
                        repr,
                        expected_notify,
                        actual_notify,
                    });
                } else {
                    correct_decisions += 1;
                }
            }
        }
    }

    ReprProofStats {
        total_triples,
        deleted_reads,
        surviving_reads,
        missed_deletions,
        excess_invalidations,
        correct_decisions,
        shortest_missed,
        shortest_excess,
    }
}

fn replay_witness(pipe: &InvalidationPipelineIr, w: &InvalidationWitness) -> Option<bool> {
    let spec = comparison(pipe).ok()?;
    let idx_str = w.tracked_index.to_string();
    let new_str = w.new_length.to_string();
    Some(eval_js_comparison(spec, (w.tracked_index, &idx_str), (w.new_length, &new_str), w.repr))
}

// ---------------------------------------------------------------------------
// Top-Level Study Entry Point & `--diff` Contrast
// ---------------------------------------------------------------------------

type BasePipeEntry<'a> = (&'a InvalidationPipelineIr, Result<InvalidationProof, String>);

pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let mut cache = Cache::new();
    let head_ir = value_flow::invalidations(head);
    let base_ir = base.map(value_flow::invalidations);

    let mut base_by_full: BTreeMap<(String, String, String, String), BasePipeEntry<'_>> = BTreeMap::new();
    let mut base_by_trigger: BTreeMap<(String, String), BasePipeEntry<'_>> = BTreeMap::new();
    let mut base_by_names: BTreeMap<(String, String), BasePipeEntry<'_>> = BTreeMap::new();
    let mut single_base: Option<BasePipeEntry<'_>> = None;

    if let Some(ref b_ir) = base_ir {
        for bp in b_ir {
            let res = cached(&mut cache, bp);
            base_by_full.insert(
                (bp.trigger_path.clone(), bp.trigger_name.clone(), bp.handler_path.clone(), bp.setter_name.clone()),
                (bp, res.clone()),
            );
            base_by_trigger.entry((bp.trigger_path.clone(), bp.trigger_name.clone())).or_insert((bp, res.clone()));
            base_by_names.entry((bp.trigger_name.clone(), bp.setter_name.clone())).or_insert((bp, res.clone()));
            if b_ir.len() == 1 {
                single_base = Some((bp, res));
            }
        }
    }

    let mut used_ids = BTreeSet::new();
    let mut cases = Vec::new();
    for pipe in &head_ir {
        let fallback_single = if head_ir.len() == 1 { single_base.as_ref() } else { None };
        let base_match = base_by_full
            .get(&(pipe.trigger_path.clone(), pipe.trigger_name.clone(), pipe.handler_path.clone(), pipe.setter_name.clone()))
            .or_else(|| base_by_trigger.get(&(pipe.trigger_path.clone(), pipe.trigger_name.clone())))
            .or_else(|| base_by_names.get(&(pipe.trigger_name.clone(), pipe.setter_name.clone())))
            .or(fallback_single);
        cases.push(build_case(&mut cache, pipe, base.is_some(), base_match, &mut used_ids));
    }

    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    cases
}

fn build_case(
    cache: &mut Cache,
    pipe: &InvalidationPipelineIr,
    has_base: bool,
    base_match: Option<&BasePipeEntry<'_>>,
    used_ids: &mut BTreeSet<String>,
) -> StudyCase {
    let base_id = format!("invalidation:{}:{}:{}", pipe.trigger_path, pipe.trigger_name, pipe.setter_name);
    let mut id = base_id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{base_id}-{suffix}");
        suffix += 1;
    }

    let title = format!("Reactive array-length invalidation: `{}` -> `{}` (`{}`)", pipe.setter_name, pipe.trigger_name, pipe.dep_map_name);
    let sites = collect_sites(pipe);

    match cached(cache, pipe) {
        Err(reason) => build_unknown_case(id, title, pipe, reason, sites),
        Ok(proof) => build_proved_case(id, title, pipe, &proof, has_base, base_match, sites),
    }
}

fn build_proved_case(
    id: String,
    title: String,
    pipe: &InvalidationPipelineIr,
    proof: &InvalidationProof,
    has_base: bool,
    base_match: Option<&BasePipeEntry<'_>>,
    sites: Vec<StudySite>,
) -> StudyCase {
    let status = if proof.has_bug() { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };
    let op = pipe.compare_op.unwrap_or(CompareOp::Ge);
    let (diff_note, replay_notes) = compute_diff_contrast(has_base, base_match, pipe, proof);

    let s = &proof.string_stats;
    let n = &proof.numeric_stats;

    let headline = if proof.has_bug() {
        if !n.has_error() && s.missed_deletions > 0 && s.excess_invalidations > 0 {
            let wm = s.shortest_missed.as_ref().expect("missed > 0");
            format!(
                "`{}` misses {} deleted-index reads and fires {} excess invalidations across {} string length writes ({}/{} numeric controls clean; shortest missed: length {} -> {} at index {}).",
                pipe.trigger_name,
                s.missed_deletions,
                s.excess_invalidations,
                s.total_triples,
                n.correct_decisions,
                n.total_triples,
                wm.old_length,
                wm.repr.format_length(wm.new_length),
                wm.tracked_index,
            )
        } else {
            let pw = proof.primary_witness().expect("buggy proof has witness");
            format!(
                "`{}` diverges on array-length invalidation ({} missed / {} excess string, {} missed / {} excess numeric across {} triples per representation; shortest witness: length {} -> {} at index {}).",
                pipe.trigger_name,
                s.missed_deletions,
                s.excess_invalidations,
                n.missed_deletions,
                n.excess_invalidations,
                s.total_triples,
                pw.old_length,
                pw.repr.format_length(pw.new_length),
                pw.tracked_index,
            )
        }
    } else {
        format!(
            "`{}` invalidates exactly the removed own-index set on all {}/{} string and {}/{} numeric array-length writes (0 missed deletions, 0 excess invalidations).",
            pipe.trigger_name, s.correct_decisions, s.total_triples, n.correct_decisions, n.total_triples,
        )
    };

    let mut summary_metrics = vec![
        ("Missed deletions (string)".to_string(), s.missed_deletions.to_string()),
        ("Excess invalidations (string)".to_string(), s.excess_invalidations.to_string()),
        ("Correct decisions (string)".to_string(), format!("{}/{}", s.correct_decisions, s.total_triples)),
        ("Numeric controls clean".to_string(), format!("{}/{}", n.correct_decisions, n.total_triples)),
        ("Missed deletions (numeric)".to_string(), n.missed_deletions.to_string()),
        ("Excess invalidations (numeric)".to_string(), n.excess_invalidations.to_string()),
        ("Deleted / surviving reads".to_string(), format!("{} / {}", s.deleted_reads, s.surviving_reads)),
        ("Predicate".to_string(), format!("key {} [{}]", op.as_str(), pipe.length_coercion.display_label())),
        ("Total decisions".to_string(), format!("{}/{}", proof.total_decisions, MAX_DECISIONS)),
    ];
    if let Some(ref note) = diff_note {
        summary_metrics.push(("Diff contrast".to_string(), note.clone()));
    }

    let input = format_input_summary(proof);

    let mut observations = Vec::new();
    if let Some(ref wm) = s.shortest_missed {
        observations.push(format_witness_observation("Shortest missed deletion (string)", wm, op, pipe));
    }
    if let Some(ref we) = s.shortest_excess {
        observations.push(format_witness_observation("Shortest excess invalidation (string)", we, op, pipe));
    }
    if let Some(ref wm) = n.shortest_missed {
        observations.push(format_witness_observation("Shortest missed deletion (numeric)", wm, op, pipe));
    }
    if let Some(ref we) = n.shortest_excess {
        observations.push(format_witness_observation("Shortest excess invalidation (numeric)", we, op, pipe));
    }

    observations.push(format!(
        "Grid breakdown (L = {MIN_LENGTH}..={MAX_LENGTH}, {} deleted reads + {} survivors per representation): string writes -> {} missed, {} excess, {}/{} correct; numeric controls -> {} missed, {} excess, {}/{} correct.",
        s.deleted_reads,
        s.surviving_reads,
        s.missed_deletions,
        s.excess_invalidations,
        s.correct_decisions,
        s.total_triples,
        n.missed_deletions,
        n.excess_invalidations,
        n.correct_decisions,
        n.total_triples,
    ));

    observations.push(format!(
        "Joined reactive pipeline: `{}` -> `{}` (`{}`) <- `{}` <- `{}`; key coercion: {}; length coercion: {}.",
        pipe.getter_name,
        pipe.track_name,
        pipe.dep_map_name,
        pipe.trigger_name,
        pipe.setter_name,
        pipe.key_coercion.display_label(),
        pipe.length_coercion.display_label(),
    ));

    if let Some(ref note) = diff_note {
        observations.push(format!("Diff contrast vs base: {note}."));
    }
    for replay in replay_notes {
        observations.push(replay);
    }

    let assumptions = vec![
        "Target is an ordinary writable dense Array without holes, prototype getters, or custom Symbol.toPrimitive / valueOf overrides."
            .to_string(),
        "Proxy `get` trap registers single-index subscribers under canonical string keys `String(i)`; subscriber does not also track `length`."
            .to_string(),
        "Write trap delegates `arr.length = newValue` to ECMA-262 `ArraySetLength` (`Reflect.set`), removing own indices `{ i | d <= i < L }`."
            .to_string(),
    ];

    let coverage = format!(
        "exhaustive concrete grid across L = {MIN_LENGTH}..={MAX_LENGTH}, 0 <= d < L, 0 <= i < L ({} triples x 2 representations = {} decisions <= {MAX_DECISIONS} cap)",
        s.total_triples, proof.total_decisions
    );

    StudyCase {
        study: "invalidation".to_string(),
        id,
        title,
        headline,
        status,
        scope: format!(
            "L = {MIN_LENGTH}..={MAX_LENGTH} · {GRID_TRIPLES_PER_REPR} triples x 2 representations · <= {MAX_DECISIONS} decisions"
        ),
        assumptions,
        source_digests: pipe.source_digests.clone(),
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

fn build_unknown_case(id: String, title: String, pipe: &InvalidationPipelineIr, reason: String, sites: Vec<StudySite>) -> StudyCase {
    StudyCase {
        study: "invalidation".to_string(),
        id,
        title,
        headline: format!("Reactive array-length invalidation for `{}` is unknown: {reason}.", pipe.trigger_name),
        status: StudyStatus::Unknown,
        scope: format!("L = {MIN_LENGTH}..={MAX_LENGTH} · {GRID_TRIPLES_PER_REPR} triples x 2 representations · <= {MAX_DECISIONS} decisions"),
        assumptions: vec![
            "Soundness requires resolved read-trap tracking and write-trap trigger sharing one dependency map, standard `Reflect.set` / `Array.isArray` semantics, provable length coercion, and no custom `Symbol.toPrimitive` / `valueOf`."
                .to_string(),
        ],
        source_digests: pipe.source_digests.clone(),
        sites,
        summary_metrics: vec![
            ("Status".to_string(), "unknown".to_string()),
            ("Dependency map".to_string(), pipe.dep_map_name.clone()),
            ("Length coercion".to_string(), pipe.length_coercion.display_label()),
        ],
        input: String::new(),
        observations: vec![format!("Reactive array-length invalidation proof blocked: {reason}.")],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "unknown (soundness precondition unsatisfied)".to_string(),
        unknown_reason: Some(reason),
    }
}

fn compute_diff_contrast(
    has_base: bool,
    base_match: Option<&BasePipeEntry<'_>>,
    head_pipe: &InvalidationPipelineIr,
    head_proof: &InvalidationProof,
) -> (Option<String>, Vec<String>) {
    if !has_base {
        return (None, Vec::new());
    }
    let Some((base_pipe, base_res)) = base_match else {
        return (
            Some(format!(
                "new in head ({} missed / {} excess string, {} missed / {} excess numeric)",
                head_proof.string_stats.missed_deletions,
                head_proof.string_stats.excess_invalidations,
                head_proof.numeric_stats.missed_deletions,
                head_proof.numeric_stats.excess_invalidations,
            )),
            Vec::new(),
        );
    };
    let Ok(base_proof) = base_res else {
        return (
            Some(format!(
                "base unknown -> head ({} missed / {} excess string, {} missed / {} excess numeric)",
                head_proof.string_stats.missed_deletions,
                head_proof.string_stats.excess_invalidations,
                head_proof.numeric_stats.missed_deletions,
                head_proof.numeric_stats.excess_invalidations,
            )),
            Vec::new(),
        );
    };

    let mut replays = Vec::new();
    match (base_proof.has_bug(), head_proof.has_bug()) {
        (true, false) => {
            let note = format!(
                "resolved: {} -> 0 missed deletions, {} -> 0 excess invalidations (string); {} -> 0 missed (numeric)",
                base_proof.string_stats.missed_deletions,
                base_proof.string_stats.excess_invalidations,
                base_proof.numeric_stats.missed_deletions,
            );
            if let Some(ref bw) = base_proof.string_stats.shortest_missed
                && let Some(head_actual) = replay_witness(head_pipe, bw)
            {
                replays.push(format!(
                    "Witness replay on length {} -> {} at index {}: base {} (expected {}), head {}.",
                    bw.old_length,
                    bw.repr.format_length(bw.new_length),
                    bw.tracked_index,
                    action_word(bw.actual_notify),
                    action_word(bw.expected_notify),
                    action_word(head_actual),
                ));
            }
            if let Some(ref bw) = base_proof.string_stats.shortest_excess
                && let Some(head_actual) = replay_witness(head_pipe, bw)
            {
                replays.push(format!(
                    "Excess witness replay on length {} -> {} at index {}: base {} (expected {}), head {}.",
                    bw.old_length,
                    bw.repr.format_length(bw.new_length),
                    bw.tracked_index,
                    action_word(bw.actual_notify),
                    action_word(bw.expected_notify),
                    action_word(head_actual),
                ));
            }
            (Some(note), replays)
        }
        (false, true) => {
            let note = format!(
                "regression: 0 -> {} missed deletions, 0 -> {} excess invalidations (string); 0 -> {} missed (numeric)",
                head_proof.string_stats.missed_deletions,
                head_proof.string_stats.excess_invalidations,
                head_proof.numeric_stats.missed_deletions,
            );
            if let Some(hw) = head_proof.primary_witness()
                && let Some(base_actual) = replay_witness(base_pipe, hw)
            {
                replays.push(format!(
                    "Witness replay on length {} -> {} at index {}: base {} (expected {}), head {}.",
                    hw.old_length,
                    hw.repr.format_length(hw.new_length),
                    hw.tracked_index,
                    action_word(base_actual),
                    action_word(hw.expected_notify),
                    action_word(hw.actual_notify),
                ));
            }
            (Some(note), replays)
        }
        (true, true) => {
            let note = format!(
                "still broken: {} -> {} missed, {} -> {} excess (string); {} -> {} missed (numeric)",
                base_proof.string_stats.missed_deletions,
                head_proof.string_stats.missed_deletions,
                base_proof.string_stats.excess_invalidations,
                head_proof.string_stats.excess_invalidations,
                base_proof.numeric_stats.missed_deletions,
                head_proof.numeric_stats.missed_deletions,
            );
            (Some(note), replays)
        }
        (false, false) => (
            Some(format!(
                "clean in both base and head (0/{} string, 0/{} numeric)",
                head_proof.string_stats.total_triples, head_proof.numeric_stats.total_triples
            )),
            replays,
        ),
    }
}

// ---------------------------------------------------------------------------
// Formatting Helpers
// ---------------------------------------------------------------------------

fn format_input_summary(proof: &InvalidationProof) -> String {
    let mut parts = Vec::new();
    if let Some(ref w) = proof.string_stats.shortest_missed {
        parts.push(format!("missed: length {} -> {}, tracked index {}", w.old_length, w.repr.format_length(w.new_length), w.tracked_index));
    }
    if let Some(ref w) = proof.string_stats.shortest_excess {
        parts.push(format!("excess: length {} -> {}, tracked index {}", w.old_length, w.repr.format_length(w.new_length), w.tracked_index));
    }
    if parts.is_empty()
        && let Some(w) = proof.primary_witness()
    {
        parts.push(format!("length {} -> {}, tracked index {}", w.old_length, w.repr.format_length(w.new_length), w.tracked_index));
    }
    if parts.is_empty() {
        format!("L = {MIN_LENGTH}..={MAX_LENGTH} · 0 <= d < L · 0 <= i < L · {GRID_TRIPLES_PER_REPR} triples x 2 representations")
    } else {
        parts.join("; ")
    }
}

fn format_witness_observation(label: &str, w: &InvalidationWitness, op: CompareOp, pipe: &InvalidationPipelineIr) -> String {
    let lhs = if pipe.key_coercion.is_numeric() { w.tracked_index.to_string() } else { format!("\"{}\"", w.tracked_index) };
    let rhs = if pipe.length_coercion.is_numeric() || w.repr == WriteRepr::Number {
        w.new_length.to_string()
    } else {
        format!("\"{}\"", w.new_length)
    };
    let status_word = if w.expected_notify { "removed by ArraySetLength" } else { "survives ArraySetLength" };
    format!(
        "{label}: dense array of length {}, subscribed to index {}, set `length = {}` -> index {} {status_word}, but `{} {} {}` evaluates to `{}` ({}).",
        w.old_length,
        w.tracked_index,
        w.repr.format_length(w.new_length),
        w.tracked_index,
        lhs,
        op.as_str(),
        rhs,
        w.actual_notify,
        action_word(w.actual_notify),
    )
}

fn action_word(notified: bool) -> &'static str {
    if notified { "notifies" } else { "skips notification" }
}

fn collect_sites(pipe: &InvalidationPipelineIr) -> Vec<StudySite> {
    let mut out = Vec::new();
    for s in &pipe.sites {
        let converted = s.clone();
        if !out.iter().any(|x: &StudySite| {
            x.path == converted.path && x.line == converted.line && x.column == converted.column && x.label == converted.label
        }) {
            out.push(converted);
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Unit Tests (Pure Rust Concrete Grid Prover Verification)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_pipeline(op: CompareOp, length_coercion: CoercionKind) -> InvalidationPipelineIr {
        InvalidationPipelineIr {
            handler_path: "src/baseHandlers.ts".to_string(),
            trigger_path: "src/effect.ts".to_string(),
            getter_name: "get".to_string(),
            setter_name: "set".to_string(),
            track_name: "track".to_string(),
            trigger_name: "trigger".to_string(),
            dep_map_name: "targetMap".to_string(),
            compare_op: Some(op),
            key_coercion: CoercionKind::Raw { has_type_assertion: false, assertion_excerpt: None },
            length_coercion,
            blocking_reasons: Vec::new(),
            sites: Vec::new(),
            source_digests: Vec::new(),
        }
    }

    #[test]
    fn raw_ge_proves_exact_9880_missed_and_9880_excess_with_clean_numeric_controls() {
        let pipe = mk_pipeline(
            CompareOp::Ge,
            CoercionKind::Raw { has_type_assertion: true, assertion_excerpt: Some("newValue as number".to_string()) },
        );
        let proof = prove_pipeline(&pipe).expect("proof succeeds");
        assert!(proof.has_bug());
        assert_eq!(proof.total_decisions, 178_880);
        assert_eq!(proof.string_stats.total_triples, 89_440);
        assert_eq!(proof.string_stats.deleted_reads, 45_760);
        assert_eq!(proof.string_stats.surviving_reads, 43_680);
        assert_eq!(proof.string_stats.missed_deletions, 9_880);
        assert_eq!(proof.string_stats.excess_invalidations, 9_880);
        assert_eq!(proof.string_stats.correct_decisions, 69_680);

        let wm = proof.string_stats.shortest_missed.as_ref().unwrap();
        assert_eq!((wm.old_length, wm.new_length, wm.tracked_index), (11, 2, 10));
        assert_eq!(wm.repr, WriteRepr::StringDecimal);

        let we = proof.string_stats.shortest_excess.as_ref().unwrap();
        assert_eq!((we.old_length, we.new_length, we.tracked_index), (11, 10, 2));
        assert_eq!(we.repr, WriteRepr::StringDecimal);

        assert_eq!(proof.numeric_stats.total_triples, 89_440);
        assert_eq!(proof.numeric_stats.missed_deletions, 0);
        assert_eq!(proof.numeric_stats.excess_invalidations, 0);
        assert_eq!(proof.numeric_stats.correct_decisions, 89_440);
    }

    #[test]
    fn coerced_ge_proves_zero_missed_and_zero_excess() {
        let pipe = mk_pipeline(
            CompareOp::Ge,
            CoercionKind::Numeric { mechanism: "helper `toNumber` (parseFloat(...))".to_string(), helper_site: None },
        );
        let proof = prove_pipeline(&pipe).expect("proof succeeds");
        assert!(!proof.has_bug());
        assert_eq!(proof.string_stats.missed_deletions, 0);
        assert_eq!(proof.string_stats.excess_invalidations, 0);
        assert_eq!(proof.string_stats.correct_decisions, 89_440);
        assert_eq!(proof.numeric_stats.missed_deletions, 0);
        assert_eq!(proof.numeric_stats.excess_invalidations, 0);
        assert_eq!(proof.numeric_stats.correct_decisions, 89_440);
    }

    #[test]
    fn strict_gt_mutation_proves_2080_missed_per_representation() {
        let pipe = mk_pipeline(CompareOp::Gt, CoercionKind::Numeric { mechanism: "Number(...)".to_string(), helper_site: None });
        let proof = prove_pipeline(&pipe).expect("proof succeeds");
        assert!(proof.has_bug());
        assert_eq!(proof.string_stats.missed_deletions, 2_080);
        assert_eq!(proof.string_stats.excess_invalidations, 0);
        assert_eq!(proof.numeric_stats.missed_deletions, 2_080);
        assert_eq!(proof.numeric_stats.excess_invalidations, 0);
        let ws = proof.string_stats.shortest_missed.as_ref().unwrap();
        assert_eq!((ws.old_length, ws.new_length, ws.tracked_index), (1, 0, 0));
        let wn = proof.numeric_stats.shortest_missed.as_ref().unwrap();
        assert_eq!((wn.old_length, wn.new_length, wn.tracked_index), (1, 0, 0));
    }

    #[test]
    fn opaque_coercion_or_blocker_returns_unknown() {
        let pipe = mk_pipeline(CompareOp::Ge, CoercionKind::Opaque { reason: "opaque coercion helper `mystery`".to_string(), site: None });
        let err = prove_pipeline(&pipe).unwrap_err();
        assert!(err.contains("mystery"), "got: {err}");
    }
}
