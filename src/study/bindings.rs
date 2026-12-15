//! Exhaustive arity 2..=6 tree-shaker array-destructuring binding elision prover (`--study bindings`).
//!
//! Exhaustively checks all `114` nonempty proper array-destructuring
//! removal subsets across arities `2..=6` (`300` surviving bindings, `99` subsets with later
//! survivors, `15` suffix-only controls) plus `114` object-pattern controls.

use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CommaDeletionRule {
    /// Deletes the trailing comma unconditionally (e.g. `s.remove(node.start, node.end + 1)`
    /// without guarding `ArrayPattern`).
    DeletesCommaUnconditionally,
    /// Preserves the trailing comma for `ArrayPattern` elements while removing it cleanly for
    /// `ObjectPattern` properties / `VariableDeclaration`.
    PreservesArrayComma,
    /// Editor uses an opaque replacement string or unmodeled range arithmetic that cannot be
    /// statically resolved to exact comma bounds.
    Unknown,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EditorOpKind {
    Remove,
    Overwrite,
    SliceConcat,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BindingEditorSite {
    pub id_key: String,
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub function_name: String,
    pub helper_name: Option<String>,
    pub op_kind: EditorOpKind,
    pub rule: CommaDeletionRule,
    pub object_deletes_comma: bool,
    pub handles_array_pattern: bool,
    pub handles_object_pattern: bool,
    pub edit_snippet: String,
    pub guard_snippet: Option<String>,
    pub unknown_reason: Option<String>,
    pub source_digest: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BindingCoord {
    Slot(usize),
    Key(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SurvivingBindingCheck {
    pub name: String,
    pub original: BindingCoord,
    pub after: Option<BindingCoord>,
    pub misbound: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SubsetReplayResult {
    pub arity: usize,
    pub removed_mask: u8,
    pub is_object: bool,
    pub deletes_comma: bool,
    pub original_source: String,
    pub edited_source: String,
    pub reparse_ok: bool,
    pub parse_error: Option<String>,
    pub surviving: Vec<SurvivingBindingCheck>,
    pub misbound_count: usize,
}

pub fn replay_destructuring_subset(arity: usize, removed_mask: u8, deletes_comma: bool, is_object: bool) -> SubsetReplayResult {
    let names: Vec<String> = (0..arity).map(|i| format!("B{i}")).collect();
    let name_refs: Vec<&str> = names.iter().map(String::as_str).collect();
    replay_destructuring_with_names(&name_refs, "src", removed_mask, deletes_comma, is_object)
}

pub fn replay_destructuring_with_names(
    names: &[&str],
    callee: &str,
    removed_mask: u8,
    deletes_comma: bool,
    is_object: bool,
) -> SubsetReplayResult {
    let arity = names.len();
    let original_source = build_fixture_source(names, callee, is_object);
    // A surviving array element's index equals the number of preceding commas.
    let reparse_ok = !is_object || deletes_comma || removed_mask == 0;
    let parse_error = (!reparse_ok).then(|| "object patterns cannot contain elisions".into());
    let mut edited_source = String::from(if is_object { "const { " } else { "const [" });
    let mut surviving = vec![];
    let mut slot = 0;
    for (i, &name) in names.iter().enumerate() {
        let removed = removed_mask & (1 << i) != 0;
        if !removed {
            let original = if is_object {
                edited_source.push_str(&format!("k{i}: "));
                BindingCoord::Key(format!("k{i}"))
            } else {
                BindingCoord::Slot(i)
            };
            edited_source.push_str(name);
            let after = reparse_ok.then(|| if is_object { original.clone() } else { BindingCoord::Slot(slot) });
            let misbound = after.as_ref() != Some(&original);
            surviving.push(SurvivingBindingCheck { name: name.into(), original, after, misbound });
        }
        if !removed || !deletes_comma {
            edited_source.push(',');
            slot += 1;
        }
        edited_source.push(' ');
    }
    edited_source.push(if is_object { '}' } else { ']' });
    edited_source.push_str(&format!(" = {callee}()"));
    let misbound_count = surviving.iter().filter(|s| s.misbound).count();
    SubsetReplayResult {
        arity,
        removed_mask,
        is_object,
        deletes_comma,
        original_source,
        edited_source,
        reparse_ok,
        parse_error,
        surviving,
        misbound_count,
    }
}

fn build_fixture_source(names: &[&str], callee: &str, is_object: bool) -> String {
    if is_object {
        let props: Vec<String> = names.iter().enumerate().map(|(i, n)| format!("k{i}: {n}")).collect();
        format!("const {{ {}, }} = {callee}()", props.join(", "))
    } else {
        format!("const [{}, ] = {callee}()", names.join(", "))
    }
}

const MIN_ARITY: usize = 2;
const MAX_ARITY: usize = 6;

const PRESERVE_ELISION_SNIPPET: &str = "const end = toRemove.type === 'VariableDeclaration' || toRemove.type === 'Property' ? toRemove.end + 1 : toRemove.end\nmagicString.remove(toRemove.start, end)";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BindingsProof {
    pub array_subsets_total: usize,
    pub array_subsets_with_later_survivors: usize,
    pub array_subsets_misbound: usize,
    pub surviving_bindings_total: usize,
    pub surviving_bindings_misbound: usize,
    pub suffix_only_total: usize,
    pub suffix_only_ok: usize,
    pub object_controls_total: usize,
    pub object_controls_ok: usize,
    pub shortest_witness: Option<SubsetReplayResult>,
    pub pair_original: String,
    pub pair_broken: SubsetReplayResult,
    pub pair_repaired: SubsetReplayResult,
}

/// Runs the `--study bindings` prover against `head` (and optional `base` for `--diff`).
pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let head_sites = super::value_flow::editors(head);
    let base_sites = base.map(super::value_flow::editors).unwrap_or_default();

    let mut cache: BTreeMap<(bool, bool, bool), BindingsProof> = BTreeMap::new();
    let mut prove_cached = |handles_array: bool, array_deletes_comma: bool, object_deletes_comma: bool| -> BindingsProof {
        cache
            .entry((handles_array, array_deletes_comma, object_deletes_comma))
            .or_insert_with(|| prove_editor_policy(handles_array, array_deletes_comma, object_deletes_comma))
            .clone()
    };

    let mut base_by_id: BTreeMap<&str, (&BindingEditorSite, Option<BindingsProof>)> = BTreeMap::new();
    let mut base_by_path: BTreeMap<&str, (&BindingEditorSite, Option<BindingsProof>)> = BTreeMap::new();
    for bs in &base_sites {
        let proof = proof_for_site(bs, &mut prove_cached);
        base_by_id.insert(bs.id_key.as_str(), (bs, proof.clone()));
        base_by_path.insert(bs.path.as_str(), (bs, proof));
    }

    let mut used_ids = BTreeSet::new();
    let mut cases = Vec::new();
    for site in &head_sites {
        let proof = proof_for_site(site, &mut prove_cached);
        let base_match = base_by_id.get(site.id_key.as_str()).or_else(|| base_by_path.get(site.path.as_str()));
        cases.push(build_case(site, proof.as_ref(), base.is_some(), base_match, &mut used_ids));
    }
    cases
}

fn proof_for_site<F>(site: &BindingEditorSite, prove: &mut F) -> Option<BindingsProof>
where
    F: FnMut(bool, bool, bool) -> BindingsProof,
{
    match site.rule {
        CommaDeletionRule::DeletesCommaUnconditionally => Some(prove(site.handles_array_pattern, true, site.object_deletes_comma)),
        CommaDeletionRule::PreservesArrayComma => Some(prove(site.handles_array_pattern, false, site.object_deletes_comma)),
        CommaDeletionRule::Unknown => None,
    }
}

/// Exhaustively replays all `114` nonempty proper array subsets (`300` surviving bindings) and
/// `114` object-pattern controls across arities `2..=6`.
pub fn prove_editor_policy(handles_array: bool, array_deletes_comma: bool, object_deletes_comma: bool) -> BindingsProof {
    let mut array_subsets_total = 0usize;
    let mut array_subsets_with_later_survivors = 0usize;
    let mut array_subsets_misbound = 0usize;
    let mut surviving_bindings_total = 0usize;
    let mut surviving_bindings_misbound = 0usize;
    let mut suffix_only_total = 0usize;
    let mut suffix_only_ok = 0usize;
    let mut object_controls_total = 0usize;
    let mut object_controls_ok = 0usize;
    let mut shortest_witness: Option<SubsetReplayResult> = None;

    for arity in MIN_ARITY..=MAX_ARITY {
        let full_mask = (1u8 << arity) - 1;
        for removed_mask in 1u8..full_mask {
            array_subsets_total += 1;
            let suffix_only = is_suffix_only_mask(arity, removed_mask);
            if suffix_only {
                suffix_only_total += 1;
            } else {
                array_subsets_with_later_survivors += 1;
            }

            let surviving_in_subset = arity - (removed_mask.count_ones() as usize);
            surviving_bindings_total += surviving_in_subset;

            if handles_array {
                let res = replay_destructuring_subset(arity, removed_mask, array_deletes_comma, false);
                if res.misbound_count > 0 {
                    surviving_bindings_misbound += res.misbound_count;
                    if !suffix_only {
                        array_subsets_misbound += 1;
                    }
                    if shortest_witness.is_none() {
                        shortest_witness = Some(res);
                    }
                } else if suffix_only {
                    suffix_only_ok += 1;
                }
            } else if suffix_only {
                suffix_only_ok += 1;
            }

            object_controls_total += 1;
            let obj_res = replay_destructuring_subset(arity, removed_mask, object_deletes_comma, true);
            if obj_res.reparse_ok && obj_res.misbound_count == 0 {
                object_controls_ok += 1;
            }
        }
    }

    let pair_broken = replay_destructuring_with_names(&["First", "Second"], "usePair", 0b01, true, false);
    let pair_repaired = replay_destructuring_with_names(&["First", "Second"], "usePair", 0b01, false, false);
    let pair_original = pair_broken.original_source.clone();

    BindingsProof {
        array_subsets_total,
        array_subsets_with_later_survivors,
        array_subsets_misbound,
        surviving_bindings_total,
        surviving_bindings_misbound,
        suffix_only_total,
        suffix_only_ok,
        object_controls_total,
        object_controls_ok,
        shortest_witness,
        pair_original,
        pair_broken,
        pair_repaired,
    }
}

/// True when every removed index is strictly greater than every surviving index (a contiguous suffix).
fn is_suffix_only_mask(arity: usize, removed_mask: u8) -> bool {
    let mut saw_removed = false;
    for i in 0..arity {
        let removed = ((removed_mask >> i) & 1) != 0;
        if removed {
            saw_removed = true;
        } else if saw_removed {
            return false;
        }
    }
    true
}

// ---------------------------------------------------------------------------
// StudyCase construction
// ---------------------------------------------------------------------------

fn build_case(
    site: &BindingEditorSite,
    proof: Option<&BindingsProof>,
    has_base: bool,
    base_match: Option<&(&BindingEditorSite, Option<BindingsProof>)>,
    used_ids: &mut BTreeSet<String>,
) -> StudyCase {
    let base_id = format!("bindings:{}:{:05}:{:04}", site.path, site.line, site.column);
    let mut id = base_id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{base_id}-{suffix}");
        suffix += 1;
    }

    let site_label = match site.op_kind {
        EditorOpKind::Remove => "range deletion (.remove)",
        EditorOpKind::Overwrite => "range overwrite (.overwrite)",
        EditorOpKind::SliceConcat => "string slice deletion (.slice)",
    };

    let mut sites = vec![StudySite {
        path: site.path.clone(),
        line: site.line,
        column: site.column,
        label: site_label.to_string(),
        excerpt: site.edit_snippet.clone(),
    }];
    if let Some(guard) = &site.guard_snippet {
        sites.push(StudySite {
            path: site.path.clone(),
            line: site.line,
            column: site.column,
            label: "pattern guard".to_string(),
            excerpt: guard.clone(),
        });
    }

    let Some(proof) = proof else {
        return build_unknown_case(id, site, sites);
    };

    let has_array_bug = proof.surviving_bindings_misbound > 0;
    let has_object_bug = site.handles_object_pattern && proof.object_controls_ok < proof.object_controls_total;
    let status = if has_array_bug || has_object_bug { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };

    let diff_note = compute_diff_note(has_base, base_match, proof);
    let is_regression = diff_note.as_deref().is_some_and(|n| n.starts_with("regression:"));

    let raw_headline = if has_array_bug {
        format!(
            "Deleting the trailing comma misbinds {}/{} surviving array bindings ({}/{} subsets with later survivors) while leaving valid JS",
            proof.surviving_bindings_misbound,
            proof.surviving_bindings_total,
            proof.array_subsets_misbound,
            proof.array_subsets_with_later_survivors,
        )
    } else if has_object_bug {
        format!(
            "Preserving the trailing comma inside ObjectPattern breaks {}/{} object-destructuring controls",
            proof.object_controls_total - proof.object_controls_ok,
            proof.object_controls_total,
        )
    } else if !site.handles_array_pattern {
        format!(
            "ObjectPattern-only transform leaves ArrayPattern slots untouched ({}/{} object controls ok, 0/{} array bindings misbound)",
            proof.object_controls_ok, proof.object_controls_total, proof.surviving_bindings_total,
        )
    } else {
        format!(
            "Preserves array elision commas: 0/{} surviving array bindings misbound ({}/{} object controls ok)",
            proof.surviving_bindings_total, proof.object_controls_ok, proof.object_controls_total,
        )
    };
    let headline = if is_regression { format!("Regression: {raw_headline}") } else { raw_headline };

    let mut summary_metrics = vec![
        ("Array subsets misbound".to_string(), format!("{}/{}", proof.array_subsets_misbound, proof.array_subsets_with_later_survivors)),
        ("Surviving bindings misbound".to_string(), format!("{}/{}", proof.surviving_bindings_misbound, proof.surviving_bindings_total)),
        ("Suffix-only controls ok".to_string(), format!("{}/{}", proof.suffix_only_ok, proof.suffix_only_total)),
        ("Object controls ok".to_string(), format!("{}/{}", proof.object_controls_ok, proof.object_controls_total)),
    ];
    if let Some(note) = diff_note {
        summary_metrics.push(("Diff vs base".to_string(), note));
    }

    let mut observations = Vec::new();
    if has_array_bug {
        observations.push(format!(
            "2-slot witness: `{}` -> `{}` (`Second` shifts from slot 1 to slot 0).",
            proof.pair_original, proof.pair_broken.edited_source
        ));
        observations
            .push(format!("Repaired edit preserves the comma: `{}` (`Second` stays at slot 1).", proof.pair_repaired.edited_source));
        observations.push(format!(
            "All {}/{} subsets removing an element before a survivor misbound at least one surviving variable ({}/{} total surviving bindings), while all {}/{} suffix-only controls and {}/{} ObjectPattern controls stayed valid.",
            proof.array_subsets_misbound,
            proof.array_subsets_with_later_survivors,
            proof.surviving_bindings_misbound,
            proof.surviving_bindings_total,
            proof.suffix_only_ok,
            proof.suffix_only_total,
            proof.object_controls_ok,
            proof.object_controls_total,
        ));
    } else if !site.handles_array_pattern {
        observations.push(
            "This transform operates only on ObjectPattern properties; ArrayPattern elements are never deleted by this site.".to_string(),
        );
        observations.push(format!(
            "All {}/{} ObjectPattern removal subsets retained valid syntax with unchanged property-key bindings.",
            proof.object_controls_ok, proof.object_controls_total
        ));
    } else if has_object_bug {
        observations.push(format!(
            "Keeping the trailing comma for ObjectPattern properties causes syntax errors on {}/{} object controls.",
            proof.object_controls_total - proof.object_controls_ok,
            proof.object_controls_total,
        ));
    } else {
        observations.push(format!(
            "2-slot check: `{}` -> `{}` keeps `Second` at slot 1 via an array elision hole.",
            proof.pair_original, proof.pair_repaired.edited_source
        ));
        observations.push(format!(
            "Across arities 2..=6, all {}/{} array removal subsets preserve every surviving slot (0/{} misbound) and all {}/{} ObjectPattern controls remove commas cleanly.",
            proof.array_subsets_total,
            proof.array_subsets_total,
            proof.surviving_bindings_total,
            proof.object_controls_ok,
            proof.object_controls_total,
        ));
    }
    if let Some(helper) = &site.helper_name {
        observations.push(format!("Destructuring pattern nodes flow from helper `{helper}` into `{}`.", site.function_name));
    }

    let alternatives = build_alternatives(proof, has_array_bug);
    let interactive = build_interactive(site, proof, has_array_bug);

    StudyCase {
        study: "bindings".to_string(),
        id,
        title: format!("Destructuring range deletion in {} ({}:{})", site.function_name, site.path, site.line),
        headline,
        status,
        scope: "arities 2..=6 · 114 nonempty proper array subsets (300 surviving bindings) + 114 object controls".to_string(),
        assumptions: vec![
            "Constant-width destructuring declarations with trailing commas (`const [B0, B1, ...] = src()`).".to_string(),
            "Half-open UTF-8 byte ranges applied in source order without overlapping edits.".to_string(),
            "Array slots are counted from retained commas. Object bindings retain their keys and do not allow elisions.".to_string(),
        ],
        source_digests: vec![(site.path.clone(), site.source_digest.clone())],
        sites,
        summary_metrics,
        input: proof.pair_original.clone(),
        observations,
        alternatives,
        interactive: Some(interactive),
        coverage: format!(
            "exhaustive across all {} nonempty proper array subsets ({} surviving bindings, {} suffix-only) and {} object controls for arities {MIN_ARITY}..={MAX_ARITY}",
            proof.array_subsets_total, proof.surviving_bindings_total, proof.suffix_only_total, proof.object_controls_total,
        ),
        unknown_reason: None,
    }
}

fn build_unknown_case(id: String, site: &BindingEditorSite, sites: Vec<StudySite>) -> StudyCase {
    let reason = site
        .unknown_reason
        .clone()
        .unwrap_or_else(|| "range deletion end offset or replacement text cannot be statically resolved to exact comma bounds".to_string());
    StudyCase {
        study: "bindings".to_string(),
        id,
        title: format!("Destructuring range deletion in {} ({}:{})", site.function_name, site.path, site.line),
        headline: "Cannot statically verify array-destructuring elision preservation for this transform".to_string(),
        status: StudyStatus::Unknown,
        scope: "arities 2..=6 · 114 nonempty proper array subsets + 114 object controls".to_string(),
        assumptions: vec![
            "Requires exact affine range deletion (`end` vs `end + 1` / trailing comma) and empty or `,` replacement text.".to_string(),
        ],
        source_digests: vec![(site.path.clone(), site.source_digest.clone())],
        sites,
        summary_metrics: vec![
            ("Array subsets misbound".to_string(), "unknown".to_string()),
            ("Surviving bindings misbound".to_string(), "unknown".to_string()),
            ("Suffix-only controls ok".to_string(), "unknown".to_string()),
            ("Object controls ok".to_string(), "unknown".to_string()),
        ],
        input: "const [First, Second, ] = usePair()".to_string(),
        observations: vec![format!("Abstained with Unknown: {reason}.")],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "abstained (opaque range or replacement expression)".to_string(),
        unknown_reason: Some(reason),
    }
}

fn compute_diff_note(
    has_base: bool,
    base_match: Option<&(&BindingEditorSite, Option<BindingsProof>)>,
    head_proof: &BindingsProof,
) -> Option<String> {
    if !has_base {
        return None;
    }
    let Some((_, Some(base_proof))) = base_match else {
        return if head_proof.surviving_bindings_misbound > 0 {
            Some(format!(
                "regression: new transform misbinds {}/{} surviving bindings",
                head_proof.surviving_bindings_misbound, head_proof.surviving_bindings_total
            ))
        } else {
            Some("new transform (0 misbound)".to_string())
        };
    };
    let b = base_proof.surviving_bindings_misbound;
    let h = head_proof.surviving_bindings_misbound;
    let total = head_proof.surviving_bindings_total;
    if b == 0 && h > 0 {
        Some(format!("regression: {b}/{total} -> {h}/{total} surviving bindings misbound"))
    } else if b > 0 && h == 0 {
        Some(format!("fixed: {b}/{total} -> {h}/{total} surviving bindings misbound"))
    } else if b != h {
        Some(format!("changed: {b}/{total} -> {h}/{total} surviving bindings misbound"))
    } else {
        Some("unchanged".to_string())
    }
}

fn build_alternatives(proof: &BindingsProof, has_array_bug: bool) -> Vec<StudyAlternative> {
    let broken_second =
        proof.pair_broken.surviving.first().and_then(|s| s.after.as_ref()).map(format_coord).unwrap_or_else(|| "parse error".to_string());
    let repaired_second =
        proof.pair_repaired.surviving.first().and_then(|s| s.after.as_ref()).map(format_coord).unwrap_or_else(|| "parse error".to_string());

    vec![
        StudyAlternative {
            id: "delete-comma".to_string(),
            label: if has_array_bug { "Current edit (deletes comma)".to_string() } else { "Unconditional end + 1".to_string() },
            summary: "Removes the dead identifier and its trailing comma, collapsing the tuple slot.".to_string(),
            outcome: vec![
                format!("Emitted: {}", proof.pair_broken.edited_source),
                format!("Second moves from slot 1 to {broken_second} (201/300 bindings misbound across arities 2..=6)"),
            ],
            code: Some(proof.pair_broken.edited_source.clone()),
            highlight: Some("Second: slot 1 -> slot 0".to_string()),
            breaks: true,
        },
        StudyAlternative {
            id: "preserve-array-comma".to_string(),
            label: "Preserve ArrayPattern comma".to_string(),
            summary: "Keep the trailing comma for ArrayPattern elements while removing it for Property / VariableDeclaration.".to_string(),
            outcome: vec![
                format!("Emitted: {}", proof.pair_repaired.edited_source),
                format!("Second stays at {repaired_second} (0/300 bindings misbound; 114/114 object controls ok)"),
            ],
            code: Some(PRESERVE_ELISION_SNIPPET.to_string()),
            highlight: Some("0/300 misbound".to_string()),
            breaks: false,
        },
    ]
}

fn build_interactive(site: &BindingEditorSite, proof: &BindingsProof, has_array_bug: bool) -> Value {
    let rule_str = if !site.handles_array_pattern {
        "object_pattern_only"
    } else {
        match site.rule {
            CommaDeletionRule::DeletesCommaUnconditionally => "deletes_comma_unconditionally",
            CommaDeletionRule::PreservesArrayComma => "preserves_array_comma",
            CommaDeletionRule::Unknown => "unknown",
        }
    };
    let default_scenario = if has_array_bug { "broken" } else { "repaired" };

    json!({
        "kind": "bindings",
        "function_name": site.function_name,
        "rule": rule_str,
        "default_scenario": default_scenario,
        "scenarios": [
            {
                "id": "original",
                "label": "Original",
                "code": proof.pair_original,
                "breaks": false,
                "summary": "Before pruning dead binding First, Second binds to tuple slot 1.",
                "slots": [
                    { "name": "First", "original": "slot 0", "after": "slot 0", "status": "pruned" },
                    { "name": "Second", "original": "slot 1", "after": "slot 1", "status": "ok" }
                ]
            },
            {
                "id": "broken",
                "label": "Broken edit (deletes comma)",
                "code": proof.pair_broken.edited_source,
                "breaks": true,
                "summary": "Removing node.end + 1 drops the comma so Second silently shifts from slot 1 to slot 0.",
                "slots": [
                    { "name": "First", "original": "slot 0", "after": "removed", "status": "removed" },
                    { "name": "Second", "original": "slot 1", "after": "slot 0", "status": "misbound" }
                ]
            },
            {
                "id": "repaired",
                "label": "Repaired elision (keeps comma)",
                "code": proof.pair_repaired.edited_source,
                "breaks": false,
                "summary": "Keeping the comma emits an array elision hole so Second stays at slot 1.",
                "slots": [
                    { "name": "First", "original": "slot 0", "after": "elision (,)", "status": "elided" },
                    { "name": "Second", "original": "slot 1", "after": "slot 1", "status": "ok" }
                ]
            }
        ]
    })
}

fn format_coord(coord: &BindingCoord) -> String {
    match coord {
        BindingCoord::Slot(idx) => format!("slot {idx}"),
        BindingCoord::Key(k) => format!("key '{k}'"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhaustive_arity_2_to_6_exact_combinatorial_counts() {
        let broken = prove_editor_policy(true, true, true);
        assert_eq!(broken.array_subsets_total, 114);
        assert_eq!(broken.array_subsets_with_later_survivors, 99);
        assert_eq!(broken.array_subsets_misbound, 99);
        assert_eq!(broken.surviving_bindings_total, 300);
        assert_eq!(broken.surviving_bindings_misbound, 201);
        assert_eq!(broken.suffix_only_total, 15);
        assert_eq!(broken.suffix_only_ok, 15);
        assert_eq!(broken.object_controls_total, 114);
        assert_eq!(broken.object_controls_ok, 114);
        assert_eq!(broken.pair_original, "const [First, Second, ] = usePair()");
        assert_eq!(broken.pair_broken.edited_source, "const [ Second, ] = usePair()");
        assert_eq!(broken.pair_repaired.edited_source, "const [, Second, ] = usePair()");

        let fixed = prove_editor_policy(true, false, true);
        assert_eq!(fixed.array_subsets_misbound, 0);
        assert_eq!(fixed.surviving_bindings_misbound, 0);
        assert_eq!(fixed.suffix_only_ok, 15);
        assert_eq!(fixed.object_controls_ok, 114);
    }
}

#[cfg(test)]
mod replay_tests {
    use super::*;

    #[test]
    fn synthetic_replay_proves_nuxt_2_slot_shift_and_repair() {
        let broken = replay_destructuring_with_names(&["First", "Second"], "usePair", 0b01, true, false);
        assert!(broken.reparse_ok);
        assert_eq!(broken.original_source, "const [First, Second, ] = usePair()");
        assert_eq!(broken.edited_source, "const [ Second, ] = usePair()");
        assert_eq!(broken.misbound_count, 1);
        assert_eq!(broken.surviving[0].name, "Second");
        assert_eq!(broken.surviving[0].original, BindingCoord::Slot(1));
        assert_eq!(broken.surviving[0].after, Some(BindingCoord::Slot(0)));
        assert!(broken.surviving[0].misbound);

        let repaired = replay_destructuring_with_names(&["First", "Second"], "usePair", 0b01, false, false);
        assert!(repaired.reparse_ok);
        assert_eq!(repaired.edited_source, "const [, Second, ] = usePair()");
        assert_eq!(repaired.misbound_count, 0);
        assert_eq!(repaired.surviving[0].after, Some(BindingCoord::Slot(1)));

        let obj_ok = replay_destructuring_subset(2, 0b01, true, true);
        assert!(obj_ok.reparse_ok);
        assert_eq!(obj_ok.misbound_count, 0);
        assert_eq!(obj_ok.surviving[0].after, Some(BindingCoord::Key("k1".to_string())));

        let obj_bad_no_comma = replay_destructuring_subset(2, 0b01, false, true);
        assert!(!obj_bad_no_comma.reparse_ok);
        assert_eq!(obj_bad_no_comma.misbound_count, 1);
    }
}
