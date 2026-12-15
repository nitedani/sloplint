//! Plain-data facts, finite driver-encoder prover (`201,312` comparisons across 3 dialects),
//! independent symbolic trace-equivalence prover (`55,314` traces across 3 callers), and
//! package export-map preservation verifier for `missing-generated-value-encoder`.

use crate::finding::Span;
use std::collections::BTreeMap;

/// Maximum column count in the finite driver-encoder proof (`1..=4`).
pub const MAX_GENERATED_ENCODER_COLUMNS: usize = 4;

/// Maximum number of callers consolidated in one package group.
pub const MAX_GENERATED_ENCODER_CALLERS: usize = 8;

/// Maximum slot count in the independent symbolic trace-equivalence proof (`1..=6`).
pub const MAX_TRACE_SLOTS: usize = 6;

/// Comparisons per dialect over 1..=4 columns: `Σ_{n=1..4}(16^n - 7^n) = 67,104`.
pub const DRIVER_COMPARISONS_PER_DIALECT: usize = 67_104;

/// Comparisons per dialect containing at least one generated value (`55,998`).
pub const DRIVER_GENERATED_PER_DIALECT: usize = 55_998;

/// Explicit-only control comparisons per dialect (`11,106`).
pub const DRIVER_EXPLICIT_PER_DIALECT: usize = 11_106;

/// Failing comparisons per dialect when the column encoder is dropped (`44,604`).
pub const DRIVER_FAILURES_PER_UNBOUND_DIALECT: usize = 44_604;

/// Symbolic traces per caller over 1..=6 slots: `Σ_{n=1..6}(5^n - 3^n) = 18,438`.
pub const TRACES_PER_CALLER: usize = 18_438;

/// Extracted parameter wrapper class (`class Param<T, E> { constructor(value, encoder = noopEncoder) }`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParamClassInfo {
    pub class_name: String,
    pub value_field: String,
    pub encoder_field: String,
    pub default_encoder_ident: Option<String>,
    pub encoder_optional: bool,
}

/// Extracted identity fallback encoder (`const noopEncoder = { mapToDriverValue: (v) => v }`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NoopEncoderInfo {
    pub ident: String,
    pub map_method: String,
}

/// Extracted driver parameter-serialization site invoking `chunk.encoder.mapToDriverValue(chunk.value)`
/// on `Param` instances while forwarding bare scalars unencoded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DriverEncodeSite {
    pub param_class_name: String,
    pub value_field: String,
    pub encoder_field: String,
    pub map_method: String,
    pub bare_passthrough: bool,
    pub inline_only: bool,
    pub sql_type_name: Option<String>,
    pub tag_export_name: Option<String>,
    pub span: Span,
}

/// Extracted parameter-constructor helper (`sql.param(value, encoder?) -> new Param(value, encoder)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParamCtorInfo {
    pub tag_name: Option<String>,
    pub method_name: String,
    pub param_class_name: String,
    pub encoder_optional: bool,
}

/// Extracted explicit update-set mapper (`mapUpdateSet`) that drops undefined entries, rejects
/// empty updates, and wraps explicit scalar values with `new Param(val, col)` / `sql.param(val, col)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExplicitUpdateMapperInfo {
    pub fn_name: String,
    pub return_type: Option<String>,
    pub param_class_name: String,
    pub rejects_empty: bool,
    pub wraps_with_column: bool,
    pub span: Span,
}

/// Extracted column codec implementation (distinguishing differentiating codecs from identity-only).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CustomCodecInfo {
    pub class_name: String,
    pub map_method: String,
    pub is_differentiating: bool,
    pub span: Span,
}

/// Extracted base column class carrying the update-hook property (`onUpdateFn` / `$onUpdateFn`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ColumnClassInfo {
    pub class_name: String,
    pub hook_prop: String,
    pub is_abstract: bool,
}

/// Operator used to fall back from explicit `set[colName]` to generated update hook value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FallbackOp {
    /// Nullish coalescing `set[colName] ?? ...`.
    Nullish,
    /// Logical OR `set[colName] || ...`.
    LogicalOr,
    /// Conditional `set[colName] ? ... : ...`.
    Ternary,
}

/// Classification of how a dialect update-set builder handles generated column values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GeneratedValueHandling {
    /// Wraps the generated hook return value with `sql.param(col.hook(), col)` (attaching encoder).
    BoundWithColumnEncoder { param_method: String, fallback_op: FallbackOp },
    /// Calls `sql.param(col.hook())` without the column encoder argument (falls back to noopEncoder).
    BoundMissingEncoder { param_method: String, fallback_op: FallbackOp },
    /// Interpolates `col.hook()` directly into the SQL template without wrapping in `Param(val, col)`.
    UnwrappedInterpolation { fallback_op: FallbackOp },
    /// Value is pre-encoded (`col.mapToDriverValue(...)`) or wrapped in raw SQL (`sql.raw(...)`); abstain.
    PreEncodedOrRaw,
}

impl GeneratedValueHandling {
    /// Whether this branch keeps the column's driver encoder attached to generated values.
    pub fn attaches_encoder(&self) -> Option<bool> {
        match self {
            Self::BoundWithColumnEncoder { .. } => Some(true),
            Self::BoundMissingEncoder { .. } | Self::UnwrappedInterpolation { .. } => Some(false),
            Self::PreEncodedOrRaw => None,
        }
    }

    /// True only when the branch uses strict nullish fallback `??` with `sql.param(..., col)`.
    pub fn is_clean_nullish_bound(&self) -> bool {
        matches!(self, Self::BoundWithColumnEncoder { fallback_op: FallbackOp::Nullish, .. })
    }
}

/// One extracted dialect update-set assignment builder method.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GeneratedUpdateSite {
    pub span: Span,
    pub method_name: String,
    pub method_bytes: (u32, u32),
    pub body_bytes: (u32, u32),
    pub cols_stmt_bytes: (u32, u32),
    pub table_param: String,
    pub set_param: String,
    pub set_type: Option<String>,
    pub return_type: Option<String>,
    pub cols_var: String,
    pub key_var: String,
    pub col_var: String,
    pub hook_prop: String,
    pub tag_var: String,
    pub handling: GeneratedValueHandling,
    pub separator_literal: Option<String>,
    pub called_by_enclosing_class: bool,
    pub uses_inline_mode: bool,
    pub proof_imports: Vec<usize>,
}

/// Extracted package build export-reducer script (`pkg.exports = entries.reduce((acc, p) => { ... })`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportReducerScript {
    pub span: Span,
    pub callback_brace_offset: u32,
    pub acc_param: String,
    pub path_param: String,
    pub strips_index_suffix: bool,
    pub glob_prefix: String,
    pub indent: String,
}

/// All extracted generated-column-encoder facts for one source file.
#[derive(Clone, Debug, Default)]
pub struct GeneratedEncoderFacts {
    pub param_classes: Vec<ParamClassInfo>,
    pub noop_encoders: Vec<NoopEncoderInfo>,
    pub driver_sites: Vec<DriverEncodeSite>,
    pub param_ctors: Vec<ParamCtorInfo>,
    pub explicit_mappers: Vec<ExplicitUpdateMapperInfo>,
    pub custom_codecs: Vec<CustomCodecInfo>,
    pub column_classes: Vec<ColumnClassInfo>,
    pub update_sites: Vec<GeneratedUpdateSite>,
    pub export_reducers: Vec<ExportReducerScript>,
    pub has_hazard: bool,
}

/// Shortest reproducible witness for a missing generated-value column encoder.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GeneratedEncoderWitness {
    pub dialect_index: usize,
    pub column_count: usize,
    pub codes: Vec<u8>,
    pub actual: Vec<String>,
    pub expected: Vec<String>,
}

impl GeneratedEncoderWitness {
    pub fn format_vectors(&self) -> String {
        format!("[{}] instead of [{}]", self.actual.join(", "), self.expected.join(", "))
    }
}

/// Complete finite proof summary over all `d × Σ_{n=1..4}(16^n - 7^n)` update matrices.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GeneratedEncoderProof {
    pub dialects: usize,
    pub total_comparisons: usize,
    pub generated_comparisons: usize,
    pub explicit_comparisons: usize,
    pub failing_generated: usize,
    pub failing_explicit: usize,
    pub shortest_witness: Option<GeneratedEncoderWitness>,
}

impl GeneratedEncoderProof {
    pub fn total_failures(&self) -> usize {
        self.failing_generated + self.failing_explicit
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DriverVal {
    Num(u8),
    Str(u8),
}

impl DriverVal {
    fn encode(value: u8, codec: u8) -> Self {
        match codec {
            0 => Self::Num(value),
            1 => Self::Num(value + 1),
            _ => Self::Str(value),
        }
    }

    fn render(self) -> String {
        match self {
            Self::Num(n) => n.to_string(),
            Self::Str(n) => format!("'{n}'"),
        }
    }
}

#[inline]
fn slot_mode(code: u8) -> u8 {
    if code == 0 { 0 } else { (code - 1) % 5 + 1 }
}

/// Run the exact finite driver-encoder proof over 1..=4 ordered columns and all `bound_flags`
/// dialects (`d × 67,104` comparisons: `201,312` for 3 dialects).
///
/// Each column code `x ∈ 0..16` encodes either omitted (`0`) or 5 modes (`explicit 0`, `explicit 1`,
/// `explicit 0 overriding hook`, `generated 0`, `generated 1`) × 3 codecs (`identity`, `x => x + 1`,
/// `x => String(x)`). At least one explicit column is required.
pub fn prove_generated_encoder(bound_flags: &[bool]) -> GeneratedEncoderProof {
    let dialects = bound_flags.len();
    let mut total_comparisons = 0usize;
    let mut generated_comparisons = 0usize;
    let mut explicit_comparisons = 0usize;
    let mut failing_generated = 0usize;
    let mut failing_explicit = 0usize;
    let mut shortest_witness: Option<GeneratedEncoderWitness> = None;

    if dialects == 0 {
        return GeneratedEncoderProof {
            dialects: 0,
            total_comparisons: 0,
            generated_comparisons: 0,
            explicit_comparisons: 0,
            failing_generated: 0,
            failing_explicit: 0,
            shortest_witness: None,
        };
    }

    let mut codes = [0u8; MAX_GENERATED_ENCODER_COLUMNS];
    let mut expected = [DriverVal::Num(0); MAX_GENERATED_ENCODER_COLUMNS];
    let mut slot_val = [0u8; MAX_GENERATED_ENCODER_COLUMNS];
    let mut slot_auto = [false; MAX_GENERATED_ENCODER_COLUMNS];
    let mut slot_codec = [0u8; MAX_GENERATED_ENCODER_COLUMNS];

    for len in 1..=MAX_GENERATED_ENCODER_COLUMNS {
        let total_words = 16usize.pow(len as u32);
        for mut word in 0..total_words {
            let mut has_explicit = false;
            for idx in (0..len).rev() {
                let c = (word % 16) as u8;
                word /= 16;
                codes[idx] = c;
                let m = slot_mode(c);
                if (1..=3).contains(&m) {
                    has_explicit = true;
                }
            }
            if !has_explicit {
                continue;
            }

            let mut active = 0usize;
            let mut has_generated = false;
            for &c in &codes[..len] {
                let m = slot_mode(c);
                if m == 0 {
                    continue;
                }
                let val = u8::from(matches!(m, 2 | 5));
                let auto = m >= 4;
                let codec = (c - 1) / 5;
                if auto {
                    has_generated = true;
                }
                slot_val[active] = val;
                slot_auto[active] = auto;
                slot_codec[active] = codec;
                expected[active] = DriverVal::encode(val, codec);
                active += 1;
            }

            for (dialect_index, &bound) in bound_flags.iter().enumerate() {
                total_comparisons += 1;
                if has_generated {
                    generated_comparisons += 1;
                } else {
                    explicit_comparisons += 1;
                }

                let mut differs = false;
                for i in 0..active {
                    let effective_codec = if slot_auto[i] && !bound { 0 } else { slot_codec[i] };
                    let actual_v = DriverVal::encode(slot_val[i], effective_codec);
                    if actual_v != expected[i] {
                        differs = true;
                        break;
                    }
                }

                if differs {
                    if has_generated {
                        failing_generated += 1;
                    } else {
                        failing_explicit += 1;
                    }
                    if shortest_witness.is_none() {
                        let actual_vec: Vec<String> = (0..active)
                            .map(|i| {
                                let effective_codec = if slot_auto[i] && !bound { 0 } else { slot_codec[i] };
                                DriverVal::encode(slot_val[i], effective_codec).render()
                            })
                            .collect();
                        let expected_vec: Vec<String> = expected[..active].iter().map(|v| v.render()).collect();
                        shortest_witness = Some(GeneratedEncoderWitness {
                            dialect_index,
                            column_count: len,
                            codes: codes[..len].to_vec(),
                            actual: actual_vec,
                            expected: expected_vec,
                        });
                    }
                }
            }
        }
    }

    GeneratedEncoderProof {
        dialects,
        total_comparisons,
        generated_comparisons,
        explicit_comparisons,
        failing_generated,
        failing_explicit,
        shortest_witness,
    }
}

/// Independent observable operation extracted from one dialect update-set assignment loop:
/// whether generated values pass the column encoder and the exact separator literal between clauses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AssignmentOp {
    pub bound: bool,
    pub separator: String,
}

/// Summary of the independent 1..=6 slot symbolic trace-equivalence check (`55,314` traces across 3 callers).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceDiffSummary {
    pub callers: usize,
    pub total_traces: usize,
    pub differing_traces: usize,
    pub shortest_counterexample: Option<Vec<u8>>,
}

/// Compare `(before, after)` `AssignmentOp` pairs across every 1..=6 slot trace over 5 slot states
/// (`0` omitted, `1` explicit, `2` explicit overriding hook, `3` generated succeeds, `4` generated throws)
/// with at least one explicit slot (`Σ_{n=1..6}(5^n - 3^n) = 18,438` traces per caller).
pub fn compare_assignment_traces(pairs: &[(AssignmentOp, AssignmentOp)]) -> TraceDiffSummary {
    let callers = pairs.len();
    let mut total_traces = 0usize;
    let mut differing_traces = 0usize;
    let mut shortest_counterexample: Option<Vec<u8>> = None;

    if callers == 0 {
        return TraceDiffSummary { callers: 0, total_traces: 0, differing_traces: 0, shortest_counterexample: None };
    }

    let mut word_slots = [0u8; MAX_TRACE_SLOTS];
    let mut active_vals = [0u8; MAX_TRACE_SLOTS];

    for len in 1..=MAX_TRACE_SLOTS {
        let total_words = 5usize.pow(len as u32);
        for mut word in 0..total_words {
            let mut has_explicit = false;
            for idx in (0..len).rev() {
                let s = (word % 5) as u8;
                word /= 5;
                word_slots[idx] = s;
                if s == 1 || s == 2 {
                    has_explicit = true;
                }
            }
            if !has_explicit {
                continue;
            }

            let mut active_len = 0usize;
            for &s in &word_slots[..len] {
                if s > 0 {
                    active_vals[active_len] = s;
                    active_len += 1;
                }
            }

            for (before, after) in pairs {
                total_traces += 1;
                if trace_differs(before, after, &active_vals[..active_len]) {
                    differing_traces += 1;
                    if shortest_counterexample.is_none() {
                        shortest_counterexample = Some(word_slots[..len].to_vec());
                    }
                }
            }
        }
    }

    TraceDiffSummary { callers, total_traces, differing_traces, shortest_counterexample }
}

#[inline]
fn trace_differs(before: &AssignmentOp, after: &AssignmentOp, active: &[u8]) -> bool {
    let bound_diff = before.bound != after.bound;
    let sep_diff = before.separator != after.separator;
    if !bound_diff && !sep_diff {
        return false;
    }
    for (i, &v) in active.iter().enumerate() {
        if v == 4 {
            // Throwing hook halts both traces at `Hook(key), Throw(key)` before parameter or separator.
            return false;
        }
        if v == 3 && bound_diff {
            return true;
        }
        if i + 1 < active.len() && sep_diff {
            return true;
        }
    }
    false
}

/// Summary of verified package export-map preservation over a source inventory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportMapSummary {
    pub input_entries: usize,
    pub public_keys: usize,
    pub colliding_keys: usize,
}

/// Verify that adding `new_helper_rel` to a package whose build script reduces `entries` into
/// public export keys preserves the exact public export map and per-key candidate ordering when
/// `skipped_rel` is skipped by the export reducer.
pub fn verify_export_inventory(entries: &[&str], new_helper_rel: &str, skipped_rel: Option<&str>) -> Result<ExportMapSummary, String> {
    if entries.contains(&new_helper_rel) {
        return Err(format!("helper path `{new_helper_rel}` already exists in export inventory"));
    }

    let mut before: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut after: BTreeMap<String, Vec<String>> = BTreeMap::new();

    for &path in entries {
        let Some((key, val)) = export_key_and_entry(path) else {
            continue;
        };
        before.entry(key.clone()).or_default().push(val.clone());
        if skipped_rel != Some(path) {
            after.entry(key).or_default().push(val);
        }
    }

    let (new_key, new_val) = export_key_and_entry(new_helper_rel)
        .ok_or_else(|| format!("helper path `{new_helper_rel}` is outside `src/**/*.ts` export reducer domain"))?;
    if before.contains_key(&new_key) {
        return Err(format!("helper export key `{new_key}` collides with an existing public export"));
    }
    if skipped_rel != Some(new_helper_rel) {
        after.entry(new_key).or_default().push(new_val);
    }

    if before != after {
        return Err(format!(
            "public export map drifted: {} keys before vs {} keys after (missing skip for `{new_helper_rel}`)",
            before.len(),
            after.len()
        ));
    }

    let colliding_keys = before.values().filter(|v| v.len() > 1).count();
    Ok(ExportMapSummary { input_entries: entries.len(), public_keys: before.len(), colliding_keys })
}

fn export_key_and_entry(path: &str) -> Option<(String, String)> {
    let (_, after_prefix) = path.split_once('/')?;
    let stem = after_prefix.strip_suffix(".ts")?;
    let key = if stem == "index" { ".".to_string() } else { format!("./{}", stem.strip_suffix("/index").unwrap_or(stem)) };
    let val = format!("{stem}.js {stem}.cjs {stem}.d.ts {stem}.d.cts");
    Some((key, val))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finite_driver_proof_matches_exact_drizzle_counts_and_shortest_witness() {
        // Parent: all 3 dialects drop the column encoder on generated updates.
        let parent = prove_generated_encoder(&[false, false, false]);
        assert_eq!(parent.total_comparisons, 201_312);
        assert_eq!(parent.generated_comparisons, 167_994);
        assert_eq!(parent.explicit_comparisons, 33_318);
        assert_eq!(parent.failing_generated, 133_812);
        assert_eq!(parent.failing_explicit, 0);
        let w = parent.shortest_witness.expect("shortest witness must exist");
        assert_eq!(w.column_count, 2);
        assert_eq!(w.actual, vec!["0", "0"]);
        assert_eq!(w.expected, vec!["0", "1"]);

        // Fixed: all 3 dialects attach the column encoder.
        let fixed = prove_generated_encoder(&[true, true, true]);
        assert_eq!(fixed.total_comparisons, 201_312);
        assert_eq!(fixed.total_failures(), 0);
        assert!(fixed.shortest_witness.is_none());

        // One dialect missed: exact 44,604 failures.
        let one_missed = prove_generated_encoder(&[true, false, true]);
        assert_eq!(one_missed.total_comparisons, 201_312);
        assert_eq!(one_missed.failing_generated, 44_604);
        assert_eq!(one_missed.failing_explicit, 0);
        assert_eq!(one_missed.shortest_witness.unwrap().dialect_index, 1);
    }

    #[test]
    fn symbolic_trace_oracle_matches_exact_55314_and_catches_both_mutations() {
        let good = AssignmentOp { bound: true, separator: ", ".to_string() };
        let omitted_encoder = AssignmentOp { bound: false, separator: ", ".to_string() };
        let space_sep = AssignmentOp { bound: true, separator: " ".to_string() };

        let clean = compare_assignment_traces(&[(good.clone(), good.clone()), (good.clone(), good.clone()), (good.clone(), good.clone())]);
        assert_eq!(clean.total_traces, 55_314);
        assert_eq!(clean.differing_traces, 0);
        assert_eq!(clean.shortest_counterexample, None);

        let wrong_enc = compare_assignment_traces(&[
            (good.clone(), omitted_encoder.clone()),
            (good.clone(), omitted_encoder.clone()),
            (good.clone(), omitted_encoder),
        ]);
        assert_eq!(wrong_enc.total_traces, 55_314);
        assert_eq!(wrong_enc.differing_traces, 26_028);
        assert_eq!(wrong_enc.shortest_counterexample, Some(vec![1, 3]));

        let wrong_sep =
            compare_assignment_traces(&[(good.clone(), space_sep.clone()), (good.clone(), space_sep.clone()), (good, space_sep)]);
        assert_eq!(wrong_sep.total_traces, 55_314);
        assert_eq!(wrong_sep.differing_traces, 42_174);
        assert_eq!(wrong_sep.shortest_counterexample, Some(vec![1, 1]));
    }

    #[test]
    fn export_inventory_verifier_preserves_249_to_248_mapping_and_rejects_leak() {
        let mut owned: Vec<String> = (0..247).map(|i| format!("src/mod{i}.ts")).collect();
        owned.push("src/pg-core/utils.ts".to_string());
        owned.push("src/pg-core/utils/index.ts".to_string());
        let refs: Vec<&str> = owned.iter().map(String::as_str).collect();
        assert_eq!(refs.len(), 249);

        let ok = verify_export_inventory(&refs, "src/assignments.ts", Some("src/assignments.ts")).expect("skip must preserve exports");
        assert_eq!(ok, ExportMapSummary { input_entries: 249, public_keys: 248, colliding_keys: 1 });

        let err = verify_export_inventory(&refs, "src/assignments.ts", None).expect_err("omitting skip must leak public export");
        assert!(err.contains("248 keys before vs 249 keys after"), "{err}");
    }
}
