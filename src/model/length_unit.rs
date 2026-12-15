//! Plain-data facts, exact finite Unicode scalar vs UTF-16 length prover (`24,024` decisions across
//! 3 checks × 2 routes), and independent `2,376`-trace symbolic guard-equivalence oracle for
//! `schema-length-unit-drift`.

use crate::finding::Span;
use std::collections::BTreeMap;

/// Maximum Unicode scalar length in the finite domain (`0..=5`, yielding `364` words over 3 chars).
pub const MAX_LENGTH_UNIT_SCALARS: usize = 5;

/// Maximum integer length limit `B` in the finite domain (`0..=10`, yielding `11` limits).
pub const MAX_LENGTH_UNIT_BOUND: usize = 10;

/// Decisions per check per route: `364 words × 11 limits = 4,004`.
pub const LENGTH_UNIT_DECISIONS_PER_CHECK: usize = 4_004;

/// Total decisions across 3 checks (`max`, `min`, `exact`) × 2 routes (`runtime`, `compiled`).
pub const LENGTH_UNIT_TOTAL_DECISIONS: usize = 24_024;

/// Exact failing decisions when both runtime and compiled routes measure raw UTF-16 `.length`.
pub const LENGTH_UNIT_PARENT_FAILURES: usize = 3_884;

/// Maximum UTF-16 unit count in the independent trace-equivalence oracle (`0..=10` -> `36` `(U, P)` pairs).
pub const LENGTH_UNIT_TRACE_UNITS_MAX: usize = 10;

/// Total traces in the independent symbolic guard-equivalence oracle (`36 × 11 × 3 × 2 = 2,376`).
pub const LENGTH_UNIT_TOTAL_TRACES: usize = 2_376;

/// Which length constraint a validator or compiler template enforces.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LengthCheckKind {
    Maximum,
    Minimum,
    Exact,
}

impl LengthCheckKind {
    pub const ALL: [Self; 3] = [Self::Maximum, Self::Minimum, Self::Exact];

    pub const fn index(self) -> usize {
        match self {
            Self::Maximum => 0,
            Self::Minimum => 1,
            Self::Exact => 2,
        }
    }

    pub const fn label(self) -> &'static str {
        match self {
            Self::Maximum => "max",
            Self::Minimum => "min",
            Self::Exact => "exact",
        }
    }

    pub const fn json_schema_keyword(self) -> &'static str {
        match self {
            Self::Maximum => "maxLength",
            Self::Minimum => "minLength",
            Self::Exact => "minLength/maxLength",
        }
    }

    pub const fn canonical_upper_op(self) -> UpperOp {
        match self {
            Self::Maximum => UpperOp::Gt,
            Self::Minimum => UpperOp::Lt,
            Self::Exact => UpperOp::Le,
        }
    }
}

/// Execution route observed in the finite schema-length proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LengthRoute {
    Runtime,
    Compiled,
}

impl LengthRoute {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Runtime => "runtime",
            Self::Compiled => "compiled",
        }
    }
}

/// Symbolic scan-guard policy deciding when a length check invokes the surrogate-pair scalar
/// counter instead of trusting raw UTF-16 `.length` (`U`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LengthScanPolicy {
    /// Measures raw UTF-16 `.length` directly without counting surrogate pairs.
    RawUtf16,
    /// Always measures Unicode scalar values (unconditional scalar counter or code-point iteration).
    AlwaysScalar,
    /// `U > B` (canonical fast path for maximum length).
    GreaterThanBound,
    /// `U >= B && U < 2 * B` (canonical fast path for minimum length).
    GeBoundLtTwice,
    /// `U >= B && U <= 2 * B` (canonical fast path for exact length).
    GeBoundLeTwice,
    /// `U > B && U < 2 * B` (strict lower bound missing `U == B` when `P < B`).
    GtBoundLtTwice,
    /// `U > B && U <= 2 * B` (strict lower bound missing `U == B` when `P < B`).
    GtBoundLeTwice,
    /// `U > B - 1 && U < 2 * B` (integer-equivalent spelling of `U >= B && U < 2 * B`).
    GtBoundMinusOneLtTwice,
    /// `U > B - 1 && U <= 2 * B` (integer-equivalent spelling of `U >= B && U <= 2 * B`).
    GtBoundMinusOneLeTwice,
    /// General parameterized guard where `upper_factor_half` stores `2 * factor` (`2 -> 4`, `1.5 -> 3`, `3 -> 6`).
    Window { lower_strict: bool, upper_inclusive: bool, upper_factor_half: u32 },
}

impl LengthScanPolicy {
    #[inline]
    pub fn should_scan(self, units: usize, bound: usize) -> bool {
        match self {
            Self::RawUtf16 => false,
            Self::AlwaysScalar => true,
            Self::GreaterThanBound => units > bound,
            Self::GeBoundLtTwice => units >= bound && units < 2 * bound,
            Self::GeBoundLeTwice => units >= bound && units <= 2 * bound,
            Self::GtBoundLtTwice => units > bound && units < 2 * bound,
            Self::GtBoundLeTwice => units > bound && units <= 2 * bound,
            Self::GtBoundMinusOneLtTwice => units + 1 > bound && units < 2 * bound,
            Self::GtBoundMinusOneLeTwice => units + 1 > bound && units <= 2 * bound,
            Self::Window { lower_strict, upper_inclusive, upper_factor_half } => {
                let lower_ok = if lower_strict { units > bound } else { units >= bound };
                let lhs = 2 * units;
                let rhs = bound * upper_factor_half as usize;
                let upper_ok = if upper_inclusive { lhs <= rhs } else { lhs < rhs };
                lower_ok && upper_ok
            }
        }
    }

    pub const fn is_canonical_for(self, kind: LengthCheckKind) -> bool {
        matches!(
            (kind, self),
            (LengthCheckKind::Maximum, Self::GreaterThanBound)
                | (LengthCheckKind::Minimum, Self::GeBoundLtTwice)
                | (LengthCheckKind::Exact, Self::GeBoundLeTwice)
        )
    }
}

/// Unit measured by an extracted string-length helper function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CounterUnit {
    UnicodeScalar,
    Bytes,
    Graphemes,
}

/// Extracted string-length helper function definition (`codePointLength`, byte counter, grapheme counter).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScalarCounterInfo {
    pub fn_name: String,
    pub unit: CounterUnit,
    pub span: Span,
}

/// Extracted JSON Schema string processor emitting `type: "string"` and `minLength`/`maxLength`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JsonSchemaLengthContract {
    pub span: Span,
    pub min_field: Option<String>,
    pub max_field: Option<String>,
    pub excluded: bool,
}

/// Extracted runtime string length check closure or function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuntimeLengthCheck {
    pub span: Span,
    pub expr_bytes: (u32, u32),
    pub assign_bytes: Option<(u32, u32)>,
    pub kind: LengthCheckKind,
    pub bound_field: String,
    pub def_ident: String,
    pub payload_param: String,
    pub input_var: String,
    pub units_var: String,
    pub len_var: String,
    pub helper_receiver: Option<String>,
    pub helper_fn: Option<String>,
    pub policy: LengthScanPolicy,
    pub tail_start_byte: Option<u32>,
    pub tail_safe_for_refactor: bool,
    pub has_issue_push: bool,
    pub already_refactored: bool,
    pub excluded: bool,
}

/// Extracted compiled/generated JS validator length guard template.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledLengthTemplate {
    pub span: Span,
    pub tpl_bytes: (u32, u32),
    pub case_bytes: (u32, u32),
    pub kind: LengthCheckKind,
    pub bound_field: String,
    pub def_ident: String,
    pub accessor_var: String,
    pub bound_var: String,
    pub policy: LengthScanPolicy,
    pub has_twice_arg: bool,
    pub already_refactored: bool,
    pub excluded: bool,
}

/// All extracted schema Unicode-length facts for one source file.
#[derive(Clone, Debug, Default)]
pub struct LengthUnitFacts {
    pub contracts: Vec<JsonSchemaLengthContract>,
    pub counters: Vec<ScalarCounterInfo>,
    pub runtime_checks: Vec<RuntimeLengthCheck>,
    pub compiled_templates: Vec<CompiledLengthTemplate>,
    pub has_scalar_template_emitter: bool,
    pub has_compiled_fallback_gate: bool,
    pub has_hazard: bool,
}

/// Shortest reproducible counterexample where runtime or compiled validation contradicts the
/// exported JSON Schema Unicode scalar length contract.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LengthUnitWitness {
    pub route: LengthRoute,
    pub kind: LengthCheckKind,
    pub input: String,
    pub scalar_len: usize,
    pub utf16_units: usize,
    pub bound: usize,
    pub expected_outcome: i8,
    pub actual_outcome: i8,
}

impl LengthUnitWitness {
    pub fn describe(&self) -> String {
        let exp = outcome_word(self.expected_outcome);
        let got = outcome_word(self.actual_outcome);
        format!(
            "{:?} ({} Unicode scalar{}, {} UTF-16 units) at {}: {} ({} expects {}, {} returned {})",
            self.input,
            self.scalar_len,
            if self.scalar_len == 1 { "" } else { "s" },
            self.utf16_units,
            self.kind.json_schema_keyword(),
            self.bound,
            "JSON Schema",
            exp,
            self.route.label(),
            got,
        )
    }
}

fn outcome_word(code: i8) -> &'static str {
    match code {
        0 => "accept",
        1 => "reject(too_big)",
        _ => "reject(too_small)",
    }
}

/// Complete exact proof summary across the 364-word × 11-limit finite Unicode domain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SchemaLengthUnitProof {
    pub total_decisions: usize,
    pub runtime_failures: [usize; 3],
    pub compiled_failures: [usize; 3],
    pub has_compiled: bool,
    pub shortest_witness: Option<LengthUnitWitness>,
}

impl SchemaLengthUnitProof {
    pub fn runtime_total_failures(&self) -> usize {
        self.runtime_failures.iter().sum()
    }

    pub fn compiled_total_failures(&self) -> usize {
        self.compiled_failures.iter().sum()
    }

    pub fn total_failures(&self) -> usize {
        self.runtime_total_failures() + self.compiled_total_failures()
    }
}

#[inline]
fn check_result(n: usize, kind: LengthCheckKind, bound: usize) -> i8 {
    match kind {
        LengthCheckKind::Maximum => i8::from(n > bound),
        LengthCheckKind::Minimum => -i8::from(n < bound),
        LengthCheckKind::Exact => i8::from(n > bound) - i8::from(n < bound),
    }
}

/// Run the exact finite Unicode scalar vs UTF-16 length proof over every word of length `0..=5`
/// drawn from `['a', '\u{0301}', '😀']` (`364` words) and integer limits `B ∈ 0..=10` (`4,004`
/// decisions per check per route; `24,024` total when all 3 checks exist on both routes).
pub fn prove_schema_length_unit(
    runtime: &[Option<LengthScanPolicy>; 3],
    compiled: Option<&[Option<LengthScanPolicy>; 3]>,
) -> SchemaLengthUnitProof {
    const ALPHABET: [char; 3] = ['a', '\u{0301}', '😀'];

    let mut total_decisions = 0usize;
    let mut runtime_failures = [0usize; 3];
    let mut compiled_failures = [0usize; 3];
    let mut shortest_witness: Option<LengthUnitWitness> = None;
    let has_compiled = compiled.is_some();

    let mut digits = [0usize; MAX_LENGTH_UNIT_SCALARS];
    for scalar_len in 0..=MAX_LENGTH_UNIT_SCALARS {
        let word_count = 3usize.pow(scalar_len as u32);
        for mut word_idx in 0..word_count {
            let mut pairs = 0usize;
            for slot in (0..scalar_len).rev() {
                let d = word_idx % 3;
                word_idx /= 3;
                digits[slot] = d;
                if d == 2 {
                    pairs += 1;
                }
            }
            let utf16_units = scalar_len + pairs;

            for bound in 0..=MAX_LENGTH_UNIT_BOUND {
                for kind in LengthCheckKind::ALL {
                    let k = kind.index();
                    let Some(rt_policy) = runtime[k] else { continue };
                    let want = check_result(scalar_len, kind, bound);

                    let rt_scan = rt_policy.should_scan(utf16_units, bound);
                    let rt_measured = utf16_units - if rt_scan { pairs } else { 0 };
                    let slow = check_result(rt_measured, kind, bound);

                    total_decisions += 1;
                    if slow != want {
                        runtime_failures[k] += 1;
                        if shortest_witness.is_none() {
                            let input: String = digits[..scalar_len].iter().map(|&d| ALPHABET[d]).collect();
                            shortest_witness = Some(LengthUnitWitness {
                                route: LengthRoute::Runtime,
                                kind,
                                input,
                                scalar_len,
                                utf16_units,
                                bound,
                                expected_outcome: want,
                                actual_outcome: slow,
                            });
                        }
                    }

                    if let Some(comp_arr) = compiled
                        && let Some(comp_policy) = comp_arr[k]
                    {
                        let comp_scan = comp_policy.should_scan(utf16_units, bound);
                        let comp_measured = utf16_units - if comp_scan { pairs } else { 0 };
                        let fast = check_result(comp_measured, kind, bound);
                        // Fast success returns immediately; fast rejection falls back to runtime.
                        let compiled_got = if fast == 0 { 0 } else { slow };

                        total_decisions += 1;
                        if compiled_got != want {
                            compiled_failures[k] += 1;
                            if shortest_witness.is_none() {
                                let input: String = digits[..scalar_len].iter().map(|&d| ALPHABET[d]).collect();
                                shortest_witness = Some(LengthUnitWitness {
                                    route: LengthRoute::Compiled,
                                    kind,
                                    input,
                                    scalar_len,
                                    utf16_units,
                                    bound,
                                    expected_outcome: want,
                                    actual_outcome: compiled_got,
                                });
                            }
                        }
                    }
                }
            }
        }
    }

    SchemaLengthUnitProof { total_decisions, runtime_failures, compiled_failures, has_compiled, shortest_witness }
}

/// Upper comparison operator selected by `edge(key)` in the shared length-check helper.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UpperOp {
    /// `>` (maximum length).
    Gt,
    /// `<` (minimum length).
    Lt,
    /// `<=` (exact length).
    Le,
}

impl UpperOp {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Gt => ">",
            Self::Lt => "<",
            Self::Le => "<=",
        }
    }

    pub fn from_str_op(s: &str) -> Option<Self> {
        match s {
            ">" => Some(Self::Gt),
            "<" => Some(Self::Lt),
            "<=" => Some(Self::Le),
            _ => None,
        }
    }
}

/// Symbolic guard window extracted independently from a runtime guard, helper function, or
/// compiler source renderer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GuardWindowTest {
    pub upper_op: UpperOp,
    /// Twice the upper multiplier on `def[key]` (`2 -> 4`, `1.5 -> 3`, `3 -> 6`).
    pub factor_half: u32,
    /// True if lower comparison uses strict `>` instead of `>=`.
    pub open_lower: bool,
}

impl GuardWindowTest {
    pub const fn canonical(upper_op: UpperOp) -> Self {
        Self { upper_op, factor_half: 4, open_lower: false }
    }

    #[inline]
    pub fn evaluate(self, units: usize, bound: usize) -> bool {
        if self.upper_op == UpperOp::Gt {
            return units > bound;
        }
        let lower_ok = units > bound || (!self.open_lower && units == bound);
        let lhs = 2 * units;
        let rhs = bound * self.factor_half as usize;
        let upper_ok = lhs < rhs || (lhs == rhs && self.upper_op == UpperOp::Le);
        lower_ok && upper_ok
    }
}

/// One concrete falsifying trace from the `2,376`-trace independent equivalence oracle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LengthTraceCounterexample {
    pub route: LengthRoute,
    pub key: String,
    pub units: usize,
    pub points: usize,
    pub bound: usize,
    pub before_scan: bool,
    pub after_scan: bool,
    pub before_outcome: i8,
    pub after_outcome: i8,
}

/// Summary of the independent `36 (U, P) × 11 B × 3 guards × 2 routes = 2,376` trace check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LengthTraceDiffSummary {
    pub total_traces: usize,
    pub changed_runtime_guards: usize,
    pub result_diffs: usize,
    pub scan_only_diffs: usize,
    pub differing_traces: usize,
    pub shortest_counterexample: Option<LengthTraceCounterexample>,
}

/// Independently compare original guard windows `prior` against helper runtime guards `run_tests`
/// and helper source-renderer guards `src_tests` over every realizable `(U, P)` pair (`0 <= U <= 10`,
/// `ceil(U/2) <= P <= U`, 36 pairs) × `0 <= B <= 10` (11 limits) × 3 guards × 2 routes = `2,376` traces.
pub fn compare_length_guard_traces(
    prior: &BTreeMap<String, GuardWindowTest>,
    run_tests: &BTreeMap<String, GuardWindowTest>,
    src_tests: &BTreeMap<String, GuardWindowTest>,
) -> LengthTraceDiffSummary {
    let changed_runtime_guards = prior.iter().filter(|(k, g)| run_tests.get(*k) != Some(*g)).count();
    let mut total_traces = 0usize;
    let mut result_diffs = 0usize;
    let mut scan_only_diffs = 0usize;
    let mut differing_traces = 0usize;
    let mut shortest_counterexample: Option<LengthTraceCounterexample> = None;

    for units in 0..=LENGTH_UNIT_TRACE_UNITS_MAX {
        for points in units.div_ceil(2)..=units {
            for bound in 0..=MAX_LENGTH_UNIT_BOUND {
                for (key, orig) in prior {
                    let Some(&run_t) = run_tests.get(key) else { continue };
                    let Some(&src_t) = src_tests.get(key) else { continue };
                    let result = |n: usize| match orig.upper_op {
                        UpperOp::Gt => i8::from(n > bound),
                        UpperOp::Lt => -i8::from(n < bound),
                        UpperOp::Le => i8::from(n > bound) - i8::from(n < bound),
                    };
                    let obs = |t: GuardWindowTest| {
                        let scan = t.evaluate(units, bound);
                        (scan, result(if scan { points } else { units }))
                    };

                    for (route, cand) in [(LengthRoute::Runtime, run_t), (LengthRoute::Compiled, src_t)] {
                        total_traces += 1;
                        let left = obs(*orig);
                        let right = obs(cand);
                        let value_diff = match route {
                            LengthRoute::Runtime => left.1 != right.1,
                            LengthRoute::Compiled => (left.1 != 0) != (right.1 != 0),
                        };
                        let scan_diff = left.0 != right.0;
                        if value_diff {
                            result_diffs += 1;
                        } else if scan_diff {
                            scan_only_diffs += 1;
                        }
                        if scan_diff || value_diff {
                            differing_traces += 1;
                            if shortest_counterexample.is_none() {
                                shortest_counterexample = Some(LengthTraceCounterexample {
                                    route,
                                    key: key.clone(),
                                    units,
                                    points,
                                    bound,
                                    before_scan: left.0,
                                    after_scan: right.0,
                                    before_outcome: left.1,
                                    after_outcome: right.1,
                                });
                            }
                        }
                    }
                }
            }
        }
    }

    LengthTraceDiffSummary {
        total_traces,
        changed_runtime_guards,
        result_diffs,
        scan_only_diffs,
        differing_traces,
        shortest_counterexample,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finite_unicode_length_proof_matches_exact_zod_counts_and_mutations() {
        // Parent: raw UTF-16 `.length` on both runtime and compiled routes.
        let raw = [Some(LengthScanPolicy::RawUtf16); 3];
        let parent = prove_schema_length_unit(&raw, Some(&raw));
        assert_eq!(parent.total_decisions, 24_024);
        assert_eq!(parent.runtime_failures, [547, 547, 848]);
        assert_eq!(parent.compiled_failures, [547, 547, 848]);
        assert_eq!(parent.total_failures(), 3_884);
        let w = parent.shortest_witness.expect("shortest witness must exist");
        assert_eq!(w.input, "😀");
        assert_eq!(w.kind, LengthCheckKind::Maximum);
        assert_eq!(w.bound, 1);
        assert_eq!(w.scalar_len, 1);
        assert_eq!(w.utf16_units, 2);

        // Repaired: canonical scalar fast paths on both routes -> 0/24,024.
        let fixed =
            [Some(LengthScanPolicy::GreaterThanBound), Some(LengthScanPolicy::GeBoundLtTwice), Some(LengthScanPolicy::GeBoundLeTwice)];
        let ok = prove_schema_length_unit(&fixed, Some(&fixed));
        assert_eq!(ok.total_decisions, 24_024);
        assert_eq!(ok.total_failures(), 0);
        assert!(ok.shortest_witness.is_none());

        // Safe integer spelling `U > B - 1 && U < 2B` for runtime minimum -> 0/24,024.
        let safe_int = [
            Some(LengthScanPolicy::GreaterThanBound),
            Some(LengthScanPolicy::GtBoundMinusOneLtTwice),
            Some(LengthScanPolicy::GeBoundLeTwice),
        ];
        let safe = prove_schema_length_unit(&safe_int, Some(&fixed));
        assert_eq!(safe.total_decisions, 24_024);
        assert_eq!(safe.total_failures(), 0);

        // Broken runtime minimum (`U > B && U < 2B`) -> 602 failures (301 runtime + 301 compiled fallback).
        let bad_rt =
            [Some(LengthScanPolicy::GreaterThanBound), Some(LengthScanPolicy::GtBoundLtTwice), Some(LengthScanPolicy::GeBoundLeTwice)];
        let rt_res = prove_schema_length_unit(&bad_rt, Some(&fixed));
        assert_eq!(rt_res.runtime_failures, [0, 301, 0]);
        assert_eq!(rt_res.compiled_failures, [0, 301, 0]);
        assert_eq!(rt_res.total_failures(), 602);

        // Broken compiled minimum template only (`U > B && U < 2B`) -> 301 failures on compiled only.
        let comp_res = prove_schema_length_unit(&fixed, Some(&bad_rt));
        assert_eq!(comp_res.runtime_failures, [0, 0, 0]);
        assert_eq!(comp_res.compiled_failures, [0, 301, 0]);
        assert_eq!(comp_res.total_failures(), 301);
    }

    #[test]
    fn independent_trace_oracle_matches_exact_2376_and_catches_all_three_mutations() {
        let mut prior = BTreeMap::new();
        prior.insert("maximum".to_string(), GuardWindowTest::canonical(UpperOp::Gt));
        prior.insert("minimum".to_string(), GuardWindowTest::canonical(UpperOp::Lt));
        prior.insert("length".to_string(), GuardWindowTest::canonical(UpperOp::Le));

        // Clean refactor -> 0/2,376 diffs.
        let clean = compare_length_guard_traces(&prior, &prior, &prior);
        assert_eq!(clean.total_traces, 2_376);
        assert_eq!(clean.changed_runtime_guards, 0);
        assert_eq!(clean.differing_traces, 0);
        assert!(clean.shortest_counterexample.is_none());

        // Mutation 1: reduce exact upper threshold from 2B to 1.5B -> 43/2,376 (12 result + 31 scan-only).
        let mut mut_exact = prior.clone();
        mut_exact.get_mut("length").unwrap().factor_half = 3;
        let res_exact = compare_length_guard_traces(&prior, &mut_exact, &prior);
        assert_eq!(res_exact.total_traces, 2_376);
        assert_eq!(res_exact.changed_runtime_guards, 1);
        assert_eq!(res_exact.result_diffs, 12);
        assert_eq!(res_exact.scan_only_diffs, 31);
        assert_eq!(res_exact.differing_traces, 43);

        // Mutation 2: raise minimum upper threshold from 2B to 3B -> 43/2,376 (0 result + 43 scan-only).
        let mut mut_scan = prior.clone();
        mut_scan.get_mut("minimum").unwrap().factor_half = 6;
        let res_scan = compare_length_guard_traces(&prior, &mut_scan, &prior);
        assert_eq!(res_scan.total_traces, 2_376);
        assert_eq!(res_scan.changed_runtime_guards, 1);
        assert_eq!(res_scan.result_diffs, 0);
        assert_eq!(res_scan.scan_only_diffs, 43);
        assert_eq!(res_scan.differing_traces, 43);

        // Mutation 3: render strict lower bound `>` instead of `>=` -> 71/2,376 (50 result + 21 scan-only).
        let mut mut_emit = prior.clone();
        mut_emit.get_mut("minimum").unwrap().open_lower = true;
        mut_emit.get_mut("length").unwrap().open_lower = true;
        let res_emit = compare_length_guard_traces(&prior, &prior, &mut_emit);
        assert_eq!(res_emit.total_traces, 2_376);
        assert_eq!(res_emit.changed_runtime_guards, 0);
        assert_eq!(res_emit.result_diffs, 50);
        assert_eq!(res_emit.scan_only_diffs, 21);
        assert_eq!(res_emit.differing_traces, 71);
    }
}
