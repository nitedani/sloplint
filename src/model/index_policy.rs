//! Plain-data facts and pure-Rust 46-state symbolic ASCII-digit DFA oracle for
//! `divergent-index-policy`.
//!
//! Tracks locally implemented decimal-key and canonical ECMAScript array-index recognizers,
//! computes exact shortest distinguishing inputs across overlapping policies (`"00"` for
//! zero-padding, `"4294967295"` for uint32 overflow), and proves symbolic caller-outcome
//! equivalence over arbitrary string lengths via a bounded 46-state symbolic DFA.

use crate::finding::Span;
use std::cmp::Ordering;
use std::collections::{BTreeSet, VecDeque};

/// Maximum number of callers consolidated in one family.
pub const MAX_INDEX_POLICY_CALLERS: usize = 8;

/// Maximum number of input character classes explored by the symbolic DFA.
pub const MAX_INDEX_INPUT_CLASSES: usize = 64;

/// Maximum number of reachable product states explored before failing closed.
pub const MAX_INDEX_PRODUCT_STATES: usize = 4096;

/// Exact reachable state count of the symbolic ASCII-digit DFA.
pub const EXPECTED_INDEX_DFA_STATES: usize = 46;

/// Exclusive upper bound (`2^32 - 1 = 0xFFFFFFFF`) for ECMAScript canonical array indices.
pub const ARRAY_INDEX_LIMIT_STR: &str = "4294967295";
pub const ARRAY_INDEX_LIMIT_U64: u64 = 4_294_967_295;
pub const ARRAY_INDEX_MAX_INCLUSIVE_U64: u64 = 4_294_967_294;

const ASCII_DIGIT_CLASSES: [char; 11] = ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', '_'];

/// Distinct decimal-key / array-index acceptance policies recognized across source files.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IndexPolicyKind {
    /// Any nonempty ASCII-digit string (`/^\d+$/` or `/^[0-9]+$/`).
    AllDigits,
    /// `"0"` or positive decimal without leading zeros (`/^(0|[1-9][0-9]*)$/` or `/^(0|[1-9]\d*)$/`).
    UnpaddedDecimal,
    /// Canonical ECMAScript array index: unpadded decimal strictly less than `2^32 - 1` (`4294967295`).
    CanonicalArrayIndex,
}

impl IndexPolicyKind {
    /// Parse a stateless decimal regex literal pattern + flags into its policy kind.
    pub fn from_regex(pattern: &str, flags: &str) -> Option<Self> {
        if !flags.is_empty() {
            return None;
        }
        let norm = pattern.replace(r"\d", "[0-9]");
        match norm.as_str() {
            "^[0-9]+$" => Some(Self::AllDigits),
            "^(0|[1-9][0-9]*)$" | "^(?:0|[1-9][0-9]*)$" | "^([1-9][0-9]*|0)$" | "^(?:[1-9][0-9]*|0)$" => Some(Self::UnpaddedDecimal),
            _ => None,
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            Self::AllDigits => "all-digits",
            Self::UnpaddedDecimal => "unpadded-decimal",
            Self::CanonicalArrayIndex => "canonical-array-index",
        }
    }
}

/// Caller result and control-flow contract around a local decimal-key check.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IndexCallerContract {
    /// `re.test(s) ? Number(s) : s` (or `globalThis.Number(s)`).
    DecodeNumberOrKey,
    /// Boolean `re.test(s)` feeding adjacent `parseInt` / `Number` / array logic.
    BoolCheckWithParseInt,
    /// `if (!re.test(s)) { throw ... } return Number(s)` (throw site preserved).
    ParseNumberOrThrow,
    /// Canonical array-index boolean branch (`String(n) === s && Number.isInteger(n) && n >= 0 && n < 0xFFFFFFFF`).
    CanonicalIndexBranch,
}

/// All extracted local decimal-key/array-index recognizer sites and safety hazards in one file.
#[derive(Clone, Debug, Default)]
pub struct IndexPolicyFacts {
    pub sites: Vec<IndexPolicySite>,
    /// Import indices (into `FileFacts::imports`) whose namespace binding is enumerated or escaped.
    pub namespace_enumerated_imports: Vec<usize>,
    /// True if the file contains `eval`, `with`, `RegExp.prototype` mutation, or legacy `RegExp.$1`..`$9` reads.
    pub has_reflection_hazard: bool,
}

/// One locally implemented decimal-key or canonical array-index check with adjacent numeric/array sink evidence.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IndexPolicySite {
    pub span: Span,
    pub policy: IndexPolicyKind,
    pub contract: IndexCallerContract,
    /// Identifier spelling of the tested string/key binding (e.g. `key`, `token`, `segment`).
    pub arg_name: String,
    /// Exact byte span `[start, end)` of the expression or guard slot to rewrite.
    /// - `DecodeNumberOrKey`: the entire conditional expression `re.test(x) ? Number(x) : x`
    /// - `BoolCheckWithParseInt`: the `re.test(x)` call expression
    /// - `ParseNumberOrThrow`: the `if (!re.test(x))` header up to and including the closing `)` of the condition
    /// - `CanonicalIndexBranch`: the canonical `String(i) === k && ...` conjunction
    pub decision_span: (u32, u32),
    /// Exact byte span `[start, end)` of the `return Number(x)` expression for `ParseNumberOrThrow`.
    pub return_expr_span: Option<(u32, u32)>,
    /// Exact byte span `[start, end)` of a removable private top-level `const re = /.../` statement.
    pub decl_stmt_span: Option<(u32, u32)>,
    /// Binding name of the private top-level `const` regex, if any.
    pub decl_name: Option<String>,
    /// For `CanonicalIndexBranch`, true when the key binding may be non-string (`PropertyKey` / union),
    /// requiring a `typeof key === "string" &&` guard before calling a string predicate.
    pub needs_string_guard: bool,
    /// True when the conditional expression in `DecodeNumberOrKey` was negated (`!re.test(x) ? x : Number(x)`).
    pub negated_conditional: bool,
}

/// Comparison operator inside a symbolic predicate extracted from a helper function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SymbolicCmp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl SymbolicCmp {
    pub fn apply_ord(self, ord: Ordering) -> bool {
        match self {
            Self::Eq => ord == Ordering::Equal,
            Self::Ne => ord != Ordering::Equal,
            Self::Lt => ord == Ordering::Less,
            Self::Le => ord != Ordering::Greater,
            Self::Gt => ord == Ordering::Greater,
            Self::Ge => ord != Ordering::Less,
        }
    }

    pub fn flip(self) -> Self {
        match self {
            Self::Eq => Self::Eq,
            Self::Ne => Self::Ne,
            Self::Lt => Self::Gt,
            Self::Le => Self::Ge,
            Self::Gt => Self::Lt,
            Self::Ge => Self::Le,
        }
    }
}

/// First-principles symbolic boolean predicate over a string `s`, evaluated over the 46-state DFA.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SymbolicPredicate {
    Const(bool),
    Policy(IndexPolicyKind),
    LengthCmp(SymbolicCmp, usize),
    StartsWithZero,
    LexCmpLimit { op: SymbolicCmp, limit: String },
    NumericCmpLimit { op: SymbolicCmp, limit: u64 },
    Not(Box<SymbolicPredicate>),
    And(Box<SymbolicPredicate>, Box<SymbolicPredicate>),
    Or(Box<SymbolicPredicate>, Box<SymbolicPredicate>),
}

/// Symbolic value/effect produced by a caller decision for input string `s`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SymbolicOutcome {
    NumberOfInput,
    OriginalInput,
    Bool(bool),
    ThrowAtOriginalSite,
    Undefined,
}

/// One caller decision: evaluates `predicate` on symbolic string `s`, producing `on_true` or `on_false`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymbolicDecision {
    pub predicate: SymbolicPredicate,
    pub on_true: SymbolicOutcome,
    pub on_false: SymbolicOutcome,
}

/// One state of the exact 46-state symbolic ASCII-digit DFA.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DigitDfaState {
    /// At least one non-ASCII-digit UTF-16 code unit was observed.
    NonDigit,
    /// Pure ASCII-digit string summarized by:
    /// - `len`: length saturated at 11 (`0..=11`)
    /// - `leading_zero`: true iff the string starts with `'0'`
    /// - `cmp_limit`: ordering of the first `len.min(10)` digits against `"4294967295"`
    Digits { len: u8, leading_zero: bool, cmp_limit: Ordering },
}

impl DigitDfaState {
    pub fn empty() -> Self {
        Self::Digits { len: 0, leading_zero: false, cmp_limit: Ordering::Equal }
    }

    pub fn of_str(s: &str) -> Self {
        if !s.bytes().all(|b| b.is_ascii_digit()) {
            return Self::NonDigit;
        }
        let len = s.len().min(11) as u8;
        let prefix_len = s.len().min(10);
        let leading_zero = s.starts_with('0');
        let cmp_limit = s[..prefix_len].cmp(&ARRAY_INDEX_LIMIT_STR[..prefix_len]);
        Self::Digits { len, leading_zero, cmp_limit }
    }

    pub fn step(self, ch: char) -> Self {
        match self {
            Self::NonDigit => Self::NonDigit,
            Self::Digits { len, leading_zero, cmp_limit } => {
                if !ch.is_ascii_digit() {
                    return Self::NonDigit;
                }
                let next_len = (len + 1).min(11);
                let next_leading_zero = if len == 0 { ch == '0' } else { leading_zero };
                let next_cmp = if len < 10 && cmp_limit == Ordering::Equal {
                    let limit_ch = ARRAY_INDEX_LIMIT_STR.as_bytes()[len as usize] as char;
                    ch.cmp(&limit_ch)
                } else {
                    cmp_limit
                };
                Self::Digits { len: next_len, leading_zero: next_leading_zero, cmp_limit: next_cmp }
            }
        }
    }
}

impl SymbolicPredicate {
    /// Evaluate `self` on a symbolic DFA state. Returns `None` if the predicate depends on
    /// information not invariant across the state (fail closed).
    pub fn eval(&self, state: DigitDfaState) -> Option<bool> {
        match self {
            Self::Const(b) => Some(*b),
            Self::Policy(kind) => Some(eval_policy(*kind, state)),
            Self::Not(inner) => inner.eval(state).map(|b| !b),
            Self::And(left, right) => {
                let lv = left.eval(state)?;
                if !lv {
                    return Some(false);
                }
                right.eval(state)
            }
            Self::Or(left, right) => {
                let lv = left.eval(state)?;
                if lv {
                    return Some(true);
                }
                right.eval(state)
            }
            Self::LengthCmp(op, k) => match state {
                DigitDfaState::NonDigit => None,
                DigitDfaState::Digits { len, .. } => eval_saturated_len_cmp(len as usize, *op, *k),
            },
            Self::StartsWithZero => match state {
                DigitDfaState::NonDigit => None,
                DigitDfaState::Digits { leading_zero, .. } => Some(leading_zero),
            },
            Self::LexCmpLimit { op, limit } => {
                if limit != ARRAY_INDEX_LIMIT_STR {
                    return None;
                }
                match state {
                    DigitDfaState::NonDigit => None,
                    DigitDfaState::Digits { len, cmp_limit, .. } => {
                        let full_ord = match cmp_limit {
                            Ordering::Equal => (len as usize).cmp(&10),
                            other => other,
                        };
                        Some(op.apply_ord(full_ord))
                    }
                }
            }
            Self::NumericCmpLimit { op, limit } => match state {
                DigitDfaState::NonDigit => None,
                DigitDfaState::Digits { len, leading_zero, cmp_limit } => {
                    if len == 0 {
                        return None;
                    }
                    if *limit == 0 {
                        return match op {
                            SymbolicCmp::Ge => Some(true),
                            SymbolicCmp::Lt => Some(false),
                            SymbolicCmp::Eq if len == 1 || !leading_zero => Some(len == 1 && leading_zero),
                            SymbolicCmp::Ne | SymbolicCmp::Gt if len == 1 || !leading_zero => Some(!(len == 1 && leading_zero)),
                            _ => None,
                        };
                    }
                    // Multi-digit zero-padded strings cannot have their exact numeric value deduced
                    // past length saturation (`"00000000005"` has value 5 at len 11).
                    if leading_zero && len > 1 {
                        return None;
                    }
                    let ord_vs_4294967295 = match len.cmp(&10) {
                        Ordering::Less => Ordering::Less,
                        Ordering::Equal => cmp_limit,
                        Ordering::Greater => Ordering::Greater,
                    };
                    if *limit == ARRAY_INDEX_LIMIT_U64 {
                        Some(op.apply_ord(ord_vs_4294967295))
                    } else if *limit == ARRAY_INDEX_MAX_INCLUSIVE_U64 {
                        match op {
                            SymbolicCmp::Le => Some(ord_vs_4294967295 == Ordering::Less),
                            SymbolicCmp::Gt => Some(ord_vs_4294967295 != Ordering::Less),
                            _ => None,
                        }
                    } else {
                        None
                    }
                }
            },
        }
    }
}

fn eval_policy(kind: IndexPolicyKind, state: DigitDfaState) -> bool {
    match state {
        DigitDfaState::NonDigit => false,
        DigitDfaState::Digits { len, leading_zero, cmp_limit } => match kind {
            IndexPolicyKind::AllDigits => len >= 1,
            IndexPolicyKind::UnpaddedDecimal => len >= 1 && (len == 1 || !leading_zero),
            IndexPolicyKind::CanonicalArrayIndex => {
                len >= 1 && (len == 1 || !leading_zero) && (len < 10 || (len == 10 && cmp_limit == Ordering::Less))
            }
        },
    }
}

fn eval_saturated_len_cmp(sat_len: usize, op: SymbolicCmp, k: usize) -> Option<bool> {
    if k <= 10 {
        return Some(op.apply_ord(sat_len.cmp(&k)));
    }
    if k == 11 {
        return match op {
            SymbolicCmp::Lt => Some(sat_len < 11),
            SymbolicCmp::Ge => Some(sat_len >= 11),
            _ => None,
        };
    }
    None
}

impl SymbolicDecision {
    /// Expected symbolic decision for an original caller site (`policy` + `contract`).
    pub fn for_original(policy: IndexPolicyKind, contract: IndexCallerContract) -> Self {
        let predicate = SymbolicPredicate::Policy(policy);
        let (on_true, on_false) = match contract {
            IndexCallerContract::DecodeNumberOrKey => (SymbolicOutcome::NumberOfInput, SymbolicOutcome::OriginalInput),
            IndexCallerContract::BoolCheckWithParseInt | IndexCallerContract::CanonicalIndexBranch => {
                (SymbolicOutcome::Bool(true), SymbolicOutcome::Bool(false))
            }
            IndexCallerContract::ParseNumberOrThrow => (SymbolicOutcome::NumberOfInput, SymbolicOutcome::ThrowAtOriginalSite),
        };
        Self { predicate, on_true, on_false }
    }

    pub fn eval(&self, state: DigitDfaState) -> Option<SymbolicOutcome> {
        let matched = self.predicate.eval(state)?;
        Some(if matched { self.on_true } else { self.on_false })
    }
}

/// Failure returned when the 46-state symbolic ASCII-digit DFA oracle finds a mismatch or fails closed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IndexEquivalenceError {
    Counterexample { shortest: String, expected: SymbolicOutcome, actual: SymbolicOutcome, states_visited: usize },
    UnsupportedPredicate,
    StateLimitExceeded { states_visited: usize },
}

/// Prove exact symbolic outcome equivalence of `expected` and `actual` across all arbitrary-length
/// UTF-16 strings via breadth-first exploration of the 46-state symbolic ASCII-digit DFA.
///
/// Returns `Ok(46)` when both decisions agree on every reachable state, or `Err` with the
/// exact shortest counterexample string (e.g. `"00"` or `"4294967295"`).
pub fn prove_symbolic_decision_equivalence(expected: &SymbolicDecision, actual: &SymbolicDecision) -> Result<usize, IndexEquivalenceError> {
    prove_symbolic_decision_equivalence_bounded(expected, actual, MAX_INDEX_PRODUCT_STATES)
}

fn prove_symbolic_decision_equivalence_bounded(
    expected: &SymbolicDecision,
    actual: &SymbolicDecision,
    max_states: usize,
) -> Result<usize, IndexEquivalenceError> {
    debug_assert!(ASCII_DIGIT_CLASSES.len() <= MAX_INDEX_INPUT_CLASSES);

    let mut queue: VecDeque<(DigitDfaState, String)> = VecDeque::new();
    let mut seen: BTreeSet<DigitDfaState> = BTreeSet::new();
    let start = DigitDfaState::empty();
    seen.insert(start);
    queue.push_back((start, String::new()));

    let mut visited = 0usize;
    while let Some((state, word)) = queue.pop_front() {
        visited += 1;
        if visited > max_states {
            return Err(IndexEquivalenceError::StateLimitExceeded { states_visited: visited - 1 });
        }
        let exp = expected.eval(state).ok_or(IndexEquivalenceError::UnsupportedPredicate)?;
        let act = actual.eval(state).ok_or(IndexEquivalenceError::UnsupportedPredicate)?;
        if exp != act {
            return Err(IndexEquivalenceError::Counterexample { shortest: word, expected: exp, actual: act, states_visited: visited });
        }
        for ch in ASCII_DIGIT_CLASSES {
            let next_state = state.step(ch);
            if seen.insert(next_state) {
                let mut next_word = String::with_capacity(word.len() + 1);
                next_word.push_str(&word);
                next_word.push(ch);
                queue.push_back((next_state, next_word));
            }
        }
    }

    Ok(visited)
}

/// Compute the exact shortest distinguishing input between two decimal-key policies using
/// the 46-state symbolic ASCII-digit DFA.
///
/// - `AllDigits` vs `UnpaddedDecimal` -> `Some("00")`
/// - `AllDigits` vs `CanonicalArrayIndex` -> `Some("00")`
/// - `UnpaddedDecimal` vs `CanonicalArrayIndex` -> `Some("4294967295")`
pub fn shortest_distinguishing_input(left: IndexPolicyKind, right: IndexPolicyKind) -> Option<String> {
    let d_left = SymbolicDecision::for_original(left, IndexCallerContract::BoolCheckWithParseInt);
    let d_right = SymbolicDecision::for_original(right, IndexCallerContract::BoolCheckWithParseInt);
    match prove_symbolic_decision_equivalence(&d_left, &d_right) {
        Ok(_) => None,
        Err(IndexEquivalenceError::Counterexample { shortest, .. }) => Some(shortest),
        Err(_) => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dfa_visits_exact_46_states_and_finds_shortest_00_and_4294967295_witnesses() {
        for policy in [IndexPolicyKind::AllDigits, IndexPolicyKind::UnpaddedDecimal, IndexPolicyKind::CanonicalArrayIndex] {
            let dec = SymbolicDecision::for_original(policy, IndexCallerContract::BoolCheckWithParseInt);
            assert_eq!(prove_symbolic_decision_equivalence(&dec, &dec), Ok(46));
        }

        assert_eq!(shortest_distinguishing_input(IndexPolicyKind::AllDigits, IndexPolicyKind::UnpaddedDecimal).as_deref(), Some("00"));
        assert_eq!(shortest_distinguishing_input(IndexPolicyKind::AllDigits, IndexPolicyKind::CanonicalArrayIndex).as_deref(), Some("00"));
        assert_eq!(
            shortest_distinguishing_input(IndexPolicyKind::UnpaddedDecimal, IndexPolicyKind::CanonicalArrayIndex).as_deref(),
            Some("4294967295")
        );
        assert_eq!(shortest_distinguishing_input(IndexPolicyKind::UnpaddedDecimal, IndexPolicyKind::UnpaddedDecimal), None);
    }

    #[test]
    fn symbolic_helper_predicates_prove_exact_equivalence_and_reject_00_and_4294967295_mutations() {
        let unpadded_clean = SymbolicPredicate::And(
            Box::new(SymbolicPredicate::Policy(IndexPolicyKind::AllDigits)),
            Box::new(SymbolicPredicate::Or(
                Box::new(SymbolicPredicate::LengthCmp(SymbolicCmp::Eq, 1)),
                Box::new(SymbolicPredicate::Not(Box::new(SymbolicPredicate::StartsWithZero))),
            )),
        );
        let unpadded_safe_le1 = SymbolicPredicate::And(
            Box::new(SymbolicPredicate::Policy(IndexPolicyKind::AllDigits)),
            Box::new(SymbolicPredicate::Or(
                Box::new(SymbolicPredicate::LengthCmp(SymbolicCmp::Le, 1)),
                Box::new(SymbolicPredicate::Not(Box::new(SymbolicPredicate::StartsWithZero))),
            )),
        );
        let unpadded_broken_le2 = SymbolicPredicate::And(
            Box::new(SymbolicPredicate::Policy(IndexPolicyKind::AllDigits)),
            Box::new(SymbolicPredicate::Or(
                Box::new(SymbolicPredicate::LengthCmp(SymbolicCmp::Le, 2)),
                Box::new(SymbolicPredicate::Not(Box::new(SymbolicPredicate::StartsWithZero))),
            )),
        );

        let orig_unpadded = SymbolicDecision::for_original(IndexPolicyKind::UnpaddedDecimal, IndexCallerContract::ParseNumberOrThrow);
        let clean_dec = SymbolicDecision {
            predicate: unpadded_clean.clone(),
            on_true: SymbolicOutcome::NumberOfInput,
            on_false: SymbolicOutcome::ThrowAtOriginalSite,
        };
        let safe_dec = SymbolicDecision {
            predicate: unpadded_safe_le1,
            on_true: SymbolicOutcome::NumberOfInput,
            on_false: SymbolicOutcome::ThrowAtOriginalSite,
        };
        let broken_00_dec = SymbolicDecision {
            predicate: unpadded_broken_le2,
            on_true: SymbolicOutcome::NumberOfInput,
            on_false: SymbolicOutcome::ThrowAtOriginalSite,
        };

        assert_eq!(prove_symbolic_decision_equivalence(&orig_unpadded, &clean_dec), Ok(46));
        assert_eq!(prove_symbolic_decision_equivalence(&orig_unpadded, &safe_dec), Ok(46));

        let err_00 = prove_symbolic_decision_equivalence(&orig_unpadded, &broken_00_dec).unwrap_err();
        assert!(matches!(
            err_00,
            IndexEquivalenceError::Counterexample {
                ref shortest,
                expected: SymbolicOutcome::ThrowAtOriginalSite,
                actual: SymbolicOutcome::NumberOfInput,
                ..
            } if shortest == "00"
        ));

        let bounded_clean = SymbolicPredicate::And(
            Box::new(unpadded_clean.clone()),
            Box::new(SymbolicPredicate::Or(
                Box::new(SymbolicPredicate::LengthCmp(SymbolicCmp::Lt, 10)),
                Box::new(SymbolicPredicate::And(
                    Box::new(SymbolicPredicate::LengthCmp(SymbolicCmp::Eq, 10)),
                    Box::new(SymbolicPredicate::LexCmpLimit { op: SymbolicCmp::Lt, limit: ARRAY_INDEX_LIMIT_STR.to_string() }),
                )),
            )),
        );
        let bounded_broken = SymbolicPredicate::And(
            Box::new(unpadded_clean),
            Box::new(SymbolicPredicate::Or(
                Box::new(SymbolicPredicate::LengthCmp(SymbolicCmp::Lt, 10)),
                Box::new(SymbolicPredicate::And(
                    Box::new(SymbolicPredicate::LengthCmp(SymbolicCmp::Eq, 10)),
                    Box::new(SymbolicPredicate::LexCmpLimit { op: SymbolicCmp::Le, limit: ARRAY_INDEX_LIMIT_STR.to_string() }),
                )),
            )),
        );
        let orig_bounded = SymbolicDecision::for_original(IndexPolicyKind::CanonicalArrayIndex, IndexCallerContract::CanonicalIndexBranch);
        let clean_bounded_dec =
            SymbolicDecision { predicate: bounded_clean, on_true: SymbolicOutcome::Bool(true), on_false: SymbolicOutcome::Bool(false) };
        let broken_bounded_dec =
            SymbolicDecision { predicate: bounded_broken, on_true: SymbolicOutcome::Bool(true), on_false: SymbolicOutcome::Bool(false) };

        assert_eq!(prove_symbolic_decision_equivalence(&orig_bounded, &clean_bounded_dec), Ok(46));
        let err_limit = prove_symbolic_decision_equivalence(&orig_bounded, &broken_bounded_dec).unwrap_err();
        assert!(matches!(
            err_limit,
            IndexEquivalenceError::Counterexample {
                ref shortest,
                expected: SymbolicOutcome::Bool(false),
                actual: SymbolicOutcome::Bool(true),
                ..
            } if shortest == "4294967295"
        ));
    }

    #[test]
    fn rejects_stateful_regex_flags_and_state_limit() {
        assert_eq!(IndexPolicyKind::from_regex(r"^\d+$", ""), Some(IndexPolicyKind::AllDigits));
        assert_eq!(IndexPolicyKind::from_regex(r"^[0-9]+$", ""), Some(IndexPolicyKind::AllDigits));
        assert_eq!(IndexPolicyKind::from_regex(r"^(0|[1-9][0-9]*)$", ""), Some(IndexPolicyKind::UnpaddedDecimal));
        assert_eq!(IndexPolicyKind::from_regex(r"^(0|[1-9]\d*)$", ""), Some(IndexPolicyKind::UnpaddedDecimal));
        assert_eq!(IndexPolicyKind::from_regex(r"^\d+$", "g"), None);
        assert_eq!(IndexPolicyKind::from_regex(r"^\d+$", "y"), None);
        assert_eq!(IndexPolicyKind::from_regex(r"^\d+$", "i"), None);

        let dec = SymbolicDecision::for_original(IndexPolicyKind::AllDigits, IndexCallerContract::BoolCheckWithParseInt);
        assert_eq!(
            prove_symbolic_decision_equivalence_bounded(&dec, &dec, 10),
            Err(IndexEquivalenceError::StateLimitExceeded { states_visited: 10 })
        );
    }
}
