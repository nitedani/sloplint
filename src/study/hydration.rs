//! Pure Rust SSR Hydration Comment-Nesting & Marker-Depth Prover (`--study hydration`).
//!
//! Intersects every server-emitted opening comment-marker class (`Exact`, `PrefixNumeric`,
//! `PrefixPayload`) against the client walker's opening/closing marker predicates using a
//! bounded product DFA (`<= 32` marker classes, `<= 1,024` product states), enumerates all
//! balanced nesting forests for `0..=4` nested pairs (`sum Catalan(n) * k^n`, e.g. `19,303`
//! forests for 6 representative opening tokens), simulates the extracted client DOM walker
//! in linear time (`<= 128` siblings), and contrasts `--diff base..head`.

use super::word_flow;
use crate::model::Program;
use crate::study::{StudyCase, StudySite, StudyStatus};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub const MAX_MARKER_CLASSES: usize = 32;
pub const MAX_PRODUCT_STATES: usize = 1_024;
pub const MAX_REPLAY_SIBLINGS: usize = 128;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum MarkerPattern {
    /// Exact HTML comment inner data string (e.g. `"["`, `"[!"`, `"]"`).
    Exact(String),
    /// Constant prefix followed by a signed numeric suffix (e.g. `"[2"`, `"[-1"`).
    PrefixNumeric { prefix: String },
    /// Constant prefix followed by serialized/arbitrary payload (e.g. `"[?0"`, `"[?\"E\""`).
    PrefixPayload { prefix: String },
}

impl MarkerPattern {
    pub fn describe(&self) -> String {
        match self {
            Self::Exact(s) => format!("exact `{s}`"),
            Self::PrefixNumeric { prefix } => format!("numeric `{prefix}<int>`"),
            Self::PrefixPayload { prefix } => format!("payload `{prefix}<data>`"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmittedMarkerIr {
    pub pattern: MarkerPattern,
    /// True when the dynamic suffix was an untyped plain JS parameter with no
    /// local numeric or string/serializer evidence.
    pub ambiguous_param_kind: bool,
    pub site: StudySite,
    pub emitter_fn: String,
    pub source_digest: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ServerEmitterGroupIr {
    pub package: String,
    pub close_marker: Option<String>,
    pub close_site: Option<StudySite>,
    pub openings: Vec<EmittedMarkerIr>,
    pub source_digests: Vec<(String, String)>,
    pub unknown_reasons: Vec<(String, StudySite)>,
    pub const_origins: Vec<(usize, String)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum LenCmpOp {
    Eq,
    Neq,
    Gt,
    Ge,
    Lt,
    Le,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum MarkerPred {
    Eq(String),
    Neq(String),
    StartsWith(String),
    EndsWith(String),
    CharAtEq { index: usize, ch: char },
    SliceNumeric { offset: usize, parse_int: bool, signed_int_only: bool },
    LengthCmp { op: LenCmpOp, value: usize },
    RegexPrefixNumeric { prefix: String, allow_negative: bool },
    Or(Box<MarkerPred>, Box<MarkerPred>),
    And(Box<MarkerPred>, Box<MarkerPred>),
    Not(Box<MarkerPred>),
    Bool(bool),
    Opaque(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum BranchOrder {
    CloseFirst,
    OpenFirst,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClientWalkerIr {
    pub package: String,
    pub path: String,
    pub fn_name: String,
    pub source_digest: String,
    pub walker_site: StudySite,
    pub close_branch_site: Option<StudySite>,
    pub open_branch_site: Option<StudySite>,
    pub close_pred: MarkerPred,
    pub open_pred: MarkerPred,
    pub branch_order: BranchOrder,
    pub removes_siblings: bool,
    pub unknown_reasons: Vec<(String, StudySite)>,
    pub const_origins: Vec<(usize, String)>,
    pub extra_digests: Vec<(String, String)>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct HydrationProgramIr {
    pub server_groups: Vec<ServerEmitterGroupIr>,
    pub client_walkers: Vec<ClientWalkerIr>,
}
const MAX_FOREST_PAIRS: usize = 4;
const MAX_ENUM_TOKENS: usize = 8;
const CATALAN: [usize; 5] = [1, 1, 2, 5, 14];

// ---------------------------------------------------------------------------
// Pure-Rust Predicate Evaluator (ECMAScript Number / parseInt Semantics)
// ---------------------------------------------------------------------------

fn js_number_is_finite(s: &str) -> bool {
    let t = s.trim();
    if t.is_empty() {
        return true; // Number("") === 0 in JS
    }
    t.parse::<f64>().is_ok_and(|v| v.is_finite())
}

fn js_parse_int_is_finite(s: &str) -> bool {
    let t = s.trim_start();
    let rest = t.strip_prefix('-').or_else(|| t.strip_prefix('+')).unwrap_or(t);
    rest.chars().next().is_some_and(|c| c.is_ascii_digit())
}

fn is_signed_int_only(s: &str) -> bool {
    let rest = s.strip_prefix('-').unwrap_or(s);
    !rest.is_empty() && rest.chars().all(|c| c.is_ascii_digit())
}

fn eval_pred(pred: &MarkerPred, data: &str) -> Result<bool, String> {
    match pred {
        MarkerPred::Bool(b) => Ok(*b),
        MarkerPred::Eq(s) => Ok(data == s),
        MarkerPred::Neq(s) => Ok(data != s),
        MarkerPred::StartsWith(p) => Ok(data.starts_with(p.as_str())),
        MarkerPred::EndsWith(s) => Ok(data.ends_with(s.as_str())),
        MarkerPred::CharAtEq { index, ch } => Ok(data.chars().nth(*index) == Some(*ch)),
        MarkerPred::SliceNumeric { offset, parse_int, signed_int_only } => {
            let sliced: String = data.chars().skip(*offset).collect();
            if *signed_int_only {
                Ok(is_signed_int_only(&sliced))
            } else if *parse_int {
                Ok(js_parse_int_is_finite(&sliced))
            } else {
                Ok(js_number_is_finite(&sliced))
            }
        }
        MarkerPred::LengthCmp { op, value } => {
            let len = data.chars().count();
            Ok(match op {
                LenCmpOp::Eq => len == *value,
                LenCmpOp::Neq => len != *value,
                LenCmpOp::Gt => len > *value,
                LenCmpOp::Ge => len >= *value,
                LenCmpOp::Lt => len < *value,
                LenCmpOp::Le => len <= *value,
            })
        }
        MarkerPred::RegexPrefixNumeric { prefix, allow_negative } => {
            let Some(rest) = data.strip_prefix(prefix.as_str()) else { return Ok(false) };
            let digits = if *allow_negative { rest.strip_prefix('-').or_else(|| rest.strip_prefix('+')).unwrap_or(rest) } else { rest };
            Ok(!digits.is_empty() && digits.chars().all(|c| c.is_ascii_digit()))
        }
        MarkerPred::Or(a, b) => Ok(eval_pred(a, data)? || eval_pred(b, data)?),
        MarkerPred::And(a, b) => Ok(eval_pred(a, data)? && eval_pred(b, data)?),
        MarkerPred::Not(inner) => Ok(!eval_pred(inner, data)?),
        MarkerPred::Opaque(reason) => Err(reason.clone()),
    }
}

// ---------------------------------------------------------------------------
// Bounded Product DFA for Exact Marker-Language Intersection (<= 1,024 states)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct Dfa {
    start: usize,
    accept: Vec<bool>,
    /// transitions[state][sym_idx] = next_state
    transitions: Vec<Vec<usize>>,
}

impl Dfa {
    fn complement(&self) -> Self {
        Self { start: self.start, accept: self.accept.iter().map(|&a| !a).collect(), transitions: self.transitions.clone() }
    }
}

fn build_alphabet(pattern: &MarkerPattern, pred: &MarkerPred) -> Vec<char> {
    let mut chars = BTreeSet::new();
    match pattern {
        MarkerPattern::Exact(s) => chars.extend(s.chars()),
        MarkerPattern::PrefixNumeric { prefix } | MarkerPattern::PrefixPayload { prefix } => chars.extend(prefix.chars()),
    }
    collect_pred_chars(pred, &mut chars);
    // Representative numeric, sign, decimal, whitespace, and payload characters first;
    // keep the fallback sentinel last so shortest DFA witnesses prefer readable digits/chars.
    for c in ['0', '1', '-', '+', '.', ' ', '"', 'E'] {
        chars.insert(c);
    }
    let mut out: Vec<char> = chars.into_iter().collect();
    out.push('\u{0001}');
    out
}

fn collect_pred_chars(pred: &MarkerPred, out: &mut BTreeSet<char>) {
    match pred {
        MarkerPred::Eq(s) | MarkerPred::Neq(s) | MarkerPred::StartsWith(s) | MarkerPred::EndsWith(s) => out.extend(s.chars()),
        MarkerPred::CharAtEq { ch, .. } => {
            out.insert(*ch);
        }
        MarkerPred::RegexPrefixNumeric { prefix, .. } => out.extend(prefix.chars()),
        MarkerPred::Or(a, b) | MarkerPred::And(a, b) => {
            collect_pred_chars(a, out);
            collect_pred_chars(b, out);
        }
        MarkerPred::Not(inner) => collect_pred_chars(inner, out),
        MarkerPred::SliceNumeric { .. } | MarkerPred::LengthCmp { .. } | MarkerPred::Bool(_) | MarkerPred::Opaque(_) => {}
    }
}

fn compile_exact_dfa(s: &str, alphabet: &[char]) -> Dfa {
    let chars: Vec<char> = s.chars().collect();
    let n = chars.len();
    let dead = n + 1;
    let mut transitions = vec![vec![dead; alphabet.len()]; n + 2];
    for (i, &target) in chars.iter().enumerate() {
        for (ai, &c) in alphabet.iter().enumerate() {
            if c == target {
                transitions[i][ai] = i + 1;
            }
        }
    }
    let mut accept = vec![false; n + 2];
    accept[n] = true;
    Dfa { start: 0, accept, transitions }
}

fn compile_starts_with_dfa(prefix: &str, alphabet: &[char]) -> Dfa {
    let chars: Vec<char> = prefix.chars().collect();
    let n = chars.len();
    let dead = n + 1;
    let mut transitions = vec![vec![dead; alphabet.len()]; n + 2];
    for (i, &target) in chars.iter().enumerate() {
        for (ai, &c) in alphabet.iter().enumerate() {
            if c == target {
                transitions[i][ai] = i + 1;
            }
        }
    }
    transitions[n].fill(n);
    let mut accept = vec![false; n + 2];
    accept[n] = true;
    Dfa { start: 0, accept, transitions }
}

fn compile_ends_with_dfa(suffix: &str, alphabet: &[char]) -> Dfa {
    let chars: Vec<char> = suffix.chars().collect();
    let n = chars.len();
    if n == 0 {
        return Dfa { start: 0, accept: vec![true], transitions: vec![vec![0; alphabet.len()]] };
    }
    let mut transitions = vec![vec![0usize; alphabet.len()]; n + 1];
    for state in 0..=n {
        for (ai, &c) in alphabet.iter().enumerate() {
            let mut next_str: Vec<char> = chars[..state].to_vec();
            next_str.push(c);
            let mut best = 0;
            for k in (1..=n.min(next_str.len())).rev() {
                if next_str[next_str.len() - k..] == chars[..k] {
                    best = k;
                    break;
                }
            }
            transitions[state][ai] = best;
        }
    }
    let mut accept = vec![false; n + 1];
    accept[n] = true;
    Dfa { start: 0, accept, transitions }
}

fn compile_char_at_dfa(index: usize, ch: char, alphabet: &[char]) -> Dfa {
    let acc = index + 1;
    let dead = index + 2;
    let mut transitions = vec![vec![dead; alphabet.len()]; index + 3];
    for (s, row) in transitions.iter_mut().enumerate().take(index) {
        row.fill(s + 1);
    }
    for (ai, &c) in alphabet.iter().enumerate() {
        transitions[index][ai] = if c == ch { acc } else { dead };
    }
    transitions[acc].fill(acc);
    let mut accept = vec![false; index + 3];
    accept[acc] = true;
    Dfa { start: 0, accept, transitions }
}

fn compile_length_cmp_dfa(op: LenCmpOp, value: usize, alphabet: &[char]) -> Dfa {
    let cap = value.min(64) + 1;
    let mut transitions = vec![vec![cap; alphabet.len()]; cap + 1];
    for (s, row) in transitions.iter_mut().enumerate().take(cap) {
        for cell in row.iter_mut() {
            *cell = s + 1;
        }
    }
    let accept: Vec<bool> = (0..=cap)
        .map(|len| match op {
            LenCmpOp::Eq => len == value,
            LenCmpOp::Neq => len != value,
            LenCmpOp::Gt => len > value,
            LenCmpOp::Ge => len >= value,
            LenCmpOp::Lt => len < value,
            LenCmpOp::Le => len <= value,
        })
        .collect();
    Dfa { start: 0, accept, transitions }
}

fn compile_prefix_numeric_dfa(prefix: &str, allow_negative: bool, allow_plus: bool, alphabet: &[char]) -> Dfa {
    let chars: Vec<char> = prefix.chars().collect();
    let p = chars.len();
    let sign_state = p + 1;
    let digits_state = p + 2;
    let dead = p + 3;
    let mut transitions = vec![vec![dead; alphabet.len()]; p + 4];
    for (i, &target) in chars.iter().enumerate() {
        for (ai, &c) in alphabet.iter().enumerate() {
            if c == target {
                transitions[i][ai] = i + 1;
            }
        }
    }
    for (ai, &c) in alphabet.iter().enumerate() {
        if c.is_ascii_digit() {
            transitions[p][ai] = digits_state;
            transitions[sign_state][ai] = digits_state;
            transitions[digits_state][ai] = digits_state;
        } else if (c == '-' && allow_negative) || (c == '+' && allow_plus) {
            transitions[p][ai] = sign_state;
        }
    }
    let mut accept = vec![false; p + 4];
    accept[digits_state] = true;
    Dfa { start: 0, accept, transitions }
}

fn compile_prefix_payload_dfa(prefix: &str, alphabet: &[char]) -> Dfa {
    let chars: Vec<char> = prefix.chars().collect();
    let p = chars.len();
    let payload = p + 1;
    let dead = p + 2;
    let mut transitions = vec![vec![dead; alphabet.len()]; p + 3];
    for (i, &target) in chars.iter().enumerate() {
        for (ai, &c) in alphabet.iter().enumerate() {
            if c == target {
                transitions[i][ai] = i + 1;
            }
        }
    }
    transitions[p].fill(payload);
    transitions[payload].fill(payload);
    let mut accept = vec![false; p + 3];
    accept[payload] = true;
    Dfa { start: 0, accept, transitions }
}

fn compile_slice_numeric_dfa(offset: usize, parse_int: bool, signed_int_only: bool, alphabet: &[char]) -> Dfa {
    if signed_int_only {
        // Consume `offset` arbitrary chars, then `-?[0-9]+`.
        let p = offset;
        let sign_state = p + 1;
        let digits_state = p + 2;
        let dead = p + 3;
        let mut transitions = vec![vec![dead; alphabet.len()]; p + 4];
        for (i, row) in transitions.iter_mut().enumerate().take(p) {
            for cell in row.iter_mut() {
                *cell = i + 1;
            }
        }
        for (ai, &c) in alphabet.iter().enumerate() {
            if c.is_ascii_digit() {
                transitions[p][ai] = digits_state;
                transitions[sign_state][ai] = digits_state;
                transitions[digits_state][ai] = digits_state;
            } else if c == '-' {
                transitions[p][ai] = sign_state;
            }
        }
        let mut accept = vec![false; p + 4];
        accept[digits_state] = true;
        return Dfa { start: 0, accept, transitions };
    }

    if parse_int {
        // Consume `offset` chars, optional whitespace, optional +/-, then >= 1 digit, then anything.
        let ws = offset;
        let sign = offset + 1;
        let ok = offset + 2;
        let dead = offset + 3;
        let mut transitions = vec![vec![dead; alphabet.len()]; offset + 4];
        for (i, row) in transitions.iter_mut().enumerate().take(offset) {
            for cell in row.iter_mut() {
                *cell = i + 1;
            }
        }
        for (ai, &c) in alphabet.iter().enumerate() {
            if c.is_whitespace() {
                transitions[ws][ai] = ws;
            } else if c == '-' || c == '+' {
                transitions[ws][ai] = sign;
            } else if c.is_ascii_digit() {
                transitions[ws][ai] = ok;
                transitions[sign][ai] = ok;
            }
            transitions[ok][ai] = ok;
        }
        let mut accept = vec![false; offset + 4];
        accept[ok] = true;
        return Dfa { start: 0, accept, transitions };
    }

    // General JS `!isNaN(Number(data.slice(offset)))`:
    // States after `offset`:
    //   lead_ws (accept: Number("") === 0), sign, int_digits (accept), dot_only, frac_digits (accept), trail_ws (accept), dead.
    let lead_ws = offset;
    let sign = offset + 1;
    let int_digits = offset + 2;
    let dot_only = offset + 3;
    let frac_digits = offset + 4;
    let trail_ws = offset + 5;
    let dead = offset + 6;
    let mut transitions = vec![vec![dead; alphabet.len()]; offset + 7];
    for (i, row) in transitions.iter_mut().enumerate().take(offset) {
        for cell in row.iter_mut() {
            *cell = i + 1;
        }
    }
    for (ai, &c) in alphabet.iter().enumerate() {
        if c.is_whitespace() {
            transitions[lead_ws][ai] = lead_ws;
            transitions[int_digits][ai] = trail_ws;
            transitions[frac_digits][ai] = trail_ws;
            transitions[trail_ws][ai] = trail_ws;
        } else if c == '-' || c == '+' {
            transitions[lead_ws][ai] = sign;
        } else if c == '.' {
            transitions[lead_ws][ai] = dot_only;
            transitions[sign][ai] = dot_only;
            transitions[int_digits][ai] = frac_digits;
        } else if c.is_ascii_digit() {
            transitions[lead_ws][ai] = int_digits;
            transitions[sign][ai] = int_digits;
            transitions[int_digits][ai] = int_digits;
            transitions[dot_only][ai] = frac_digits;
            transitions[frac_digits][ai] = frac_digits;
        }
    }
    let mut accept = vec![false; offset + 7];
    // For strings shorter than `offset`, `data.slice(offset)` is `""`, and `Number("") === 0`!
    for acc in accept.iter_mut().take(offset) {
        *acc = true;
    }
    accept[lead_ws] = true;
    accept[int_digits] = true;
    accept[frac_digits] = true;
    accept[trail_ws] = true;
    Dfa { start: 0, accept, transitions }
}

fn compile_pattern_dfa(pattern: &MarkerPattern, alphabet: &[char]) -> Dfa {
    match pattern {
        MarkerPattern::Exact(s) => compile_exact_dfa(s, alphabet),
        MarkerPattern::PrefixNumeric { prefix } => compile_prefix_numeric_dfa(prefix, true, false, alphabet),
        MarkerPattern::PrefixPayload { prefix } => compile_prefix_payload_dfa(prefix, alphabet),
    }
}

fn compile_pred_dfa(pred: &MarkerPred, alphabet: &[char]) -> Result<Dfa, String> {
    match pred {
        MarkerPred::Bool(b) => Ok(Dfa { start: 0, accept: vec![*b], transitions: vec![vec![0; alphabet.len()]] }),
        MarkerPred::Eq(s) => Ok(compile_exact_dfa(s, alphabet)),
        MarkerPred::Neq(s) => Ok(compile_exact_dfa(s, alphabet).complement()),
        MarkerPred::StartsWith(p) => Ok(compile_starts_with_dfa(p, alphabet)),
        MarkerPred::EndsWith(s) => Ok(compile_ends_with_dfa(s, alphabet)),
        MarkerPred::CharAtEq { index, ch } => Ok(compile_char_at_dfa(*index, *ch, alphabet)),
        MarkerPred::LengthCmp { op, value } => Ok(compile_length_cmp_dfa(*op, *value, alphabet)),
        MarkerPred::SliceNumeric { offset, parse_int, signed_int_only } => {
            Ok(compile_slice_numeric_dfa(*offset, *parse_int, *signed_int_only, alphabet))
        }
        MarkerPred::RegexPrefixNumeric { prefix, allow_negative } => {
            Ok(compile_prefix_numeric_dfa(prefix, *allow_negative, *allow_negative, alphabet))
        }
        MarkerPred::Not(inner) => Ok(compile_pred_dfa(inner, alphabet)?.complement()),
        MarkerPred::Or(a, b) => {
            let da = compile_pred_dfa(a, alphabet)?;
            let db = compile_pred_dfa(b, alphabet)?;
            product_dfa(&da, &db, alphabet.len(), |x, y| x || y)
        }
        MarkerPred::And(a, b) => {
            let da = compile_pred_dfa(a, alphabet)?;
            let db = compile_pred_dfa(b, alphabet)?;
            product_dfa(&da, &db, alphabet.len(), |x, y| x && y)
        }
        MarkerPred::Opaque(reason) => Err(reason.clone()),
    }
}

fn product_dfa(a: &Dfa, b: &Dfa, alpha_len: usize, combine: impl Fn(bool, bool) -> bool) -> Result<Dfa, String> {
    let mut state_map: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    let mut queue = VecDeque::new();
    let mut accept = Vec::new();
    let mut transitions = Vec::new();

    state_map.insert((a.start, b.start), 0);
    queue.push_back((a.start, b.start));
    accept.push(combine(a.accept[a.start], b.accept[b.start]));
    transitions.push(vec![0; alpha_len]);

    while let Some((qa, qb)) = queue.pop_front() {
        let cur_id = state_map[&(qa, qb)];
        for sym in 0..alpha_len {
            let na = a.transitions[qa][sym];
            let nb = b.transitions[qb][sym];
            let next_id = if let Some(&id) = state_map.get(&(na, nb)) {
                id
            } else {
                let id = accept.len();
                if id >= MAX_PRODUCT_STATES {
                    return Err(format!("DFA product state bound ({MAX_PRODUCT_STATES}) exceeded"));
                }
                state_map.insert((na, nb), id);
                accept.push(combine(a.accept[na], b.accept[nb]));
                transitions.push(vec![0; alpha_len]);
                queue.push_back((na, nb));
                id
            };
            transitions[cur_id][sym] = next_id;
        }
    }

    Ok(Dfa { start: 0, accept, transitions })
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum LanguageCheck {
    Covered { product_states: usize },
    Missed { witness: String, product_states: usize },
}

/// Checks `L(pattern) ⊆ L(pred)` via bounded product BFS (`<= MAX_PRODUCT_STATES`).
fn check_class_containment(pattern: &MarkerPattern, pred: &MarkerPred) -> Result<LanguageCheck, String> {
    let alphabet = build_alphabet(pattern, pred);
    let dfa_pat = compile_pattern_dfa(pattern, &alphabet);
    let dfa_pred = compile_pred_dfa(pred, &alphabet)?;
    let (states, witness) = find_product_witness(&dfa_pat, &dfa_pred, &alphabet, |in_pat, in_pred| in_pat && !in_pred)?;
    match witness {
        Some(w) => Ok(LanguageCheck::Missed { witness: w, product_states: states }),
        None => Ok(LanguageCheck::Covered { product_states: states }),
    }
}

/// Checks `L(pattern) ∩ L(close_pred) = ∅` via bounded product BFS (`<= MAX_PRODUCT_STATES`).
fn check_class_disjoint(pattern: &MarkerPattern, close_pred: &MarkerPred) -> Result<(usize, Option<String>), String> {
    let alphabet = build_alphabet(pattern, close_pred);
    let dfa_pat = compile_pattern_dfa(pattern, &alphabet);
    let dfa_close = compile_pred_dfa(close_pred, &alphabet)?;
    find_product_witness(&dfa_pat, &dfa_close, &alphabet, |in_pat, in_close| in_pat && in_close)
}

fn find_product_witness(
    a: &Dfa,
    b: &Dfa,
    alphabet: &[char],
    target: impl Fn(bool, bool) -> bool,
) -> Result<(usize, Option<String>), String> {
    let mut visited: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut queue: VecDeque<(usize, usize, String)> = VecDeque::new();
    visited.insert((a.start, b.start));
    queue.push_back((a.start, b.start, String::new()));

    while let Some((qa, qb, word)) = queue.pop_front() {
        if target(a.accept[qa], b.accept[qb]) {
            let pretty = word.replace('\u{0001}', "x");
            return Ok((visited.len(), Some(pretty)));
        }
        for (sym, &ch) in alphabet.iter().enumerate() {
            let na = a.transitions[qa][sym];
            let nb = b.transitions[qb][sym];
            if visited.insert((na, nb)) {
                if visited.len() > MAX_PRODUCT_STATES {
                    return Err(format!("DFA product state bound ({MAX_PRODUCT_STATES}) exceeded"));
                }
                let mut next_word = word.clone();
                next_word.push(ch);
                queue.push_back((na, nb, next_word));
            }
        }
    }
    Ok((visited.len(), None))
}

// ---------------------------------------------------------------------------
// Balanced-Forest Enumeration & Linear-Time Walker Simulation
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum DomNode<'a> {
    Comment(&'a str),
    Element(&'a str),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum WalkOutcome {
    StoppedAt(usize),
    Overrun,
}

fn simulate_walker(
    tape: &[DomNode<'_>],
    close_pred: &MarkerPred,
    open_pred: &MarkerPred,
    order: BranchOrder,
) -> Result<WalkOutcome, String> {
    let mut depth: i32 = 0;
    for (idx, node) in tape.iter().enumerate() {
        let DomNode::Comment(data) = node else { continue };
        match order {
            BranchOrder::CloseFirst => {
                if eval_pred(close_pred, data)? {
                    if depth == 0 {
                        return Ok(WalkOutcome::StoppedAt(idx));
                    }
                    depth -= 1;
                } else if eval_pred(open_pred, data)? {
                    depth += 1;
                }
            }
            BranchOrder::OpenFirst => {
                if eval_pred(open_pred, data)? {
                    depth += 1;
                } else if eval_pred(close_pred, data)? {
                    if depth == 0 {
                        return Ok(WalkOutcome::StoppedAt(idx));
                    }
                    depth -= 1;
                }
            }
        }
    }
    Ok(WalkOutcome::Overrun)
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct WitnessTrace {
    nested_pairs: usize,
    tape_tokens: Vec<String>,
    outer_close_idx: usize,
    stopped_idx: Option<usize>,
    left_behind_siblings: usize,
    missed_token: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ClassVerdict {
    pattern: MarkerPattern,
    covered: bool,
    missed_witness: Option<String>,
    product_states: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct HydrationProof {
    close_marker: String,
    tokens: Vec<String>,
    recognized_token_flags: Vec<bool>,
    class_verdicts: Vec<ClassVerdict>,
    total_product_states: usize,
    total_forests: usize,
    early_stops: usize,
    overruns: usize,
    ordinary_total: usize,
    ordinary_clean: usize,
    max_replay_len: usize,
    minimal_witness: Option<WitnessTrace>,
    removes_siblings: bool,
}

impl HydrationProof {
    fn has_bug(&self) -> bool {
        self.early_stops > 0 || self.overruns > 0 || self.class_verdicts.iter().any(|c| !c.covered)
    }
}

fn refine_openings(server: &ServerEmitterGroupIr, walker: &ClientWalkerIr) -> Vec<EmittedMarkerIr> {
    let exact_prefixes: BTreeSet<&str> = server
        .openings
        .iter()
        .filter_map(|o| match &o.pattern {
            MarkerPattern::Exact(s) => Some(s.as_str()),
            _ => None,
        })
        .collect();

    server
        .openings
        .iter()
        .map(|o| {
            let mut cloned = o.clone();
            if cloned.ambiguous_param_kind
                && let MarkerPattern::PrefixPayload { ref prefix } = cloned.pattern
                && exact_prefixes.contains(prefix.as_str())
                && pred_has_numeric_suffix_for(&walker.open_pred, prefix)
                && eval_pred(&walker.open_pred, &format!("{prefix}\"E\"")) == Ok(false)
            {
                cloned.pattern = MarkerPattern::PrefixNumeric { prefix: prefix.clone() };
            }
            cloned
        })
        .collect()
}

fn pred_has_numeric_suffix_for(pred: &MarkerPred, prefix: &str) -> bool {
    let plen = prefix.chars().count();
    match pred {
        MarkerPred::SliceNumeric { offset, .. } => *offset == plen,
        MarkerPred::RegexPrefixNumeric { prefix: p, .. } => p == prefix,
        MarkerPred::And(a, b) | MarkerPred::Or(a, b) => pred_has_numeric_suffix_for(a, prefix) || pred_has_numeric_suffix_for(b, prefix),
        MarkerPred::Not(inner) => pred_has_numeric_suffix_for(inner, prefix),
        _ => false,
    }
}

fn prove_pair(server: &ServerEmitterGroupIr, walker: &ClientWalkerIr) -> Result<HydrationProof, String> {
    if let Some((reason, _)) = server.unknown_reasons.first() {
        return Err(reason.clone());
    }
    if let Some((reason, _)) = walker.unknown_reasons.first() {
        return Err(reason.clone());
    }
    let Some(close_marker) = &server.close_marker else {
        return Err("unresolved server closing delimiter".to_string());
    };
    let openings = refine_openings(server, walker);
    if openings.is_empty() {
        return Err("no server opening comment-marker classes extracted".to_string());
    }
    if openings.len() > MAX_MARKER_CLASSES {
        return Err(format!("marker class bound ({MAX_MARKER_CLASSES}) exceeded ({} classes)", openings.len()));
    }

    // Disjointness checks: closing marker must satisfy close_pred and NOT open_pred,
    // and no server opening class may intersect close_pred.
    if !eval_pred(&walker.close_pred, close_marker)? {
        return Err(format!("client close predicate does not recognize server closing marker `{close_marker}`"));
    }
    if eval_pred(&walker.open_pred, close_marker)? {
        return Err(format!("token roles are not disjoint: closing marker `{close_marker}` also matches client opening predicate"));
    }

    let mut class_verdicts = Vec::new();
    let mut total_product_states = 0usize;
    let mut tokens: Vec<String> = Vec::new();

    for em in &openings {
        let (disj_states, overlap) = check_class_disjoint(&em.pattern, &walker.close_pred)?;
        total_product_states += disj_states;
        if let Some(shared) = overlap {
            return Err(format!(
                "token roles are not disjoint: server opening class {} overlaps client close predicate on `{shared}`",
                em.pattern.describe()
            ));
        }

        let check = check_class_containment(&em.pattern, &walker.open_pred)?;
        let (covered, missed_witness, states) = match check {
            LanguageCheck::Covered { product_states } => (true, None, product_states),
            LanguageCheck::Missed { witness, product_states } => (false, Some(witness), product_states),
        };
        total_product_states += states;

        let mut reps = representative_tokens(&em.pattern);
        if let Some(ref w) = missed_witness {
            // Ensure the missed witness is represented if all default reps happened to match.
            let any_rep_missed = reps.iter().any(|r| eval_pred(&walker.open_pred, r) == Ok(false));
            if !any_rep_missed && !reps.contains(w) {
                reps.push(w.clone());
            }
        }
        for r in reps {
            if !tokens.contains(&r) {
                tokens.push(r);
            }
        }

        class_verdicts.push(ClassVerdict { pattern: em.pattern.clone(), covered, missed_witness, product_states: states });
    }

    let recognized_token_flags: Vec<bool> = tokens.iter().map(|t| eval_pred(&walker.open_pred, t)).collect::<Result<Vec<_>, _>>()?;

    // Enumerate balanced forests over `0..=4` nested pairs and simulate the client walker!
    let k = tokens.len();
    let mut total_forests = 0usize;
    let mut early_stops = 0usize;
    let mut overruns = 0usize;
    let mut ordinary_total = 0usize;
    let mut ordinary_clean = 0usize;
    let mut max_replay_len = 0usize;
    let mut minimal_witness: Option<WitnessTrace> = None;

    if k <= MAX_ENUM_TOKENS {
        // Precompute token recognition bits for fast linear-time simulation of all 19,303+ forests.
        let close_tag = k as u8;
        let mut seq = Vec::with_capacity(MAX_FOREST_PAIRS * 2);

        for n in 0..=MAX_FOREST_PAIRS {
            enumerate_forests(n, 0, k as u8, close_tag, &mut seq, &mut |forest| {
                total_forests += 1;
                let mut tape: Vec<DomNode<'_>> = Vec::with_capacity(n * 3 + 2);
                let mut all_recognized = true;
                let mut first_unrecognized: Option<&str> = None;

                for &tag in forest {
                    if tag == close_tag {
                        tape.push(DomNode::Comment(close_marker.as_str()));
                        tape.push(DomNode::Element("stale sibling"));
                    } else {
                        let idx = tag as usize;
                        if !recognized_token_flags[idx] {
                            all_recognized = false;
                            if first_unrecognized.is_none() {
                                first_unrecognized = Some(tokens[idx].as_str());
                            }
                        }
                        tape.push(DomNode::Comment(tokens[idx].as_str()));
                    }
                }
                let outer_close_idx = tape.len();
                tape.push(DomNode::Comment(close_marker.as_str()));
                tape.push(DomNode::Element("after outer"));
                max_replay_len = max_replay_len.max(tape.len());

                if tape.len() > MAX_REPLAY_SIBLINGS {
                    return;
                }

                // Fast linear-time replay using the extracted open/close token decisions
                // (verified equivalent to `simulate_walker` below for minimal witnesses).
                let outcome = fast_simulate_forest(forest, close_tag, &recognized_token_flags, outer_close_idx);

                if all_recognized {
                    ordinary_total += 1;
                    if outcome == WalkOutcome::StoppedAt(outer_close_idx) {
                        ordinary_clean += 1;
                    }
                }

                match outcome {
                    WalkOutcome::StoppedAt(idx) if idx == outer_close_idx => {}
                    WalkOutcome::StoppedAt(idx) => {
                        early_stops += 1;
                        if minimal_witness.is_none() {
                            // Double-check the witness through the full predicate-based walker simulator.
                            let verified = simulate_walker(&tape, &walker.close_pred, &walker.open_pred, walker.branch_order)
                                .unwrap_or(WalkOutcome::Overrun);
                            let stop = match verified {
                                WalkOutcome::StoppedAt(s) => Some(s),
                                WalkOutcome::Overrun => None,
                            };
                            let left_behind = tape[idx + 1..outer_close_idx].iter().filter(|n| matches!(n, DomNode::Element(_))).count();
                            minimal_witness = Some(WitnessTrace {
                                nested_pairs: n,
                                tape_tokens: format_tape_tokens(&tape),
                                outer_close_idx,
                                stopped_idx: stop,
                                left_behind_siblings: left_behind,
                                missed_token: first_unrecognized.unwrap_or("?").to_string(),
                            });
                        }
                    }
                    WalkOutcome::Overrun => {
                        overruns += 1;
                        if minimal_witness.is_none() {
                            minimal_witness = Some(WitnessTrace {
                                nested_pairs: n,
                                tape_tokens: format_tape_tokens(&tape),
                                outer_close_idx,
                                stopped_idx: None,
                                left_behind_siblings: 0,
                                missed_token: first_unrecognized.unwrap_or("?").to_string(),
                            });
                        }
                    }
                }
            });
        }
    } else {
        // Exact closed-form Catalan counts for k > 8 (still bounded <= MAX_MARKER_CLASSES = 32),
        // plus direct linear-time replay of the minimal witness tape.
        let r = recognized_token_flags.iter().filter(|&&ok| ok).count();
        for (n, &cat) in CATALAN.iter().enumerate() {
            let total_n = cat * k.pow(n as u32);
            let ord_n = cat * r.pow(n as u32);
            total_forests += total_n;
            ordinary_total += ord_n;
            ordinary_clean += ord_n;
            early_stops += total_n - ord_n;
        }
        max_replay_len = 5;
        if let Some(missed_idx) = recognized_token_flags.iter().position(|&ok| !ok) {
            let tok = &tokens[missed_idx];
            let tape = vec![
                DomNode::Comment(tok.as_str()),
                DomNode::Comment(close_marker.as_str()),
                DomNode::Element("stale sibling"),
                DomNode::Comment(close_marker.as_str()),
                DomNode::Element("after outer"),
            ];
            let verified = simulate_walker(&tape, &walker.close_pred, &walker.open_pred, walker.branch_order)?;
            let stopped_idx = match verified {
                WalkOutcome::StoppedAt(s) => Some(s),
                WalkOutcome::Overrun => None,
            };
            minimal_witness = Some(WitnessTrace {
                nested_pairs: 1,
                tape_tokens: format_tape_tokens(&tape),
                outer_close_idx: 3,
                stopped_idx,
                left_behind_siblings: 1,
                missed_token: tok.clone(),
            });
        }
    }

    Ok(HydrationProof {
        close_marker: close_marker.clone(),
        tokens,
        recognized_token_flags,
        class_verdicts,
        total_product_states,
        total_forests,
        early_stops,
        overruns,
        ordinary_total,
        ordinary_clean,
        max_replay_len,
        minimal_witness,
        removes_siblings: walker.removes_siblings,
    })
}

fn representative_tokens(pattern: &MarkerPattern) -> Vec<String> {
    match pattern {
        MarkerPattern::Exact(s) => vec![s.clone()],
        MarkerPattern::PrefixNumeric { prefix } => vec![format!("{prefix}2"), format!("{prefix}-1")],
        MarkerPattern::PrefixPayload { prefix } => vec![format!("{prefix}0"), format!("{prefix}\"E\"")],
    }
}

fn enumerate_forests(left: usize, depth: usize, k: u8, close_tag: u8, seq: &mut Vec<u8>, visit: &mut impl FnMut(&[u8])) {
    if left == 0 && depth == 0 {
        visit(seq);
        return;
    }
    if left > 0 {
        for tag in 0..k {
            seq.push(tag);
            enumerate_forests(left - 1, depth + 1, k, close_tag, seq, visit);
            seq.pop();
        }
    }
    if depth > 0 {
        seq.push(close_tag);
        enumerate_forests(left, depth - 1, k, close_tag, seq, visit);
        seq.pop();
    }
}

/// Linear-time simulation of the DOM sibling tape corresponding to `forest`.
/// Each open tag occupies 1 tape slot; each close tag occupies 2 slots (inner close + sibling).
fn fast_simulate_forest(forest: &[u8], close_tag: u8, recognized: &[bool], outer_close_idx: usize) -> WalkOutcome {
    let mut depth: i32 = 0;
    let mut tape_idx: usize = 0;
    for &tag in forest {
        if tag == close_tag {
            if depth == 0 {
                return WalkOutcome::StoppedAt(tape_idx);
            }
            depth -= 1;
            tape_idx += 2; // inner close + trailing sibling element
        } else {
            if recognized[tag as usize] {
                depth += 1;
            }
            tape_idx += 1;
        }
    }
    // Reached the outer close comment at `outer_close_idx`.
    if depth == 0 { WalkOutcome::StoppedAt(outer_close_idx) } else { WalkOutcome::Overrun }
}

fn format_tape_tokens(tape: &[DomNode<'_>]) -> Vec<String> {
    tape.iter()
        .map(|n| match n {
            DomNode::Comment(s) => format!("<!--{s}-->"),
            DomNode::Element(label) => format!("<{label}>"),
        })
        .collect()
}

// ---------------------------------------------------------------------------
// Pairing & Public Study Entry Point
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum PairedEntry<'a> {
    Matched { server: &'a ServerEmitterGroupIr, walker: &'a ClientWalkerIr },
    UnmatchedWalker { walker: &'a ClientWalkerIr },
    UnmatchedServer { server: &'a ServerEmitterGroupIr },
}

fn pair_program<'a>(servers: &'a [ServerEmitterGroupIr], walkers: &'a [ClientWalkerIr]) -> Vec<PairedEntry<'a>> {
    let mut used_servers = BTreeSet::new();
    let mut entries = Vec::new();

    for walker in walkers {
        let mut best: Option<(usize, usize)> = None; // (score, server_idx)
        for (s_idx, server) in servers.iter().enumerate() {
            if server.package != walker.package {
                continue;
            }
            let close_matches = server.close_marker.as_deref().is_some_and(|cm| eval_pred(&walker.close_pred, cm) == Ok(true));
            let shared_origins = server.const_origins.iter().filter(|o| walker.const_origins.contains(o)).count();
            let unresolved_match = server.close_marker.is_none() && !server.unknown_reasons.is_empty();

            if close_matches || shared_origins > 0 || unresolved_match {
                let score = usize::from(close_matches) * 100 + shared_origins * 10 + usize::from(unresolved_match);
                if best.is_none_or(|(bs, _)| score > bs) {
                    best = Some((score, s_idx));
                }
            }
        }
        if let Some((_, s_idx)) = best {
            used_servers.insert(s_idx);
            entries.push(PairedEntry::Matched { server: &servers[s_idx], walker });
        } else {
            entries.push(PairedEntry::UnmatchedWalker { walker });
        }
    }

    for (s_idx, server) in servers.iter().enumerate() {
        if !used_servers.contains(&s_idx) {
            entries.push(PairedEntry::UnmatchedServer { server });
        }
    }
    entries
}

/// Runs the SSR hydration marker-depth prover against `head` (and optional `base` for `--diff`).
pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let mut proofs = BTreeMap::new();
    let mut prove = |server: &ServerEmitterGroupIr, walker: &ClientWalkerIr| {
        if !server.unknown_reasons.is_empty() || !walker.unknown_reasons.is_empty() {
            return prove_pair(server, walker);
        }
        let classes: Vec<_> = server.openings.iter().map(|m| (m.pattern.clone(), m.ambiguous_param_kind)).collect();
        let key = (
            classes,
            server.close_marker.clone(),
            walker.open_pred.clone(),
            walker.close_pred.clone(),
            walker.branch_order,
            walker.removes_siblings,
        );
        proofs.entry(key).or_insert_with(|| prove_pair(server, walker)).clone()
    };
    let head_ir = word_flow::hydration(head);
    let base_ir = base.map(word_flow::hydration);

    let mut base_by_walker: BTreeMap<(String, String), Result<HydrationProof, String>> = BTreeMap::new();
    let mut base_by_pkg_close: BTreeMap<(String, Option<String>), Result<HydrationProof, String>> = BTreeMap::new();

    if let Some(ref b_ir) = base_ir {
        for entry in pair_program(&b_ir.server_groups, &b_ir.client_walkers) {
            if let PairedEntry::Matched { server, walker } = entry {
                let res = prove(server, walker);
                base_by_walker.insert((walker.path.clone(), walker.fn_name.clone()), res.clone());
                base_by_pkg_close.entry((server.package.clone(), server.close_marker.clone())).or_insert(res);
            }
        }
    }

    let head_entries = pair_program(&head_ir.server_groups, &head_ir.client_walkers);
    let mut used_ids = BTreeSet::new();
    let mut cases = Vec::new();

    for entry in head_entries {
        match entry {
            PairedEntry::Matched { server, walker } => {
                let proof_res = prove(server, walker);
                let base_match = base_by_walker
                    .get(&(walker.path.clone(), walker.fn_name.clone()))
                    .or_else(|| base_by_pkg_close.get(&(server.package.clone(), server.close_marker.clone())));
                cases.push(build_matched_case(server, walker, &proof_res, base.is_some(), base_match, &mut used_ids));
            }
            PairedEntry::UnmatchedWalker { walker } => {
                cases.push(build_unmatched_walker_case(walker, &mut used_ids));
            }
            PairedEntry::UnmatchedServer { server } => {
                cases.push(build_unmatched_server_case(server, &mut used_ids));
            }
        }
    }

    cases
}

// ---------------------------------------------------------------------------
// StudyCase Construction (`interactive: None`, clean `studyOps.buildCard`)
// ---------------------------------------------------------------------------

fn alloc_case_id(base_id: String, used_ids: &mut BTreeSet<String>) -> String {
    let mut id = base_id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{base_id}-{suffix}");
        suffix += 1;
    }
    id
}

fn build_matched_case(
    server: &ServerEmitterGroupIr,
    walker: &ClientWalkerIr,
    proof_res: &Result<HydrationProof, String>,
    has_base: bool,
    base_match: Option<&Result<HydrationProof, String>>,
    used_ids: &mut BTreeSet<String>,
) -> StudyCase {
    let id = alloc_case_id(format!("hydration:{}:{:05}:{:04}", walker.path, walker.walker_site.line, walker.walker_site.column), used_ids);
    let mut sites = vec![walker.walker_site.clone()];
    if let Some(s) = &walker.close_branch_site {
        sites.push(s.clone());
    }
    if let Some(s) = &walker.open_branch_site {
        sites.push(s.clone());
    }
    if let Some(s) = &server.close_site {
        sites.push(s.clone());
    }
    for em in &server.openings {
        sites.push(em.site.clone());
    }

    let mut digests: BTreeMap<String, String> = BTreeMap::new();
    digests.insert(walker.path.clone(), walker.source_digest.clone());
    for (p, d) in &walker.extra_digests {
        digests.entry(p.clone()).or_insert_with(|| d.clone());
    }
    for (p, d) in &server.source_digests {
        digests.entry(p.clone()).or_insert_with(|| d.clone());
    }
    let source_digests: Vec<(String, String)> = digests.into_iter().collect();
    let title = format!("Hydration marker depth in {}", walker.fn_name);

    match proof_res {
        Err(reason) => StudyCase {
            study: "hydration".to_string(),
            id,
            title,
            headline: format!("Hydration marker depth could not be proved within the bounded scope: {reason}."),
            status: StudyStatus::Unknown,
            scope: format!(
                "bounded <= {MAX_MARKER_CLASSES} marker classes, <= {MAX_PRODUCT_STATES} DFA product states, <= {MAX_REPLAY_SIBLINGS} replay siblings"
            ),
            assumptions: base_assumptions(),
            source_digests,
            sites,
            summary_metrics: vec![("Walker".to_string(), walker.fn_name.clone()), ("Status".to_string(), "unknown".to_string())],
            input: String::new(),
            observations: vec![format!("Stopped without a sound verdict: {reason}.")],
            alternatives: Vec::new(),
            interactive: None,
            coverage: "incomplete (unresolved delimiter, unknown escaping, or scope bound reached)".to_string(),
            unknown_reason: Some(reason.clone()),
        },
        Ok(proof) => build_proved_case(id, title, server, walker, proof, has_base, base_match, sites, source_digests),
    }
}

#[allow(clippy::too_many_arguments)]
fn build_proved_case(
    id: String,
    title: String,
    server: &ServerEmitterGroupIr,
    walker: &ClientWalkerIr,
    proof: &HydrationProof,
    has_base: bool,
    base_match: Option<&Result<HydrationProof, String>>,
    sites: Vec<StudySite>,
    source_digests: Vec<(String, String)>,
) -> StudyCase {
    let status = if proof.has_bug() { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };
    let diff_note = compute_diff_note(has_base, base_match, walker, proof);

    let missed_classes: Vec<&ClassVerdict> = proof.class_verdicts.iter().filter(|c| !c.covered).collect();
    let headline = if let Some(w) = &proof.minimal_witness {
        let sibling_effect = if proof.removes_siblings {
            "leaving a stale DOM sibling behind"
        } else {
            "skipping the remaining siblings inside the outer block"
        };
        format!(
            "Hydration walker stops early at inner `<!--{}-->` on unrecognized opening `<!--{}-->`, {sibling_effect} ({}/{} balanced forests).",
            proof.close_marker, w.missed_token, proof.early_stops, proof.total_forests,
        )
    } else if !missed_classes.is_empty() {
        format!("Hydration walker misses {} server-emitted opening marker class(es) under DFA language intersection.", missed_classes.len())
    } else {
        format!(
            "Client walker recognizes every server opening marker class and returns at the exact outer `<!--{}-->` across all {} balanced forests (0/{} early stops).",
            proof.close_marker, proof.total_forests, proof.total_forests,
        )
    };

    let mut summary_metrics = vec![
        ("Early stops".to_string(), format!("{}/{}", proof.early_stops, proof.total_forests)),
        ("Ordinary clean".to_string(), format!("{}/{}", proof.ordinary_clean, proof.ordinary_total)),
        (
            "Opening classes".to_string(),
            format!("{}/{} recognized", proof.class_verdicts.iter().filter(|c| c.covered).count(), proof.class_verdicts.len()),
        ),
        ("Opening tokens".to_string(), proof.tokens.len().to_string()),
        ("DFA product states".to_string(), proof.total_product_states.to_string()),
    ];
    if let Some(note) = &diff_note {
        summary_metrics.push(("Diff contrast".to_string(), note.clone()));
    }

    let input = match &proof.minimal_witness {
        Some(w) => format!(
            "[{}] -> client returns at index {} (inner `<!--{}-->`) instead of outer index {} (leaves {} stale sibling)",
            w.tape_tokens.join(", "),
            w.stopped_idx.map_or_else(|| "overrun".to_string(), |i| i.to_string()),
            proof.close_marker,
            w.outer_close_idx,
            w.left_behind_siblings,
        ),
        None => format!(
            "{} balanced forests (0..={MAX_FOREST_PAIRS} nested pairs) over opening tokens [{}] paired with close `<!--{}-->`",
            proof.total_forests,
            proof.tokens.join(", "),
            proof.close_marker,
        ),
    };

    let mut observations = Vec::new();
    if let Some(w) = &proof.minimal_witness {
        observations.push(format!(
            "Minimal witness ({} nested pair): {} — client depth stays 0 at `<!--{}-->`, returns at inner `<!--{}-->` (index {}), leaving {} sibling(s) before outer `<!--{}-->` (index {}).",
            w.nested_pairs,
            w.tape_tokens.join(" "),
            w.missed_token,
            proof.close_marker,
            w.stopped_idx.map_or_else(|| "overrun".to_string(), |i| i.to_string()),
            w.left_behind_siblings,
            proof.close_marker,
            w.outer_close_idx,
        ));
    }
    for (cv, em) in proof.class_verdicts.iter().zip(&server.openings) {
        if cv.covered {
            observations.push(format!(
                "Server opening {} ({} at {}:{}) is covered by client opening predicate ({} DFA product states).",
                cv.pattern.describe(),
                em.emitter_fn,
                em.site.path,
                em.site.line,
                cv.product_states,
            ));
        } else {
            observations.push(format!(
                "Server opening {} ({} at {}:{}) is MISSED by client opening predicate (shortest missed token: `{}`, {} DFA product states).",
                cv.pattern.describe(),
                em.emitter_fn,
                em.site.path,
                em.site.line,
                cv.missed_witness.as_deref().unwrap_or("?"),
                cv.product_states,
            ));
        }
    }
    observations.push(format!(
        "Balanced forest simulation (0..={MAX_FOREST_PAIRS} pairs, {} representative opening tokens): {}/{} early stops, {} overruns, {}/{} ordinary-marker forests clean.",
        proof.tokens.len(),
        proof.early_stops,
        proof.total_forests,
        proof.overruns,
        proof.ordinary_clean,
        proof.ordinary_total,
    ));
    if let Some(note) = &diff_note {
        observations.push(format!("Diff contrast vs base: {note}."));
    }

    let coverage = format!(
        "exhaustive DFA intersection ({} classes <= {MAX_MARKER_CLASSES}, {} product states <= {MAX_PRODUCT_STATES}) + {} balanced forests (0..={MAX_FOREST_PAIRS} pairs, max replay {} <= {MAX_REPLAY_SIBLINGS} siblings)",
        proof.class_verdicts.len(),
        proof.total_product_states,
        proof.total_forests,
        proof.max_replay_len,
    );

    StudyCase {
        study: "hydration".to_string(),
        id,
        title,
        headline,
        status,
        scope: format!(
            "bounded <= {MAX_MARKER_CLASSES} marker classes, <= {MAX_PRODUCT_STATES} DFA product states, <= {MAX_REPLAY_SIBLINGS} replay siblings"
        ),
        assumptions: base_assumptions(),
        source_digests,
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

fn build_unmatched_walker_case(walker: &ClientWalkerIr, used_ids: &mut BTreeSet<String>) -> StudyCase {
    let id = alloc_case_id(format!("hydration:{}:{:05}:{:04}", walker.path, walker.walker_site.line, walker.walker_site.column), used_ids);
    let reason = "missing paired server comment-marker emitter in package".to_string();
    let mut sites = vec![walker.walker_site.clone()];
    if let Some(s) = &walker.close_branch_site {
        sites.push(s.clone());
    }
    if let Some(s) = &walker.open_branch_site {
        sites.push(s.clone());
    }
    let mut digests = vec![(walker.path.clone(), walker.source_digest.clone())];
    for (p, d) in &walker.extra_digests {
        if !digests.iter().any(|(ep, _)| ep == p) {
            digests.push((p.clone(), d.clone()));
        }
    }
    digests.sort();
    StudyCase {
        study: "hydration".to_string(),
        id,
        title: format!("Hydration marker depth in {}", walker.fn_name),
        headline: format!("Hydration marker depth could not be proved: {reason}."),
        status: StudyStatus::Unknown,
        scope: format!(
            "bounded <= {MAX_MARKER_CLASSES} marker classes, <= {MAX_PRODUCT_STATES} DFA product states, <= {MAX_REPLAY_SIBLINGS} replay siblings"
        ),
        assumptions: base_assumptions(),
        source_digests: digests,
        sites,
        summary_metrics: vec![("Walker".to_string(), walker.fn_name.clone()), ("Status".to_string(), "unknown".to_string())],
        input: String::new(),
        observations: vec![format!("Extracted client depth-walker `{}` without a paired server emitter.", walker.fn_name)],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "incomplete (missing paired server comment-marker emitter)".to_string(),
        unknown_reason: Some(reason),
    }
}

fn build_unmatched_server_case(server: &ServerEmitterGroupIr, used_ids: &mut BTreeSet<String>) -> StudyCase {
    let anchor = server
        .close_site
        .as_ref()
        .or_else(|| server.openings.first().map(|o| &o.site))
        .or_else(|| server.unknown_reasons.first().map(|(_, s)| s));
    let (path, line, col) = anchor.map_or(("<server>", 1, 1), |s| (s.path.as_str(), s.line, s.column));
    let id = alloc_case_id(format!("hydration:{path}:{line:05}:{col:04}"), used_ids);
    let reason = server
        .unknown_reasons
        .first()
        .map(|(r, _)| r.clone())
        .unwrap_or_else(|| "missing paired client hydration depth-walker in package".to_string());
    let mut sites = Vec::new();
    if let Some(s) = &server.close_site {
        sites.push(s.clone());
    }
    for em in &server.openings {
        sites.push(em.site.clone());
    }
    for (_, s) in &server.unknown_reasons {
        sites.push(s.clone());
    }
    StudyCase {
        study: "hydration".to_string(),
        id,
        title: format!("Hydration server emitters ({})", server.close_marker.as_deref().unwrap_or("unresolved close")),
        headline: format!("Hydration marker depth could not be proved: {reason}."),
        status: StudyStatus::Unknown,
        scope: format!(
            "bounded <= {MAX_MARKER_CLASSES} marker classes, <= {MAX_PRODUCT_STATES} DFA product states, <= {MAX_REPLAY_SIBLINGS} replay siblings"
        ),
        assumptions: base_assumptions(),
        source_digests: server.source_digests.clone(),
        sites,
        summary_metrics: vec![
            ("Opening classes".to_string(), server.openings.len().to_string()),
            ("Status".to_string(), "unknown".to_string()),
        ],
        input: String::new(),
        observations: vec![format!("Stopped without a sound verdict: {reason}.")],
        alternatives: Vec::new(),
        interactive: None,
        coverage: "incomplete (missing paired client depth-walker or unresolved server marker)".to_string(),
        unknown_reason: Some(reason),
    }
}

fn compute_diff_note(
    has_base: bool,
    base_match: Option<&Result<HydrationProof, String>>,
    head_walker: &ClientWalkerIr,
    head_proof: &HydrationProof,
) -> Option<String> {
    if !has_base {
        return None;
    }
    let Some(base_res) = base_match else {
        return Some(if head_proof.has_bug() {
            format!("new hydration witness in head ({}/{} early stops)", head_proof.early_stops, head_proof.total_forests)
        } else {
            format!("new verified hydration walker in head (0/{} early stops)", head_proof.total_forests)
        });
    };
    let Ok(base_proof) = base_res else {
        return Some("base domain was unknown; head is now within proved scope".to_string());
    };
    let b = base_proof.early_stops;
    let bt = base_proof.total_forests;
    let h = head_proof.early_stops;
    let ht = head_proof.total_forests;

    if b > 0 && h == 0 && !head_proof.has_bug() {
        // Replay base minimal witness on head walker to confirm the exact base counterexample passes.
        let replay_note = base_proof
            .minimal_witness
            .as_ref()
            .map(|w| {
                let tape = vec![
                    DomNode::Comment(w.missed_token.as_str()),
                    DomNode::Comment(base_proof.close_marker.as_str()),
                    DomNode::Element("stale sibling"),
                    DomNode::Comment(base_proof.close_marker.as_str()),
                    DomNode::Element("after outer"),
                ];
                let ok = simulate_walker(&tape, &head_walker.close_pred, &head_walker.open_pred, head_walker.branch_order)
                    == Ok(WalkOutcome::StoppedAt(3));
                if ok {
                    format!("; base witness `<!--{}-->` now reaches outer `<!--{}-->`", w.missed_token, base_proof.close_marker)
                } else {
                    String::new()
                }
            })
            .unwrap_or_default();
        Some(format!("resolved: early stops dropped from {b}/{bt} to 0/{ht}{replay_note}"))
    } else if b == 0 && h > 0 {
        Some(format!("regression: early stops rose from 0/{bt} to {h}/{ht}"))
    } else if b != h || bt != ht {
        Some(format!("changed: early stops moved from {b}/{bt} to {h}/{ht}"))
    } else {
        Some(format!("unchanged: {h}/{ht} early stops in both base and head"))
    }
}

fn base_assumptions() -> Vec<String> {
    vec![
        "Server output is well-balanced across emitted opening/closing HTML comment markers with disjoint open/close roles and stable DOM sibling order."
            .to_string(),
        "Each opening comment adds 1 to nesting depth, each closing comment subtracts 1 (stopping at depth 0), and non-comment DOM nodes do not alter depth."
            .to_string(),
        "Induction over concatenation and nesting lifts 0..=4 balanced-forest verification and DFA language containment to arbitrary balanced nesting depths."
            .to_string(),
    ]
}

// ---------------------------------------------------------------------------
// Unit Tests (Exact 19,303 / 15,362 / 3,941 / 0 Prover Verification)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn mk_site(path: &str, label: &str) -> StudySite {
        StudySite { path: path.to_string(), line: 10, column: 2, label: label.to_string(), excerpt: label.to_string() }
    }

    fn svelte_shape_server() -> ServerEmitterGroupIr {
        ServerEmitterGroupIr {
            package: String::new(),
            close_marker: Some("]".to_string()),
            close_site: Some(mk_site("server/renderer.js", "close")),
            openings: vec![
                EmittedMarkerIr {
                    pattern: MarkerPattern::Exact("[".to_string()),
                    ambiguous_param_kind: false,
                    site: mk_site("server/renderer.js", "open"),
                    emitter_fn: "block".to_string(),
                    source_digest: "xxh3:0000000000000001".to_string(),
                },
                EmittedMarkerIr {
                    pattern: MarkerPattern::Exact("[!".to_string()),
                    ambiguous_param_kind: false,
                    site: mk_site("server/renderer.js", "else"),
                    emitter_fn: "else_block".to_string(),
                    source_digest: "xxh3:0000000000000001".to_string(),
                },
                EmittedMarkerIr {
                    pattern: MarkerPattern::PrefixNumeric { prefix: "[".to_string() },
                    ambiguous_param_kind: false,
                    site: mk_site("server/renderer.js", "branch"),
                    emitter_fn: "branch".to_string(),
                    source_digest: "xxh3:0000000000000001".to_string(),
                },
                EmittedMarkerIr {
                    pattern: MarkerPattern::PrefixPayload { prefix: "[?".to_string() },
                    ambiguous_param_kind: false,
                    site: mk_site("server/renderer.js", "failed"),
                    emitter_fn: "boundary".to_string(),
                    source_digest: "xxh3:0000000000000001".to_string(),
                },
            ],
            source_digests: vec![("server/renderer.js".to_string(), "xxh3:0000000000000001".to_string())],
            unknown_reasons: Vec::new(),
            const_origins: Vec::new(),
        }
    }

    fn mk_walker(open_pred: MarkerPred) -> ClientWalkerIr {
        ClientWalkerIr {
            package: String::new(),
            path: "client/hydration.js".to_string(),
            fn_name: "skip_nodes".to_string(),
            source_digest: "xxh3:0000000000000002".to_string(),
            walker_site: mk_site("client/hydration.js", "skip_nodes"),
            close_branch_site: None,
            open_branch_site: None,
            close_pred: MarkerPred::Eq("]".to_string()),
            open_pred,
            branch_order: BranchOrder::CloseFirst,
            removes_siblings: true,
            unknown_reasons: Vec::new(),
            const_origins: Vec::new(),
            extra_digests: Vec::new(),
        }
    }

    fn base_ordinary_pred() -> MarkerPred {
        MarkerPred::Or(
            Box::new(MarkerPred::Or(Box::new(MarkerPred::Eq("[".to_string())), Box::new(MarkerPred::Eq("[!".to_string())))),
            Box::new(MarkerPred::And(
                Box::new(MarkerPred::CharAtEq { index: 0, ch: '[' }),
                Box::new(MarkerPred::SliceNumeric { offset: 1, parse_int: false, signed_int_only: false }),
            )),
        )
    }

    #[test]
    fn broken_parent_proves_exact_15362_of_19303_and_3941_ordinary_clean() {
        let server = svelte_shape_server();
        let walker = mk_walker(base_ordinary_pred());
        let proof = prove_pair(&server, &walker).expect("proof");
        assert_eq!(proof.tokens, vec!["[", "[!", "[2", "[-1", "[?0", "[?\"E\""]);
        assert_eq!(proof.total_forests, 19_303);
        assert_eq!(proof.early_stops, 15_362);
        assert_eq!(proof.overruns, 0);
        assert_eq!(proof.ordinary_total, 3_941);
        assert_eq!(proof.ordinary_clean, 3_941);
        assert!(proof.has_bug());

        let w = proof.minimal_witness.as_ref().expect("witness");
        assert_eq!(w.nested_pairs, 1);
        assert_eq!(w.missed_token, "[?0");
        assert_eq!(w.stopped_idx, Some(1));
        assert_eq!(w.outer_close_idx, 3);
        assert_eq!(w.left_behind_siblings, 1);
    }

    #[test]
    fn exact_equality_mutation_also_proves_exact_15362_of_19303() {
        let server = svelte_shape_server();
        let exact_bug = MarkerPred::Or(Box::new(base_ordinary_pred()), Box::new(MarkerPred::Eq("[?".to_string())));
        let walker = mk_walker(exact_bug);
        let proof = prove_pair(&server, &walker).expect("proof");
        assert_eq!(proof.total_forests, 19_303);
        assert_eq!(proof.early_stops, 15_362);
        assert_eq!(proof.ordinary_total, 3_941);
        assert_eq!(proof.ordinary_clean, 3_941);
        assert!(proof.has_bug());
    }

    #[test]
    fn fixed_starts_with_proves_0_of_19303_exhaustive() {
        let server = svelte_shape_server();
        let fixed = MarkerPred::Or(Box::new(base_ordinary_pred()), Box::new(MarkerPred::StartsWith("[?".to_string())));
        let walker = mk_walker(fixed);
        let proof = prove_pair(&server, &walker).expect("proof");
        assert_eq!(proof.total_forests, 19_303);
        assert_eq!(proof.early_stops, 0);
        assert_eq!(proof.overruns, 0);
        assert_eq!(proof.ordinary_total, 19_303);
        assert_eq!(proof.ordinary_clean, 19_303);
        assert!(!proof.has_bug());
        assert!(proof.class_verdicts.iter().all(|c| c.covered));
        assert!(proof.minimal_witness.is_none());
    }
}
