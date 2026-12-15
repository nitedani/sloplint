//! Pure Rust RFC 9110 §12.5.1 HTTP Content-Negotiation Specificity & Quality Prover
//! (`--study negotiation`).
//!
//! Evaluates extracted `Accept` / media-type negotiation selectors against the RFC 9110
//! §12.5.1 specificity-first effective quality oracle across the bounded 4,800-request
//! wildcard matrix plus 320 no-wildcard controls (5,120 total <= 8,192 cap), using exact
//! integer thousandths (`0, 200, 500, 800, 1000`).

use super::word_flow;
use crate::model::Program;
use crate::study::{StudyCase, StudySite, StudyStatus};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum SelectionStrategy {
    /// Filter/sort ranges first, then select the first offer matching the highest-ranked range.
    RangeFirst,
    /// Score each offer by its most specific matching range, then select the maximum effective quality.
    OfferSpecificityFirst,
}

impl SelectionStrategy {
    pub fn label(self) -> &'static str {
        match self {
            Self::RangeFirst => "range-first ranked search",
            Self::OfferSpecificityFirst => "offer-first specificity resolution",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ZeroFilterStage {
    /// Parser drops q <= 0 before the selector sees ranges.
    InParser,
    /// Selector removes q <= 0 ranges before specificity/wildcard resolution.
    BeforeSpecificity,
    /// Selector resolves specificity (or records exact overrides) before filtering q <= 0.
    AfterSpecificity,
}

impl ZeroFilterStage {
    pub fn label(self) -> &'static str {
        match self {
            Self::InParser => "parser filters q <= 0 before selector",
            Self::BeforeSpecificity => "filters q <= 0 before specificity resolution",
            Self::AfterSpecificity => "resolves specificity before filtering q <= 0",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ExactGuardScope {
    /// No exact-type override guard on wildcard matches.
    None,
    /// Tracks only q === 0 / q <= 0 exact types (misses positive-but-inferior exact overrides).
    RejectedOnly,
    /// Tracks exact types collected AFTER filtering q > 0 (misses q === 0 exact rejections).
    PositiveOnly,
    /// Tracks all unfiltered exact types before filtering q > 0.
    AllExact,
}

impl ExactGuardScope {
    pub fn label(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::RejectedOnly => "rejected exact types only (q === 0)",
            Self::PositiveOnly => "positive exact types only (collected after q > 0 filter)",
            Self::AllExact => "all exact types collected before q > 0 filter",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct ExactOverrideGuard {
    pub scope: ExactGuardScope,
    pub case_insensitive: bool,
    pub blocks_type_wildcard: bool,
    pub blocks_any_wildcard: bool,
}

impl Default for ExactOverrideGuard {
    fn default() -> Self {
        Self { scope: ExactGuardScope::None, case_insensitive: true, blocks_type_wildcard: false, blocks_any_wildcard: false }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum SortOrder {
    QualityDescSpecificityDesc,
    QualityDescOnly,
    SpecificityDescQualityDesc,
    HeaderOrder,
}

impl SortOrder {
    pub fn label(self) -> &'static str {
        match self {
            Self::QualityDescSpecificityDesc => "quality desc, specificity desc",
            Self::QualityDescOnly => "quality desc",
            Self::SpecificityDescQualityDesc => "specificity desc, quality desc",
            Self::HeaderOrder => "header order",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum FallbackPolicy {
    ConfiguredDefault,
    FirstOffer,
    Undefined,
}

impl FallbackPolicy {
    pub fn label(self) -> &'static str {
        match self {
            Self::ConfiguredDefault => "caller-configured default",
            Self::FirstOffer => "first server offer",
            Self::Undefined => "undefined / no match",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct NegotiationModel {
    pub strategy: SelectionStrategy,
    pub zero_filter: ZeroFilterStage,
    /// Exclusive minimum quality threshold in thousandths (`q > 0` => `0`, no filter => `-1`).
    pub min_q_exclusive: i32,
    pub sort_order: SortOrder,
    pub exact_guard: ExactOverrideGuard,
    pub case_insensitive_exact: bool,
    pub case_insensitive_type_wildcard: bool,
    pub type_wildcard_matches: bool,
    pub any_wildcard_matches: bool,
    pub fallback: FallbackPolicy,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinkedParserIr {
    pub name: String,
    pub path: String,
    pub source_digest: String,
    pub retains_zero_quality: bool,
    pub site: StudySite,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NegotiationSelectorIr {
    pub source_digests: Vec<(String, String)>,
    pub key: String,
    pub path: String,
    pub source_digest: String,
    pub selector_name: String,
    pub wrapper_name: Option<String>,
    pub model: NegotiationModel,
    pub selector_site: StudySite,
    pub filter_site: Option<StudySite>,
    pub match_site: Option<StudySite>,
    pub guard_site: Option<StudySite>,
    pub wrapper_site: Option<StudySite>,
    pub parser: Option<LinkedParserIr>,
    pub opaque_reason: Option<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct NegotiationProgramIr {
    pub selectors: Vec<NegotiationSelectorIr>,
}
const MAX_COMBINATIONS: usize = 8_192;
const TOTAL_WILDCARD_MATRIX: usize = 4_800;
const TOTAL_NO_WILDCARD_CONTROLS: usize = 320;
const TOTAL_OVERLAPPING_CLEAN: usize = 2_880;

const OFFER_HTML: &str = "text/html";
const OFFER_JSON: &str = "application/json";
const OFFER_PLAIN: &str = "Text/Plain";

const HTML_QUALS: [i32; 5] = [0, 200, 500, 800, 1000];
const WILD_QUALS: [i32; 5] = [0, 200, 500, 800, 1000];
const JSON_QUALS: [i32; 4] = [200, 500, 800, 1000];
const CASE_FORMS: [(&str, &str); 2] = [("text/html", "text/*"), ("TEXT/HTML", "TEXT/*")];
const PERMS_3: [[usize; 3]; 6] = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
const OFFER_LISTS: [&[&str]; 4] =
    [&[OFFER_HTML, OFFER_JSON], &[OFFER_JSON, OFFER_HTML], &[OFFER_HTML, OFFER_PLAIN, OFFER_JSON], &[OFFER_PLAIN, OFFER_HTML, OFFER_JSON]];

// ---------------------------------------------------------------------------
// RFC 9110 §12.5.1 Oracle & Extracted Selector Simulator
// ---------------------------------------------------------------------------

fn range_specificity(range: &str) -> u8 {
    if range == "*/*" {
        1
    } else if range.ends_with("/*") {
        2
    } else {
        3
    }
}

fn rfc_matches(range: &str, offer: &str) -> bool {
    if range == "*/*" {
        return true;
    }
    if let Some(prefix) = range.strip_suffix("/*") {
        return offer.split_once('/').is_some_and(|(major, _)| major.eq_ignore_ascii_case(prefix));
    }
    range.eq_ignore_ascii_case(offer)
}

/// RFC 9110 §12.5.1 effective quality for `offer`: quality of the most specific matching
/// range in `raw_ranges` (ties broken by max quality), or `0` if unmatched.
fn rfc_effective_range<'a>(raw_ranges: &'a [(&'a str, i32)], offer: &str) -> (Option<(&'a str, i32)>, i32) {
    let mut best_spec = 0u8;
    let mut best_match: Option<(&'a str, i32)> = None;
    for &(range, q) in raw_ranges {
        if !rfc_matches(range, offer) {
            continue;
        }
        let sp = range_specificity(range);
        if sp > best_spec || (sp == best_spec && best_match.is_none_or(|(_, prev_q)| q > prev_q)) {
            best_spec = sp;
            best_match = Some((range, q));
        }
    }
    let eff_q = best_match.map_or(0, |(_, q)| q);
    (best_match, eff_q)
}

fn selector_direct_match(model: &NegotiationModel, range: &str, offer: &str) -> bool {
    if range == "*/*" {
        return model.any_wildcard_matches;
    }
    if let Some(prefix) = range.strip_suffix("/*") {
        if !model.type_wildcard_matches {
            return false;
        }
        let Some((offer_major, _)) = offer.split_once('/') else { return false };
        return if model.case_insensitive_type_wildcard { offer_major.eq_ignore_ascii_case(prefix) } else { offer_major == prefix };
    }
    if model.case_insensitive_exact { range.eq_ignore_ascii_case(offer) } else { range == offer }
}

fn evaluate_selector(model: &NegotiationModel, raw_ranges: &[(&str, i32)], offers: &[&str], default_offer: &str) -> Option<usize> {
    let selector_input: Vec<(&str, i32)> = if model.zero_filter == ZeroFilterStage::InParser {
        raw_ranges.iter().copied().filter(|&(_, q)| q > model.min_q_exclusive).collect()
    } else {
        raw_ranges.to_vec()
    };

    let selected = match model.strategy {
        SelectionStrategy::OfferSpecificityFirst => evaluate_offer_first(model, &selector_input, offers),
        SelectionStrategy::RangeFirst => evaluate_range_first(model, &selector_input, offers),
    };

    if selected.is_some() {
        return selected;
    }
    match model.fallback {
        FallbackPolicy::ConfiguredDefault => offers.iter().position(|&o| o == default_offer),
        FallbackPolicy::FirstOffer => (!offers.is_empty()).then_some(0),
        FallbackPolicy::Undefined => None,
    }
}

fn evaluate_offer_first(model: &NegotiationModel, ranges: &[(&str, i32)], offers: &[&str]) -> Option<usize> {
    let pool: Vec<(&str, i32)> = if model.zero_filter == ZeroFilterStage::BeforeSpecificity {
        ranges.iter().copied().filter(|&(_, q)| q > model.min_q_exclusive).collect()
    } else {
        ranges.to_vec()
    };

    let mut best_offer: Option<(usize, i32)> = None;
    for (idx, &offer) in offers.iter().enumerate() {
        let mut best_spec = 0u8;
        let mut best_q = 0i32;
        for &(range, q) in &pool {
            if !selector_direct_match(model, range, offer) {
                continue;
            }
            let sp = range_specificity(range);
            if sp > best_spec || (sp == best_spec && q > best_q) {
                best_spec = sp;
                best_q = q;
            }
        }
        if best_q > model.min_q_exclusive && best_offer.is_none_or(|(_, prev_q)| best_q > prev_q) {
            best_offer = Some((idx, best_q));
        }
    }
    best_offer.map(|(idx, _)| idx)
}

fn evaluate_range_first(model: &NegotiationModel, ranges: &[(&str, i32)], offers: &[&str]) -> Option<usize> {
    let exact_keys: Vec<String> = match model.exact_guard.scope {
        ExactGuardScope::None => Vec::new(),
        ExactGuardScope::AllExact => ranges
            .iter()
            .filter(|&&(r, _)| range_specificity(r) == 3)
            .map(|&(r, _)| if model.exact_guard.case_insensitive { r.to_ascii_lowercase() } else { r.to_string() })
            .collect(),
        ExactGuardScope::RejectedOnly => ranges
            .iter()
            .filter(|&&(r, q)| range_specificity(r) == 3 && q <= 0)
            .map(|&(r, _)| if model.exact_guard.case_insensitive { r.to_ascii_lowercase() } else { r.to_string() })
            .collect(),
        ExactGuardScope::PositiveOnly => ranges
            .iter()
            .filter(|&&(r, q)| range_specificity(r) == 3 && q > model.min_q_exclusive)
            .map(|&(r, _)| if model.exact_guard.case_insensitive { r.to_ascii_lowercase() } else { r.to_string() })
            .collect(),
    };

    let mut ranked: Vec<(&str, i32)> = ranges.iter().copied().filter(|&(_, q)| q > model.min_q_exclusive).collect();
    match model.sort_order {
        SortOrder::QualityDescSpecificityDesc => ranked.sort_by_key(|&(r, q)| (-q, -(range_specificity(r) as i32))),
        SortOrder::QualityDescOnly => ranked.sort_by_key(|&(_, q)| -q),
        SortOrder::SpecificityDescQualityDesc => ranked.sort_by_key(|&(r, q)| (-(range_specificity(r) as i32), -q)),
        SortOrder::HeaderOrder => {}
    }

    for (range, q) in ranked {
        if q <= 0 {
            continue;
        }
        let sp = range_specificity(range);
        let guarded_wildcard = (sp == 2 && model.exact_guard.blocks_type_wildcard) || (sp == 1 && model.exact_guard.blocks_any_wildcard);
        for (idx, &offer) in offers.iter().enumerate() {
            if !selector_direct_match(model, range, offer) {
                continue;
            }
            if guarded_wildcard && !exact_keys.is_empty() {
                let offer_key = if model.exact_guard.case_insensitive { offer.to_ascii_lowercase() } else { offer.to_string() };
                if exact_keys.iter().any(|k| k == &offer_key) {
                    continue;
                }
            }
            return Some(idx);
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Proof Engine (4,800-Request Wildcard Matrix + 320 No-Wildcard Controls)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
struct OfferEvaluationRow {
    offer: String,
    controlling_range: String,
    effective_q: i32,
    selected: bool,
    optimal: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct WitnessCase {
    header: String,
    offers: Vec<String>,
    picked: Option<String>,
    picked_q: i32,
    best_offer: String,
    best_q: i32,
    rows: Vec<OfferEvaluationRow>,
    rank_key: (u8, usize, u8, u8, u8, i32, i32, i32),
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct SiblingCheck {
    header: String,
    offers: Vec<String>,
    picked: Option<String>,
    picked_q: i32,
    expected: String,
    passed: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct NegotiationProof {
    total_wildcard: usize,
    suboptimal_total: usize,
    rejected_q0_wins: usize,
    inferior_positive_wins: usize,
    overlapping_clean_total: usize,
    overlapping_clean_passed: usize,
    no_wildcard_total: usize,
    no_wildcard_suboptimal: usize,
    evaluated_combinations: usize,
    witness: Option<WitnessCase>,
    sibling_check: SiblingCheck,
}

impl NegotiationProof {
    fn has_bug(&self) -> bool {
        self.suboptimal_total > 0 || self.no_wildcard_suboptimal > 0 || !self.sibling_check.passed
    }
}

fn format_q(q_thousandths: i32) -> String {
    match q_thousandths {
        0 => "0".to_string(),
        1000 => "1".to_string(),
        q if q % 100 == 0 => format!("0.{}", q / 100),
        q if q % 10 == 0 => format!("0.{:02}", q / 10),
        q => format!("0.{q:03}"),
    }
}

fn format_header(ranges: &[(&str, i32)]) -> String {
    ranges.iter().map(|&(r, q)| format!("{r};q={}", format_q(q))).collect::<Vec<_>>().join(", ")
}

fn build_offer_rows(raw_ranges: &[(&str, i32)], offers: &[&str], picked: Option<usize>, best_q: i32) -> Vec<OfferEvaluationRow> {
    offers
        .iter()
        .enumerate()
        .map(|(idx, &offer)| {
            let (ctrl, eff_q) = rfc_effective_range(raw_ranges, offer);
            let controlling_range = match ctrl {
                Some((r, q)) => format!("{r};q={}", format_q(q)),
                None => "none".to_string(),
            };
            OfferEvaluationRow {
                offer: offer.to_string(),
                controlling_range,
                effective_q: eff_q,
                selected: picked == Some(idx),
                optimal: eff_q == best_q && best_q > 0,
            }
        })
        .collect()
}

fn prove_model(model: &NegotiationModel) -> NegotiationProof {
    let mut total_wildcard = 0usize;
    let mut suboptimal_total = 0usize;
    let mut rejected_q0_wins = 0usize;
    let mut inferior_positive_wins = 0usize;
    let mut overlapping_clean_total = 0usize;
    let mut overlapping_clean_passed = 0usize;
    let mut no_wildcard_total = 0usize;
    let mut no_wildcard_suboptimal = 0usize;
    let mut best_witness: Option<WitnessCase> = None;

    for &h in &HTML_QUALS {
        for &j in &JSON_QUALS {
            for (case_idx, &(html_tok, wild_tok)) in CASE_FORMS.iter().enumerate() {
                for (offer_idx, &offers) in OFFER_LISTS.iter().enumerate() {
                    // 320 no-wildcard controls (2 orders of [html, json])
                    for rev in [false, true] {
                        let mut pair = [(html_tok, h), (OFFER_JSON, j)];
                        if rev {
                            pair.reverse();
                        }
                        let picked_idx = evaluate_selector(model, &pair, offers, OFFER_JSON);
                        let best_q = offers.iter().map(|&o| rfc_effective_range(&pair, o).1).max().unwrap_or(0);
                        let got_q = picked_idx.map_or(0, |i| rfc_effective_range(&pair, offers[i]).1);
                        if got_q < best_q {
                            no_wildcard_suboptimal += 1;
                            let cand =
                                make_witness_case(&pair, offers, picked_idx, got_q, best_q, 2, case_idx as u8, offer_idx as u8, 0, h, 0, j);
                            if best_witness.as_ref().is_none_or(|cur| cand.rank_key < cur.rank_key) {
                                best_witness = Some(cand);
                            }
                        }
                        no_wildcard_total += 1;
                    }

                    // 4,800 wildcard-matrix requests
                    for &w in &WILD_QUALS {
                        let base_ranges = [(html_tok, h), (wild_tok, w), (OFFER_JSON, j)];
                        for (perm_idx, perm) in PERMS_3.iter().enumerate() {
                            let raw = [base_ranges[perm[0]], base_ranges[perm[1]], base_ranges[perm[2]]];
                            let picked_idx = evaluate_selector(model, &raw, offers, OFFER_JSON);
                            let best_q = offers.iter().map(|&o| rfc_effective_range(&raw, o).1).max().unwrap_or(0);
                            let got_q = picked_idx.map_or(0, |i| rfc_effective_range(&raw, offers[i]).1);
                            if got_q < best_q {
                                suboptimal_total += 1;
                                if got_q == 0 {
                                    rejected_q0_wins += 1;
                                } else {
                                    inferior_positive_wins += 1;
                                }
                                let severity = if got_q == 0 { 0u8 } else { 1u8 };
                                let cand = make_witness_case(
                                    &raw,
                                    offers,
                                    picked_idx,
                                    got_q,
                                    best_q,
                                    severity,
                                    case_idx as u8,
                                    offer_idx as u8,
                                    perm_idx as u8,
                                    h,
                                    w,
                                    j,
                                );
                                if best_witness.as_ref().is_none_or(|cur| cand.rank_key < cur.rank_key) {
                                    best_witness = Some(cand);
                                }
                            }
                            if w <= h {
                                overlapping_clean_total += 1;
                                if got_q == best_q {
                                    overlapping_clean_passed += 1;
                                }
                            }
                            total_wildcard += 1;
                        }
                    }
                }
            }
        }
    }

    // Explicit sibling check: `text/*;q=1` must still select `Text/Plain` (preserving case)
    // when `text/html;q=0` shadows only `text/html`.
    let sibling_ranges = [(OFFER_HTML, 0), ("text/*", 1000), (OFFER_JSON, 500)];
    let sibling_offers = &[OFFER_HTML, OFFER_PLAIN, OFFER_JSON];
    let sibling_picked_idx = evaluate_selector(model, &sibling_ranges, sibling_offers, OFFER_JSON);
    let sibling_picked = sibling_picked_idx.map(|i| sibling_offers[i].to_string());
    let sibling_picked_q = sibling_picked_idx.map_or(0, |i| rfc_effective_range(&sibling_ranges, sibling_offers[i]).1);
    let sibling_passed = sibling_picked.as_deref() == Some(OFFER_PLAIN);

    let sibling_check = SiblingCheck {
        header: format_header(&sibling_ranges),
        offers: sibling_offers.iter().map(|s| (*s).to_string()).collect(),
        picked: sibling_picked,
        picked_q: sibling_picked_q,
        expected: OFFER_PLAIN.to_string(),
        passed: sibling_passed,
    };

    let evaluated_combinations = total_wildcard + no_wildcard_total;
    debug_assert!(evaluated_combinations <= MAX_COMBINATIONS);
    debug_assert_eq!(total_wildcard, TOTAL_WILDCARD_MATRIX);
    debug_assert_eq!(no_wildcard_total, TOTAL_NO_WILDCARD_CONTROLS);
    debug_assert_eq!(overlapping_clean_total, TOTAL_OVERLAPPING_CLEAN);

    NegotiationProof {
        total_wildcard,
        suboptimal_total,
        rejected_q0_wins,
        inferior_positive_wins,
        overlapping_clean_total,
        overlapping_clean_passed,
        no_wildcard_total,
        no_wildcard_suboptimal,
        evaluated_combinations,
        witness: best_witness,
        sibling_check,
    }
}

#[allow(clippy::too_many_arguments)]
fn make_witness_case(
    raw: &[(&str, i32)],
    offers: &[&str],
    picked_idx: Option<usize>,
    picked_q: i32,
    best_q: i32,
    severity: u8,
    case_idx: u8,
    offer_idx: u8,
    perm_idx: u8,
    h: i32,
    w: i32,
    j: i32,
) -> WitnessCase {
    let best_offer = offers.iter().copied().find(|&o| rfc_effective_range(raw, o).1 == best_q).unwrap_or(OFFER_JSON).to_string();
    // Prefer canonical clean weights (h=0, w=1000, j=500) or (h=200, w=1000, j=500)
    // as the shortest, clearest witness when they fail.
    let canonical_weight_rank = if (h == 0 && w == 1000 && j == 500) || (h == 200 && w == 1000 && j == 500) { 0u8 } else { 1u8 };
    let rank_key = (severity, offers.len(), case_idx, perm_idx, canonical_weight_rank, offer_idx as i32, h, -w + j);
    WitnessCase {
        header: format_header(raw),
        offers: offers.iter().map(|s| (*s).to_string()).collect(),
        picked: picked_idx.map(|i| offers[i].to_string()),
        picked_q,
        best_offer,
        best_q,
        rows: build_offer_rows(raw, offers, picked_idx, best_q),
        rank_key,
    }
}

// ---------------------------------------------------------------------------
// Public Study Entry Point (`--study negotiation` / `--study all`)
// ---------------------------------------------------------------------------

pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let mut proofs = BTreeMap::new();
    let head_ir = word_flow::negotiation(head);
    if head_ir.selectors.is_empty() {
        return Vec::new();
    }

    let base_ir = base.map(word_flow::negotiation);
    let mut base_by_key: BTreeMap<String, (&NegotiationSelectorIr, Option<NegotiationProof>)> = BTreeMap::new();
    let mut base_by_path: BTreeMap<String, Vec<(&NegotiationSelectorIr, Option<NegotiationProof>)>> = BTreeMap::new();
    if let Some(ref bir) = base_ir {
        for sel in &bir.selectors {
            let proof = if sel.opaque_reason.is_none() {
                Some(proofs.entry(sel.model.clone()).or_insert_with(|| prove_model(&sel.model)).clone())
            } else {
                None
            };
            base_by_key.insert(sel.key.clone(), (sel, proof.clone()));
            base_by_path.entry(sel.path.clone()).or_default().push((sel, proof));
        }
    }

    let mut cases = Vec::new();
    for (idx, sel) in head_ir.selectors.iter().enumerate() {
        let base_match = base_by_key
            .get(&sel.key)
            .or_else(|| base_by_path.get(&sel.path).and_then(|list| if list.len() == 1 { list.first() } else { None }));
        let case = build_study_case(&mut proofs, idx + 1, sel, base.is_some(), base_match);
        cases.push(case);
    }
    cases
}

fn build_study_case(
    proofs: &mut BTreeMap<NegotiationModel, NegotiationProof>,
    ordinal: usize,
    sel: &NegotiationSelectorIr,
    has_base: bool,
    base_match: Option<&(&NegotiationSelectorIr, Option<NegotiationProof>)>,
) -> StudyCase {
    let id = format!("negotiation-{ordinal}");
    let source_digests = sel.source_digests.clone();
    let sites = collect_sites(sel);
    let title = match &sel.wrapper_name {
        Some(w) if w != &sel.selector_name => format!("HTTP content negotiation in {} ({})", sel.selector_name, w),
        _ => format!("HTTP content negotiation in {}", sel.selector_name),
    };

    if let Some(reason) = &sel.opaque_reason {
        return StudyCase {
            study: "negotiation".to_string(),
            id,
            title,
            headline: format!("Content-negotiation specificity cannot be proved statically: {reason}"),
            status: StudyStatus::Unknown,
            scope: "RFC 9110 §12.5.1 bounded 4,800-request wildcard matrix + 320 no-wildcard controls".to_string(),
            assumptions: vec!["Requires an analyzable default selector path without dynamic or opaque external matchers.".to_string()],
            source_digests,
            sites,
            summary_metrics: vec![("Verdict".to_string(), "Unknown (opaque matcher)".to_string())],
            input: format!("Blocked at {}:{}:{}", sel.selector_site.path, sel.selector_site.line, sel.selector_site.column),
            observations: vec![format!("Blocking premise: {reason}.")],
            alternatives: Vec::new(),
            interactive: None,
            coverage: "Blocked before 4,800-request RFC 9110 matrix proof".to_string(),
            unknown_reason: Some(reason.clone()),
        };
    }

    let proof = proofs.entry(sel.model.clone()).or_insert_with(|| prove_model(&sel.model));
    let diff_note = compute_diff_note(has_base, base_match, proof);
    let status = if proof.has_bug() { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope };

    let headline = build_headline(proof);
    let (input, offer_rows_obs) = build_input_and_rows(proof);

    let mut summary_metrics = vec![
        ("Matrix".to_string(), format!("{}/{} suboptimal", proof.suboptimal_total, proof.total_wildcard)),
        ("Rejected q=0 wins".to_string(), proof.rejected_q0_wins.to_string()),
        ("Inferior positive wins".to_string(), proof.inferior_positive_wins.to_string()),
        (
            "No-wildcard controls".to_string(),
            format!("{}/{} optimal", proof.no_wildcard_total - proof.no_wildcard_suboptimal, proof.no_wildcard_total),
        ),
        ("Overlapping clean (w <= h)".to_string(), format!("{}/{} optimal", proof.overlapping_clean_passed, proof.overlapping_clean_total)),
        (
            "Sibling wildcard".to_string(),
            match &proof.sibling_check.picked {
                Some(p) if proof.sibling_check.passed => format!("{p} (q={})", format_q(proof.sibling_check.picked_q)),
                Some(p) => format!("{p} (q={}, expected {})", format_q(proof.sibling_check.picked_q), proof.sibling_check.expected),
                None => format!("none (expected {})", proof.sibling_check.expected),
            },
        ),
    ];
    if let Some(ref note) = diff_note {
        summary_metrics.push(("Diff".to_string(), note.clone()));
    }

    let mut observations = Vec::new();
    if let Some(ref note) = diff_note {
        observations.push(format!("Diff contrast: {note}."));
    }
    observations.extend(offer_rows_obs);
    observations.push(format!(
        "Sibling wildcard check: Accept: {} with offers [{}] -> picked {} (effective q={}, expected {}).",
        proof.sibling_check.header,
        proof.sibling_check.offers.join(", "),
        proof.sibling_check.picked.as_deref().unwrap_or("none"),
        format_q(proof.sibling_check.picked_q),
        proof.sibling_check.expected,
    ));
    observations.push(format!(
        "Extracted pipeline: {}; {}; sort: {}; exact-override guard: {} (case-insensitive: {}).",
        sel.model.strategy.label(),
        sel.model.zero_filter.label(),
        sel.model.sort_order.label(),
        sel.model.exact_guard.scope.label(),
        sel.model.exact_guard.case_insensitive,
    ));
    if let Some(p) = &sel.parser {
        observations.push(format!("Linked parser `{}` ({}:{}) retains q=0: {}.", p.name, p.site.path, p.site.line, p.retains_zero_quality));
    }

    let assumptions = vec![
        "RFC 9110 §12.5.1 specificity order: exact type/subtype > type/* > */*, with case-insensitive media-type names (RFC 9110 §8.3.1)."
            .to_string(),
        "Exact integer thousandths {0, 0.2, 0.5, 0.8, 1} for text/html and text/*, and {0.2, 0.5, 0.8, 1} for application/json so at least one positive offer always exists."
            .to_string(),
        "Parameter precedence, duplicate exact ranges, and custom application weights are outside this bounded matrix.".to_string(),
    ];

    StudyCase {
        study: "negotiation".to_string(),
        id,
        title,
        headline,
        status,
        scope: format!(
            "RFC 9110 §12.5.1 bounded negotiation matrix ({} wildcard + {} no-wildcard = {} combinations <= {MAX_COMBINATIONS})",
            proof.total_wildcard, proof.no_wildcard_total, proof.evaluated_combinations
        ),
        assumptions,
        source_digests,
        sites,
        summary_metrics,
        input,
        observations,
        alternatives: Vec::new(),
        interactive: None,
        coverage: format!(
            "Exhaustive over {}/{} wildcard matrix requests (5×5×4×2×4×6) + {}/{} no-wildcard controls ({} overlapping w<=h clean)",
            proof.total_wildcard, TOTAL_WILDCARD_MATRIX, proof.no_wildcard_total, TOTAL_NO_WILDCARD_CONTROLS, proof.overlapping_clean_total,
        ),
        unknown_reason: None,
    }
}

fn build_headline(proof: &NegotiationProof) -> String {
    if let Some(w) = &proof.witness {
        if w.picked_q == 0 && w.picked.as_deref().is_some_and(|p| p.eq_ignore_ascii_case(OFFER_HTML)) {
            return "The wildcard picks HTML after the client gave HTML a quality of zero.".to_string();
        }
        return match &w.picked {
            Some(picked) => format!(
                "The wildcard picks {picked} (effective q={}) instead of {} (effective q={}).",
                format_q(w.picked_q),
                w.best_offer,
                format_q(w.best_q),
            ),
            None => format!("The selector returns no match when {} is acceptable with effective q={}.", w.best_offer, format_q(w.best_q),),
        };
    }
    if !proof.sibling_check.passed {
        return format!("The wildcard fails to select unrejected sibling {} under text/*;q=1.", proof.sibling_check.expected);
    }
    "Every tested request picks an offer with maximal RFC 9110 effective quality across all 4,800 wildcard combinations and 320 no-wildcard controls."
        .to_string()
}

fn build_input_and_rows(proof: &NegotiationProof) -> (String, Vec<String>) {
    if let Some(w) = &proof.witness {
        let input = format!(
            "Accept: {} | offers: [{}] -> picked {} (effective q={}) instead of {} (effective q={})",
            w.header,
            w.offers.join(", "),
            w.picked.as_deref().unwrap_or("none"),
            format_q(w.picked_q),
            w.best_offer,
            format_q(w.best_q),
        );
        let mut obs = vec![format!("Witness header: Accept: {}", w.header)];
        for row in &w.rows {
            let tag = match (row.selected, row.optimal) {
                (true, true) => "selected, optimal",
                (true, false) => "selected (suboptimal)",
                (false, true) => "not selected (best available)",
                (false, false) => "not selected",
            };
            obs.push(format!(
                "Offer `{}`: controlling range `{}` -> effective q={} [{tag}].",
                row.offer,
                row.controlling_range,
                format_q(row.effective_q),
            ));
        }
        return (input, obs);
    }

    // Clean proof: show canonical RFC 9110 reference request & per-offer controlling ranges.
    let canonical_ranges = [(OFFER_HTML, 0), ("text/*", 1000), (OFFER_JSON, 500)];
    let canonical_offers = &[OFFER_HTML, OFFER_JSON];
    let rows = build_offer_rows(&canonical_ranges, canonical_offers, Some(1), 500);
    let header = format_header(&canonical_ranges);
    let input = format!("Accept: {header} | offers: [text/html, application/json] -> picked application/json (effective q=0.5)");
    let mut obs = vec![format!("Reference check: Accept: {header}")];
    for row in rows {
        let tag = if row.selected { "selected, optimal" } else { "excluded (q=0)" };
        obs.push(format!(
            "Offer `{}`: controlling range `{}` -> effective q={} [{tag}].",
            row.offer,
            row.controlling_range,
            format_q(row.effective_q),
        ));
    }
    (input, obs)
}

fn collect_sites(sel: &NegotiationSelectorIr) -> Vec<StudySite> {
    let mut sites = vec![sel.selector_site.clone()];
    if let Some(s) = &sel.filter_site {
        sites.push(s.clone());
    }
    if let Some(s) = &sel.guard_site {
        sites.push(s.clone());
    }
    if let Some(s) = &sel.match_site {
        sites.push(s.clone());
    }
    if let Some(s) = &sel.wrapper_site {
        sites.push(s.clone());
    }
    if let Some(p) = &sel.parser {
        sites.push(p.site.clone());
    }
    sites
}

fn compute_diff_note(
    has_base: bool,
    base_match: Option<&(&NegotiationSelectorIr, Option<NegotiationProof>)>,
    head_proof: &NegotiationProof,
) -> Option<String> {
    if !has_base {
        return None;
    }
    let Some((_, Some(base_proof))) = base_match else {
        return Some(if head_proof.has_bug() {
            format!(
                "new negotiation defect in head: {}/{} suboptimal selections ({} rejected q=0, {} inferior positive)",
                head_proof.suboptimal_total, head_proof.total_wildcard, head_proof.rejected_q0_wins, head_proof.inferior_positive_wins,
            )
        } else {
            "new clean negotiation selector in head (0/4,800 suboptimal selections)".to_string()
        });
    };
    let b = base_proof.suboptimal_total;
    let h = head_proof.suboptimal_total;
    if b == 0 && h > 0 {
        Some(format!(
            "regression: suboptimal selections rose from 0/4,800 to {h}/4,800 ({} rejected q=0, {} inferior positive)",
            head_proof.rejected_q0_wins, head_proof.inferior_positive_wins,
        ))
    } else if b > 0 && h == 0 && head_proof.no_wildcard_suboptimal == 0 && head_proof.sibling_check.passed {
        Some(format!(
            "resolved: suboptimal selections dropped from {b}/4,800 ({} rejected q=0, {} inferior positive) to 0/4,800",
            base_proof.rejected_q0_wins, base_proof.inferior_positive_wins,
        ))
    } else if b != h {
        Some(format!("changed: suboptimal selections moved from {b}/4,800 to {h}/4,800"))
    } else {
        Some(format!("unchanged: {h}/4,800 suboptimal selections in both base and head"))
    }
}

// ---------------------------------------------------------------------------
// Unit Tests (Exact RFC 9110 Matrix Counts)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn base_range_model(guard: ExactOverrideGuard, zero_filter: ZeroFilterStage) -> NegotiationModel {
        NegotiationModel {
            strategy: SelectionStrategy::RangeFirst,
            zero_filter,
            min_q_exclusive: 0,
            sort_order: SortOrder::QualityDescSpecificityDesc,
            exact_guard: guard,
            case_insensitive_exact: true,
            case_insensitive_type_wildcard: true,
            type_wildcard_matches: true,
            any_wildcard_matches: false,
            fallback: FallbackPolicy::ConfiguredDefault,
        }
    }

    #[test]
    fn hono_parent_proves_exact_480_suboptimal_including_216_q0_and_264_inferior_positive() {
        let model = base_range_model(ExactOverrideGuard::default(), ZeroFilterStage::BeforeSpecificity);
        let proof = prove_model(&model);
        assert_eq!(proof.total_wildcard, 4_800);
        assert_eq!(proof.no_wildcard_total, 320);
        assert_eq!(proof.no_wildcard_suboptimal, 0);
        assert_eq!(proof.suboptimal_total, 480);
        assert_eq!(proof.rejected_q0_wins, 216);
        assert_eq!(proof.inferior_positive_wins, 264);
        assert_eq!(proof.overlapping_clean_total, 2_880);
        assert_eq!(proof.overlapping_clean_passed, 2_880);
        assert!(proof.has_bug());

        let w = proof.witness.as_ref().expect("witness");
        assert_eq!(w.header, "text/html;q=0, text/*;q=1, application/json;q=0.5");
        assert_eq!(w.offers, vec!["text/html", "application/json"]);
        assert_eq!(w.picked.as_deref(), Some("text/html"));
        assert_eq!(w.picked_q, 0);
        assert_eq!(w.best_offer, "application/json");
        assert_eq!(w.best_q, 500);
        assert_eq!(build_headline(&proof), "The wildcard picks HTML after the client gave HTML a quality of zero.");
    }

    #[test]
    fn hono_fix_proves_zero_suboptimal_and_selects_plain_text_sibling() {
        let model = base_range_model(
            ExactOverrideGuard {
                scope: ExactGuardScope::AllExact,
                case_insensitive: true,
                blocks_type_wildcard: true,
                blocks_any_wildcard: false,
            },
            ZeroFilterStage::AfterSpecificity,
        );
        let proof = prove_model(&model);
        assert_eq!(proof.total_wildcard, 4_800);
        assert_eq!(proof.no_wildcard_total, 320);
        assert_eq!(proof.no_wildcard_suboptimal, 0);
        assert_eq!(proof.suboptimal_total, 0);
        assert_eq!(proof.rejected_q0_wins, 0);
        assert_eq!(proof.inferior_positive_wins, 0);
        assert_eq!(proof.overlapping_clean_passed, 2_880);
        assert!(proof.sibling_check.passed);
        assert_eq!(proof.sibling_check.picked.as_deref(), Some("Text/Plain"));
        assert_eq!(proof.sibling_check.picked_q, 1000);
        assert!(!proof.has_bug());
    }

    #[test]
    fn partial_fix_blocking_only_q0_still_loses_264_positive_inferior_cases() {
        let model = base_range_model(
            ExactOverrideGuard {
                scope: ExactGuardScope::RejectedOnly,
                case_insensitive: true,
                blocks_type_wildcard: true,
                blocks_any_wildcard: false,
            },
            ZeroFilterStage::BeforeSpecificity,
        );
        let proof = prove_model(&model);
        assert_eq!(proof.rejected_q0_wins, 0);
        assert_eq!(proof.inferior_positive_wins, 264);
        assert_eq!(proof.suboptimal_total, 264);
        assert!(proof.has_bug());
        let w = proof.witness.as_ref().expect("witness");
        assert_eq!(w.header, "text/html;q=0.2, text/*;q=1, application/json;q=0.5");
        assert_eq!(w.picked.as_deref(), Some("text/html"));
        assert_eq!(w.picked_q, 200);
    }

    #[test]
    fn exact_set_built_after_filter_or_parser_dropping_zero_loses_216_q0_cases() {
        let after_filter = base_range_model(
            ExactOverrideGuard {
                scope: ExactGuardScope::PositiveOnly,
                case_insensitive: true,
                blocks_type_wildcard: true,
                blocks_any_wildcard: false,
            },
            ZeroFilterStage::BeforeSpecificity,
        );
        let p1 = prove_model(&after_filter);
        assert_eq!(p1.rejected_q0_wins, 216);
        assert_eq!(p1.inferior_positive_wins, 0);
        assert_eq!(p1.suboptimal_total, 216);

        let parser_drops = base_range_model(
            ExactOverrideGuard {
                scope: ExactGuardScope::AllExact,
                case_insensitive: true,
                blocks_type_wildcard: true,
                blocks_any_wildcard: false,
            },
            ZeroFilterStage::InParser,
        );
        let p2 = prove_model(&parser_drops);
        assert_eq!(p2.rejected_q0_wins, 216);
        assert_eq!(p2.inferior_positive_wins, 0);
        assert_eq!(p2.suboptimal_total, 216);
    }

    #[test]
    fn case_sensitive_exact_guard_fails_uppercase_half_of_matrix() {
        let model = base_range_model(
            ExactOverrideGuard {
                scope: ExactGuardScope::AllExact,
                case_insensitive: false,
                blocks_type_wildcard: true,
                blocks_any_wildcard: false,
            },
            ZeroFilterStage::AfterSpecificity,
        );
        let proof = prove_model(&model);
        assert_eq!(proof.suboptimal_total, 240);
        assert_eq!(proof.rejected_q0_wins, 108);
        assert_eq!(proof.inferior_positive_wins, 132);
        assert!(proof.has_bug());
    }

    #[test]
    fn offer_first_specificity_selector_is_clean_when_unfiltered_and_broken_when_prefiltered() {
        let clean = NegotiationModel {
            strategy: SelectionStrategy::OfferSpecificityFirst,
            zero_filter: ZeroFilterStage::AfterSpecificity,
            min_q_exclusive: 0,
            sort_order: SortOrder::HeaderOrder,
            exact_guard: ExactOverrideGuard::default(),
            case_insensitive_exact: true,
            case_insensitive_type_wildcard: true,
            type_wildcard_matches: true,
            any_wildcard_matches: false,
            fallback: FallbackPolicy::ConfiguredDefault,
        };
        let p_clean = prove_model(&clean);
        assert_eq!(p_clean.suboptimal_total, 0);
        assert!(p_clean.sibling_check.passed);
        assert!(!p_clean.has_bug());

        let prefiltered = NegotiationModel { zero_filter: ZeroFilterStage::BeforeSpecificity, ..clean };
        let p_broken = prove_model(&prefiltered);
        // 216 strict w > j losses + 96 w == j offer-order tie losses where text/html precedes json/plain.
        assert_eq!(p_broken.rejected_q0_wins, 312);
        assert_eq!(p_broken.inferior_positive_wins, 0);
        assert!(p_broken.has_bug());
    }
}
