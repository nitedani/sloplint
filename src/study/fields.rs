//! Exhaustive 341-word FormData / URLSearchParams Codec Fidelity Prover (`--study fields`).
//!
//! Enumerates all `1 + 4 + 16 + 64 + 256 = 341` multi-value entry sequences of length `0..=4`
//! over `{pet, tag} x {dog, cat}`, replays `(encode, decode)` with exact JS property-insertion
//! and `FormData.append` / `FormData.set` semantics, and classifies `getAll` loss vs global
//! iteration-order reordering.

use super::word_flow;
use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use serde::Serialize;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

const KEYS: [&str; 2] = ["pet", "tag"];
const ALPHABET: [(&str, &str); 4] = [("pet", "dog"), ("pet", "cat"), ("tag", "dog"), ("tag", "cat")];
const MAX_WORD_LEN: usize = 4;
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ContainerKind {
    FormData,
    UrlSearchParams,
}

impl ContainerKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::FormData => "FormData",
            Self::UrlSearchParams => "URLSearchParams",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum EncoderStrategy {
    LastWriteRecord,
    FirstWriteRecord,
    ArrayPromotionRecord,
    OrderedPairs,
    Unknown,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum DecoderStrategy {
    RecordSingleAppend,
    RecordArrayFlattenAppend,
    RecordArrayFlattenSet,
    PairsAppend,
    PairsSet,
    UrlSearchParamsInit,
    Unknown,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldsCodecIr {
    pub id_key: String,
    pub name: String,
    pub container: ContainerKind,
    pub path: String,
    pub source_digests: Vec<(String, String)>,
    pub encoder_strategy: EncoderStrategy,
    pub decoder_strategy: DecoderStrategy,
    pub encoder_site: StudySite,
    pub decoder_site: StudySite,
    pub guard_site: Option<StudySite>,
    pub encoder_note: Option<String>,
    pub decoder_note: Option<String>,
    pub filters_string_only: bool,
}

/// One entry in a finite test word, retaining its 1-based occurrence index per key.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WordEntry {
    pub key: &'static str,
    pub occurrence: usize,
    pub value: &'static str,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WireSlot {
    Scalar(String),
    Array(Vec<String>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WireValue {
    /// Plain JS object preserving first-insertion property order for non-index string keys.
    Record(Vec<(String, WireSlot)>),
    /// Ordered `[key, value]` JSON array.
    Pairs(Vec<(String, String)>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayResult {
    pub serialized: String,
    pub decoded_entries: Vec<(String, String)>,
    pub get_all_preserved: bool,
    pub whole_sequence_preserved: bool,
    pub decode_error: Option<&'static str>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WordWitness {
    pub entries: Vec<WordEntry>,
    pub serialized: String,
    pub decoded_entries: Vec<(String, String)>,
    pub mismatched_key: Option<String>,
    pub expected_get_all: Vec<String>,
    pub actual_get_all: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CodecProof {
    pub total_words: usize,
    pub repeated_key_total: usize,
    pub repeated_key_getall_lost: usize,
    pub unique_key_total: usize,
    pub unique_key_lost: usize,
    pub identical_dup_total: usize,
    pub identical_dup_lost: usize,
    pub whole_sequence_preserved: usize,
    pub order_only_reordered: usize,
    pub shortest_getall_witness: Option<WordWitness>,
    pub shortest_identical_dup_witness: Option<WordWitness>,
    pub shortest_order_witness: Option<WordWitness>,
}

/// Runs the `--study fields` codec fidelity prover against `head` (and optional `base` for diffing).
pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let codecs = word_flow::fields(head);
    if codecs.is_empty() {
        return vec![];
    }
    let before = base.map(word_flow::fields).unwrap_or_default();
    let words = enumerate_words();
    let promotion = (EncoderStrategy::ArrayPromotionRecord, DecoderStrategy::RecordArrayFlattenAppend);
    let pairs = (EncoderStrategy::OrderedPairs, DecoderStrategy::PairsAppend);
    let model = |c: &FieldsCodecIr| (c.encoder_strategy, c.decoder_strategy);
    let mut proofs = BTreeMap::new();
    for key in codecs.iter().chain(&before).map(model).chain([promotion, pairs]) {
        if key.0 != EncoderStrategy::Unknown && key.1 != DecoderStrategy::Unknown {
            proofs.entry(key).or_insert_with(|| prove_pair(&words, key.0, key.1));
        }
    }
    let mut by_id = BTreeMap::new();
    let mut by_path = BTreeMap::new();
    for c in &before {
        by_id.insert(&c.id_key, model(c));
        by_path.insert((&c.path, c.container), model(c));
    }
    let mut used_ids = BTreeSet::new();
    codecs
        .iter()
        .map(|codec| {
            let old = by_id.get(&codec.id_key).or_else(|| by_path.get(&(&codec.path, codec.container)));
            build_case(
                codec,
                proofs.get(&model(codec)),
                base.is_some(),
                old.and_then(|k| proofs.get(k)),
                &proofs[&promotion],
                &proofs[&pairs],
                &mut used_ids,
            )
        })
        .collect()
}

/// Enumerates all `1 + 4 + 16 + 64 + 256 = 341` sequences of length `0..=4` over
/// `{("pet","dog"), ("pet","cat"), ("tag","dog"), ("tag","cat")}`, shortest first.
pub fn enumerate_words() -> Vec<Vec<WordEntry>> {
    let mut all: Vec<Vec<(&'static str, &'static str)>> = vec![Vec::new()];
    let mut layer: Vec<Vec<(&'static str, &'static str)>> = vec![Vec::new()];

    for _len in 1..=MAX_WORD_LEN {
        let mut next_layer = Vec::with_capacity(layer.len() * ALPHABET.len());
        for prefix in &layer {
            for &pair in &ALPHABET {
                let mut w = Vec::with_capacity(prefix.len() + 1);
                w.extend_from_slice(prefix);
                w.push(pair);
                next_layer.push(w);
            }
        }
        all.extend(next_layer.iter().cloned());
        layer = next_layer;
    }

    all.into_iter().map(tag_occurrences).collect()
}

fn tag_occurrences(pairs: Vec<(&'static str, &'static str)>) -> Vec<WordEntry> {
    let mut counts = [0usize; 2];
    pairs
        .into_iter()
        .map(|(key, value)| {
            let slot = usize::from(key != "pet");
            counts[slot] += 1;
            WordEntry { key, occurrence: counts[slot], value }
        })
        .collect()
}

/// Exhaustively replays `(encoder, decoder)` over every word in `words`.
pub fn prove_pair(words: &[Vec<WordEntry>], encoder: EncoderStrategy, decoder: DecoderStrategy) -> CodecProof {
    let mut repeated_key_total = 0usize;
    let mut repeated_key_getall_lost = 0usize;
    let mut unique_key_total = 0usize;
    let mut unique_key_lost = 0usize;
    let mut identical_dup_total = 0usize;
    let mut identical_dup_lost = 0usize;
    let mut whole_sequence_preserved = 0usize;
    let mut order_only_reordered = 0usize;

    let mut shortest_getall_witness: Option<WordWitness> = None;
    let mut shortest_getall_is_distinct = false;
    let mut shortest_identical_dup_witness: Option<WordWitness> = None;
    let mut shortest_order_witness: Option<WordWitness> = None;
    let mut shortest_order_is_distinct = false;

    for word in words {
        let replay = replay_word(word, encoder, decoder);
        let has_repeat = has_repeated_key(word);
        let is_identical_dup = is_identical_two_entry_dup(word);

        if has_repeat {
            repeated_key_total += 1;
            if !replay.get_all_preserved {
                repeated_key_getall_lost += 1;
            }
        } else {
            unique_key_total += 1;
            if !replay.get_all_preserved {
                unique_key_lost += 1;
            }
        }

        if is_identical_dup {
            identical_dup_total += 1;
            if !replay.get_all_preserved {
                identical_dup_lost += 1;
                if shortest_identical_dup_witness.is_none() {
                    shortest_identical_dup_witness = Some(make_witness(word, &replay));
                }
            }
        }

        if replay.whole_sequence_preserved {
            whole_sequence_preserved += 1;
        } else if replay.get_all_preserved {
            order_only_reordered += 1;
            let distinct_vals = has_distinct_values_for_repeated_key(word);
            let replace_order = match &shortest_order_witness {
                None => true,
                Some(prev) => word.len() == prev.entries.len() && !shortest_order_is_distinct && distinct_vals,
            };
            if replace_order {
                shortest_order_witness = Some(make_witness(word, &replay));
                shortest_order_is_distinct = distinct_vals;
            }
        }

        if !replay.get_all_preserved {
            let distinct_vals = has_distinct_values_for_repeated_key(word);
            let should_replace = match &shortest_getall_witness {
                None => true,
                Some(prev) => word.len() == prev.entries.len() && !shortest_getall_is_distinct && distinct_vals,
            };
            if should_replace {
                shortest_getall_witness = Some(make_witness(word, &replay));
                shortest_getall_is_distinct = distinct_vals;
            }
        }
    }

    CodecProof {
        total_words: words.len(),
        repeated_key_total,
        repeated_key_getall_lost,
        unique_key_total,
        unique_key_lost,
        identical_dup_total,
        identical_dup_lost,
        whole_sequence_preserved,
        order_only_reordered,
        shortest_getall_witness,
        shortest_identical_dup_witness,
        shortest_order_witness,
    }
}

pub fn replay_word(word: &[WordEntry], encoder: EncoderStrategy, decoder: DecoderStrategy) -> ReplayResult {
    let wire = encode_word(word, encoder);
    let serialized = wire_to_json(&wire);
    let (decoded_entries, decode_error) = decode_wire(&wire, decoder);

    let input_pairs: Vec<(String, String)> = word.iter().map(|e| (e.key.to_string(), e.value.to_string())).collect();
    let whole_sequence_preserved = decode_error.is_none() && decoded_entries == input_pairs;

    let get_all_preserved = if decode_error.is_some() {
        false
    } else {
        let mut all_keys: BTreeSet<&str> = KEYS.into_iter().collect();
        for (k, _) in &decoded_entries {
            all_keys.insert(k.as_str());
        }
        all_keys.into_iter().all(|k| get_all(&input_pairs, k) == get_all(&decoded_entries, k))
    };

    ReplayResult { serialized, decoded_entries, get_all_preserved, whole_sequence_preserved, decode_error }
}

fn encode_word(word: &[WordEntry], strategy: EncoderStrategy) -> WireValue {
    match strategy {
        EncoderStrategy::LastWriteRecord => {
            let mut rec: Vec<(String, WireSlot)> = Vec::new();
            for e in word {
                if let Some((_, slot)) = rec.iter_mut().find(|(k, _)| k == e.key) {
                    *slot = WireSlot::Scalar(e.value.to_string());
                } else {
                    rec.push((e.key.to_string(), WireSlot::Scalar(e.value.to_string())));
                }
            }
            WireValue::Record(rec)
        }
        EncoderStrategy::FirstWriteRecord => {
            let mut rec: Vec<(String, WireSlot)> = Vec::new();
            for e in word {
                if !rec.iter().any(|(k, _)| k == e.key) {
                    rec.push((e.key.to_string(), WireSlot::Scalar(e.value.to_string())));
                }
            }
            WireValue::Record(rec)
        }
        EncoderStrategy::ArrayPromotionRecord => {
            let mut rec: Vec<(String, WireSlot)> = Vec::new();
            for e in word {
                if let Some((_, slot)) = rec.iter_mut().find(|(k, _)| k == e.key) {
                    match slot {
                        WireSlot::Scalar(prev) => {
                            let first = std::mem::take(prev);
                            *slot = WireSlot::Array(vec![first, e.value.to_string()]);
                        }
                        WireSlot::Array(items) => items.push(e.value.to_string()),
                    }
                } else {
                    rec.push((e.key.to_string(), WireSlot::Scalar(e.value.to_string())));
                }
            }
            WireValue::Record(rec)
        }
        EncoderStrategy::OrderedPairs => WireValue::Pairs(word.iter().map(|e| (e.key.to_string(), e.value.to_string())).collect()),
        EncoderStrategy::Unknown => WireValue::Record(Vec::new()),
    }
}

fn decode_wire(wire: &WireValue, strategy: DecoderStrategy) -> (Vec<(String, String)>, Option<&'static str>) {
    let mut out: Vec<(String, String)> = Vec::new();
    match strategy {
        DecoderStrategy::RecordSingleAppend => match wire {
            WireValue::Record(entries) => {
                for (k, slot) in entries {
                    let val = match slot {
                        WireSlot::Scalar(v) => v.clone(),
                        WireSlot::Array(items) => items.join(","),
                    };
                    out.push((k.clone(), val));
                }
                (out, None)
            }
            WireValue::Pairs(pairs) => {
                for (idx, (k, v)) in pairs.iter().enumerate() {
                    out.push((idx.to_string(), format!("{k},{v}")));
                }
                (out, None)
            }
        },
        DecoderStrategy::RecordArrayFlattenAppend => match wire {
            WireValue::Record(entries) => {
                for (k, slot) in entries {
                    match slot {
                        WireSlot::Scalar(v) => out.push((k.clone(), v.clone())),
                        WireSlot::Array(items) => {
                            for item in items {
                                out.push((k.clone(), item.clone()));
                            }
                        }
                    }
                }
                (out, None)
            }
            WireValue::Pairs(pairs) => {
                for (idx, (k, v)) in pairs.iter().enumerate() {
                    out.push((idx.to_string(), k.clone()));
                    out.push((idx.to_string(), v.clone()));
                }
                (out, None)
            }
        },
        DecoderStrategy::RecordArrayFlattenSet => match wire {
            WireValue::Record(entries) => {
                for (k, slot) in entries {
                    match slot {
                        WireSlot::Scalar(v) => fd_set(&mut out, k, v),
                        WireSlot::Array(items) => {
                            for item in items {
                                fd_set(&mut out, k, item);
                            }
                        }
                    }
                }
                (out, None)
            }
            WireValue::Pairs(pairs) => {
                for (idx, (k, v)) in pairs.iter().enumerate() {
                    let key = idx.to_string();
                    fd_set(&mut out, &key, k);
                    fd_set(&mut out, &key, v);
                }
                (out, None)
            }
        },
        DecoderStrategy::PairsAppend => match wire {
            WireValue::Pairs(pairs) => (pairs.clone(), None),
            WireValue::Record(_) => (out, Some("decoder expects iterable [key, value] pairs but encoder emitted a plain object")),
        },
        DecoderStrategy::PairsSet => match wire {
            WireValue::Pairs(pairs) => {
                for (k, v) in pairs {
                    fd_set(&mut out, k, v);
                }
                (out, None)
            }
            WireValue::Record(_) => (out, Some("decoder expects iterable [key, value] pairs but encoder emitted a plain object")),
        },
        DecoderStrategy::UrlSearchParamsInit => match wire {
            WireValue::Pairs(pairs) => (pairs.clone(), None),
            WireValue::Record(_) => decode_wire(wire, DecoderStrategy::RecordSingleAppend),
        },
        DecoderStrategy::Unknown => (out, Some("opaque decoder")),
    }
}

/// Exact WHATWG `FormData.prototype.set` / `URLSearchParams.prototype.set` semantics:
/// updates the first matching entry in-place and removes all subsequent duplicates.
fn fd_set(out: &mut Vec<(String, String)>, key: &str, value: &str) {
    if let Some(first_idx) = out.iter().position(|(k, _)| k == key) {
        out[first_idx].1 = value.to_string();
        let mut idx = first_idx + 1;
        while idx < out.len() {
            if out[idx].0 == key {
                out.remove(idx);
            } else {
                idx += 1;
            }
        }
    } else {
        out.push((key.to_string(), value.to_string()));
    }
}

fn wire_to_json(wire: &WireValue) -> String {
    match wire {
        WireValue::Record(entries) => {
            let mut s = String::from("{");
            for (i, (k, slot)) in entries.iter().enumerate() {
                if i > 0 {
                    s.push(',');
                }
                s.push_str(&format!("\"{k}\":"));
                match slot {
                    WireSlot::Scalar(v) => s.push_str(&format!("\"{v}\"")),
                    WireSlot::Array(items) => {
                        s.push('[');
                        for (j, item) in items.iter().enumerate() {
                            if j > 0 {
                                s.push(',');
                            }
                            s.push_str(&format!("\"{item}\""));
                        }
                        s.push(']');
                    }
                }
            }
            s.push('}');
            s
        }
        WireValue::Pairs(pairs) => {
            let mut s = String::from("[");
            for (i, (k, v)) in pairs.iter().enumerate() {
                if i > 0 {
                    s.push(',');
                }
                s.push_str(&format!("[\"{k}\",\"{v}\"]"));
            }
            s.push(']');
            s
        }
    }
}

fn get_all<'a>(entries: &'a [(String, String)], key: &str) -> Vec<&'a str> {
    entries.iter().filter(|(k, _)| k == key).map(|(_, v)| v.as_str()).collect()
}

fn has_repeated_key(word: &[WordEntry]) -> bool {
    word.iter().any(|e| e.occurrence > 1)
}

fn is_identical_two_entry_dup(word: &[WordEntry]) -> bool {
    word.len() == 2 && word[0].key == word[1].key && word[0].value == word[1].value
}

fn has_distinct_values_for_repeated_key(word: &[WordEntry]) -> bool {
    for key in KEYS {
        let vals: Vec<&str> = word.iter().filter(|e| e.key == key).map(|e| e.value).collect();
        if vals.len() > 1 && vals.windows(2).any(|w| w[0] != w[1]) {
            return true;
        }
    }
    false
}

fn make_witness(word: &[WordEntry], replay: &ReplayResult) -> WordWitness {
    let input_pairs: Vec<(String, String)> = word.iter().map(|e| (e.key.to_string(), e.value.to_string())).collect();
    let mut mismatched_key = None;
    let mut expected_get_all = Vec::new();
    let mut actual_get_all = Vec::new();

    for key in KEYS {
        let exp = get_all(&input_pairs, key);
        let act = get_all(&replay.decoded_entries, key);
        if exp != act {
            mismatched_key = Some(key.to_string());
            expected_get_all = exp.into_iter().map(String::from).collect();
            actual_get_all = act.into_iter().map(String::from).collect();
            break;
        }
    }

    WordWitness {
        entries: word.to_vec(),
        serialized: replay.serialized.clone(),
        decoded_entries: replay.decoded_entries.clone(),
        mismatched_key,
        expected_get_all,
        actual_get_all,
    }
}

// ---------------------------------------------------------------------------
// StudyCase construction
// ---------------------------------------------------------------------------

fn build_case(
    codec: &FieldsCodecIr,
    proof: Option<&CodecProof>,
    has_base: bool,
    base_match: Option<&CodecProof>,
    array_promo_proof: &CodecProof,
    ordered_pairs_proof: &CodecProof,
    used_ids: &mut BTreeSet<String>,
) -> StudyCase {
    let base_id = format!("fields:{}:{:05}:{:04}", codec.path, codec.encoder_site.line, codec.encoder_site.column);
    let mut id = base_id.clone();
    let mut suffix = 2usize;
    while !used_ids.insert(id.clone()) {
        id = format!("{base_id}-{suffix}");
        suffix += 1;
    }

    let mut sites = vec![codec.encoder_site.clone(), codec.decoder_site.clone()];
    sites.extend(codec.guard_site.clone());

    let mut assumptions = vec![
        format!(
            "String-valued {} entries over alphabet {{pet, tag}} x {{dog, cat}}, lengths 0..=4 (341 sequences).",
            codec.container.as_str()
        ),
        "Plain string keys (no numeric index keys, prototype keys, or File/Blob payloads).".to_string(),
        "JSON serialization round-trip preserves plain object insertion order and array order.".to_string(),
    ];
    if codec.filters_string_only {
        assumptions.push("Encoder filters for string values (`typeof value === 'string'`); Files/Blobs are excluded.".to_string());
    }

    let alternatives = build_alternatives(codec.container, array_promo_proof, ordered_pairs_proof);
    let title = format!("{} codec fidelity in {} ({}:{})", codec.container.as_str(), codec.name, codec.path, codec.encoder_site.line);
    let scope = format!("{} round-trip · 341 finite words (lengths 0..=4 over {{pet, tag}} x {{dog, cat}})", codec.container.as_str());

    let Some(proof) = proof else {
        let mut reasons = Vec::new();
        if codec.encoder_strategy == EncoderStrategy::Unknown {
            reasons.push(codec.encoder_note.clone().unwrap_or_else(|| "encoder uses unmodeled logic".to_string()));
        }
        if codec.decoder_strategy == DecoderStrategy::Unknown {
            reasons.push(codec.decoder_note.clone().unwrap_or_else(|| "decoder uses unmodeled logic".to_string()));
        }
        let reason_text = reasons.join("; ");
        return StudyCase {
            study: "fields".to_string(),
            id,
            title,
            headline: format!("Codec fidelity is unknown: {reason_text}"),
            status: StudyStatus::Unknown,
            scope,
            assumptions,
            source_digests: codec.source_digests.clone(),
            sites,
            summary_metrics: vec![
                ("Container".to_string(), codec.container.as_str().to_string()),
                ("Encoder".to_string(), encoder_label(codec.encoder_strategy).to_string()),
                ("Decoder".to_string(), decoder_label(codec.decoder_strategy).to_string()),
            ],
            input: "pet=dog, pet=cat".to_string(),
            observations: vec![format!("Abstained because {reason_text}.")],
            alternatives,
            interactive: None,
            coverage: "unknown — opaque or File/Blob-only codec outside finite string model".to_string(),
            unknown_reason: Some(reason_text),
        };
    };

    let status = if proof.repeated_key_getall_lost > 0 || proof.unique_key_lost > 0 {
        StudyStatus::Witness
    } else {
        StudyStatus::ExhaustiveWithinScope
    };

    let diff_note = build_diff_note(has_base, base_match, proof);
    let headline = build_headline(codec, proof, diff_note.as_ref());

    let mut summary_metrics = vec![
        ("Repeated-key getAll loss".to_string(), format!("{} / {}", proof.repeated_key_getall_lost, proof.repeated_key_total)),
        ("Unique-key controls".to_string(), format!("{} / {} loss", proof.unique_key_lost, proof.unique_key_total)),
        ("Identical duplicate loss".to_string(), format!("{} / {}", proof.identical_dup_lost, proof.identical_dup_total)),
        ("Whole-sequence order preserved".to_string(), format!("{} / {}", proof.whole_sequence_preserved, proof.total_words)),
    ];
    if let Some(dn) = &diff_note {
        summary_metrics.push(("Diff vs base".to_string(), dn.metric.clone()));
    }

    let (input, observations) = build_observations(codec, proof, diff_note.as_ref());
    let interactive = build_interactive(codec);

    let coverage = if status == StudyStatus::Witness {
        format!(
            "exhaustive over all {} sequences (lengths 0..=4): {}/{} repeated-key sequences lose values under getAll",
            proof.total_words, proof.repeated_key_getall_lost, proof.repeated_key_total
        )
    } else if proof.order_only_reordered > 0 {
        format!(
            "exhaustive over all {} sequences (lengths 0..=4): 0/{} getAll loss; {}/{} exact order ({} interleaved sequences reordered)",
            proof.total_words, proof.repeated_key_total, proof.whole_sequence_preserved, proof.total_words, proof.order_only_reordered
        )
    } else {
        format!(
            "exhaustive over all {} sequences (lengths 0..=4): 0/{} getAll loss and {}/{} exact sequence order preserved",
            proof.total_words, proof.repeated_key_total, proof.whole_sequence_preserved, proof.total_words
        )
    };

    StudyCase {
        study: "fields".to_string(),
        id,
        title,
        headline,
        status,
        scope,
        assumptions,
        source_digests: codec.source_digests.clone(),
        sites,
        summary_metrics,
        input,
        observations,
        alternatives,
        interactive: Some(interactive),
        coverage,
        unknown_reason: None,
    }
}

struct DiffNote {
    is_regression: bool,
    metric: String,
    observation: String,
}

fn build_diff_note(has_base: bool, base_match: Option<&CodecProof>, head_proof: &CodecProof) -> Option<DiffNote> {
    if !has_base {
        return None;
    }
    let Some(base_proof) = base_match else {
        if head_proof.repeated_key_getall_lost > 0 {
            return Some(DiffNote {
                is_regression: true,
                metric: format!("new lossy codec ({}/{} getAll loss)", head_proof.repeated_key_getall_lost, head_proof.repeated_key_total),
                observation: format!(
                    "New codec in head loses values on {}/{} repeated-key sequences under getAll.",
                    head_proof.repeated_key_getall_lost, head_proof.repeated_key_total
                ),
            });
        }
        return None;
    };

    if base_proof.repeated_key_getall_lost < head_proof.repeated_key_getall_lost {
        return Some(DiffNote {
            is_regression: true,
            metric: format!(
                "regression: {}/{} -> {}/{} getAll loss",
                base_proof.repeated_key_getall_lost,
                base_proof.repeated_key_total,
                head_proof.repeated_key_getall_lost,
                head_proof.repeated_key_total
            ),
            observation: format!(
                "Regression vs base: repeated-key getAll loss increased from {}/{} to {}/{}.",
                base_proof.repeated_key_getall_lost,
                base_proof.repeated_key_total,
                head_proof.repeated_key_getall_lost,
                head_proof.repeated_key_total
            ),
        });
    }

    if base_proof.repeated_key_getall_lost > head_proof.repeated_key_getall_lost {
        return Some(DiffNote {
            is_regression: false,
            metric: format!(
                "fixed: {}/{} -> {}/{} getAll loss",
                base_proof.repeated_key_getall_lost,
                base_proof.repeated_key_total,
                head_proof.repeated_key_getall_lost,
                head_proof.repeated_key_total
            ),
            observation: format!(
                "Fixed vs base: repeated-key getAll loss dropped from {}/{} to {}/{}.",
                base_proof.repeated_key_getall_lost,
                base_proof.repeated_key_total,
                head_proof.repeated_key_getall_lost,
                head_proof.repeated_key_total
            ),
        });
    }

    if base_proof.whole_sequence_preserved > head_proof.whole_sequence_preserved {
        return Some(DiffNote {
            is_regression: false,
            metric: format!(
                "order relaxed: {}/{} -> {}/{} exact order",
                base_proof.whole_sequence_preserved, base_proof.total_words, head_proof.whole_sequence_preserved, head_proof.total_words
            ),
            observation: format!(
                "Order preservation vs base changed from {}/{} to {}/{} exact sequences (getAll remains 0/{} loss).",
                base_proof.whole_sequence_preserved,
                base_proof.total_words,
                head_proof.whole_sequence_preserved,
                head_proof.total_words,
                head_proof.repeated_key_total
            ),
        });
    }

    Some(DiffNote {
        is_regression: false,
        metric: "unchanged".to_string(),
        observation: "Codec fidelity is unchanged relative to base.".to_string(),
    })
}

fn build_headline(codec: &FieldsCodecIr, proof: &CodecProof, diff_note: Option<&DiffNote>) -> String {
    if let Some(dn) = diff_note
        && dn.is_regression
    {
        return format!(
            "Regression: {}/{} repeated-key {} sequences lose values under getAll ({})",
            proof.repeated_key_getall_lost,
            proof.repeated_key_total,
            codec.container.as_str(),
            dn.metric
        );
    }
    if proof.repeated_key_getall_lost > 0 {
        format!(
            "{}/{} repeated-key {} sequences lose values under getAll ({} + {})",
            proof.repeated_key_getall_lost,
            proof.repeated_key_total,
            codec.container.as_str(),
            encoder_label(codec.encoder_strategy),
            decoder_label(codec.decoder_strategy)
        )
    } else if proof.order_only_reordered > 0 {
        format!(
            "0/{} repeated-key getAll loss; {}/{} exact whole-sequence order preserved ({} interleaved sequences reordered)",
            proof.repeated_key_total, proof.whole_sequence_preserved, proof.total_words, proof.order_only_reordered
        )
    } else {
        format!(
            "0/{} repeated-key getAll loss and {}/{} exact whole-sequence order preserved",
            proof.repeated_key_total, proof.whole_sequence_preserved, proof.total_words
        )
    }
}

fn build_observations(codec: &FieldsCodecIr, proof: &CodecProof, diff_note: Option<&DiffNote>) -> (String, Vec<String>) {
    let mut obs = Vec::new();
    let input = if let Some(w) = &proof.shortest_getall_witness {
        let input_str = format_word(&w.entries);
        if let Some(key) = &w.mismatched_key {
            obs.push(format!(
                "Shortest getAll witness: {input_str} serializes to {} -> getAll('{key}') = {} instead of {}.",
                w.serialized,
                format_string_vec(&w.actual_get_all),
                format_string_vec(&w.expected_get_all),
            ));
        } else {
            obs.push(format!(
                "Shortest getAll witness: {input_str} serializes to {} -> decoded {}.",
                w.serialized,
                format_pairs(&w.decoded_entries)
            ));
        }
        if let Some(dup) = &proof.shortest_identical_dup_witness
            && let Some(key) = &dup.mismatched_key
        {
            obs.push(format!(
                "Identical duplicates also lose occurrences ({}/{}): {} -> getAll('{key}') = {} instead of {}.",
                proof.identical_dup_lost,
                proof.identical_dup_total,
                format_word(&dup.entries),
                format_string_vec(&dup.actual_get_all),
                format_string_vec(&dup.expected_get_all),
            ));
        }
        obs.push(format!(
            "Unique-key controls pass ({}/{} loss), masking the bug unless a key repeats.",
            proof.unique_key_lost, proof.unique_key_total
        ));
        input_str
    } else if let Some(w) = &proof.shortest_order_witness {
        let input_str = format_word(&w.entries);
        obs.push(format!(
            "All {}/{} repeated-key sequences and {}/{} unique-key controls preserve per-key getAll(key) values in order.",
            proof.repeated_key_total, proof.repeated_key_total, proof.unique_key_total, proof.unique_key_total
        ));
        obs.push(format!(
            "Global iteration-order note: {}/{} interleaved sequences reorder across keys ({} -> {}). Use ordered [key, value] pairs if cross-key iteration order matters.",
            proof.order_only_reordered,
            proof.total_words,
            input_str,
            format_pairs(&w.decoded_entries)
        ));
        input_str
    } else {
        obs.push(format!(
            "All {}/{} sequences preserve per-key getAll(key) values, identical duplicates ({}/{}), and exact cross-key iteration order.",
            proof.total_words, proof.total_words, proof.identical_dup_total, proof.identical_dup_total
        ));
        "pet=dog, tag=dog, pet=cat".to_string()
    };

    if let Some(note) = &codec.encoder_note {
        obs.push(format!("Encoder detail: {note}."));
    }
    if let Some(note) = &codec.decoder_note {
        obs.push(format!("Decoder detail: {note}."));
    }
    if let Some(dn) = diff_note {
        obs.push(dn.observation.clone());
    }

    (input, obs)
}

fn build_alternatives(container: ContainerKind, array_promo: &CodecProof, ordered_pairs: &CodecProof) -> Vec<StudyAlternative> {
    let ctor = container.as_str();
    let array_code = format!(
        "// Encoder (scalar-to-array promotion)\n\
const entries: Record<string, string | Array<string>> = {{}}\n\
v.forEach((value, key) => {{\n\
  const entry = entries[key]\n\
  if (entry !== undefined) {{\n\
    if (Array.isArray(entry)) entry.push(value)\n\
    else entries[key] = [entry, value]\n\
  }} else {{\n\
    entries[key] = value\n\
  }}\n\
}})\n\
// Decoder (flatten array values)\n\
const out = new {ctor}()\n\
Object.entries(v).forEach(([key, value]) => {{\n\
  if (Array.isArray(value)) value.forEach((item) => out.append(key, item))\n\
  else out.append(key, value)\n\
}})"
    );

    let pairs_code = format!(
        "// Encoder (ordered [key, value] pairs)\n\
const encode = (v: {ctor}) => Array.from(v.entries())\n\
// Decoder (sequential append)\n\
const decode = (pairs: Array<[string, string]>) => {{\n\
  const out = new {ctor}()\n\
  for (const [key, value] of pairs) out.append(key, value)\n\
  return out\n\
}}"
    );

    vec![
        StudyAlternative {
            id: "array-promotion".to_string(),
            label: "Array promotion (per-key getAll)".to_string(),
            summary: format!(
                "Promotes repeated keys to arrays on encode and flattens arrays on decode; preserves 100% of per-key getAll values ({}/{} loss) while grouping interleaved keys ({}/{} exact order).",
                array_promo.repeated_key_getall_lost,
                array_promo.repeated_key_total,
                array_promo.whole_sequence_preserved,
                array_promo.total_words
            ),
            outcome: vec![
                format!("Repeated-key getAll loss: {} / {}", array_promo.repeated_key_getall_lost, array_promo.repeated_key_total),
                format!("Unique-key controls: {} / {} loss", array_promo.unique_key_lost, array_promo.unique_key_total),
                format!("Identical duplicate loss: {} / {}", array_promo.identical_dup_lost, array_promo.identical_dup_total),
                format!(
                    "Whole-sequence order preserved: {} / {} ({} interleaved reordered)",
                    array_promo.whole_sequence_preserved, array_promo.total_words, array_promo.order_only_reordered
                ),
            ],
            code: Some(array_code),
            highlight: Some(format!("0/{} getAll loss", array_promo.repeated_key_total)),
            breaks: false,
        },
        StudyAlternative {
            id: "ordered-pairs".to_string(),
            label: "Ordered pairs (exact sequence order)".to_string(),
            summary: format!(
                "Serializes as an ordered [key, value][] array and appends each tuple in sequence; preserves both getAll ({}/{} loss) and full cross-key iteration order ({}/{}).",
                ordered_pairs.repeated_key_getall_lost,
                ordered_pairs.repeated_key_total,
                ordered_pairs.whole_sequence_preserved,
                ordered_pairs.total_words
            ),
            outcome: vec![
                format!("Repeated-key getAll loss: {} / {}", ordered_pairs.repeated_key_getall_lost, ordered_pairs.repeated_key_total),
                format!("Unique-key controls: {} / {} loss", ordered_pairs.unique_key_lost, ordered_pairs.unique_key_total),
                format!("Identical duplicate loss: {} / {}", ordered_pairs.identical_dup_lost, ordered_pairs.identical_dup_total),
                format!("Whole-sequence order preserved: {} / {}", ordered_pairs.whole_sequence_preserved, ordered_pairs.total_words),
            ],
            code: Some(pairs_code),
            highlight: Some(format!("{}/{} exact order", ordered_pairs.whole_sequence_preserved, ordered_pairs.total_words)),
            breaks: false,
        },
    ]
}

#[derive(Serialize)]
struct CodecEvalView {
    id: &'static str,
    label: String,
    serialized: String,
    decoded_entries: Vec<[String; 2]>,
    decoded_get_all: BTreeMap<String, Vec<String>>,
    get_all_ok: bool,
    order_ok: bool,
}

#[derive(Serialize)]
struct SequenceLabView {
    id: &'static str,
    label: String,
    input_entries: Vec<[String; 2]>,
    input_get_all: BTreeMap<String, Vec<String>>,
    codecs: Vec<CodecEvalView>,
}

fn build_interactive(codec: &FieldsCodecIr) -> Value {
    let presets: &[(&str, &[(&str, &str)])] = &[
        ("distinct-repeat", &[("pet", "dog"), ("pet", "cat")]),
        ("identical-dup", &[("pet", "dog"), ("pet", "dog")]),
        ("interleaved", &[("pet", "dog"), ("tag", "dog"), ("pet", "cat")]),
        ("unique-control", &[("pet", "dog"), ("tag", "cat")]),
        ("four-interleaved", &[("pet", "dog"), ("tag", "cat"), ("pet", "cat"), ("tag", "dog")]),
    ];

    let mut sequences = Vec::with_capacity(presets.len());
    for &(seq_id, raw_pairs) in presets {
        let word = tag_occurrences(raw_pairs.to_vec());
        let input_pairs: Vec<(String, String)> = word.iter().map(|e| (e.key.to_string(), e.value.to_string())).collect();

        let current_eval = eval_view(
            "current",
            format!("Current ({})", encoder_short(codec.encoder_strategy)),
            &replay_word(&word, codec.encoder_strategy, codec.decoder_strategy),
        );
        let promo_eval = eval_view(
            "array-promotion",
            "Array promotion".to_string(),
            &replay_word(&word, EncoderStrategy::ArrayPromotionRecord, DecoderStrategy::RecordArrayFlattenAppend),
        );
        let pairs_eval = eval_view(
            "ordered-pairs",
            "Ordered pairs".to_string(),
            &replay_word(&word, EncoderStrategy::OrderedPairs, DecoderStrategy::PairsAppend),
        );

        sequences.push(SequenceLabView {
            id: seq_id,
            label: format_word(&word),
            input_entries: input_pairs.iter().map(|(k, v)| [k.clone(), v.clone()]).collect(),
            input_get_all: collect_get_all_map(&input_pairs),
            codecs: vec![current_eval, promo_eval, pairs_eval],
        });
    }

    json!({
        "kind": "fields",
        "container": codec.container.as_str(),
        "sequences": sequences,
    })
}

fn eval_view(id: &'static str, label: String, replay: &ReplayResult) -> CodecEvalView {
    CodecEvalView {
        id,
        label,
        serialized: replay.serialized.clone(),
        decoded_entries: replay.decoded_entries.iter().map(|(k, v)| [k.clone(), v.clone()]).collect(),
        decoded_get_all: collect_get_all_map(&replay.decoded_entries),
        get_all_ok: replay.get_all_preserved,
        order_ok: replay.whole_sequence_preserved,
    }
}

fn collect_get_all_map(entries: &[(String, String)]) -> BTreeMap<String, Vec<String>> {
    let mut map: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (k, v) in entries {
        map.entry(k.clone()).or_default().push(v.clone());
    }
    map
}

fn format_word(word: &[WordEntry]) -> String {
    if word.is_empty() {
        return "(empty)".to_string();
    }
    word.iter().map(|e| format!("{}={}", e.key, e.value)).collect::<Vec<_>>().join(", ")
}

fn format_pairs(pairs: &[(String, String)]) -> String {
    if pairs.is_empty() {
        return "(empty)".to_string();
    }
    pairs.iter().map(|(k, v)| format!("{k}={v}")).collect::<Vec<_>>().join(", ")
}

fn format_string_vec(items: &[String]) -> String {
    let inner = items.iter().map(|s| format!("'{s}'")).collect::<Vec<_>>().join(", ");
    format!("[{inner}]")
}

fn encoder_label(strategy: EncoderStrategy) -> &'static str {
    match strategy {
        EncoderStrategy::LastWriteRecord => "last-write record",
        EncoderStrategy::FirstWriteRecord => "first-write record",
        EncoderStrategy::ArrayPromotionRecord => "array-promotion record",
        EncoderStrategy::OrderedPairs => "ordered pairs",
        EncoderStrategy::Unknown => "unknown",
    }
}

fn encoder_short(strategy: EncoderStrategy) -> &'static str {
    match strategy {
        EncoderStrategy::LastWriteRecord => "last-write",
        EncoderStrategy::FirstWriteRecord => "first-write",
        EncoderStrategy::ArrayPromotionRecord => "array-promotion",
        EncoderStrategy::OrderedPairs => "ordered-pairs",
        EncoderStrategy::Unknown => "unknown",
    }
}

fn decoder_label(strategy: DecoderStrategy) -> &'static str {
    match strategy {
        DecoderStrategy::RecordSingleAppend => "single-append decoder",
        DecoderStrategy::RecordArrayFlattenAppend => "array-flatten append decoder",
        DecoderStrategy::RecordArrayFlattenSet => "array-flatten set decoder",
        DecoderStrategy::PairsAppend => "pairs append decoder",
        DecoderStrategy::PairsSet => "pairs set decoder",
        DecoderStrategy::UrlSearchParamsInit => "URLSearchParams(init) decoder",
        DecoderStrategy::Unknown => "unknown",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn enumerates_exact_341_words_with_exact_partition_counts() {
        let words = enumerate_words();
        assert_eq!(words.len(), 341);

        let last_write = prove_pair(&words, EncoderStrategy::LastWriteRecord, DecoderStrategy::RecordSingleAppend);
        assert_eq!(last_write.repeated_key_total, 328);
        assert_eq!(last_write.repeated_key_getall_lost, 328);
        assert_eq!(last_write.unique_key_total, 13);
        assert_eq!(last_write.unique_key_lost, 0);
        assert_eq!(last_write.identical_dup_total, 4);
        assert_eq!(last_write.identical_dup_lost, 4);
        assert_eq!(last_write.whole_sequence_preserved, 13);
        assert_eq!(last_write.order_only_reordered, 0);

        let first_write = prove_pair(&words, EncoderStrategy::FirstWriteRecord, DecoderStrategy::RecordSingleAppend);
        assert_eq!(first_write.repeated_key_getall_lost, 328);
        assert_eq!(first_write.unique_key_lost, 0);
        assert_eq!(first_write.identical_dup_lost, 4);
        assert_eq!(first_write.whole_sequence_preserved, 13);

        let promo = prove_pair(&words, EncoderStrategy::ArrayPromotionRecord, DecoderStrategy::RecordArrayFlattenAppend);
        assert_eq!(promo.repeated_key_getall_lost, 0);
        assert_eq!(promo.unique_key_lost, 0);
        assert_eq!(promo.identical_dup_lost, 0);
        assert_eq!(promo.whole_sequence_preserved, 197);
        assert_eq!(promo.order_only_reordered, 144);
        let order_w = promo.shortest_order_witness.as_ref().expect("interleaved witness");
        assert_eq!(format_word(&order_w.entries), "pet=dog, tag=dog, pet=cat");
        assert_eq!(format_pairs(&order_w.decoded_entries), "pet=dog, pet=cat, tag=dog");

        let pairs = prove_pair(&words, EncoderStrategy::OrderedPairs, DecoderStrategy::PairsAppend);
        assert_eq!(pairs.repeated_key_getall_lost, 0);
        assert_eq!(pairs.unique_key_lost, 0);
        assert_eq!(pairs.identical_dup_lost, 0);
        assert_eq!(pairs.whole_sequence_preserved, 341);
        assert_eq!(pairs.order_only_reordered, 0);
    }

    #[test]
    fn decoder_set_bug_loses_all_repeated_keys_even_with_ordered_pairs() {
        let words = enumerate_words();
        let pairs_set = prove_pair(&words, EncoderStrategy::OrderedPairs, DecoderStrategy::PairsSet);
        assert_eq!(pairs_set.repeated_key_getall_lost, 328);
        assert_eq!(pairs_set.unique_key_lost, 0);
        assert_eq!(pairs_set.identical_dup_lost, 4);

        let promo_set = prove_pair(&words, EncoderStrategy::ArrayPromotionRecord, DecoderStrategy::RecordArrayFlattenSet);
        assert_eq!(promo_set.repeated_key_getall_lost, 328);
        assert_eq!(promo_set.unique_key_lost, 0);
    }
}
