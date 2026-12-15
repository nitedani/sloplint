//! Round-trip one metric through the Fetch quoted-string collector used by Server Timing.

use super::{StudyCase, StudySite, StudyStatus, word_flow};
use crate::model::Program;
use serde::Serialize;
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Encoder {
    None,
    GlobalQuoteAndBackslash,
    NonGlobalQuoteAndBackslash,
    QuoteOnly,
    BackslashOnly,
    Opaque,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Branch {
    pub encoder: Encoder,
    pub with_duration: bool,
    pub omit_empty: bool,
    pub prefix: String,
}

pub(crate) struct Emitter {
    pub id: String,
    pub source_digests: Vec<(String, String)>,
    pub sites: Vec<StudySite>,
    pub branches: Vec<Branch>,
}

fn collect(quoted: &str) -> String {
    #[derive(Clone, Copy)]
    enum State {
        Start,
        QuotedContent,
        EscapedChar,
        Closed,
    }
    use State::*;
    let mut state = Start;
    let mut value = String::new();
    for ch in quoted.chars() {
        state = match (state, ch) {
            (Start, '"') => QuotedContent,
            (Start, _) | (Closed, _) => break,
            (QuotedContent, '"') => Closed,
            (QuotedContent, '\\') => EscapedChar,
            (QuotedContent | EscapedChar, _) => {
                value.push(ch);
                QuotedContent
            }
        };
    }
    if matches!(state, EscapedChar) {
        value.push('\\');
    }
    value
}

fn serialize(branch: &Branch, description: &str) -> String {
    let mut header = branch.prefix.clone();
    if description.is_empty() && branch.omit_empty {
        return header;
    }
    header.push_str(";desc=\"");
    let mut escaped = false;
    for ch in description.chars() {
        let escape = match branch.encoder {
            Encoder::None => false,
            Encoder::GlobalQuoteAndBackslash => matches!(ch, '"' | '\\'),
            Encoder::NonGlobalQuoteAndBackslash => !escaped && matches!(ch, '"' | '\\'),
            Encoder::QuoteOnly => ch == '"',
            Encoder::BackslashOnly => ch == '\\',
            Encoder::Opaque => unreachable!(),
        };
        if escape {
            header.push('\\');
            escaped = true;
        }
        header.push(ch);
    }
    header.push('"');
    header
}

#[derive(Serialize)]
struct Witness {
    description: String,
    with_duration: bool,
    header: String,
    parsed: String,
}

#[derive(Default, Serialize)]
struct Proof {
    total_cases: usize,
    failures: usize,
    failures_by_overload: [usize; 2],
    witness: Option<Witness>,
}

fn prove(branches: &[Branch]) -> Option<Proof> {
    if branches.is_empty() || branches.iter().any(|b| b.encoder == Encoder::Opaque) {
        return None;
    }
    let mut proof = Proof::default();
    let alphabet = ['"', '\\', 'a', ';'];
    for len in 0..=5 {
        for word in 0..4usize.pow(len) {
            let description: String = (0..len).rev().map(|pos| alphabet[(word >> (2 * pos)) & 3]).collect();
            for branch in branches {
                let header = serialize(branch, &description);
                let parsed = header.split_once(";desc=").map_or_else(String::new, |(_, quoted)| collect(quoted));
                proof.total_cases += 1;
                if parsed != description {
                    proof.failures += 1;
                    proof.failures_by_overload[usize::from(branch.with_duration)] += 1;
                    proof.witness.get_or_insert_with(|| Witness {
                        description: description.clone(),
                        with_duration: branch.with_duration,
                        header,
                        parsed,
                    });
                }
            }
        }
    }
    Some(proof)
}

fn study(emitter: Emitter, proof: Option<&Proof>, base: Option<usize>) -> StudyCase {
    let mut case = StudyCase {
        study: "metric-quoting".into(),
        id: emitter.id,
        title: "Server-Timing description fidelity".into(),
        headline: String::new(),
        status: StudyStatus::Unknown,
        scope: "One metric per header, descriptions of length 0–5 over double quote, backslash, a and semicolon".into(),
        assumptions: vec![
            "Standard string, array and HTTP header methods, with emission enabled.".into(),
            "Middleware shares the request context and preserves the metric buffer.".into(),
        ],
        source_digests: emitter.source_digests,
        sites: emitter.sites,
        summary_metrics: vec![],
        input: String::new(),
        observations: vec![],
        alternatives: vec![],
        interactive: None,
        coverage: String::new(),
        unknown_reason: None,
    };
    let Some(proof) = proof else {
        case.unknown_reason = Some("Could not verify an unrestricted description and its complete path to Server-Timing.".into());
        return case;
    };
    let mut data = serde_json::json!(proof);
    if let Some(previous) = base {
        data["diff_contrast"] = serde_json::json!({"base_failures": previous, "head_failures": proof.failures});
    }
    case.interactive = Some(data);
    case.coverage = format!("{} / {} descriptions change during parsing", proof.failures, proof.total_cases);
    case.headline = format!("Server-Timing: {}", case.coverage);
    case.status = StudyStatus::ExhaustiveWithinScope;
    if let Some(w) = &proof.witness {
        case.status = StudyStatus::Witness;
        case.input = format!("description {:?}", w.description);
        case.observations.push(format!("Server-Timing: {} parses as description {:?}", w.header, w.parsed));
    }
    case
}

pub fn run(program: &Program, before: Option<&Program>) -> Vec<StudyCase> {
    let mut cache = BTreeMap::new();
    let mut base = BTreeMap::new();
    for emitter in before.into_iter().flat_map(word_flow::metrics) {
        if let Some(proof) = cache.entry(emitter.branches.clone()).or_insert_with(|| prove(&emitter.branches)) {
            base.insert(emitter.id, proof.failures);
        }
    }
    word_flow::metrics(program)
        .into_iter()
        .map(|emitter| {
            let previous = base.get(&emitter.id).copied();
            let proof = cache.entry(emitter.branches.clone()).or_insert_with(|| prove(&emitter.branches));
            study(emitter, proof.as_ref(), previous)
        })
        .collect()
}
