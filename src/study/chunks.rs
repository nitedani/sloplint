//! Exhaustive UTF-8 chunk-boundary partition analysis.

#[path = "utf8.rs"]
pub mod utf8;

use crate::front::study_chunks::{ChunkReaderSite, DecodeKind, extract_program};
use crate::model::Program;
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use serde_json::{Map, Value, json};
use utf8::{JSON_LINE_FIXTURE, PartitionAnalysis, TEXT_STREAM_FIXTURE, analyze_fixture};

const MAX_CASES: usize = 32;

pub fn run(head: &Program, _base: Option<&Program>) -> Vec<StudyCase> {
    let sites = extract_program(head);
    let mut json_analysis: Option<PartitionAnalysis> = None;
    let mut text_analysis: Option<PartitionAnalysis> = None;
    let mut cases = Vec::new();

    for site in sites.into_iter().filter(|s| !s.has_persistent_decoder).take(MAX_CASES) {
        let analysis = if site.expects_json {
            json_analysis.get_or_insert_with(|| analyze_fixture(JSON_LINE_FIXTURE, true))
        } else {
            text_analysis.get_or_insert_with(|| analyze_fixture(TEXT_STREAM_FIXTURE, false))
        };
        cases.push(build_case(&site, analysis));
    }

    cases
}

fn build_case(site: &ChunkReaderSite, analysis: &PartitionAnalysis) -> StudyCase {
    let bad_cuts_str = format_cuts(&analysis.bad_cuts);
    let default_cut = analysis.bad_cuts.first().copied().unwrap_or(1);
    let default_cut_key = default_cut.to_string();
    let split_witness = analysis.single_cuts.get(&default_cut_key);

    let headline = if site.expects_json {
        format!(
            "Your JSON parsed cleanly {} times and silently changed the string in {} of them",
            analysis.parsed_valid_json, analysis.changed
        )
    } else {
        format!(
            "{} of {} chunk splits of \"{}\" silently replace characters with U+FFFD",
            analysis.changed, analysis.total, TEXT_STREAM_FIXTURE
        )
    };

    let summary_metrics = if site.expects_json {
        vec![
            ("Partitions".to_string(), analysis.total.to_string()),
            ("Parsed valid JSON".to_string(), analysis.parsed_valid_json.to_string()),
            ("Identical".to_string(), analysis.identical.to_string()),
            ("Silently changed".to_string(), analysis.changed.to_string()),
        ]
    } else {
        vec![
            ("Partitions".to_string(), analysis.total.to_string()),
            ("Identical".to_string(), analysis.identical.to_string()),
            ("Silently changed".to_string(), analysis.changed.to_string()),
            ("Corrupting single cuts".to_string(), bad_cuts_str.clone()),
        ]
    };

    let mut assumptions = vec![
        "Valid UTF-8 bytes delivered across arbitrary chunk boundaries (1..N bytes per chunk).".to_string(),
        "Each chunk decode flushes incomplete trailing multibyte bytes as U+FFFD without preserving carry state.".to_string(),
    ];
    if site.expects_json {
        assumptions.push("Line splitting and JSON.parse observe the string produced by per-chunk decoding.".to_string());
    }

    let one_read_display = format_visible(&analysis.single_read);
    let split_display = split_witness.map(|s| format_visible(&s.decoded)).unwrap_or_else(|| one_read_display.clone());

    let mut observations = vec![
        format!("Single-cut boundaries that corrupt the output alone: after bytes {bad_cuts_str}."),
        format!("One read yields {one_read_display}; splitting after byte {default_cut} yields {split_display}."),
    ];
    if site.expects_json {
        observations.push(format!(
            "All {} partitions still parse as valid JSON because replacement characters stay inside the string literal.",
            analysis.parsed_valid_json
        ));
    }
    observations.push(format!(
        "A persistent streaming UTF-8 decoder carries at most {} pending bytes across cuts and preserves all {} of {} partitions.",
        analysis.max_pending_bytes, analysis.persistent_preserved, analysis.total
    ));

    let alternatives = build_alternatives(site, analysis, default_cut, &one_read_display, &split_display);
    let interactive = build_interactive(site, analysis, default_cut);

    let scope = if site.expects_json {
        "chunked UTF-8 decode · line-buffered JSON reader · 9-byte fixture"
    } else if site.has_line_split {
        "chunked UTF-8 decode · line-buffered text reader · 6-byte fixture"
    } else {
        "chunked UTF-8 decode · byte stream writer · 6-byte fixture"
    };

    let input = if site.expects_json {
        format!("{} ({} bytes)", format_visible(JSON_LINE_FIXTURE), analysis.bytes.len())
    } else {
        format!("{} ({} bytes)", format_visible(TEXT_STREAM_FIXTURE), analysis.bytes.len())
    };

    StudyCase {
        study: "chunks".to_string(),
        id: format!("chunks:{}:{:05}:{:04}", site.path, site.line, site.column),
        title: format!("Per-chunk UTF-8 decode in {} ({}:{})", site.function_name, site.path, site.line),
        headline,
        status: if analysis.changed > 0 { StudyStatus::Witness } else { StudyStatus::ExhaustiveWithinScope },
        scope: scope.to_string(),
        assumptions,
        source_digests: vec![(site.path.clone(), site.source_digest.clone())],
        sites: vec![StudySite {
            path: site.path.clone(),
            line: site.line,
            column: site.column,
            label: decode_kind_label(site.decode_kind).to_string(),
            excerpt: site.decode_snippet.clone(),
        }],
        summary_metrics,
        input,
        observations,
        alternatives,
        interactive: Some(interactive),
        coverage: format!(
            "exhaustive over all {} partitions of the {}-byte fixture ({} distinct outputs)",
            analysis.total,
            analysis.bytes.len(),
            analysis.distinct_outputs
        ),
        unknown_reason: None,
    }
}

fn build_alternatives(
    site: &ChunkReaderSite,
    analysis: &PartitionAnalysis,
    default_cut: usize,
    one_read_display: &str,
    split_display: &str,
) -> Vec<StudyAlternative> {
    let mut one_read_outcome = vec![format!("Decoded: {one_read_display}")];
    if site.expects_json {
        one_read_outcome.push("JSON.parse succeeds with original string".to_string());
    }

    let mut split_outcome = vec![format!("Decoded: {split_display}")];
    if site.expects_json {
        split_outcome.push("JSON.parse succeeds with silently altered string value".to_string());
    } else {
        split_outcome.push("Multibyte scalar replaced with U+FFFD characters".to_string());
    }

    vec![
        StudyAlternative {
            id: "one-read".to_string(),
            label: "One read".to_string(),
            summary: "All bytes arrive in a single chunk with no split boundaries.".to_string(),
            outcome: one_read_outcome,
            code: Some(site.decode_snippet.clone()),
            highlight: Some("0 cuts".to_string()),
            breaks: false,
        },
        StudyAlternative {
            id: format!("split-after-{default_cut}"),
            label: format!("Split after byte {default_cut}"),
            summary: format!("A chunk boundary splits a multibyte UTF-8 scalar after byte {default_cut}."),
            outcome: split_outcome,
            code: Some(site.decode_snippet.clone()),
            highlight: Some(format!("after byte {default_cut}")),
            breaks: true,
        },
        StudyAlternative {
            id: "persistent-decoder".to_string(),
            label: "Persistent StringDecoder / TextDecoder({ stream: true })".to_string(),
            summary: format!(
                "Carries up to {} incomplete UTF-8 bytes across chunk boundaries and flushes once at EOF.",
                analysis.max_pending_bytes
            ),
            outcome: vec![
                format!(
                    "All {} of {} partitions match single-read output ({} changed)",
                    analysis.persistent_preserved,
                    analysis.total,
                    analysis.total - analysis.persistent_preserved
                ),
                format!("Decoded: {one_read_display}"),
            ],
            code: Some(persistent_fix_example(site.decode_kind).to_string()),
            highlight: Some(format!("at most {} pending bytes", analysis.max_pending_bytes)),
            breaks: false,
        },
    ]
}

fn build_interactive(site: &ChunkReaderSite, analysis: &PartitionAnalysis, default_cut: usize) -> Value {
    let mut splits = Map::new();
    for (cut, outcome) in &analysis.single_cuts {
        splits.insert(
            cut.clone(),
            json!({
                "decoded": outcome.decoded,
                "json_valid": outcome.json_valid,
                "changed": outcome.changed,
            }),
        );
    }

    json!({
        "kind": "chunks",
        "bytes": analysis.bytes,
        "bad_cuts": analysis.bad_cuts,
        "default_cuts": [default_cut],
        "single_read": analysis.single_read,
        "expect_json": site.expects_json,
        "splits": splits,
    })
}

fn decode_kind_label(kind: DecodeKind) -> &'static str {
    match kind {
        DecodeKind::BufferToString => "per-chunk Buffer.toString('utf8')",
        DecodeKind::FreshTextDecoder => "fresh TextDecoder per chunk",
        DecodeKind::StatelessTextDecoder => "TextDecoder.decode(chunk) without { stream: true }",
    }
}

fn persistent_fix_example(kind: DecodeKind) -> &'static str {
    match kind {
        DecodeKind::BufferToString => {
            "const decoder = new StringDecoder('utf8')\n// per chunk:\nout += decoder.write(chunk)\n// at EOF:\nout += decoder.end()"
        }
        DecodeKind::FreshTextDecoder | DecodeKind::StatelessTextDecoder => {
            "const decoder = new TextDecoder('utf-8')\n// per chunk:\nout += decoder.decode(chunk, { stream: true })\n// at EOF:\nout += decoder.decode()"
        }
    }
}

fn format_cuts(cuts: &[usize]) -> String {
    cuts.iter().map(usize::to_string).collect::<Vec<_>>().join(", ")
}

fn format_visible(text: &str) -> String {
    text.replace('\n', "\\n")
}
