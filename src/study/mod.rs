//! Deterministic offline verification and simulation studies (`--study`).

pub mod bindings;
pub mod bodies;
pub mod buffers;
pub mod chunks;
pub mod ci;
pub mod clocks;
pub mod consumer;
pub mod countdown;
pub mod drain;
pub mod export_order;
pub mod fields;
pub mod hydration;
pub mod invalidation;
pub mod leases;
pub mod limits;
pub mod memo;
pub mod negotiation;
pub mod once;
pub mod parity;
pub mod publication;
pub mod redaction;
pub mod removal;
pub mod replay;
pub mod restart;
pub mod route_match;
pub mod schema;
pub mod scopes;
pub mod sourcemaps;
pub mod subscribe_gap;
pub mod upsert;
pub mod wake;

use crate::model::Program;
use serde::Serialize;
use std::time::Instant;

pub const REPORT_VERSION: u32 = 1;

#[derive(Debug, Clone, Copy, PartialEq, Eq, clap::ValueEnum, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum StudyKind {
    Consumers,
    Chunks,
    Restart,
    Ci,
    Parity,
    Wake,
    Memo,
    Fields,
    Replay,
    Buffers,
    Bindings,
    Leases,
    Bodies,
    Redaction,
    Schema,
    Scopes,
    Limits,
    Publication,
    Negotiation,
    Drain,
    Hydration,
    Upsert,
    Sourcemaps,
    #[serde(rename = "route-match")]
    #[value(name = "route-match")]
    RouteMatch,
    Removal,
    Countdown,
    Invalidation,
    #[serde(rename = "export-order")]
    #[value(name = "export-order")]
    ExportOrder,
    Once,
    #[serde(rename = "subscribe-gap")]
    #[value(name = "subscribe-gap")]
    SubscribeGap,
    All,
}

impl StudyKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Consumers => "consumers",
            Self::Chunks => "chunks",
            Self::Restart => "restart",
            Self::Ci => "ci",
            Self::Parity => "parity",
            Self::Wake => "wake",
            Self::Memo => "memo",
            Self::Fields => "fields",
            Self::Replay => "replay",
            Self::Buffers => "buffers",
            Self::Bindings => "bindings",
            Self::Leases => "leases",
            Self::Bodies => "bodies",
            Self::Redaction => "redaction",
            Self::Schema => "schema",
            Self::Scopes => "scopes",
            Self::Limits => "limits",
            Self::Publication => "publication",
            Self::Negotiation => "negotiation",
            Self::Drain => "drain",
            Self::Hydration => "hydration",
            Self::Upsert => "upsert",
            Self::Sourcemaps => "sourcemaps",
            Self::RouteMatch => "route-match",
            Self::Removal => "removal",
            Self::Countdown => "countdown",
            Self::Invalidation => "invalidation",
            Self::ExportOrder => "export-order",
            Self::Once => "once",
            Self::SubscribeGap => "subscribe-gap",
            Self::All => "all",
        }
    }
}

#[allow(dead_code, reason = "constructed by Phase 1 study engines")]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum StudyStatus {
    Witness,
    ExhaustiveWithinScope,
    Unknown,
}

impl StudyStatus {
    pub fn label(self) -> &'static str {
        match self {
            Self::Witness => "witness",
            Self::ExhaustiveWithinScope => "exhaustive within scope",
            Self::Unknown => "unknown",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StudySite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StudyAlternative {
    pub id: String,
    pub label: String,
    pub summary: String,
    pub outcome: Vec<String>,
    pub code: Option<String>,
    pub highlight: Option<String>,
    pub breaks: bool,
}

#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct StudyCase {
    pub study: String,
    pub id: String,
    pub title: String,
    pub headline: String,
    pub status: StudyStatus,
    pub scope: String,
    pub assumptions: Vec<String>,
    pub source_digests: Vec<(String, String)>,
    pub sites: Vec<StudySite>,
    pub summary_metrics: Vec<(String, String)>,
    pub input: String,
    pub observations: Vec<String>,
    pub alternatives: Vec<StudyAlternative>,
    pub interactive: Option<serde_json::Value>,
    pub coverage: String,
    pub unknown_reason: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct StudyReport {
    pub version: u32,
    pub study: StudyKind,
    pub repo: String,
    pub head: Option<String>,
    pub base: Option<String>,
    pub analysis_ms: u64,
    pub study_ms: u64,
    pub cases: Vec<StudyCase>,
}

/// Runs the requested study engine(s) against `head` (and optional `base`), sorting cases
/// deterministically by `(study, id)`.
pub fn run(
    kind: StudyKind,
    head: &Program,
    base: Option<&Program>,
    repo: String,
    head_rev: Option<String>,
    base_rev: Option<String>,
    analysis_ms: u64,
) -> StudyReport {
    let started = Instant::now();
    let mut cases = match kind {
        StudyKind::Consumers => consumer::run(head, base),
        StudyKind::Chunks => chunks::run(head, base),
        StudyKind::Restart => restart::run(head, base),
        StudyKind::Ci => ci::run(head, base),
        StudyKind::Parity => parity::run(head, base),
        StudyKind::Wake => wake::run(head, base),
        StudyKind::Memo => memo::run(head, base),
        StudyKind::Fields => fields::run(head, base),
        StudyKind::Replay => replay::run(head, base),
        StudyKind::Buffers => buffers::run(head, base),
        StudyKind::Bindings => bindings::run(head, base),
        StudyKind::Leases => leases::run(head, base),
        StudyKind::Bodies => bodies::run(head, base),
        StudyKind::Redaction => redaction::run(head, base),
        StudyKind::Schema => schema::run(head, base),
        StudyKind::Scopes => scopes::run(head, base),
        StudyKind::Limits => limits::run(head, base),
        StudyKind::Publication => publication::run(head, base),
        StudyKind::Negotiation => negotiation::run(head, base),
        StudyKind::Drain => drain::run(head, base),
        StudyKind::Hydration => hydration::run(head, base),
        StudyKind::Upsert => upsert::run(head, base),
        StudyKind::Sourcemaps => sourcemaps::run(head, base),
        StudyKind::RouteMatch => route_match::run(head, base),
        StudyKind::Removal => removal::run(head, base),
        StudyKind::Countdown => countdown::run(head, base),
        StudyKind::Invalidation => invalidation::run(head, base),
        StudyKind::ExportOrder => export_order::run(head, base),
        StudyKind::Once => once::run(head, base),
        StudyKind::SubscribeGap => subscribe_gap::run(head, base),
        StudyKind::All => {
            let mut all = consumer::run(head, base);
            all.extend(chunks::run(head, base));
            all.extend(restart::run(head, base));
            all.extend(ci::run(head, base));
            all.extend(parity::run(head, base));
            all.extend(wake::run(head, base));
            all.extend(memo::run(head, base));
            all.extend(fields::run(head, base));
            all.extend(replay::run(head, base));
            all.extend(buffers::run(head, base));
            all.extend(bindings::run(head, base));
            all.extend(leases::run(head, base));
            all.extend(bodies::run(head, base));
            all.extend(redaction::run(head, base));
            all.extend(schema::run(head, base));
            all.extend(scopes::run(head, base));
            all.extend(limits::run(head, base));
            all.extend(publication::run(head, base));
            all.extend(negotiation::run(head, base));
            all.extend(drain::run(head, base));
            all.extend(hydration::run(head, base));
            all.extend(upsert::run(head, base));
            all.extend(sourcemaps::run(head, base));
            all.extend(route_match::run(head, base));
            all.extend(removal::run(head, base));
            all.extend(countdown::run(head, base));
            all.extend(invalidation::run(head, base));
            all.extend(export_order::run(head, base));
            all.extend(once::run(head, base));
            all.extend(subscribe_gap::run(head, base));
            all
        }
    };
    cases.sort_by(|a, b| a.study.cmp(&b.study).then_with(|| a.id.cmp(&b.id)));
    let study_ms = started.elapsed().as_millis().min(u64::MAX as u128) as u64;
    StudyReport { version: REPORT_VERSION, study: kind, repo, head: head_rev, base: base_rev, analysis_ms, study_ms, cases }
}
