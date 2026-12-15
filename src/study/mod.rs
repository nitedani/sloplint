//! Deterministic offline verification and simulation proof engines.

pub mod bindings;
pub mod bodies;
pub mod buffers;
pub mod captured_constant;
pub mod chunks;
pub mod ci;
pub mod clocks;
pub mod consumer;
pub mod countdown;
pub mod cursor_skip;
pub mod cyclic_next_hop;
pub mod drain;
pub mod elapsed;
pub mod equality_match;
pub mod export_order;
pub mod fields;
pub mod form_redecode;
pub mod half_open;
pub(crate) mod heap_flow;
pub mod histogram;
pub mod hydration;
pub mod invalidation;
pub mod latest;
pub mod leases;
pub mod limits;
pub mod line_break;
pub mod logical_clock;
pub mod memo;
pub mod metric_quoting;
pub mod missed_abort;
pub mod namespace_default;
pub mod negotiation;
pub mod once;
mod order_flow;
pub mod parity;
pub mod pointer;
pub mod publication;
pub mod redaction;
pub mod removal;
pub mod replace_template;
pub mod replay;
pub mod response_completion;
pub mod restart;
pub mod retry_input;
pub mod reviver_pollution;
pub mod route_match;
pub mod same_value;
pub mod schema;
pub mod scopes;
pub mod semaphore;
pub mod sourcemaps;
pub mod spent_throttle;
pub mod subscribe_gap;
pub mod thenable_slot;
pub mod trie_pruning;
pub mod upsert;
mod value_flow;
pub mod wake;
mod word_flow;

use serde::Serialize;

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
