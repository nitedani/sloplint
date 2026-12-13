//! What the flow engines proved, gathered once per program, and the bridge from a `FlowFinding` to
//! the rule that reports it.

use super::{protocol, react, settle, taint, tick, value};
use crate::finding::Finding;
use crate::front::oracle::Queries;
use crate::model::{FlowFinding, FlowKind, FlowResults, Program};
use crate::rules::Rule;
use rayon::prelude::*;
use std::collections::BTreeSet;

/// Every engine, in the order that decides which one reports a fault two of them prove.
const ENGINES: &[fn(&Program) -> Vec<FlowFinding>] = &[
    value::findings,
    protocol::resource_leaks,
    protocol::uses_after_close,
    protocol::unchecked_fetch_statuses,
    protocol::dropped_disposers,
    protocol::unhandled_pipes,
    protocol::reentrant_acquires,
    protocol::retention_chains,
    protocol::unread_callback_errors,
    protocol::blocking_calls,
    settle::unsettled_promises,
    settle::delayed_rejections,
    settle::dropped_callback_promises,
    tick::ambient_states,
    react::findings,
    taint::analyze,
];

/// Deduplicate unwind copies at the operation, keeping separate faults on a single line.
pub fn report(program: &Program) -> FlowResults {
    let bodies = program.files.iter().flat_map(|f| f.flows.iter().flatten());
    let (lowered, opaque) = bodies.fold((0u32, 0u32), |(lowered, opaque), body| (lowered + 1, opaque + u32::from(body.opaque)));
    let found: Vec<Vec<FlowFinding>> = ENGINES.par_iter().map(|engine| engine(program)).collect();
    let mut findings = Vec::new();
    let mut copies = BTreeSet::new();
    for f in found.into_iter().flatten() {
        if copies.insert((f.kind, f.function, f.span, f.message.clone())) {
            findings.push(f);
        }
    }
    FlowResults { findings, lowered, opaque }
}

/// The spans whose types the engines read from the checker. None of the engines asks yet, so the
/// checker builds no second program; a domain that reads `FileFacts::oracle_types` adds its spans here.
pub fn oracle_queries(_program: &Program) -> Queries {
    Queries::new()
}

/// The findings of `kind`, as `rule`'s.
pub fn emit(program: &Program, kind: FlowKind, rule: &'static Rule, out: &mut Vec<Finding>) {
    out.extend(findings(program, kind, rule));
}

/// The findings of `kind`, as `rule`'s, with their traces.
pub fn findings<'p>(program: &'p Program, kind: FlowKind, rule: &'static Rule) -> impl Iterator<Item = Finding> + 'p {
    program.flow.findings.iter().filter(move |f| f.kind == kind).map(move |found| {
        let function = program.function(found.function);
        let path = program.function_path(found.function);
        let subject = found
            .trace
            .input
            .as_ref()
            .and_then(|input| found.message.strip_suffix(&format!(" (breaks on `{input}`)")))
            .unwrap_or(&found.message);
        let mut finding = Finding::new(rule, path, found.span, &function.anchor, subject, found.message.clone());
        finding.trace.clone_from(&found.trace.steps);
        finding.evidence.input.clone_from(&found.trace.input);
        finding
    })
}
