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
    let mut proved = BTreeSet::new();
    for engine in found {
        let mut copies = BTreeSet::new();
        let mut operations = Vec::new();
        for f in engine {
            // Different engines can name the source or the sink as the primary location.
            // Compare the traced operation and its origin, preserving independent sources.
            let endpoints = f
                .trace
                .steps
                .first()
                .zip(f.trace.steps.last())
                .map(|(from, to)| (from.path.clone(), from.span.start, to.path.clone(), to.span));
            let site = endpoints.unwrap_or_else(|| {
                let path = program.function_path(f.function);
                (path.clone(), f.span.start, path.clone(), f.span)
            });
            let key = (f.kind, f.function, site);
            if !proved.contains(&key) && copies.insert((key.clone(), f.span, f.message.clone())) {
                operations.push(key);
                findings.push(f);
            }
        }
        proved.extend(operations);
    }
    FlowResults { findings, lowered, opaque }
}

/// Ask about receiver, result and parameter types at the same sites the solver can reach.
/// Module initialization is an executable body, even in a file with no functions.
pub fn oracle_queries(program: &Program) -> Queries {
    use crate::model::Op;
    let mut queries = Queries::new();
    for (file, facts) in program.files.iter().enumerate() {
        let spans = facts
            .flows
            .iter()
            .flatten()
            .chain(&facts.initializer)
            .filter(|body| !body.opaque)
            .flat_map(|body| {
                let params = body.locals[..usize::from(body.params)].iter().map(|local| local.span);
                let reads = body
                    .ops
                    .iter()
                    .zip(&body.spans)
                    .filter(|(op, _)| matches!(op, Op::Call { .. } | Op::Load { .. } | Op::Await { .. } | Op::Assert { .. }));
                params.chain(reads.map(|(_, span)| *span)).filter(|span| span.end > span.start).map(|span| (span.start, span.end))
            })
            .chain(facts.rewrites.values().map(|pass| pass.receiver))
            .collect::<Vec<_>>();
        if !spans.is_empty() {
            queries.insert(file, spans);
        }
    }
    queries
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
        let subject = match found.kind {
            // The bad operation is stable even if a different caller supplies a shorter witness.
            FlowKind::NullDerefOnFeasiblePath => program
                .snapshot
                .text(path)
                .and_then(|s| s.get(found.span.start as usize..found.span.end as usize))
                .unwrap_or(&found.message),
            _ => found
                .trace
                .input
                .as_ref()
                .and_then(|input| found.message.strip_suffix(&format!(" (breaks on `{input}`)")))
                .unwrap_or(&found.message),
        };
        let mut finding = Finding::new(rule, path, found.span, &function.anchor, subject, found.message.clone());
        found.trace.attach(&mut finding);
        finding
    })
}
