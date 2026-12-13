//! What the flow engines proved, gathered once per program, and the bridge from a `FlowFinding` to
//! the rule that reports it.

use super::{protocol, react, settle, taint, tick, value};
use crate::finding::{Finding, TraceStep};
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

/// Runs every engine over the program's lowered bodies, in parallel. A fault is reported once: by
/// the first engine that proves its kind on a line of a function, which a later engine's finding
/// is on or traces through; and an engine's copies of one finding (a `finally` is lowered once per
/// way into it) are one.
pub fn report(program: &Program) -> FlowResults {
    let bodies = program.files.iter().flat_map(|f| f.flows.iter().flatten());
    let (lowered, opaque) = bodies.fold((0u32, 0u32), |(lowered, opaque), body| (lowered + 1, opaque + u32::from(body.opaque)));
    let found: Vec<Vec<FlowFinding>> = ENGINES.par_iter().map(|engine| engine(program)).collect();
    let mut findings = Vec::new();
    let (mut copies, mut earlier) = (BTreeSet::new(), BTreeSet::new());
    for engine in found {
        let lines: Vec<_> = engine.iter().map(|f| (f.kind, f.function, f.span.line)).collect();
        for f in engine {
            let path = program.function_path(f.function);
            let traced = f.trace.steps.iter().filter(|s| &s.path == path).map(|s| s.span.line);
            let proved = std::iter::once(f.span.line).chain(traced).any(|line| earlier.contains(&(f.kind, f.function, line)));
            if !proved && copies.insert((f.kind, f.function, f.span.start, f.message.clone())) {
                findings.push(f);
            }
        }
        earlier.extend(lines);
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
        let mut finding = Finding::new(rule, path, found.span, &function.anchor, &found.message, found.message.clone());
        finding.trace = found.trace.steps.iter().take(crate::model::Trace::MAX_STEPS).cloned().collect::<Vec<TraceStep>>();
        finding
    })
}
