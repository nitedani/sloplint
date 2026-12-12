//! What the flow engines proved, gathered once per program, and the bridge from a `FlowFinding` to
//! the rule that reports it.

use crate::finding::{Finding, TraceStep};
use crate::front::oracle::Queries;
use crate::model::{FlowKind, FlowResults, Program};
use crate::rules::Rule;

/// Runs every engine over the program's lowered bodies. The engines' domains add their findings here.
pub fn report(program: &Program) -> FlowResults {
    let bodies = program.files.iter().flat_map(|f| f.flows.iter().flatten());
    let (lowered, opaque) = bodies.fold((0u32, 0u32), |(lowered, opaque), body| (lowered + 1, opaque + u32::from(body.opaque)));
    let mut findings = super::value::findings(program);
    let mut seen: std::collections::BTreeSet<_> = findings.iter().map(|f| (f.kind, f.function, f.span.start)).collect();
    for found in super::taint::analyze(program).flow {
        if seen.insert((found.kind, found.function, found.span.start)) {
            findings.push(found);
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
    for found in program.flow.findings.iter().filter(|f| f.kind == kind) {
        let function = program.function(found.function);
        let path = program.function_path(found.function);
        let mut finding = Finding::new(rule, path, found.span, &function.anchor, &found.message, found.message.clone());
        finding.trace = found.trace.steps.iter().take(crate::model::Trace::MAX_STEPS).cloned().collect::<Vec<TraceStep>>();
        out.push(finding);
    }
}
