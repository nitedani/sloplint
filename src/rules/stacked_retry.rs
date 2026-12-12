use super::lexicon;
use super::{Category, Lane, Priority, Rule, Run, at_function, function_witness};
use crate::finding::Finding;
use crate::flow::interp;
use crate::model::{CalleeRef, Effects, FunctionId, Op, Program};

pub static RULE: Rule = Rule {
    id: "stacked-retry",
    summary: "A retry around a call that already retries, multiplying the attempts",
    help: "retry in one place",
    profile: None,
    priority: Priority::P2,
    category: Category::Errors,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    for id in 0..program.calls.functions.len() {
        let Some(inner) = retried(program, id) else { continue };
        let message = format!("this retries `{}`, which already retries", program.function(inner).label());
        let mut finding = at_function(&RULE, program, id, message);
        finding.witness.push(function_witness(program, inner, "the inner retry".to_string()));
        out.push(finding);
    }
}

/// A function that retries in function `id`: called in a loop that catches and goes round again,
/// or in a callback handed to `retry(…)`, written there or earlier in the body.
fn retried(program: &Program, id: FunctionId) -> Option<FunctionId> {
    let calls = &program.calls;
    let retries = |f: FunctionId| program.summaries[f].effects.has(Effects::RETRIES);
    let function = program.function(id);
    let resolved = || function.calls.iter().zip(&calls.targets[id]).filter_map(|(c, t)| t.map(|t| (c, t)));
    if function.retry_loop
        && let Some((_, target)) = resolved().find(|(_, t)| retries(*t))
    {
        return Some(target);
    }
    let wrappers: Vec<usize> =
        (0..function.calls.len()).filter(|i| calls.targets[id][*i].is_none() && lexicon::retries(&function.calls[*i].name)).collect();
    let handed = handed(program, id, &wrappers);
    for wrapper in wrappers {
        let span = function.calls[wrapper].span;
        let written = calls.inner[id][1..].iter().copied().filter(|f| span.contains(program.function(*f).span));
        let callbacks: Vec<FunctionId> = written.chain(handed.iter().filter(|(w, _)| *w == wrapper).map(|(_, f)| *f)).collect();
        for callback in &callbacks {
            let inside = calls.inner[*callback].iter().flat_map(|f| calls.targets[*f].iter().flatten());
            if let Some(target) = inside.copied().find(|t| retries(*t)) {
                return Some(target);
            }
        }
    }
    None
}

/// The closures function `id` passes to the calls at `wrappers`, as (call, closure).
fn handed(program: &Program, id: FunctionId, wrappers: &[usize]) -> Vec<(usize, FunctionId)> {
    let Some(cx) = interp::Cx::new(program, &program.summaries, id) else { return Vec::new() };
    let first = program.calls.functions.partition_point(|(f, _)| *f < cx.file);
    let mut out = Vec::new();
    for op in &cx.body.ops {
        let Op::Call { callee: CalleeRef::Site(site), args, .. } = op else { continue };
        let site = *site as usize;
        if !wrappers.contains(&site) {
            continue;
        }
        for arg in args {
            if let Some(Op::Closure { function, .. }) = cx.defs[arg.value as usize].map(|d| &cx.body.ops[d as usize]) {
                out.push((site, first + function));
            }
        }
    }
    out
}
