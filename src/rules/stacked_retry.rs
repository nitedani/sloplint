use super::lexicon;
use super::{Category, Lane, Priority, Rule, Run, at_function, function_witness};
use crate::finding::Finding;
use crate::model::{Effects, FunctionId, Program};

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
/// or in a callback handed to `retry(…)`.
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
    let wrappers = function.calls.iter().zip(&calls.targets[id]).filter(|(c, t)| t.is_none() && lexicon::retries(&c.name));
    for (wrapper, _) in wrappers {
        let callbacks = calls.inner[id][1..].iter().filter(|f| wrapper.span.contains(program.function(**f).span));
        for callback in callbacks {
            let inside = calls.inner[*callback].iter().flat_map(|f| calls.targets[*f].iter().flatten());
            if let Some(target) = inside.copied().find(|t| retries(*t)) {
                return Some(target);
            }
        }
    }
    None
}
