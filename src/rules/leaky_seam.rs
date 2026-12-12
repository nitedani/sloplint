//! A module's own `Map`, `Set`, array or object handed out by reference, and changed by a caller in
//! another module: through the function that returns it, or through any function that returns what
//! that one returns.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{FileId, FileKind, FunctionId, MutableReturnFact, Origin, Program, ResultMutationFact};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "leaky-seam",
    summary: "An exported function that returns a module-level `Map`, `Set`, array or object by reference, which a caller in another module mutates",
    help: "return a copy or a read-only view, and give the module a function for the change its callers make",
    profile: None,
    priority: Priority::P2,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    let first = |file: FileId| program.calls.functions.partition_point(|(f, _)| *f < file);
    let sources = || program.files.iter().enumerate().filter(|(_, f)| f.kind == FileKind::Source);
    let mut returns: BTreeMap<FunctionId, Vec<&MutableReturnFact>> = BTreeMap::new();
    for (file, facts) in sources() {
        for fact in &facts.seams.mutable_returns {
            let id = first(file) + fact.function;
            // A function that returns a fresh object on every path hands out no state of its own.
            if program.summaries[id].ret.origin != Origin::Fresh {
                returns.entry(id).or_default().push(fact);
            }
        }
    }
    if returns.is_empty() {
        return;
    }
    let reach = through(program, &returns);
    let mut mutations: BTreeMap<FunctionId, Vec<(FileId, &ResultMutationFact)>> = BTreeMap::new();
    for (file, facts) in sources() {
        for mutation in &facts.seams.result_mutations {
            let Some(called) = program.calls.targets[first(file) + mutation.function][mutation.call] else { continue };
            let Some(&target) = reach.get(&called) else { continue };
            if program.calls.functions[target].0 != file {
                mutations.entry(target).or_default().push((file, mutation));
            }
        }
    }
    for (target, callers) in mutations {
        let path = program.function_path(target);
        let function = program.function(target);
        let sites = &returns[&target];
        let binding = &sites[0].binding;
        let message = format!(
            "`{}` returns the module's `{binding}` by reference, and {}",
            function.label(),
            match callers.len() {
                1 => "a caller in another module changes it".to_string(),
                n => format!("{n} callers in other modules change it"),
            }
        );
        let subject = format!("{}:{binding}", function.label());
        let mut finding = Finding::new(&RULE, path, sites[0].span, &sites[0].anchor, &subject, message);
        finding.measure = callers.len() as u32;
        for site in &sites[1..] {
            finding.witness.push(Witness { path: path.clone(), span: site.span, note: format!("also returns `{}`", site.binding) });
        }
        for (file, mutation) in callers {
            let note = format!("changes it through `{}`", mutation.member);
            finding.witness.push(Witness { path: program.files[file].path.clone(), span: mutation.span, note });
        }
        out.push(finding);
    }
}

/// Per function that hands out a module's state, the function whose module it is: each function of
/// `returns`, and any function whose summary returns outer state it got from calling one of those.
fn through(program: &Program, returns: &BTreeMap<FunctionId, Vec<&MutableReturnFact>>) -> BTreeMap<FunctionId, FunctionId> {
    let mut reach: BTreeMap<FunctionId, FunctionId> = returns.keys().map(|id| (*id, *id)).collect();
    let forwarders: Vec<FunctionId> =
        (0..program.calls.functions.len()).filter(|id| program.summaries[*id].ret.origin == Origin::Outer).collect();
    loop {
        let before = reach.len();
        for &id in &forwarders {
            if reach.contains_key(&id) {
                continue;
            }
            let called = program.calls.inner[id].iter().flat_map(|f| program.calls.targets[*f].iter().flatten());
            if let Some(owner) = called.filter_map(|t| reach.get(t)).next() {
                reach.insert(id, *owner);
            }
        }
        if reach.len() == before {
            return reach;
        }
    }
}
