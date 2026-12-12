use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{FileId, FileKind, FunctionId, MutableReturnFact, Program, ResultMutationFact};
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
            returns.entry(first(file) + fact.function).or_default().push(fact);
        }
    }
    if returns.is_empty() {
        return;
    }
    let mut mutations: BTreeMap<FunctionId, Vec<(FileId, &ResultMutationFact)>> = BTreeMap::new();
    for (file, facts) in sources() {
        for mutation in &facts.seams.result_mutations {
            let Some(target) = program.calls.targets[first(file) + mutation.function][mutation.call] else { continue };
            if program.calls.functions[target].0 != file && returns.contains_key(&target) {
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
