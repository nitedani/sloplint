use super::{Category, Lane, Priority, Rule, Run, at_function, function_witness};
use crate::finding::Finding;
use crate::model::{BodyShape, FileKind, FunctionId, Program};
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "data-clump",
    summary: "The same three parameters, by name and type, in a row in three or more functions of one package",
    help: "give the three one type, and pass that",
    profile: None,
    priority: Priority::P3,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

const FUNCTIONS: usize = 3;
/// Names too general to say the values belong together, and orders every reader knows.
const GENERIC: &[&str] = &[
    "a", "b", "c", "x", "y", "z", "i", "j", "k", "n", "w", "h", "args", "value", "key", "index", "id", "name", "type", "data", "item",
    "event", "e", "err", "error", "ctx", "context", "req", "res", "next", "options", "opts", "props", "width", "height", "lat", "lng",
];

/// Three parameters in a row, each a name and its annotation's hash.
type Triple<'p> = [(&'p str, u64); 3];

fn run(program: &Program, out: &mut Vec<Finding>) {
    // Per package and triple, the functions that take it.
    let mut clumps: BTreeMap<(String, Triple), BTreeSet<FunctionId>> = BTreeMap::new();
    for (id, (file, index)) in program.calls.functions.iter().enumerate() {
        let facts = &program.files[*file];
        let function = &facts.functions[*index];
        if facts.kind != FileKind::Source || function.inline || matches!(function.body, BodyShape::Forward { .. }) {
            continue;
        }
        let package = program.workspace.package_of(&facts.path).map_or_else(String::new, |p| p.dir.clone());
        let params: Vec<Option<(&str, u64)>> =
            function.params.iter().map(|p| Some((p.name.as_deref().filter(|n| !p.rest && !GENERIC.contains(n))?, p.annotation?))).collect();
        for run in params.windows(3) {
            if let [Some(a), Some(b), Some(c)] = run {
                clumps.entry((package.clone(), [*a, *b, *c])).or_default().insert(id);
            }
        }
    }
    let mut reported: Vec<(BTreeSet<FunctionId>, Vec<&str>)> = Vec::new();
    for ((_, params), functions) in clumps {
        // Overloads and repeated declarations of one name count once.
        let names: BTreeSet<(usize, &str)> =
            functions.iter().map(|f| (program.calls.functions[*f].0, program.function(*f).label())).collect();
        let names_only: Vec<&str> = params.iter().map(|(n, _)| *n).collect();
        let overlapping =
            reported.iter().any(|(set, seen)| *set == functions && names_only.iter().filter(|n| seen.contains(n)).count() >= 2);
        if names.len() < FUNCTIONS || overlapping {
            continue;
        }
        let mut ids = functions.iter().copied();
        let Some(first) = ids.next() else { continue };
        let message = format!("`{}` travel together through {} functions", names_only.join("`, `"), functions.len());
        let mut finding = at_function(&RULE, program, first, message);
        finding.witness = ids.map(|f| function_witness(program, f, format!("also in `{}`", program.function(f).label()))).collect();
        out.push(finding);
        reported.push((functions, names_only));
    }
}
