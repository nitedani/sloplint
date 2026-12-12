use super::{Category, Lane, Priority, Rule, Run};
use crate::correspondence::Correspondence;
use crate::finding::{Finding, MODULE_ANCHOR, Witness};
use crate::graph;
use crate::model::{Edge, FileId, FileKind, Program};
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "module-cycle",
    summary: "Modules that import each other at runtime, so load order decides which one sees the other half-initialized",
    help: "move what both sides need into a module neither imports, or make one side import only types",
    profile: None,
    priority: Priority::P2,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: Some(rewitness),
};

/// One strongly connected component of runtime imports.
struct Cycle {
    /// Sorted, so the first member has the smallest path.
    members: BTreeSet<FileId>,
    /// Every import between two members.
    edges: Vec<(FileId, Edge)>,
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    for cycle in cycles(program) {
        let first = *cycle.members.first().expect("a component has members");
        let through_first = cycle.edges.iter().filter(|(from, _)| *from == first);
        let witness = through_first.filter_map(|edge| shortest_through(program, &cycle, edge)).min_by_key(Vec::len);
        let witness = witness.expect("every member of a component lies on a cycle");
        let names: Vec<&str> = cycle.members.iter().map(|f| program.files[*f].path.as_str()).collect();
        let message = format!("{} modules import each other at runtime: {}", names.len(), names.join(", "));
        let path = &program.files[first].path;
        let mut finding = Finding::new(&RULE, path, witness[0].span, MODULE_ANCHOR, &names.join("\n"), message);
        finding.measure = cycle.edges.len() as u32;
        finding.witness = witness;
        out.push(finding);
    }
}

/// In a diff, the witness is the shortest cycle through each import the base does not have.
fn rewitness(places: &Correspondence, finding: &mut Finding) {
    let (head, base) = (places.after(), places.before());
    let cycle = cycles(head)
        .into_iter()
        .find(|c| c.members.first().is_some_and(|f| head.files[*f].path == finding.path))
        .expect("a module-cycle finding comes from a cycle of the same program");
    let old: BTreeSet<(&str, &str)> = base
        .runtime_edges
        .iter()
        .enumerate()
        .flat_map(|(from, edges)| edges.iter().map(move |e| (base.files[from].path.as_str(), base.files[e.to].path.as_str())))
        .collect();
    let mut witness = Vec::new();
    for edge in cycle.edges.iter().filter(|(from, e)| !old.contains(&(head.files[*from].path.as_str(), head.files[e.to].path.as_str()))) {
        if let Some(mut path) = shortest_through(head, &cycle, edge) {
            path[0].note = format!("new import, closing this cycle: {}", path[0].note);
            witness.extend(path);
        }
    }
    if !witness.is_empty() {
        finding.witness = witness;
    }
}

/// The shortest cycle that starts with `edge`, as one witness per import.
fn shortest_through(program: &Program, cycle: &Cycle, (from, edge): &(FileId, Edge)) -> Option<Vec<Witness>> {
    let mut next = vec![Vec::new(); program.files.len()];
    for (file, e) in cycle.edges.iter().filter(|(file, e)| file != from || e.to == edge.to) {
        next[*file].push(e.to);
    }
    let files = graph::shortest_cycle(&next, *from, |_| true)?;
    let witness = (0..files.len()).map(|i| {
        let (file, to) = (files[i], files[(i + 1) % files.len()]);
        let step = program.runtime_edges[file].iter().find(|e| e.to == to).expect("a cycle follows runtime edges");
        Witness { path: program.files[file].path.clone(), span: step.span, note: format!("imports {}", program.files[to].path) }
    });
    Some(witness.collect())
}

/// Components with two or more members, or a module that imports itself, except all-generated ones.
fn cycles(program: &Program) -> Vec<Cycle> {
    let mut out = Vec::new();
    for members in components(&program.runtime_edges, |e| e.to) {
        let members: BTreeSet<FileId> = members.into_iter().collect();
        let edges: Vec<(FileId, Edge)> = members
            .iter()
            .flat_map(|f| program.runtime_edges[*f].iter().filter(|e| members.contains(&e.to)).map(|e| (*f, e.clone())))
            .collect();
        let generated = members.iter().all(|f| program.files[*f].kind == FileKind::Generated);
        if !edges.is_empty() && !generated {
            out.push(Cycle { members, edges });
        }
    }
    out
}

/// The strongly connected components of a graph whose edges name their head through `to`.
pub fn components<E>(edges: &[Vec<E>], to: impl Fn(&E) -> usize) -> Vec<Vec<usize>> {
    let edges: Vec<Vec<usize>> = edges.iter().map(|e| e.iter().map(&to).collect()).collect();
    graph::scc(&edges)
}
