use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, MODULE_ANCHOR, Witness};
use crate::model::{Edge, FileId, FileKind, Program};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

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
fn rewitness(head: &Program, base: &Program, finding: &mut Finding) {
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
    let mut previous: BTreeMap<FileId, (FileId, &Edge)> = BTreeMap::new();
    let mut queue = VecDeque::from([edge.to]);
    let mut seen = BTreeSet::from([edge.to]);
    while let Some(file) = queue.pop_front().filter(|f| f != from) {
        for (_, next) in cycle.edges.iter().filter(|(f, _)| *f == file) {
            if seen.insert(next.to) {
                previous.insert(next.to, (file, next));
                queue.push_back(next.to);
            }
        }
    }
    if !seen.contains(from) {
        return None;
    }
    let mut steps = vec![(*from, edge)];
    let mut at = *from;
    while at != edge.to {
        let (before, step) = previous[&at];
        steps.insert(1, (before, step));
        at = before;
    }
    let witness = steps.into_iter().map(|(file, step)| Witness {
        path: program.files[file].path.clone(),
        span: step.span,
        note: format!("imports {}", program.files[step.to].path),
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

/// Tarjan's strongly connected components of the graph where `to` names each edge's head, with an
/// explicit stack so deep import chains cannot overflow the call stack.
pub fn components<E>(edges: &[Vec<E>], to: impl Fn(&E) -> usize) -> Vec<Vec<usize>> {
    const UNVISITED: usize = usize::MAX;
    let mut index = vec![UNVISITED; edges.len()];
    let mut low = vec![0; edges.len()];
    let mut on_stack = vec![false; edges.len()];
    let mut stack = Vec::new();
    let mut next_index = 0;
    let mut out = Vec::new();
    for start in 0..edges.len() {
        if index[start] != UNVISITED {
            continue;
        }
        let mut work: Vec<(FileId, usize)> = vec![(start, 0)];
        while let Some(&(file, child)) = work.last() {
            if child == 0 && index[file] == UNVISITED {
                index[file] = next_index;
                low[file] = next_index;
                next_index += 1;
                stack.push(file);
                on_stack[file] = true;
            }
            if let Some(edge) = edges[file].get(child) {
                work.last_mut().expect("the loop holds a frame").1 += 1;
                let next = to(edge);
                if index[next] == UNVISITED {
                    work.push((next, 0));
                } else if on_stack[next] {
                    low[file] = low[file].min(index[next]);
                }
                continue;
            }
            work.pop();
            if let Some(&(parent, _)) = work.last() {
                low[parent] = low[parent].min(low[file]);
            }
            if low[file] == index[file] {
                let mut component = Vec::new();
                while let Some(member) = stack.pop() {
                    on_stack[member] = false;
                    component.push(member);
                    if member == file {
                        break;
                    }
                }
                out.push(component);
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::finding::Span;

    fn graph(adjacency: &[&[FileId]]) -> Vec<Vec<Edge>> {
        let edge = |to| Edge { to, import: 0, span: Span::default(), reexport: false };
        adjacency.iter().map(|targets| targets.iter().map(|t| edge(*t)).collect()).collect()
    }

    fn sorted(mut components: Vec<Vec<FileId>>) -> Vec<Vec<FileId>> {
        components.iter_mut().for_each(|c| c.sort());
        components.retain(|c| c.len() > 1);
        components.sort();
        components
    }

    #[test]
    fn finds_components() {
        let edges = graph(&[&[1], &[2], &[0, 3], &[4], &[3], &[]]);
        assert_eq!(sorted(components(&edges, |e| e.to)), vec![vec![0, 1, 2], vec![3, 4]]);
    }

    #[test]
    fn a_chain_of_a_million_modules_does_not_overflow() {
        let n = 1_000_000;
        let adjacency: Vec<Vec<FileId>> = (0..n).map(|i| vec![(i + 1) % n]).collect();
        let refs: Vec<&[FileId]> = adjacency.iter().map(Vec::as_slice).collect();
        let components = components(&graph(&refs), |e| e.to);
        assert_eq!(components.len(), 1);
        assert_eq!(components[0].len(), n);
    }
}
