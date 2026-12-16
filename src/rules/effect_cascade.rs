use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{FileKind, Program};

pub static RULE: Rule = Rule {
    id: "effect-cascade",
    summary: "React effects that set state other effects depend on: a chain through two or more effects, a cycle, or one cell set by three or more effects",
    help: "compute the value during render or in the event handler that causes it; keep effects for syncing with things outside React",
    profile: None,
    priority: Priority::P2,
    category: Category::Lifecycle,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

#[derive(Clone, Copy)]
struct Edge<'a> {
    from: &'a str,
    to: &'a str,
    effect: usize,
}

enum Cascade<'a> {
    Chain(Vec<Edge<'a>>),
    Cycle(Vec<Edge<'a>>),
    Writers(&'a str, Vec<usize>),
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    for file in program.files.iter().filter(|file| file.kind == FileKind::Source) {
        for component in &file.components {
            let Some(cascade) = cascade(component) else { continue };
            let function = &file.functions[component.function];
            let label = function.label();
            let (message, steps) = match cascade {
                Cascade::Chain(edges) => (format!("effects in `{label}` pass state through a chain"), edge_steps(edges)),
                Cascade::Cycle(edges) => (format!("effects in `{label}` form a state feedback cycle"), edge_steps(edges)),
                Cascade::Writers(cell, effects) => (
                    format!("{} effects in `{label}` write `{cell}`", effects.len()),
                    effects.into_iter().map(|effect| (effect, format!("writes `{cell}`"))).collect(),
                ),
            };
            let mut finding = Finding::new(&RULE, &file.path, function.span, &function.anchor, RULE.id, message);
            finding.measure = steps.iter().map(|(effect, _)| effect).collect::<std::collections::BTreeSet<_>>().len() as u32;
            finding.witness.extend(steps.into_iter().map(|(index, step)| {
                let effect = &component.effects[index];
                let deps = effect.deps.as_ref().map_or_else(|| "no dependency array".to_owned(), |d| format!("[{}]", d.join(", ")));
                Witness { path: file.path.clone(), span: effect.span, note: format!("{deps} {step}") }
            }));
            out.push(finding);
        }
    }
}

fn edge_steps(edges: Vec<Edge<'_>>) -> Vec<(usize, String)> {
    edges.into_iter().map(|e| (e.effect, format!("reads `{}` and sets `{}`", e.from, e.to))).collect()
}

fn cascade(component: &crate::model::Component) -> Option<Cascade<'_>> {
    use std::collections::{BTreeMap, BTreeSet};

    let cells: BTreeSet<_> = component.cells.iter().map(|c| c.name.as_str()).collect();
    let mut edges: BTreeMap<&str, Vec<Edge>> = BTreeMap::new();
    let mut writers: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (index, effect) in component.effects.iter().enumerate() {
        if effect.outside && effect.cleanup {
            continue;
        }
        let targets: BTreeSet<_> = effect.sets.iter().map(|s| s.cell.as_str()).collect();
        for to in targets {
            let all_guarded = effect.sets.iter().filter(|s| s.cell == to).all(|s| s.guarded);
            writers.entry(to).or_default().push(index);
            for from in effect.deps.iter().flatten().map(String::as_str).filter(|dep| cells.contains(dep)) {
                if from == to && all_guarded {
                    continue;
                }
                edges.entry(from).or_default().push(Edge { from, to, effect: index });
            }
        }
    }
    let mut seen = BTreeSet::new();
    for &cell in edges.keys() {
        if seen.insert(cell)
            && let Some(path) = cycle(cell, &edges, &mut seen, &mut BTreeMap::new(), &mut Vec::new())
        {
            return Some(Cascade::Cycle(path));
        }
    }
    for first in edges.values().flatten() {
        if let Some(second) = edges.get(first.to).and_then(|next| next.iter().find(|e| e.effect != first.effect)) {
            let mut path = vec![*first, *second];
            let mut used = BTreeSet::from([first.effect, second.effect]);
            let mut tail = second.to;
            while let Some(edge) = edges.get(tail).and_then(|next| next.iter().find(|e| !used.contains(&e.effect))) {
                used.insert(edge.effect);
                path.push(*edge);
                tail = edge.to;
            }
            return Some(Cascade::Chain(path));
        }
    }
    writers.into_iter().find(|(_, effects)| effects.len() >= 3).map(|(cell, effects)| Cascade::Writers(cell, effects))
}

fn cycle<'a>(
    cell: &'a str,
    edges: &std::collections::BTreeMap<&str, Vec<Edge<'a>>>,
    seen: &mut std::collections::BTreeSet<&'a str>,
    active: &mut std::collections::BTreeMap<&'a str, usize>,
    path: &mut Vec<Edge<'a>>,
) -> Option<Vec<Edge<'a>>> {
    active.insert(cell, path.len());
    for &edge in edges.get(cell).into_iter().flatten() {
        path.push(edge);
        if let Some(&start) = active.get(edge.to) {
            return Some(path[start..].to_vec());
        }
        if seen.insert(edge.to)
            && let Some(cycle) = cycle(edge.to, edges, seen, active, path)
        {
            return Some(cycle);
        }
        path.pop();
    }
    active.remove(cell);
    None
}
