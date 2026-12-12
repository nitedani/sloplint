//! Every function's `Summary`, bottom-up over the call graph: callees before callers, so a call is
//! instantiated from its callee's final summary. A strongly connected component (mutual or self
//! recursion) iterates its members in id order from the empty summary until none changes, at most
//! `ROUNDS` times; a component that does not settle is truncated, which reads as unknown.

use super::calls;
use crate::flow::{EffectsDomain, interp};
use crate::model::{Effects, FunctionId, Op, Program, Summary, Trust};
use rayon::prelude::*;

/// Rounds a component iterates before its members are truncated.
const ROUNDS: usize = 8;

pub fn compute(program: &Program) -> Vec<Summary> {
    let graph = &program.calls;
    let legacy = calls::effects(&program.files, graph);
    let edges = edges(program);
    let components = tarjan(&edges);
    // A component's level is one more than its callees' highest, so components of one level read only
    // finished summaries and run in parallel.
    let mut component_of = vec![0usize; edges.len()];
    for (c, members) in components.iter().enumerate() {
        for &m in members {
            component_of[m] = c;
        }
    }
    let mut level = vec![0usize; components.len()];
    for (c, members) in components.iter().enumerate() {
        level[c] = members
            .iter()
            .flat_map(|&m| &edges[m])
            .map(|&callee| component_of[callee])
            .filter(|&d| d != c)
            .map(|d| level[d] + 1)
            .max()
            .unwrap_or(0);
    }
    let mut levels: Vec<Vec<usize>> = vec![Vec::new(); level.iter().max().map_or(0, |l| l + 1)];
    for (c, l) in level.iter().enumerate() {
        levels[*l].push(c);
    }
    let mut summaries = vec![Summary::default(); edges.len()];
    for components_here in levels {
        let (single, cyclic): (Vec<usize>, Vec<usize>) =
            components_here.into_iter().partition(|&c| components[c].len() == 1 && !edges[components[c][0]].contains(&components[c][0]));
        let done: Vec<(FunctionId, Summary)> = single
            .par_iter()
            .map(|&c| {
                let id = components[c][0];
                (id, summarize(program, &summaries, id, legacy[id]))
            })
            .collect();
        for (id, summary) in done {
            summaries[id] = summary;
        }
        for c in cyclic {
            iterate(program, &mut summaries, &components[c], &legacy);
        }
    }
    for (id, summary) in summaries.iter_mut().enumerate() {
        summary.forwards_to = calls::forwards_to(&program.files, graph, id);
    }
    summaries
}

/// Iterates one recursive component to its fixed point.
fn iterate(program: &Program, summaries: &mut [Summary], members: &[FunctionId], legacy: &[Effects]) {
    for _ in 0..ROUNDS {
        let mut changed = false;
        for &id in members {
            let summary = summarize(program, summaries, id, legacy[id]);
            if summary != summaries[id] {
                summaries[id] = summary;
                changed = true;
            }
        }
        if !changed {
            return;
        }
    }
    for &id in members {
        summaries[id].trust = Trust::Truncated;
    }
}

/// One function's summary, read against `summaries`.
fn summarize(program: &Program, summaries: &[Summary], id: FunctionId, legacy: Effects) -> Summary {
    let opaque = || Summary { effects: legacy, trust: Trust::Opaque, ..Summary::default() };
    let Some(cx) = interp::Cx::new(program, summaries, id) else { return opaque() };
    if cx.body.opaque {
        return opaque();
    }
    let mut domain = EffectsDomain::new(&cx);
    let outcome = interp::run(&cx, &mut domain, false);
    domain.summary(&cx, legacy, outcome.truncated)
}

/// Per function, the functions its summary reads: its resolved calls and the closures it creates.
fn edges(program: &Program) -> Vec<Vec<FunctionId>> {
    let graph = &program.calls;
    let mut first = vec![0usize; program.files.len()];
    for (id, (file, index)) in graph.functions.iter().enumerate() {
        if *index == 0 {
            first[*file] = id;
        }
    }
    (0..graph.functions.len())
        .map(|id| {
            let (file, index) = graph.functions[id];
            let mut out: Vec<FunctionId> = graph.targets[id].iter().flatten().copied().collect();
            if let Some(Some(body)) = program.files[file].flows.get(index) {
                out.extend(body.ops.iter().filter_map(|op| match op {
                    Op::Closure { function, .. } => Some(first[file] + *function),
                    _ => None,
                }));
            }
            out.sort_unstable();
            out.dedup();
            out
        })
        .collect()
}

/// Tarjan's strongly connected components, iteratively, callees' components first; members sorted.
fn tarjan(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    const UNSEEN: usize = usize::MAX;
    let n = edges.len();
    let mut index = vec![UNSEEN; n];
    let mut low = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut components = Vec::new();
    let mut next = 0usize;
    for root in 0..n {
        if index[root] != UNSEEN {
            continue;
        }
        // (node, position in its edge list)
        let mut frames = vec![(root, 0usize)];
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on_stack[root] = true;
        while let Some(&mut (v, ref mut at)) = frames.last_mut() {
            if let Some(&w) = edges[v].get(*at) {
                *at += 1;
                if index[w] == UNSEEN {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    frames.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
                continue;
            }
            frames.pop();
            if let Some(&(parent, _)) = frames.last() {
                low[parent] = low[parent].min(low[v]);
            }
            if low[v] == index[v] {
                let mut members = Vec::new();
                while let Some(w) = stack.pop() {
                    on_stack[w] = false;
                    members.push(w);
                    if w == v {
                        break;
                    }
                }
                members.sort_unstable();
                components.push(members);
            }
        }
    }
    components
}

#[cfg(test)]
mod tests {
    use super::tarjan;

    #[test]
    fn components_come_callees_first() {
        // 0 -> 1 <-> 2 -> 3
        let edges = vec![vec![1], vec![2], vec![1, 3], vec![]];
        assert_eq!(tarjan(&edges), vec![vec![3], vec![1, 2], vec![0]]);
    }
}
