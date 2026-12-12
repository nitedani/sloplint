//! The composed end state: the conflict-free set of moves with the most impact, made together on
//! one Board in the DAG's order and proven there. A move that regresses in the combination is
//! dropped and the rest proven again.

use super::dag::RefactorDag;
use super::search::{self, Position, dimensions, outcome};
use super::{Link, Move, PlanCx, Scored};
use std::cmp::Ordering;
use std::collections::BTreeSet;

/// Branches the exact search of one component may take before it falls back to the greedy set.
const BRANCHES: u32 = 100_000;

#[allow(dead_code, reason = "the report reads it")]
#[derive(Clone, Debug, Default)]
pub struct EndState {
    /// DAG nodes made, in the order they were proven.
    pub included: Vec<usize>,
    /// DAG nodes selected but dropped when the composed Board rejected them, and why.
    pub excluded_for_regression: Vec<(usize, String)>,
    pub cyclic_files_before: usize,
    pub cyclic_files_after: usize,
    /// Reported findings the moves together clear.
    pub findings_cured: usize,
    pub states_cut: u64,
    /// Every included move passed the blunder filter on the composed Board, and no rechecked
    /// finding is worse at the end than at the start.
    pub verified_zero_regressions: bool,
    /// A conflict component was past [`BRANCHES`] and its set was chosen greedily.
    pub greedy_fallback: bool,
}

/// The end state of `dag`'s moves; sets its `waves` to the included nodes' layers.
pub fn compose(start: &Position, dag: &mut RefactorDag, moves: &[Scored], cx: &PlanCx, links: &[Link]) -> EndState {
    let topological: Vec<usize> = dag.layers(&(0..dag.nodes.len()).collect::<Vec<_>>()).concat();
    let (mut selected, greedy_fallback) = select(dag, moves, &topological);
    let mut end = EndState { greedy_fallback, cyclic_files_before: start.cyclic_files() as usize, ..EndState::default() };
    loop {
        let mut position = start.clone();
        let mut order = Vec::new();
        let mut made: Vec<Move> = Vec::new();
        let chosen: Vec<usize> = topological.iter().copied().filter(|n| selected.contains(n)).collect();
        for node in chosen {
            let Some(mv) = search::rebased(&position.board, &moves[dag.nodes[node].move_index].mv) else {
                selected.remove(&node);
                end.excluded_for_regression.push((node, "a move before it already moved its declarations".to_string()));
                continue;
            };
            let why = match search::step(&position, &mv, cx, links) {
                Ok((after, step)) if step.gains() => {
                    position = after;
                    made.push(mv);
                    order.push(node);
                    continue;
                }
                Ok(_) => "it gains nothing once the moves before it are made".to_string(),
                Err(blunder) => format!("with the moves before it, {}", blunder.reason()),
            };
            selected.remove(&node);
            end.excluded_for_regression.push((node, why));
        }
        let total = outcome(start, &position, &made.iter().collect::<Vec<_>>(), cx, links);
        if let (Some(rule), Some(&last)) = (total.worse, order.last()) {
            selected.remove(&last);
            end.excluded_for_regression.push((last, format!("the moves together make a {rule} finding worse")));
            continue;
        }
        end.cyclic_files_after = position.cyclic_files() as usize;
        end.findings_cured = total.clears.len();
        end.states_cut = total.payoff.states_cut;
        end.verified_zero_regressions = total.worse.is_none();
        end.included = order;
        break;
    }
    dag.waves = dag.layers(&end.included);
    end
}

/// The most impactful set with no two nodes in conflict and one of each node's `requires` in it:
/// exact per component of conflicts and requirements, greedy past [`BRANCHES`].
fn select(dag: &RefactorDag, moves: &[Scored], topological: &[usize]) -> (BTreeSet<usize>, bool) {
    let value: Vec<Value> = dag.nodes.iter().map(|n| dimensions(&moves[n.move_index].payoff).map(|d| d.1)).collect();
    let mut selected = BTreeSet::new();
    let mut greedy = false;
    for component in components(dag) {
        let order: Vec<usize> = topological.iter().copied().filter(|n| component.contains(n)).collect();
        let mut search = Search { dag, value: &value, order: &order, branches: 0, best: None };
        search.branch(0, &mut Vec::new(), [0; 12]);
        match search.best {
            Some((set, _)) if search.branches <= BRANCHES => selected.extend(set),
            _ => {
                greedy = true;
                let mut set: Vec<usize> = Vec::new();
                for &n in &order {
                    if allowed(dag, &set, n) && value[n] > [0; 12] {
                        set.push(n);
                    }
                }
                selected.extend(set);
            }
        }
    }
    (selected, greedy)
}

/// A node's payoff by the order's dimensions, more better on each.
type Value = [i128; 12];

struct Search<'a> {
    dag: &'a RefactorDag,
    value: &'a [Value],
    /// The component's nodes, requirements first.
    order: &'a [usize],
    branches: u32,
    best: Option<(Vec<usize>, Value)>,
}

impl Search<'_> {
    fn branch(&mut self, k: usize, set: &mut Vec<usize>, sum: Value) {
        self.branches += 1;
        if self.branches > BRANCHES {
            return;
        }
        if self.best.as_ref().is_some_and(|(_, best)| bound(sum, &self.order[k..], self.value).cmp(best) != Ordering::Greater) {
            return;
        }
        let Some(&node) = self.order.get(k) else {
            self.best = Some((set.clone(), sum));
            return;
        };
        if allowed(self.dag, set, node) {
            set.push(node);
            self.branch(k + 1, set, add(sum, &self.value[node]));
            set.pop();
        }
        self.branch(k + 1, set, sum);
    }
}

/// `node` conflicts with nothing in `set`, which holds one of the moves it requires, if any: each
/// alone makes it legal.
fn allowed(dag: &RefactorDag, set: &[usize], node: usize) -> bool {
    let n = &dag.nodes[node];
    !n.conflicts.iter().any(|c| set.contains(c)) && (n.requires.is_empty() || n.requires.iter().any(|r| set.contains(r)))
}

/// The most any completion of `sum` with nodes of `rest` reaches, dimension by dimension.
fn bound(sum: Value, rest: &[usize], value: &[Value]) -> Value {
    rest.iter().fold(sum, |acc, &n| {
        let mut next = acc;
        for (d, v) in next.iter_mut().zip(&value[n]) {
            *d += (*v).max(0);
        }
        next
    })
}

fn add(mut sum: Value, value: &Value) -> Value {
    for (s, v) in sum.iter_mut().zip(value) {
        *s += v;
    }
    sum
}

/// Nodes joined by conflicts or requirements, each sorted, in order of their first node.
fn components(dag: &RefactorDag) -> Vec<Vec<usize>> {
    let mut root: Vec<usize> = (0..dag.nodes.len()).collect();
    fn find(root: &mut [usize], mut n: usize) -> usize {
        while root[n] != n {
            root[n] = root[root[n]];
            n = root[n];
        }
        n
    }
    for node in &dag.nodes {
        for &other in node.conflicts.iter().chain(&node.requires) {
            let (a, b) = (find(&mut root, node.id), find(&mut root, other));
            root[a.max(b)] = a.min(b);
        }
    }
    let mut out: std::collections::BTreeMap<usize, Vec<usize>> = std::collections::BTreeMap::new();
    for n in 0..dag.nodes.len() {
        let r = find(&mut root, n);
        out.entry(r).or_default().push(n);
    }
    out.into_values().collect()
}
