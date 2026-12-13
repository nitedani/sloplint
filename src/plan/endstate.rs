//! Exact selection within each connected constraint component.

pub(crate) mod review;

use super::dag::{Conflict, RefactorDag};
use super::search::{self, Position, outcome};
use super::{Cost, Link, Move, PlanCx, Scored};
use crate::impact::{self, CauseSet, Effects, Score};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Default)]
pub struct EndState {
    pub patch: super::patch::Patch,
    /// DAG nodes made, in the order they were proven.
    pub included: Vec<usize>,
    /// DAG nodes selected but dropped when the composed Board rejected them, and why.
    pub excluded_for_regression: Vec<(usize, String)>,
    pub cyclic_files_before: usize,
    pub cyclic_files_after: usize,
    /// Reported findings the moves together clear.
    pub findings_cured: usize,
    pub states_cut: crate::program::relations::Count,
    /// Every included move passed the blunder filter on the composed Board, and no rechecked
    /// finding is worse at the end than at the start.
    pub verified_zero_regressions: bool,
    /// Retained in the schema. Selection always completes the exact search.
    pub greedy_fallback: bool,
}

pub fn compose(start: &Position, dag: &mut RefactorDag, moves: &[Scored], cx: &PlanCx, links: &[Link]) -> EndState {
    compose_with(start, dag, moves, cx, links, |d| select(d, moves))
}

pub(super) fn compose_with(
    start: &Position,
    dag: &mut RefactorDag,
    moves: &[Scored],
    cx: &PlanCx,
    links: &[Link],
    select: impl Fn(&RefactorDag) -> Vec<usize>,
) -> EndState {
    let mut end = EndState { cyclic_files_before: start.cyclic_files() as usize, ..EndState::default() };
    loop {
        let chosen = select(dag);
        let waves = dag.layers(&chosen);
        let mut position = start.clone();
        let mut made = Vec::<Move>::new();
        let mut failed = None;
        for &node in waves.iter().flatten() {
            let mv = &moves[dag.nodes[node].move_index].mv;
            let Some(rebased) = search::rebased(&position.board, mv) else {
                failed = Some((node, "the binding already moved".to_string()));
                break;
            };
            match search::step(&position, &rebased, cx, links) {
                Ok((next, _)) => {
                    position = next;
                    made.push(rebased);
                }
                Err(super::Blunder::OnlyMoves) if dag.nodes[node].unlocks.iter().any(|id| chosen.contains(id)) => {
                    // A zero-credit provider is legal only as part of the line
                    // whose concrete postcondition it enables. All other
                    // blunder checks precede OnlyMoves.
                    position = position.after(&rebased);
                    made.push(rebased);
                }
                Err(e) => {
                    failed = Some((node, e.reason()));
                    break;
                }
            }
        }
        let total = outcome(start, &position, &made.iter().collect::<Vec<_>>(), cx, links);
        if let Some((id, reason)) = failed.or_else(|| Some((*chosen.last()?, format!("{} worsens", total.worse?)))) {
            end.excluded_for_regression.push((id, reason));
            dag.forbid(&chosen);
            continue;
        }
        end.included = waves.concat();
        end.cyclic_files_after = position.cyclic_files() as usize;
        end.findings_cured = total.clears.len();
        end.states_cut = total.payoff.states_cut;
        end.verified_zero_regressions = true;
        dag.waves = waves;
        return end;
    }
}

impl RefactorDag {
    pub fn forbid(&mut self, chosen: &[usize]) {
        let set: BTreeSet<_> = chosen.iter().copied().collect();
        let absent = (0..self.nodes.len()).filter(|n| !set.contains(n)).collect();
        self.forbidden.push(Conflict { all: set.into_iter().collect(), absent });
    }
}

pub fn select(dag: &RefactorDag, moves: &[Scored]) -> Vec<usize> {
    let mut chosen = Vec::new();
    for component in components(dag, moves, &[]) {
        let mut solver = Solver { dag, moves, order: &component, best: None };
        solver.branch(0, &mut BTreeSet::new());
        if let Some((_, set)) = solver.best {
            chosen.extend(set);
        }
    }
    chosen.sort_unstable();
    chosen
}

struct Solver<'a> {
    dag: &'a RefactorDag,
    moves: &'a [Scored],
    order: &'a [usize],
    best: Option<(Score, Vec<usize>)>,
}

impl Solver<'_> {
    fn admissible(&self, chosen: &BTreeSet<usize>) -> bool {
        if self.dag.forbidden.iter().any(|f| f.excludes(chosen)) {
            return false;
        }
        let mut pending = chosen.clone();
        let mut done = BTreeSet::new();
        while !pending.is_empty() {
            let n = pending.len();
            pending.retain(|i| {
                if self.dag.nodes[*i].ready(&done) {
                    done.insert(*i);
                    false
                } else {
                    true
                }
            });
            if pending.len() == n {
                return false;
            }
        }
        true
    }

    /// Optimistic bound when rest is nonempty. Every remaining cause is credited,
    /// but no remaining edit costs anything.
    fn rank(&self, set: &BTreeSet<usize>, rest: &[usize]) -> Score {
        let (causes, effects, work) = self.totals(set, rest);
        impact::score(&causes, &effects, &work)
    }

    fn totals(&self, set: &BTreeSet<usize>, rest: &[usize]) -> (CauseSet, Effects, Cost) {
        let mut causes = CauseSet::default();
        let mut effects = Effects::default();
        let mut cost = Cost::default();
        let mut covered = BTreeSet::new();
        for &id in set.iter().chain(rest) {
            let mv = &self.moves[self.dag.nodes[id].move_index];
            let p = &mv.payoff;
            let single = search::score(p);
            causes.band = causes.band.max(single.band);
            if causes.source.is_empty() || single.source < causes.source {
                causes.source = single.source;
            }
            if p.causes.weights.is_empty() {
                if mv.clears.is_empty() || mv.clears.iter().any(|i| !covered.contains(i)) {
                    causes.value = causes.value.saturating_add(if p.causes.count == 0 { single.value } else { p.causes.value });
                    covered.extend(mv.clears.iter().copied());
                }
            } else {
                for (&cause, &value) in &p.causes.weights {
                    if covered.insert(cause) {
                        causes.value = causes.value.saturating_add(value);
                    }
                }
            }
            effects.cycles = effects.cycles.saturating_add(p.cyclic_files.min(0).unsigned_abs());
            effects.states.add(&p.states_cut);
            if !set.contains(&id) {
                continue;
            }
            cost.files_edited += p.cost.files_edited;
            cost.callers += p.cost.callers;
            cost.lines_moved += p.cost.lines_moved;
            cost.inverted += p.cost.inverted;
            cost.newly_exported += p.cost.newly_exported;
        }
        (causes, effects, cost)
    }

    fn provider_only(&self, id: usize) -> bool {
        let n = &self.dag.nodes[id];
        let m = &self.moves[n.move_index];
        !n.unlocks.is_empty() && m.clears.is_empty() && m.payoff.cyclic_files >= 0 && m.payoff.states_cut.is_zero()
    }

    /// A gain may still be possible through a provider that would earn
    /// nothing on its own. Try each unmet term, including nested providers.
    fn can_complete_term(&self, set: &BTreeSet<usize>) -> bool {
        let Some(node) = set.iter().map(|&id| &self.dag.nodes[id]).find(|n| !n.ready(set)) else {
            return self.admissible(set);
        };
        node.requirements.iter().any(|term| {
            let mut next = set.clone();
            for &id in term.iter().filter(|n| !set.contains(n)) {
                if !self.provider_only(id) || self.dag.nodes[id].conflicts.iter().any(|n| next.contains(n)) {
                    return false;
                }
                next.insert(id);
            }
            self.can_complete_term(&next)
        })
    }

    /// Independent gains must all be made. Compare the score of complete plans:
    /// quitting early after a single cheap cure is never a solution.
    fn complete(&self, set: &mut BTreeSet<usize>) -> bool {
        for &id in self.order {
            let node = &self.dag.nodes[id];
            if self.provider_only(id) {
                if set.remove(&id) {
                    let redundant = self.admissible(set);
                    set.insert(id);
                    if redundant {
                        return false;
                    }
                }
                continue;
            }
            if set.contains(&id) || node.conflicts.iter().any(|n| set.contains(n)) {
                continue;
            }
            let ready = node.ready(set);
            set.insert(id);
            let feasible = if ready { !self.dag.forbidden.iter().any(|f| f.excludes(set)) } else { self.can_complete_term(set) };
            set.remove(&id);
            if feasible {
                return false;
            }
        }
        true
    }

    // Components are visited in increasing id order. A later provider can
    // still satisfy a term, even if the consumer has already been selected.
    fn supported(&self, id: usize, through: usize, set: &BTreeSet<usize>) -> bool {
        let terms = &self.dag.nodes[id].requirements;
        terms.is_empty() || terms.iter().any(|term| term.iter().all(|i| *i > through || set.contains(i)))
    }

    fn branch(&mut self, k: usize, set: &mut BTreeSet<usize>) {
        if let Some((best, _)) = &self.best
            && self.rank(set, &self.order[k..]) < *best
        {
            return;
        }
        let Some(&id) = self.order.get(k) else {
            if !self.admissible(set) || !self.complete(set) {
                return;
            }
            let score = self.rank(set, &[]);
            if self.best.as_ref().is_none_or(|(best, _)| score > *best) {
                self.best = Some((score, set.iter().copied().collect()));
            }
            return;
        };
        let node = &self.dag.nodes[id];
        if self.supported(id, id, set) && !node.conflicts.iter().any(|n| set.contains(n)) {
            set.insert(id);
            if !self.dag.forbidden.iter().any(|f| f.absent.is_empty() && f.excludes(set)) {
                self.branch(k + 1, set);
            }
            set.remove(&id);
        }
        // Omitting this provider can invalidate the last term of a prior choice.
        if node.unlocks.iter().any(|&consumer| set.contains(&consumer) && !self.supported(consumer, id, set)) {
            return;
        }
        // A ready omission in a complete plan must have a possible conflict.
        // For exact assignments, dropping a second premise can make the first
        // omission redundant. Prune as soon as every such conflict is impossible.
        let possible = |i: &usize| set.contains(i) || *i > id;
        let justified = |&omitted: &usize| {
            let n = &self.dag.nodes[omitted];
            set.contains(&omitted)
                || self.provider_only(omitted)
                || !n.ready(set)
                || n.conflicts.iter().any(possible)
                || self.dag.forbidden.iter().any(|f| {
                    f.all.contains(&omitted)
                        && f.all.iter().all(|i| *i == omitted || possible(i))
                        && !f.absent.iter().any(|n| set.contains(n))
                })
        };
        if self.order[..=k].iter().all(justified) {
            self.branch(k + 1, set);
        }
    }
}

fn components(dag: &RefactorDag, moves: &[Scored], patches: &[super::patch::Patch]) -> Vec<Vec<usize>> {
    let mut root: Vec<usize> = (0..dag.nodes.len()).collect();
    fn find(root: &mut [usize], mut n: usize) -> usize {
        while root[n] != n {
            root[n] = root[root[n]];
            n = root[n];
        }
        n
    }
    let mut join = |a, b| {
        let (a, b) = (find(&mut root, a), find(&mut root, b));
        root[a.max(b)] = a.min(b);
    };
    let mut writers = BTreeMap::new();
    let mut providers = BTreeMap::new();
    for n in &dag.nodes {
        for &other in n.conflicts.iter().chain(n.requirements.iter().flatten()) {
            join(n.id, other);
        }
        if let Some(patch) = patches.get(n.move_index) {
            for file in &patch.files {
                if let Some(other) = writers.insert(&file.path, n.id) {
                    join(n.id, other);
                }
            }
        }
        let mv = &moves[n.move_index];
        for &cause in mv.clears.iter().chain(mv.payoff.causes.weights.keys()) {
            if let Some(other) = providers.insert(cause, n.id) {
                join(n.id, other);
            }
        }
    }
    for f in &dag.forbidden {
        for &id in f.all.iter().chain(&f.absent) {
            join(f.all[0], id);
        }
    }
    let mut out = BTreeMap::<_, Vec<_>>::new();
    for n in 0..root.len() {
        out.entry(find(&mut root, n)).or_default().push(n);
    }
    out.into_values().collect()
}
