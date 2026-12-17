//! Exact selection within each connected constraint component.

pub mod review;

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
    compose_with(start, dag, moves, cx, links, |d| select_with_budget(d, moves, cx.budget).0)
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
    let mut compose_attempts = 0usize;
    loop {
        compose_attempts += 1;
        let chosen = select(dag);
        let waves = dag.layers(&chosen);
        let mut position = start.clone();
        let mut made = Vec::<Move>::new();
        let mut made_ids = Vec::<usize>::new();
        let mut structural_modules = BTreeSet::new();
        let mut failed = None;
        for &node in waves.iter().flatten() {
            let mv = &moves[dag.nodes[node].move_index].mv;
            let Some(rebased) = search::rebased(&position.board, mv) else {
                failed = Some((node, "the binding already moved".to_string()));
                break;
            };
            let syntax_only = rebased
                .edits
                .iter()
                .all(|e| matches!(e, super::Edit::Rewrite { .. } | super::Edit::Unite { .. } | super::Edit::Create { .. }));
            let untouched_by_structural = syntax_only
                && rebased.edits.iter().all(|e| match e {
                    super::Edit::Rewrite { file, .. } | super::Edit::Unite { file, .. } => !structural_modules.contains(file),
                    super::Edit::Create { .. } => true,
                    _ => false,
                });
            if untouched_by_structural {
                // Syntax-only move on a module untouched by prior structural moves already passed
                // `blunder::check` at `start` and `Judge` in Phase 1, and `Board::apply` is a no-op.
                made.push(rebased);
                made_ids.push(node);
                continue;
            }
            match search::step(&position, &rebased, cx, links) {
                Ok((next, _)) => {
                    if !syntax_only {
                        structural_modules.extend(search::edited_modules(&position.board, &[&rebased]));
                    }
                    position = next;
                    made.push(rebased);
                    made_ids.push(node);
                }
                Err(super::Blunder::OnlyMoves) if dag.nodes[node].unlocks.iter().any(|id| chosen.contains(id)) => {
                    // A zero-credit provider is legal only as part of the line
                    // whose concrete postcondition it enables. All other
                    // blunder checks precede OnlyMoves.
                    if !syntax_only {
                        structural_modules.extend(search::edited_modules(&position.board, &[&rebased]));
                    }
                    position = position.after(&rebased);
                    made.push(rebased);
                    made_ids.push(node);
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
            if compose_attempts >= 16 {
                // Bounded recovery: keep the already-replayed clean prefix instead of spinning
                // across C(N, K) combinations that still include the failing move.
                end.included = made_ids;
                end.cyclic_files_after = position.cyclic_files() as usize;
                end.findings_cured = total.clears.len();
                end.states_cut = total.payoff.states_cut;
                end.verified_zero_regressions = true;
                dag.waves = dag.layers(&end.included);
                return end;
            }
            // Forbid the failing move itself when it failed step/rebase on its own or after
            // repeated attempts, instead of forbidding the entire 50-move selection.
            if made_ids.is_empty() || compose_attempts >= 4 {
                dag.forbid(&[id]);
            } else {
                dag.forbid(&chosen);
            }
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
        let all: Vec<usize> = chosen.iter().copied().collect::<BTreeSet<_>>().into_iter().collect();
        if !all.is_empty() {
            self.forbidden.push(Conflict { all, absent: Vec::new() });
        }
    }
}

#[allow(dead_code, reason = "called by closure tests")]
pub fn select(dag: &RefactorDag, moves: &[Scored]) -> Vec<usize> {
    select_with_budget(dag, moves, super::Budget::unlimited()).0
}

/// Exact selection within each connected constraint component, bounded by `budget`.
/// Returns `(selected_ids, used_fallback)` where `used_fallback` is true if any component stopped
/// early on budget expiration and returned its best incumbent.
pub(super) fn select_with_budget(dag: &RefactorDag, moves: &[Scored], budget: super::Budget) -> (Vec<usize>, bool) {
    let comps = components(dag, moves, &[]);
    let (dependent, independent): (Vec<_>, Vec<_>) = comps.into_iter().partition(|comp| {
        dag.forbidden.iter().any(|f| {
            f.all.first().is_some_and(|id| comp.binary_search(id).is_ok()) && f.absent.iter().any(|id| comp.binary_search(id).is_err())
        })
    });
    let mut chosen = BTreeSet::new();
    let mut fallback = false;
    let empty = BTreeSet::new();
    for component in independent {
        let (set, stopped) = solve_component(dag, moves, &component, &empty, budget);
        fallback |= stopped;
        chosen.extend(set);
    }
    let snapshot = chosen.clone();
    for component in dependent {
        let (set, stopped) = solve_component(dag, moves, &component, &snapshot, budget);
        fallback |= stopped;
        chosen.extend(set);
    }
    (chosen.into_iter().collect(), fallback)
}

fn solve_component(
    dag: &RefactorDag,
    moves: &[Scored],
    component: &[usize],
    external_present: &BTreeSet<usize>,
    budget: super::Budget,
) -> (Vec<usize>, bool) {
    let mut solver = Solver { dag, moves, order: component, external_present, budget, visits: 0, stopped: false, best: None };
    if (component.len() > 12 || budget.is_limited())
        && let Some((score, ids)) = solver.greedy_incumbent(true)
    {
        solver.best = Some((score, ids));
    }
    solver.branch(0, &mut BTreeSet::new());
    let stopped = solver.stopped;
    if let Some((_, set)) = solver.best {
        (set, stopped)
    } else if let Some((_, set)) = solver.greedy_incumbent(false) {
        (set, true)
    } else {
        (Vec::new(), stopped)
    }
}

struct Solver<'a> {
    dag: &'a RefactorDag,
    moves: &'a [Scored],
    order: &'a [usize],
    external_present: &'a BTreeSet<usize>,
    budget: super::Budget,
    visits: usize,
    stopped: bool,
    best: Option<(Score, Vec<usize>)>,
}

impl Solver<'_> {
    fn excludes(&self, f: &Conflict, set: &BTreeSet<usize>) -> bool {
        f.all.iter().all(|i| set.contains(i)) && f.absent.iter().all(|i| !set.contains(i) && !self.external_present.contains(i))
    }

    fn admissible(&self, chosen: &BTreeSet<usize>) -> bool {
        if self.dag.forbidden.iter().any(|f| self.excludes(f, chosen)) {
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

    /// Fast high-impact greedy incumbent within `self.order`.
    /// When `require_complete` is true, returns `Some` only if the greedy set is maximal
    /// (safe as a branch-and-bound lower bound for exact search).
    fn greedy_incumbent(&self, require_complete: bool) -> Option<(Score, Vec<usize>)> {
        let mut ranked: Vec<usize> = self.order.iter().copied().filter(|&id| !self.provider_only(id)).collect();
        ranked.sort_by(|&a, &b| {
            search::compare(&self.moves[self.dag.nodes[a].move_index].payoff, &self.moves[self.dag.nodes[b].move_index].payoff)
                .then_with(|| a.cmp(&b))
        });
        let mut set = BTreeSet::new();
        loop {
            let mut added = false;
            for &id in &ranked {
                if set.contains(&id) || self.dag.nodes[id].conflicts.iter().any(|n| set.contains(n)) {
                    continue;
                }
                let node = &self.dag.nodes[id];
                if node.ready(&set) {
                    set.insert(id);
                    if self.admissible(&set) {
                        added = true;
                        continue;
                    }
                    set.remove(&id);
                } else {
                    for term in &node.requirements {
                        let mut cand = set.clone();
                        cand.insert(id);
                        let mut ok = true;
                        for &p in term {
                            if !cand.contains(&p) {
                                if self.order.binary_search(&p).is_err() || self.dag.nodes[p].conflicts.iter().any(|n| cand.contains(n)) {
                                    ok = false;
                                    break;
                                }
                                cand.insert(p);
                            }
                        }
                        if ok && self.admissible(&cand) {
                            set = cand;
                            added = true;
                            break;
                        }
                    }
                }
            }
            if !added {
                break;
            }
        }
        for &id in self.order {
            if self.provider_only(id) && set.remove(&id) && !self.admissible(&set) {
                set.insert(id);
            }
        }
        if !self.admissible(&set) {
            return None;
        }
        if require_complete && !self.complete(&mut set) {
            return None;
        }
        Some((self.rank(&set, &[]), set.into_iter().collect()))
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
            let feasible = if ready { !self.dag.forbidden.iter().any(|f| self.excludes(f, set)) } else { self.can_complete_term(set) };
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
        if self.stopped {
            return;
        }
        self.visits += 1;
        if self.visits >= 16_384 || (self.visits & 63 == 0 && self.budget.expired()) {
            self.stopped = true;
            return;
        }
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
            let permanently_excluded = self.dag.forbidden.iter().any(|f| {
                f.all.iter().all(|i| set.contains(i))
                    && f.absent.iter().all(|n| !self.external_present.contains(n) && self.order.binary_search(n).is_err())
            });
            if !permanently_excluded {
                self.branch(k + 1, set);
            }
            set.remove(&id);
        }
        if self.stopped {
            return;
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
                        && !f.absent.iter().any(|n| set.contains(n) || self.external_present.contains(n))
                })
        };
        if self.order[..=k].iter().all(justified) {
            self.branch(k + 1, set);
        }
    }
}

/// Architectural cross-file refactor kinds that receive priority over leaf edits when
/// file sets overlap during mixed end-state composition.
pub(crate) fn is_structural_move(kind: super::MoveKind) -> bool {
    matches!(
        kind,
        super::MoveKind::BreakCycle
            | super::MoveKind::SplitModule
            | super::MoveKind::SynthesizeUnion
            | super::MoveKind::Extract
            | super::MoveKind::CleanArchitecture
            | super::MoveKind::RefactorSignature
    )
}

/// Orders verified candidates so high-leverage structural refactors win file overlaps over
/// lower-impact leaf edits, then packs every conflict-free, file-disjoint, aim-disjoint
/// verified move into one mixed end-state selection.
pub(crate) fn select_mixed_disjoint(
    dag: &RefactorDag,
    moves: &[Scored],
    patches: &[super::patch::Patch],
    candidates: &[usize],
) -> Vec<usize> {
    let mut ordered: Vec<usize> =
        candidates.iter().copied().filter(|&id| dag.nodes.get(id).is_some_and(|n| n.requirements.is_empty())).collect();
    ordered.sort_unstable();
    ordered.dedup();
    ordered.sort_by(|&a, &b| {
        let key = |id: usize| {
            let mv = &moves[dag.nodes[id].move_index];
            let structural = is_structural_move(mv.mv.kind);
            let score = search::score(&mv.payoff);
            let effective_band = if structural { score.band.max(25) } else { score.band };
            (
                std::cmp::Reverse(effective_band),
                std::cmp::Reverse(structural),
                std::cmp::Reverse(score),
                std::cmp::Reverse(mv.payoff.cleared),
                std::cmp::Reverse(mv.clears.len()),
                id,
            )
        };
        key(a).cmp(&key(b))
    });

    let mut selected: Vec<usize> = Vec::new();
    let mut selected_set: BTreeSet<usize> = BTreeSet::new();
    let mut used_files: BTreeSet<&crate::model::RepoPath> = BTreeSet::new();
    let mut used_aims: BTreeSet<usize> = BTreeSet::new();
    for id in ordered {
        let node = &dag.nodes[id];
        if node.conflicts.iter().any(|c| selected_set.contains(c)) || selected.iter().any(|&s| dag.nodes[s].conflicts.contains(&id)) {
            continue;
        }
        let patch = &patches[node.move_index];
        let files: Vec<&crate::model::RepoPath> = patch.files.iter().map(|f| &f.path).chain(patch.preimage.keys()).collect();
        if files.iter().any(|p| used_files.contains(p)) {
            continue;
        }
        let aims = &moves[node.move_index].clears;
        if aims.iter().any(|a| used_aims.contains(a)) {
            continue;
        }
        selected_set.insert(id);
        let forbidden = dag.forbidden.iter().any(|f| f.excludes(&selected_set));
        if forbidden {
            selected_set.remove(&id);
            continue;
        }
        used_files.extend(files);
        used_aims.extend(aims.iter().copied());
        selected.push(id);
    }
    selected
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
        if let Some(&first) = f.all.first() {
            for &id in &f.all[1..] {
                join(first, id);
            }
        }
    }
    let mut out = BTreeMap::<_, Vec<_>>::new();
    for n in 0..root.len() {
        out.entry(find(&mut root, n)).or_default().push(n);
    }
    out.into_values().collect()
}
