//! Judge proposals and the selected combination on fresh, linked revisions. Never invoke the planner from a build.

use super::patch::{Blocker, FileOp, Patch, materialize_lazy};
use super::recheck::{self, Checked, Judge};
use super::search::{self, Position};
use super::{Board, Edit, Move, Plan, PlanCx, Scored, Unproven, dag, endstate};
use crate::finding::Key;
use crate::impact::{CauseSet, Model};
use crate::model::{Program, RepoPath};
use crate::{diff, targets};
use std::collections::{BTreeMap, BTreeSet};

fn reject(plan: &mut Plan, mv: &Move, why: Blocker) {
    let mut advice = search::advice(mv, Unproven::NoGain);
    advice.classification = match &why {
        Blocker::Open(_) => "open_api",
        Blocker::Regression(_) | Blocker::Oversized(_) => "real_regression",
        Blocker::NoBenefit => "no_benefit",
        _ => "unresolved_impl",
    };
    advice.reason = why.reason();
    plan.advice.push(advice);
}

fn local_check(base: &Program, cx: &PlanCx, patch: &Patch) -> Result<(), Blocker> {
    for change in &patch.files {
        let Some(file) = base.file(&change.path) else { continue };
        let Some(after) = &change.after else { continue };
        let local = recheck::analyze_as(base, cx.policy, file, after);
        let before = recheck::analyze_as(base, cx.policy, file, change.before.as_deref().unwrap());
        let mut old = BTreeMap::new();
        for f in before.findings {
            *old.entry(f.rule).or_insert(0usize) += 1;
        }
        for f in local.findings {
            let count = old.entry(f.rule).or_default();
            if *count == 0 && cx.policy.priority(f.rule, &f.path, base.profile(&f.path)).is_some() && patch.mapping.is_empty() {
                return Err(Blocker::Regression(format!("new {} at {}:{}", f.rule.name(), f.path, f.span.line)));
            }
            *count = count.saturating_sub(1);
        }
    }
    Ok(())
}

pub(super) fn together(base: &Program, patches: &[Patch], ids: &[usize]) -> Result<Patch, Blocker> {
    // A newly unlocked proposal may have been compiled on a previous wave.
    // Compose every matching preimage together before advancing the snapshot.
    let mut snapshot = base.snapshot.clone();
    let mut pending = ids.to_vec();
    let mut first = true;
    let mut patch = loop {
        let (ready, later): (Vec<_>, Vec<_>) =
            pending.into_iter().partition(|&id| patches[id].files.iter().all(|f| snapshot.text(&f.path) == f.before.as_ref()));
        if ready.is_empty()
            && let Some(file) = later.iter().flat_map(|&id| &patches[id].files).find(|f| snapshot.text(&f.path) != f.before.as_ref())
        {
            return Err(Blocker::Source(file.path.clone()));
        }
        let ops = ready.iter().flat_map(|&id| patches[id].ops.iter().cloned()).collect();
        let delta = Patch::from_ops_lazy(&snapshot, ops)?;
        if first && later.is_empty() {
            break delta;
        }
        snapshot = delta.apply(&snapshot)?;
        if later.is_empty() {
            break Patch::between_lazy(&base.snapshot, &snapshot)?;
        }
        pending = later;
        first = false;
    };
    for &i in ids {
        patch.mapping.extend(patches[i].mapping.clone());
    }
    Ok(patch)
}

fn intersect(a: &Patch, b: &Patch) -> bool {
    a.ops.iter().any(|op| {
        b.ops.iter().any(|other| match (op, other) {
            (FileOp::Replace(p, r, _), FileOp::Replace(q, s, _)) => p == q && r.start < s.end && s.start < r.end,
            (FileOp::Create(p, _), FileOp::Create(q, _)) => p.as_str().eq_ignore_ascii_case(q.as_str()),
            (FileOp::Remove(p), _) => b.preimage.contains_key(p),
            (_, FileOp::Remove(q)) => a.preimage.contains_key(q),
            _ => false,
        })
    })
}

/// Retain the evidence, never the Program, for repeated prerequisite and
/// withdrawal trials. A proposal earns only the difference to its own prefix.
#[derive(Clone, Default)]
struct Observation {
    closed: BTreeMap<Key, usize>,
    cycles: i32,
}

type Revision = Vec<(RepoPath, Option<std::sync::Arc<str>>)>;

/// Alternative derivations, withdrawals and finality probes often produce
/// identical overlays. The judge and baseline are fixed for the entire run.
/// Share only the immutable file bytes and the verdict, never a Program.
struct Trials<'a> {
    judge: Judge<'a>,
    review: bool,
    cycles: i32,
    seen: BTreeMap<Revision, Result<Observation, Blocker>>,
}

fn cyclic_files(program: &Program) -> i32 {
    let edges = &program.runtime_edges;
    crate::rules::module_cycle::components(edges, |e| e.to)
        .into_iter()
        .filter(|c| c.len() > 1 || edges[c[0]].iter().any(|e| e.to == c[0]))
        .map(|c| c.len() as i32)
        .sum()
}

impl Trials<'_> {
    fn check(&mut self, patch: &Patch, need_program: bool) -> Result<(Observation, Option<Checked>), Blocker> {
        let revision: Revision = patch.files.iter().map(|f| (f.path.clone(), f.after.clone())).collect();
        if let Some(result) = self.seen.get(&revision)
            && (!need_program || result.is_err())
        {
            return result.clone().map(|obs| (obs, None));
        }
        let result = self.judge.judge(patch).and_then(|checked| {
            if let Some((_, why)) = checked.regressions.first() {
                return Err(Blocker::Regression(why.clone()));
            }
            let cycles = cyclic_files(&checked.program);
            let evidence = Observation { closed: checked.closed.clone(), cycles: cycles - self.cycles };
            Ok((evidence, need_program.then_some(checked)))
        });
        self.seen.insert(revision, result.as_ref().map(|(e, _)| e.clone()).map_err(Clone::clone));
        result
    }

    fn observe(&mut self, patch: &Patch) -> Result<Observation, Blocker> {
        self.check(patch, false).map(|(obs, _)| obs)
    }
}

impl Observation {
    fn marginal(&self, before: &Self, cx: &PlanCx, mv: &Scored) -> (Vec<usize>, i32) {
        let mut keys = self.closed.clone();
        for (k, n) in &before.closed {
            if let Some(after) = keys.get_mut(k) {
                *after = after.saturating_sub(*n);
            }
        }
        let mut clears = BTreeSet::new();
        for &i in mv.mv.aims.iter().chain(&mv.clears) {
            if clears.contains(&i) {
                continue;
            }
            let key = cx.reported[i].finding.key();
            if let Some(n) = keys.get_mut(&key).filter(|n| **n > 0) {
                *n -= 1;
                clears.insert(i);
            }
        }
        (clears.into_iter().collect(), self.cycles - before.cycles)
    }
}

fn describe(mv: &mut Scored, patch: &Patch, cx: &PlanCx, model: &Model, impacts: &[u64]) {
    let cost = &mut mv.payoff.cost;
    cost.files_edited = patch.files.len() as u32;
    cost.lines_moved = patch
        .files
        .iter()
        .map(|f| {
            if f.unified.is_empty() {
                crate::rules::pr_oversized::changed_lines(f.before.as_deref().unwrap_or_default(), f.after.as_deref().unwrap_or_default())
                    as u32
            } else {
                f.unified.lines().skip(2).filter(|s| s.starts_with(['+', '-'])).count() as u32
            }
        })
        .sum();
    let mut cleared = [0; 4];
    for &i in &mv.clears {
        cleared[cx.reported[i].priority as usize] += 1;
    }
    mv.payoff.cleared = cleared;
    mv.payoff.causes = CauseSet::from_ids(cx.reported, impacts, mv.clears.iter().copied());
    mv.payoff.targets_cleared = cx.targets.list.iter().filter(|t| t.causes.iter().all(|i| mv.clears.contains(i))).count() as u32;
    let users = mv
        .clears
        .iter()
        .filter_map(|&i| {
            let f = &cx.reported[i];
            Some(model.production_users(cx.program.file(&f.finding.path)?, f))
        })
        .flatten()
        .collect::<BTreeSet<_>>();
    let files = patch.files.len();
    mv.explanation = format!("{files} file{} changed", if files == 1 { "" } else { "s" });
    if !users.is_empty() {
        let n = users.len();
        mv.explanation.push_str(&format!(" · used by {n} production declaration{}", if n == 1 { "" } else { "s" }));
    }
}

pub(super) fn finish(plan: &mut Plan, cx: &PlanCx, raw: Vec<crate::finding::Finding>, start: &Position) {
    if plan.moves.is_empty() {
        plan.endstate = endstate::compose(start, &mut plan.dag, &plan.moves, cx, &plan.links);
        return;
    }
    let judge = Judge::at(cx.program, cx.policy, raw);
    let mut proposals = Vec::<Scored>::new();
    let mut patches = Vec::new();
    let mut origin = Vec::new();
    for (old, m) in std::mem::take(&mut plan.moves).into_iter().enumerate() {
        let patch = match materialize_lazy(cx.program, &m.mv.edits) {
            Ok(p) => p,
            Err(e) => {
                reject(plan, &m.mv, e);
                continue;
            }
        };
        origin.push(old);
        proposals.push(m);
        patches.push(patch);
    }
    let index: BTreeMap<_, _> = origin.iter().enumerate().map(|(i, &old)| (old, i)).collect();
    let mut failed = BTreeMap::new();
    let mut cleared = BTreeMap::new();
    let before = cyclic_files(cx.program);
    let mut trials = Trials { judge, review: false, cycles: before, seen: BTreeMap::from([(Vec::new(), Ok(Observation::default()))]) };
    let mut cache = BTreeMap::from([(Vec::new(), Ok(Observation::default()))]);
    let mut assess = |mut ids: Vec<usize>| {
        ids.sort_unstable();
        cache
            .entry(ids.clone())
            .or_insert_with(|| {
                if let [id] = ids[..] {
                    trials.observe(&patches[id])
                } else {
                    together(cx.program, &patches, &ids).and_then(|p| trials.observe(&p))
                }
            })
            .clone()
    };
    for (i, &old) in origin.iter().enumerate() {
        let providers: Vec<Vec<_>> =
            plan.dag.nodes[old].requirements.iter().filter_map(|term| term.iter().map(|n| index.get(n).copied()).collect()).collect();
        let mut credit: Option<(Vec<usize>, i32)> = None;
        let mut reason = Blocker::NoBenefit;
        let terms = dag::prove_terms(&providers, |term| {
            let Ok(prefix) = assess(term.to_vec()) else {
                return false;
            };
            let mut ids = term.to_vec();
            ids.push(i);
            let after = match assess(ids) {
                Ok(result) => result,
                Err(why) => {
                    if term.is_empty() {
                        reason = why;
                    }
                    return false;
                }
            };
            let (gain, cycles) = after.marginal(&prefix, cx, &proposals[i]);
            if gain.is_empty() && cycles >= 0 {
                return false;
            }
            if let Some((guaranteed, delta)) = &mut credit {
                // A disjunction may only promise credit earned by every term.
                let common: Vec<_> = guaranteed.iter().copied().filter(|n| gain.contains(n)).collect();
                if common.is_empty() && cycles.max(*delta) >= 0 {
                    return false;
                }
                *guaranteed = common;
                *delta = cycles.max(*delta);
            } else {
                credit = Some((gain, cycles));
            }
            true
        });
        if let Some((gain, cycles)) = credit {
            cleared.insert(i, gain);
            proposals[i].payoff.cyclic_files = cycles;
            plan.dag.nodes[old].requirements =
                terms.into_iter().filter(|t| !t.is_empty()).map(|term| term.into_iter().map(|n| origin[n]).collect()).collect();
        } else {
            failed.insert(i, reason);
        }
    }
    // A verified, zero-credit provider can be indispensable. Keep it only
    // when an independently checked term actually required its presence.
    let mut needed: Vec<_> = cleared.keys().copied().collect();
    while let Some(i) = needed.pop() {
        for &provider in plan.dag.nodes[origin[i]].requirements.iter().flatten() {
            let Some(&j) = index.get(&provider) else {
                continue;
            };
            if failed.get(&j) == Some(&Blocker::NoBenefit) {
                failed.remove(&j);
                cleared.insert(j, Vec::new());
                proposals[j].payoff.cyclic_files = 0;
                proposals[j].payoff.states_cut = Default::default();
                needed.push(j);
            }
        }
    }
    loop {
        let n = failed.len();
        for (i, &old) in origin.iter().enumerate() {
            let terms = &plan.dag.nodes[old].requirements;
            if !terms.is_empty() && terms.iter().all(|term| term.iter().any(|id| index.get(id).is_none_or(|j| failed.contains_key(j)))) {
                failed.insert(i, Blocker::Unsupported("no verified prerequisite set remains".into()));
            }
        }
        if n == failed.len() {
            break;
        }
    }
    let model = Model::new(cx.program);
    let mut available = Vec::new();
    for (i, (mut m, patch)) in proposals.into_iter().zip(patches).enumerate() {
        if let Some(e) = failed.remove(&i) {
            reject(plan, &m.mv, e);
            continue;
        }
        m.clears = cleared.remove(&i).unwrap();
        describe(&mut m, &patch, cx, &model, &start.impacts);
        available.push((m, patch, origin[i]));
    }
    available.sort_by(|a, b| search::compare(&a.0.payoff, &b.0.payoff).then_with(|| a.0.mv.edits.cmp(&b.0.mv.edits)));
    let order: Vec<_> = available.iter().map(|a| a.2).collect();
    (plan.moves, plan.patches) = available.into_iter().map(|(m, p, _)| (m, p)).unzip();
    let mut dag = plan.dag.project(&order);
    for (i, a) in plan.patches.iter().enumerate() {
        for (j, b) in plan.patches.iter().enumerate().skip(i + 1) {
            if intersect(a, b) && !dag.nodes[i].conflicts.contains(&j) {
                dag.nodes[i].conflicts.push(j);
                dag.nodes[j].conflicts.push(i);
            }
        }
    }
    plan.dag = dag;
    plan.best.fill(None);
    plan.lines.clear();
    let mut tried = BTreeSet::new();
    let mut after_first = false;
    loop {
        let Some(checked) = choose(plan, cx, &mut trials, start, after_first) else {
            break;
        };
        if !discover(plan, cx, &mut trials, &checked, &mut tried) {
            break;
        }
        after_first = true;
    }
    let rank = crate::impact::rank(plan, &start.impacts);
    let mut by_score: Vec<_> = (0..plan.moves.len()).collect();
    by_score.sort_by_cached_key(|&id| std::cmp::Reverse(rank.score(plan, id)));
    for id in by_score {
        for t in search::targets_of(&plan.moves[id].mv, cx) {
            plan.best[t].get_or_insert(id);
        }
    }
    for &id in &plan.endstate.included {
        plan.lines.push(super::Line { moves: vec![id], payoff: plan.moves[id].payoff.clone(), beats_next_on: None });
    }
    for a in &mut plan.advice {
        if let Some(index) = plan.moves.iter().position(|m| !a.aims.is_empty() && a.aims.iter().all(|i| m.clears.contains(i))) {
            a.classification = "alternative";
            a.reason = format!("covered by move {}", index + 1);
        }
    }
    for patch in &mut plan.patches {
        patch.ensure_unified();
    }
    plan.endstate.patch.ensure_unified();
}

/// A stuck preimage depends only on its connected writers. Follow each
/// selected multi-file patch to the files that gate its applicability. An
/// unselected writer of any of those files remains a possible repair.
fn writer_conflict(plan: &Plan, base: &Program, ids: &[usize], failure: &Blocker) -> Option<(dag::Conflict, Vec<usize>)> {
    let (Blocker::Source(path) | Blocker::Overlap(path)) = failure else {
        return None;
    };
    let mut paths = BTreeSet::from([path]);
    let mut all = BTreeSet::new();
    loop {
        let n = all.len();
        for &id in ids {
            let patch = &plan.patches[id];
            if patch.files.iter().any(|f| paths.contains(&f.path)) && all.insert(id) {
                paths.extend(patch.files.iter().map(|f| &f.path));
            }
        }
        if n == all.len() {
            break;
        }
    }
    let absent =
        (0..plan.patches.len()).filter(|id| !all.contains(id) && plan.patches[*id].files.iter().any(|f| paths.contains(&f.path))).collect();
    let all: Vec<_> = ids.iter().copied().filter(|i| all.contains(i)).collect();
    let fails = |trial: &[usize]| together(base, &plan.patches, trial).is_err_and(|e| e == *failure);
    if all.is_empty() || !fails(&all) {
        return None;
    }
    let minimal = dag::isolate(all.clone(), |trial| !plan.dag.layers(trial).is_empty() && fails(trial));
    Some((dag::Conflict { all, absent }, minimal))
}

/// A diagnostic reproduced by re-parsing just one file can only be
/// repaired by changing that file. Keep every alternate writer eligible.
/// For a whole-program failure there is no such frame: use the exact set.
fn local_conflict(plan: &Plan, cx: &PlanCx, ids: &[usize], failure: &Blocker) -> Option<(dag::Conflict, Vec<usize>)> {
    let Blocker::Regression(why) = failure else {
        return None;
    };
    let patch = together(cx.program, &plan.patches, ids).ok()?;
    let reproduces = |f: &super::patch::FileChange| {
        let file = Patch { files: vec![f.clone()], ..Default::default() };
        matches!(local_check(cx.program,cx,&file), Err(Blocker::Regression(m)) if m.eq_ignore_ascii_case(why))
    };
    let path = &patch.files.iter().find(|f| reproduces(f))?.path;
    let (all, absent): (Vec<_>, Vec<_>) =
        (0..plan.patches.len()).filter(|&i| plan.patches[i].files.iter().any(|f| &f.path == path)).partition(|i| ids.contains(i));
    if all.is_empty() {
        return None;
    }
    let minimal = dag::isolate(all.clone(), |trial| {
        together(cx.program, &plan.patches, trial).is_ok_and(|delta| delta.files.iter().any(|f| &f.path == path && reproduces(f)))
    });
    Some((dag::Conflict { all, absent }, minimal))
}

fn choose(plan: &mut Plan, cx: &PlanCx, trials: &mut Trials, start: &Position, after_first: bool) -> Option<Checked> {
    let mut exclusions = std::mem::take(&mut plan.endstate.excluded_for_regression);
    let checked = loop {
        let select = |dag: &dag::RefactorDag| {
            if trials.review {
                endstate::review::select(dag, &plan.moves, &plan.patches, cx)
            } else {
                endstate::select_with_budget(dag, &plan.moves, cx.budget).0
            }
        };
        let mut end = if after_first {
            let selected = select(&plan.dag);
            plan.dag.waves = plan.dag.layers(&selected);
            endstate::EndState {
                included: plan.dag.waves.concat(),
                cyclic_files_before: start.cyclic_files() as usize,
                states_cut: selected.iter().map(|&id| plan.moves[id].payoff.states_cut.clone()).sum(),
                ..Default::default()
            }
        } else {
            endstate::compose_with(start, &mut plan.dag, &plan.moves, cx, &plan.links, select)
        };
        let ids = &end.included;
        if ids.is_empty() {
            plan.endstate = end;
            break None;
        }
        let reviewing = trials.review;
        if !reviewing
            && let Ok(probe) = together(cx.program, &plan.patches, ids)
            && endstate::review::exceeds_limits(&probe, cx)
        {
            trials.review = true;
            continue;
        }
        let mut check = |ids: &[usize], need_program| -> Result<_, Blocker> {
            let patch = together(cx.program, &plan.patches, ids)?;
            let (evidence, checked) = trials.check(&patch, need_program)?;
            let claims: BTreeSet<_> = ids.iter().flat_map(|&id| plan.moves[id].clears.iter().copied()).collect();
            let mut closed = evidence.closed;
            for i in claims {
                let Some(count) = closed.get_mut(&cx.reported[i].finding.key()).filter(|n| **n > 0) else {
                    return Err(Blocker::NoBenefit);
                };
                *count -= 1;
            }
            Ok((checked, patch, evidence.cycles))
        };
        match check(ids, true) {
            Ok((checked, patch, cycle_delta)) => {
                let checked = checked.expect("selected revision requested its linked program");
                end.findings_cured = checked.closed.values().sum();
                end.cyclic_files_after = (end.cyclic_files_before as i32 + cycle_delta) as usize;
                end.patch = patch;
                end.verified_zero_regressions = true;
                plan.endstate = end;
                break Some(checked);
            }
            Err(failure) => {
                let why = failure.reason();
                if !reviewing && matches!(failure, Blocker::Oversized(_)) {
                    // Only the active gate can turn on the review constraint.
                    // Keep all individual proofs available to the next solve.
                    trials.review = true;
                    exclusions.extend(ids.iter().map(|&id| (id, why.clone())));
                    continue;
                }
                if let Some((exact, relevant)) =
                    writer_conflict(plan, cx.program, ids, &failure).or_else(|| local_conflict(plan, cx, ids, &failure))
                {
                    exclusions.extend(relevant.into_iter().map(|id| (id, why.clone())));
                    plan.dag.forbidden.push(exact);
                    continue;
                }
                let failing = dag::isolate(ids.clone(), |trial| check(trial, false).is_err_and(|e| e == failure));
                for &id in &failing {
                    exclusions.push((id, why.clone()));
                }
                // Record only the minimal failing clause so unrelated conflict groups stay split.
                plan.dag.forbid(&failing);
            }
        }
    };
    exclusions.retain(|(id, _)| !plan.endstate.included.contains(id));
    exclusions.sort();
    exclusions.dedup();
    plan.endstate.excluded_for_regression.extend(exclusions);
    checked
}

/// A recipe discovered on a later revision may read many changed files.
/// Replay subsets of the providers instead of ordering all readers behind
/// every writer. Fixed preimages cheaply reject irrelevant combinations.
fn prerequisites(
    plan: &Plan,
    cx: &PlanCx,
    trials: &mut Trials,
    patch: &Patch,
    reads: &BTreeSet<RepoPath>,
    aims: &[usize],
) -> Vec<Vec<usize>> {
    let mut providers = BTreeSet::new();
    for &id in &plan.endstate.included {
        if plan.patches[id].files.iter().any(|f| reads.contains(&f.path)) {
            providers.insert(id);
        }
    }
    // Include alternate producers of the same preimages and the complete
    // dependency ancestry of each producer.
    for (id, p) in plan.patches.iter().enumerate() {
        if p.files.iter().any(|f| patch.files.iter().any(|g| f.path == g.path && f.after == g.before)) {
            providers.insert(id);
        }
    }
    let mut pending: Vec<_> = providers.iter().copied().collect();
    while let Some(i) = pending.pop() {
        for &id in plan.dag.nodes[i].requirements.iter().flatten() {
            if providers.insert(id) {
                pending.push(id);
            }
        }
    }
    dag::prove_terms(&[providers.into_iter().collect()], |term| {
        if term.iter().any(|&i| plan.dag.nodes[i].conflicts.iter().any(|j| term.contains(j))) {
            return false;
        }
        if !term.is_empty() && plan.dag.layers(term).is_empty() {
            return false;
        }
        let Ok(prefix) = together(cx.program, &plan.patches, term) else {
            return false;
        };
        let Ok(base) = prefix.apply(&cx.program.snapshot) else {
            return false;
        };
        let Ok(head) = patch.apply(&base) else {
            return false;
        };
        let Ok(combined) = Patch::between_lazy(&cx.program.snapshot, &head) else {
            return false;
        };
        let Ok(after) = trials.observe(&combined) else {
            return false;
        };
        let mut closed = after.closed;
        if !term.is_empty() {
            let Ok(before) = trials.observe(&prefix) else {
                return false;
            };
            for (k, n) in before.closed {
                let Some(count) = closed.get_mut(&k).filter(|v| **v >= n) else {
                    return false;
                };
                *count -= n;
            }
        }
        for &i in aims {
            let Some(n) = closed.get_mut(&cx.reported[i].finding.key()).filter(|v| **v > 0) else {
                return false;
            };
            *n -= 1;
        }
        true
    })
}

type Attempt = (Vec<usize>, BTreeMap<RepoPath, u128>, Vec<Edit>);

/// Generate on the committed candidate revision. Re-open selection with all
/// alternatives whenever an additional observed cause can be cured.
fn discover(plan: &mut Plan, cx: &PlanCx, trials: &mut Trials, checked: &Checked, tried: &mut BTreeSet<Attempt>) -> bool {
    let count = plan.moves.len();
    let keys: BTreeMap<Key, usize> = cx.reported.iter().enumerate().map(|(i, f)| (f.finding.key(), i)).collect();

    // Appending one more file to a full review would hide alternatives that
    // could replace an earlier choice. Probe the new change at this position.
    // The prerequisite proof and final check still start from the original.
    let follow_up = trials.review.then(|| checked.follow_up(cx.policy));
    let after = &checked.program;
    let reported = diff::full_scan(after, checked.findings.clone(), cx.policy);
    let model = Model::new(after);
    let impacts: Vec<_> = reported.iter().map(|f| model.impact(f)).collect();
    let targets = targets::synthesize(&reported, &impacts, &targets::Extents::of(after, |_| true), &after.snapshot);
    let next = PlanCx { program: after, policy: cx.policy, reported: &reported, targets: &targets, budget: cx.budget };
    let board = Board::new(after);
    for g in super::GENERATORS {
        for mut mv in g.seeds(&next).into_iter().chain(g.on(&board, &next)) {
            let aims: Vec<_> = mv.aims.iter().filter_map(|&i| keys.get(&reported[i].finding.key()).copied()).collect();
            if aims.is_empty() || mv.edits.is_empty() || aims.iter().all(|i| checked.closed.contains_key(&cx.reported[*i].finding.key())) {
                continue;
            }
            let Ok(patch) = materialize_lazy(after, &mv.edits) else { continue };
            if plan.patches.iter().any(|p| {
                p.files.len() == patch.files.len()
                    && p.files.iter().zip(&patch.files).all(|(a, b)| a.path == b.path && a.before == b.before && a.after == b.after)
            }) || !tried.insert((aims.clone(), patch.preimage.clone(), mv.edits.clone()))
            {
                continue;
            }
            let changed = |path: &RepoPath| after.snapshot.text(path) != cx.program.snapshot.text(path);
            let mut reads = BTreeSet::new();
            for f in &patch.files {
                reads.insert(f.path.clone());
                let Some(file) = after.file(&f.path) else {
                    continue;
                };
                for (_, dep, _) in after.imports.of(file) {
                    reads.insert(after.files[dep].path.clone());
                }
                for d in after.decls_of(file) {
                    for &u in &after.symbols.users[d] {
                        reads.insert(after.files[after.symbols.decls[u].0].path.clone());
                    }
                }
            }
            // Retry a failed identical recipe only when an input changed.
            if !reads.iter().any(changed) && plan.advice.iter().any(|a| a.aims == aims && a.edits == mv.edits) {
                continue;
            }
            let clears: Vec<_> = if let Some(judge) = &follow_up {
                let Ok(candidate) = judge.judge(&patch) else { continue };
                if !candidate.regressions.is_empty() {
                    continue;
                }
                aims.into_iter().filter(|&i| candidate.closed.contains_key(&cx.reported[i].finding.key())).collect()
            } else {
                let Ok(snapshot) = patch.apply(&after.snapshot) else { continue };
                let Ok(total) = Patch::between_lazy(&cx.program.snapshot, &snapshot) else { continue };
                let Ok(candidate) = trials.observe(&total) else { continue };
                if !checked.closed.iter().all(|(k, n)| candidate.closed.get(k) >= Some(n)) {
                    continue;
                }
                aims.into_iter()
                    .filter(|&i| {
                        let key = cx.reported[i].finding.key();
                        candidate.closed.get(&key) > checked.closed.get(&key)
                    })
                    .collect()
            };
            if clears.is_empty() {
                continue;
            }
            mv.aims = clears.clone();
            for step in &mut mv.steps {
                step.at = step.at.and_then(|(f, s)| Some((cx.program.file(&after.files[f].path)?, s)));
            }
            // The old file indices remain the coordinates for legacy output.
            // New files and removals are represented by their file operations.
            mv.edits = patch
                .files
                .iter()
                .filter_map(|f| {
                    let file = cx.program.file(&f.path)?;
                    let before = f.before.as_deref()?;
                    Some(Edit::Rewrite { file, span: super::syntax::span(before, 0..before.len()), text: f.after.as_deref()?.into() })
                })
                .collect();
            let id = plan.moves.len();
            let mut scored =
                Scored { mv, clears, payoff: Default::default(), touches: vec![], carries: vec![], explanation: String::new() };
            let model = Model::new(cx.program);
            describe(&mut scored, &patch, cx, &model, &cx.reported.iter().map(|f| model.impact(f)).collect::<Vec<_>>());
            let mut requirements = prerequisites(plan, cx, trials, &patch, &reads, &scored.clears);
            if requirements.is_empty() {
                continue;
            }
            if requirements[0].is_empty() {
                requirements.clear();
            }
            let requires: Vec<_> = requirements.iter().flatten().copied().collect::<BTreeSet<_>>().into_iter().collect();
            for other in 0..id {
                if !requires.contains(&other) && intersect(&patch, &plan.patches[other]) {
                    plan.dag.nodes[other].conflicts.push(id);
                }
            }
            let conflicts = (0..id).filter(|&n| plan.dag.nodes[n].conflicts.contains(&id)).collect();
            let mut footprint = dag::Footprint::default();
            footprint.files.extend(patch.files.iter().filter_map(|f| cx.program.file(&f.path)));
            footprint.reads.extend(reads.iter().filter_map(|f| cx.program.file(f)));
            if requires.is_empty() {
                plan.dag.roots.push(id);
            }
            for &i in &requires {
                plan.dag.nodes[i].unlocks.push(id);
            }
            // Only offer this newly discovered proposal as a potential repair for conflicts
            // whose files overlap it, keeping unrelated conflict groups decoupled.
            let patch_paths: BTreeSet<&RepoPath> = patch.files.iter().map(|f| &f.path).collect();
            for f in &mut plan.dag.forbidden {
                let overlaps = f
                    .all
                    .iter()
                    .any(|&other| plan.patches.get(other).is_some_and(|p| p.files.iter().any(|pf| patch_paths.contains(&pf.path))));
                if overlaps {
                    f.absent.push(id);
                }
            }
            plan.dag.nodes.push(dag::DagNode { id, move_index: id, requirements, conflicts, footprint, requires, ..Default::default() });
            plan.moves.push(scored);
            plan.patches.push(patch);
        }
    }
    plan.moves.len() != count
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{Filters, Policy};
    use crate::plan::{MoveKind, Proof};
    use crate::snapshot::Snapshot;

    #[test]
    fn preimage_conflict_keeps_alternate_writers_and_ignores_unrelated_files() {
        let snapshot = Snapshot::from_texts(&[("a.ts", "xyz"), ("other.ts", "abc")]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let base = crate::program::analyze(&snapshot, &policy).unwrap().program;
        let edit = |s: &Snapshot, path: &str, i, replacement: &str| {
            Patch::from_ops(s, vec![FileOp::Replace(RepoPath::new(path), i..i + 1, replacement.into())]).unwrap()
        };
        let first = edit(&snapshot, "a.ts", 0, "X");
        let later = edit(&first.apply(&snapshot).unwrap(), "a.ts", 1, "Y");
        let patches =
            vec![first, later, edit(&snapshot, "a.ts", 2, "Z"), edit(&snapshot, "other.ts", 0, "A"), edit(&snapshot, "a.ts", 2, "Q")];
        let mut plan = Plan { patches, ..Default::default() };
        plan.dag.nodes = (0..5).map(|id| dag::DagNode { id, move_index: id, ..Default::default() }).collect();
        plan.dag.record(BTreeMap::from([(1, vec![vec![0]])]));
        assert!(together(&base, &plan.patches, &[0, 1, 3]).is_ok());
        let chosen = [0, 2, 3, 1];
        let failure = together(&base, &plan.patches, &chosen).unwrap_err();
        let (conflict, minimal) = writer_conflict(&plan, &base, &chosen, &failure).unwrap();
        assert_eq!(minimal, [0, 2, 1]);
        assert_eq!(conflict.absent, [4]);
        assert!(conflict.excludes(&BTreeSet::from([0, 1, 2])));
        assert!(conflict.excludes(&BTreeSet::from(chosen)));
        assert!(!conflict.excludes(&BTreeSet::from([0, 1, 3])));
    }

    #[test]
    fn unrelated_sibling_cannot_earn_another_moves_credit() {
        let values = "export const local = 1\nexport const other = 2\nexport function get() { return local + other }\n";
        let snapshot = Snapshot::from_texts(&[
            ("package.json", r#"{"private":true,"main":"src/main.ts"}"#),
            ("src/main.ts", "import { get } from './values'\nconsole.log(get())\n"),
            ("src/values.ts", values),
        ]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let (program, raw) = crate::program::build(&snapshot, &policy).unwrap();
        let reported = diff::full_scan(&program, crate::gate::gate(&program, raw.clone(), &policy), &policy);
        let mut exports = reported.iter().enumerate().filter(|(_, r)| r.finding.rule.name() == "unused-export");
        let (first, r) = exports.next().unwrap();
        let second = exports.next().unwrap().0;
        let file = program.file(&r.finding.path).unwrap();
        let start = values[..r.finding.span.start as usize].rfind("export ").unwrap();
        let targets = targets::Targets { list: vec![], of: vec![None; reported.len()], health: None };
        let cx =
            PlanCx { program: &program, policy: &policy, reported: &reported, targets: &targets, budget: crate::plan::Budget::unlimited() };
        let proposal = |range, text: &str, aim| Scored {
            mv: Move {
                kind: MoveKind::Delete,
                edits: vec![Edit::Rewrite { file, span: crate::plan::syntax::span(values, range), text: text.into() }],
                aims: vec![aim],
                proof: Proof::Demand { sites: 0 },
                steps: vec![],
                text: None,
            },
            clears: vec![first],
            payoff: Default::default(),
            touches: vec![],
            carries: vec![],
            explanation: String::new(),
        };
        let mut plan = Plan {
            moves: vec![proposal(values.len()..values.len(), "\n", first), proposal(start..start + 7, "", second)],
            ..Default::default()
        };
        plan.dag.nodes = (0..2).map(|id| dag::DagNode { id, move_index: id, ..Default::default() }).collect();
        let model = Model::new(&program);
        let start = Position::new(Board::new(&program)).with_impacts(&cx, reported.iter().map(|r| model.impact(r)).collect());
        finish(&mut plan, &cx, raw, &start);
        assert!(plan.moves.iter().any(|m| m.clears.contains(&first)));
        assert!(plan.moves.iter().all(|m| !matches!(&m.mv.edits[..],[Edit::Rewrite{text,..}] if text=="\n")));
    }
}
