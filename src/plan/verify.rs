//! Judge proposals and the selected combination on fresh, linked revisions. Never invoke the planner from a build.

use super::patch::{Blocker, FileOp, Patch, materialize};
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
        Blocker::Regression(_) => "real_regression",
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

fn together(base: &Program, patches: &[Patch], ids: &[usize]) -> Result<Patch, Blocker> {
    // A newly unlocked proposal may have been compiled on a previous wave.
    // Compose every matching preimage together before advancing the snapshot.
    let mut snapshot = base.snapshot.clone();
    let mut pending = ids.to_vec();
    let mut first = true;
    let mut patch = loop {
        let (ready, later): (Vec<_>, Vec<_>) =
            pending.into_iter().partition(|&id| patches[id].files.iter().all(|f| snapshot.text(&f.path) == f.before.as_ref()));
        if ready.is_empty() && !later.is_empty() {
            return Err(Blocker::Unsupported("no applicable prerequisite snapshot".into()));
        }
        let ops = ready.iter().flat_map(|&id| patches[id].ops.iter().cloned()).collect();
        let delta = Patch::from_ops(&snapshot, ops)?;
        if first && later.is_empty() {
            break delta;
        }
        snapshot = delta.apply(&snapshot)?;
        if later.is_empty() {
            break Patch::between(&base.snapshot, &snapshot)?;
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

struct Batch<'a, 'p> {
    judge: &'a Judge<'p>,
    cx: &'a PlanCx<'p>,
    moves: &'a [Scored],
    patches: &'a [Patch],
    failed: BTreeMap<usize, Blocker>,
    cleared: BTreeMap<usize, Vec<usize>>,
}

impl Batch<'_, '_> {
    fn check(&mut self, ids: &[usize]) {
        if ids.is_empty() {
            return;
        }
        let result = together(self.cx.program, self.patches, ids).and_then(|patch| self.judge.judge(&patch));
        let failure = match result {
            Ok(checked) if checked.regressions.is_empty() => {
                let mut keys = checked.closed;
                for &id in ids {
                    let mv = &self.moves[id];
                    let claims = mv.mv.aims.iter().chain(&mv.clears);
                    let mut clears = BTreeSet::new();
                    for &i in claims {
                        if clears.contains(&i) {
                            continue;
                        }
                        let key = self.cx.reported[i].finding.key();
                        if let Some(n) = keys.get_mut(&key).filter(|n| **n > 0) {
                            *n -= 1;
                            clears.insert(i);
                        }
                    }
                    if clears.is_empty() && mv.payoff.cyclic_files >= 0 {
                        self.failed.insert(id, Blocker::NoBenefit);
                    } else {
                        self.cleared.insert(id, clears.into_iter().collect());
                    }
                }
                return;
            }
            Ok(checked) => Blocker::Regression(checked.regressions[0].1.clone()),
            Err(e) => e,
        };
        if let [id] = ids {
            self.failed.insert(*id, failure);
            return;
        }
        // A regression in a consumer may be caused by an entirely different
        // edited file. Split evenly, preserving source and generator locality.
        let (left, right) = ids.split_at(ids.len() / 2);
        self.check(left);
        self.check(right);
    }
}

fn describe(mv: &mut Scored, patch: &Patch, cx: &PlanCx, model: &Model, impacts: &[u64]) {
    let cost = &mut mv.payoff.cost;
    cost.files_edited = patch.files.len() as u32;
    cost.lines_moved = patch.files.iter().map(|f| f.unified.lines().skip(2).filter(|s| s.starts_with(['+', '-'])).count() as u32).sum();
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
        .max()
        .unwrap_or_default();
    let plural = |n| if n == 1 { "" } else { "s" };
    let n = mv.payoff.causes.count;
    mv.explanation = format!(
        "{users} production caller{} · {n} shared cause{} · {} file{} changed",
        plural(users as usize),
        plural(n),
        patch.files.len(),
        plural(patch.files.len())
    );
}

pub(super) fn finish(plan: &mut Plan, cx: &PlanCx) {
    if plan.moves.is_empty() {
        return;
    }
    let judge = match Judge::new(cx.program, cx.policy) {
        Ok(j) => j,
        Err(e) => {
            for m in std::mem::take(&mut plan.moves) {
                reject(plan, &m.mv, e.clone());
            }
            plan.best.fill(None);
            plan.lines.clear();
            plan.dag = Default::default();
            plan.endstate = Default::default();
            return;
        }
    };
    let mut proposals = Vec::<Scored>::new();
    let mut patches = Vec::new();
    let mut groups = Vec::<Vec<usize>>::new();
    let mut origin = Vec::new();
    for (old, m) in std::mem::take(&mut plan.moves).into_iter().enumerate() {
        let patch = materialize(cx.program, &m.mv.edits).and_then(|patch| {
            local_check(cx.program, cx, &patch)?;
            Ok(patch)
        });
        let patch = match patch {
            Ok(p) => p,
            Err(e) => {
                reject(plan, &m.mv, e);
                continue;
            }
        };
        let index = proposals.len();
        let fits = |i: usize| !intersect(&patches[i], &patch) && m.mv.aims.iter().all(|a| !proposals[i].mv.aims.contains(a));
        match groups.iter_mut().find(|g| g.iter().all(|&i| fits(i))) {
            Some(g) => g.push(index),
            None => groups.push(vec![index]),
        }
        origin.push(old);
        proposals.push(m);
        patches.push(patch);
    }
    let mut batch = Batch { judge: &judge, cx, moves: &proposals, patches: &patches, failed: BTreeMap::new(), cleared: BTreeMap::new() };
    for mut group in groups {
        group.sort_by_key(|&id| {
            let item = &proposals[id].mv;
            (item.aims.first().map(|&i| cx.reported[i].finding.rule), patches[id].files.first().map(|f| f.path.clone()))
        });
        batch.check(&group);
    }
    let Batch { mut failed, mut cleared, .. } = batch;
    // The projected graph supplies provenance, never proof. Check the real
    // postcondition of each dependent proposal against every candidate term.
    let index: BTreeMap<_, _> = origin.iter().enumerate().map(|(i, &old)| (old, i)).collect();
    for (i, &old) in origin.iter().enumerate() {
        let node = &plan.dag.nodes[old];
        if node.requirements.is_empty() {
            continue;
        }
        let providers: Vec<Vec<_>> =
            node.requirements.iter().filter_map(|term| term.iter().map(|n| index.get(n).copied()).collect()).collect();
        let mut credit = None;
        let terms = dag::prove_terms(&providers, |term| {
            let mut ids = term.to_vec();
            ids.push(i);
            let Ok(c) = together(cx.program, &patches, &ids).and_then(|p| judge.judge(&p)) else {
                return false;
            };
            if !c.regressions.is_empty() {
                return false;
            }
            let gain: Vec<_> = proposals[i]
                .mv
                .aims
                .iter()
                .copied()
                .filter(|&aim| {
                    c.closed.contains_key(&cx.reported[aim].finding.key())
                        && !term.iter().any(|n| cleared.get(n).is_some_and(|ids| ids.contains(&aim)))
                })
                .collect();
            if gain.is_empty() {
                return false;
            }
            credit.get_or_insert(gain);
            true
        });
        if let Some(gain) = credit {
            failed.remove(&i);
            cleared.insert(i, gain);
            plan.dag.nodes[old].requirements =
                terms.into_iter().filter(|term| !term.is_empty()).map(|term| term.into_iter().map(|n| origin[n]).collect()).collect();
        } else {
            failed.entry(i).or_insert(Blocker::NoBenefit);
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
    let impacts: Vec<_> = cx.reported.iter().map(|r| model.impact(r)).collect();
    let mut available = Vec::new();
    for (i, (mut m, patch)) in proposals.into_iter().zip(patches).enumerate() {
        if let Some(e) = failed.remove(&i) {
            reject(plan, &m.mv, e);
            continue;
        }
        m.clears = cleared.remove(&i).unwrap();
        describe(&mut m, &patch, cx, &model, &impacts);
        available.push((m, patch, origin[i]));
    }
    available.sort_by(|a, b| search::compare(&a.0.payoff, &b.0.payoff).then_with(|| a.0.mv.edits.cmp(&b.0.mv.edits)));
    let order: Vec<_> = available.iter().map(|a| a.2).collect();
    (plan.moves, plan.patches) = available.into_iter().map(|(m, p, _)| (m, p)).unzip();
    let start = Position::new(Board::new(cx.program)).with_impacts(cx, impacts);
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
    for (id, m) in plan.moves.iter().enumerate() {
        for t in search::targets_of(&m.mv, cx) {
            plan.best[t].get_or_insert(id);
        }
    }
    let mut tried = BTreeSet::new();
    let mut after_first = false;
    loop {
        let Some(checked) = choose(plan, cx, &judge, &start, after_first) else {
            break;
        };
        if !discover(plan, cx, &judge, &checked, &mut tried) {
            break;
        }
        after_first = true;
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
}

fn choose(plan: &mut Plan, cx: &PlanCx, judge: &Judge, start: &Position, after_first: bool) -> Option<Checked> {
    let mut exclusions = std::mem::take(&mut plan.endstate.excluded_for_regression);
    let checked = loop {
        let mut end = if after_first {
            let selected = endstate::select(&plan.dag, &plan.moves);
            plan.dag.waves = plan.dag.layers(&selected);
            endstate::EndState {
                included: plan.dag.waves.concat(),
                cyclic_files_before: start.cyclic_files() as usize,
                states_cut: selected.iter().map(|&id| plan.moves[id].payoff.states_cut).sum(),
                ..Default::default()
            }
        } else {
            endstate::compose(start, &mut plan.dag, &plan.moves, cx, &plan.links)
        };
        let ids = &end.included;
        if ids.is_empty() {
            plan.endstate = end;
            break None;
        }
        let check = |ids: &[usize]| -> Result<_, Blocker> {
            let patch = together(cx.program, &plan.patches, ids)?;
            let checked = judge.judge(&patch)?;
            if let Some((_, why)) = checked.regressions.first() {
                return Err(Blocker::Regression(why.clone()));
            }
            let claims: BTreeSet<_> = ids.iter().flat_map(|&id| plan.moves[id].clears.iter().copied()).collect();
            let mut closed = checked.closed.clone();
            for i in claims {
                let Some(count) = closed.get_mut(&cx.reported[i].finding.key()).filter(|n| **n > 0) else {
                    return Err(Blocker::NoBenefit);
                };
                *count -= 1;
            }
            Ok((checked, patch))
        };
        match check(ids) {
            Ok((checked, patch)) => {
                end.findings_cured = checked.closed.values().sum();
                end.cyclic_files_after = Board::new(&checked.program).components().iter().map(Vec::len).sum();
                end.patch = patch;
                end.verified_zero_regressions = true;
                plan.endstate = end;
                break Some(checked);
            }
            Err(failure) => {
                let why = failure.reason();
                let failing = dag::isolate(ids.clone(), |trial| check(trial).is_err_and(|e| e == failure));
                for &id in &failing {
                    exclusions.push((id, why.clone()));
                }
                // Other proposals might repair a failing set. Block this exact
                // assignment, allowing any alternative to be reconsidered.
                plan.dag.forbid(ids);
                if failing.len() != ids.len() {
                    plan.dag.forbid(&failing);
                }
            }
        }
    };
    plan.endstate.excluded_for_regression.extend(exclusions);
    checked
}

type Attempt = (Vec<usize>, BTreeMap<RepoPath, u128>, Vec<Edit>);

/// Generate on the committed candidate revision. Re-open selection with all
/// alternatives whenever an additional observed cause can be cured.
fn discover(plan: &mut Plan, cx: &PlanCx, judge: &Judge, checked: &Checked, tried: &mut BTreeSet<Attempt>) -> bool {
    let count = plan.moves.len();
    let keys: BTreeMap<Key, usize> = cx.reported.iter().enumerate().map(|(i, f)| (f.finding.key(), i)).collect();

    let after = &checked.program;
    let reported = diff::full_scan(after, checked.findings.clone(), cx.policy);
    let model = Model::new(after);
    let impacts: Vec<_> = reported.iter().map(|f| model.impact(f)).collect();
    let targets = targets::synthesize(&reported, &impacts, &targets::Extents::of(after, |_| true), &after.snapshot);
    let next = PlanCx { program: after, policy: cx.policy, reported: &reported, targets: &targets };
    let board = Board::new(after);
    for g in super::GENERATORS {
        for mut mv in g.seeds(&next).into_iter().chain(g.on(&board, &next)) {
            let aims: Vec<_> = mv.aims.iter().filter_map(|&i| keys.get(&reported[i].finding.key()).copied()).collect();
            if aims.is_empty() || mv.edits.is_empty() || aims.iter().all(|i| checked.closed.contains_key(&cx.reported[*i].finding.key())) {
                continue;
            }
            let Ok(patch) = materialize(after, &mv.edits) else { continue };
            if plan.patches.iter().any(|p| {
                p.files.len() == patch.files.len()
                    && p.files.iter().zip(&patch.files).all(|(a, b)| a.path == b.path && a.before == b.before && a.after == b.after)
            }) || local_check(after, &next, &patch).is_err()
                || !tried.insert((aims.clone(), patch.preimage.clone(), mv.edits.clone()))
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
            let Ok(snapshot) = patch.apply(&after.snapshot) else { continue };
            let Ok(total) = Patch::between(&cx.program.snapshot, &snapshot) else { continue };
            let Ok(candidate) = judge.judge(&total) else { continue };
            if !candidate.regressions.is_empty() || !checked.closed.keys().all(|k| candidate.closed.contains_key(k)) {
                continue;
            }
            let clears: Vec<_> = aims.into_iter().filter(|&i| candidate.closed.contains_key(&cx.reported[i].finding.key())).collect();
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
            let requires: Vec<_> =
                plan.endstate.included.iter().copied().filter(|&i| plan.patches[i].files.iter().any(|f| reads.contains(&f.path))).collect();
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
            plan.dag.nodes.push(dag::DagNode {
                id,
                move_index: id,
                requirements: (!requires.is_empty()).then(|| requires.clone()).into_iter().collect(),
                conflicts,
                footprint,
                requires,
                ..Default::default()
            });
            for t in search::targets_of(&scored.mv, cx) {
                plan.best[t].get_or_insert(id);
            }
            plan.moves.push(scored);
            plan.patches.push(patch);
        }
    }
    plan.moves.len() != count
}
