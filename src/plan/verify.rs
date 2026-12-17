//! Judge proposals and the selected combination on fresh, linked revisions. Never invoke the planner from a build.

use super::budget::Escrow;
use super::patch::{Blocker, FileOp, Patch, materialize_lazy};
use super::recheck::{self, Checked, Judge};
use super::search::{self, Position};
use super::{Board, Edit, Move, Plan, PlanCx, Scored, Spent, Unproven, dag, endstate};
use crate::finding::Key;
use crate::impact::{CauseSet, Model};
use crate::model::{DeclId, Program, RepoPath};
use crate::rules::pr_oversized::{MAX_FILES, MAX_LINES, changed_lines};
use crate::{diff, targets};
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::{Condvar, Mutex};
use std::time::{Duration, Instant};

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
        if !local.facts.parsed {
            return Err(Blocker::Regression(format!("cannot parse {}", change.path)));
        }
        let mut old = BTreeMap::new();
        if let Some(cached) = base.local.get(file) {
            for f in cached.findings.iter() {
                *old.entry(f.rule).or_insert(0usize) += 1;
            }
        } else {
            let before = recheck::analyze_as(base, cx.policy, file, change.before.as_deref().unwrap());
            for f in before.findings {
                *old.entry(f.rule).or_insert(0usize) += 1;
            }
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
            (FileOp::Replace(p, r, _), FileOp::Replace(q, s, _)) => {
                p == q && ((r.start < s.end && s.start < r.end) || (r.start == s.start && r.end == s.end))
            }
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
    enforce_pr_size: bool,
    review: bool,
    cycles: i32,
    seen: BTreeMap<Revision, Result<Observation, Blocker>>,
    last_regressions: Vec<(RepoPath, String)>,
    last_uncredited: Vec<usize>,
    escrow: Escrow,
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
        self.last_regressions.clear();
        let revision: Revision = patch.files.iter().map(|f| (f.path.clone(), f.after.clone())).collect();
        if let Some(result) = self.seen.get(&revision)
            && (!need_program || result.is_err())
        {
            return result.clone().map(|obs| (obs, None));
        }
        let started = Instant::now();
        let judged = if self.enforce_pr_size { self.judge.judge(patch) } else { self.judge.judge_batch(patch) };
        self.escrow.record_judge(started.elapsed());
        let result = judged.and_then(|checked| {
            if let Some((_, why)) = checked.regressions.first() {
                self.last_regressions = checked.regressions.clone();
                return Err(Blocker::Regression(why.clone()));
            }
            let cycles = cyclic_files(&checked.program);
            let evidence = Observation { closed: checked.closed.clone(), cycles: cycles - self.cycles };
            Ok((evidence, need_program.then_some(checked)))
        });
        self.seen.insert(revision, result.as_ref().map(|(e, _)| e.clone()).map_err(Clone::clone));
        result
    }

    fn cached(&self, patch: &Patch) -> Option<Result<Observation, Blocker>> {
        let revision: Revision = patch.files.iter().map(|f| (f.path.clone(), f.after.clone())).collect();
        self.seen.get(&revision).cloned()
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
                changed_lines(f.before.as_deref().unwrap_or_default(), f.after.as_deref().unwrap_or_default()) as u32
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum JudgeLane {
    Fast,
    ScopedCone,
    Full,
}

struct CandidateMeta {
    old: usize,
    writes: BTreeSet<RepoPath>,
    reads: BTreeSet<RepoPath>,
    decls: BTreeSet<DeclId>,
    finding_ids: BTreeSet<usize>,
    finding_keys: BTreeSet<Key>,
    changes_cycles: bool,
    local_semantic: bool,
    fast_eligible: bool,
    scoped_cone_eligible: bool,
    is_structural: bool,
    file_count: usize,
    line_est: usize,
}

impl CandidateMeta {
    fn lane(&self) -> JudgeLane {
        if self.fast_eligible {
            JudgeLane::Fast
        } else if self.scoped_cone_eligible {
            JudgeLane::ScopedCone
        } else {
            JudgeLane::Full
        }
    }

    fn needs_full_rebuild(&self) -> bool {
        self.lane() == JudgeLane::Full
    }
}

fn build_metas(
    cx: &PlanCx,
    judge: &Judge<'_>,
    dag: &dag::RefactorDag,
    origin: &[usize],
    proposals: &[Scored],
    patches: &[Patch],
) -> Vec<CandidateMeta> {
    let mut importers_of: Vec<Vec<usize>> = vec![Vec::new(); cx.program.files.len()];
    for from in 0..cx.program.files.len() {
        for (_, to, _) in cx.program.imports.of(from) {
            importers_of[to].push(from);
        }
    }
    origin
        .iter()
        .enumerate()
        .map(|(i, &old)| {
            let patch = &patches[i];
            let mv = &proposals[i];
            let node = &dag.nodes[old];
            let writes: BTreeSet<RepoPath> = patch.files.iter().map(|f| f.path.clone()).chain(patch.preimage.keys().cloned()).collect();
            let mut reads: BTreeSet<RepoPath> =
                node.footprint.files.iter().chain(&node.footprint.reads).map(|&f| cx.program.files[f].path.clone()).collect();
            for wp in &writes {
                if let Some(fid) = cx.program.file(wp) {
                    for (_, dep, _) in cx.program.imports.of(fid) {
                        reads.insert(cx.program.files[dep].path.clone());
                    }
                    for &imp in &importers_of[fid] {
                        reads.insert(cx.program.files[imp].path.clone());
                    }
                }
            }
            let finding_ids: BTreeSet<usize> = mv.mv.aims.iter().chain(&mv.clears).copied().collect();
            let finding_keys: BTreeSet<Key> = finding_ids.iter().map(|&idx| cx.reported[idx].finding.key()).collect();
            let local_semantic = matches!(mv.mv.proof, super::Proof::Semantic { .. })
                && mv.mv.edits.iter().all(|e| matches!(e, Edit::Rewrite { .. } | Edit::Create { .. }))
                && mv.payoff.cyclic_files == 0;
            let fast_eligible = patch.mapping.is_empty()
                && mv.payoff.cyclic_files == 0
                && !mv.mv.aims.is_empty()
                && patch.files.iter().all(|f| f.after.is_some() && cx.program.file(&f.path).is_some())
                && mv.mv.aims.iter().all(|&a| {
                    cx.reported
                        .get(a)
                        .is_some_and(|r| matches!(r.finding.rule.rule().run, crate::rules::Run::Local(_) | crate::rules::Run::TypeAware(_)))
                });
            let scoped_cone_eligible = !fast_eligible && judge.is_scoped_cone_move(mv, patch, cx.reported);
            let is_structural = endstate::is_structural_move(mv.mv.kind);
            CandidateMeta {
                old,
                writes,
                reads,
                decls: node.footprint.decls.clone(),
                finding_ids,
                finding_keys,
                changes_cycles: mv.payoff.cyclic_files != 0,
                local_semantic,
                fast_eligible,
                scoped_cone_eligible,
                is_structural,
                file_count: patch.files.len(),
                line_est: endstate::review::line_bound(patch),
            }
        })
        .collect()
}

fn independent_pair(a: &CandidateMeta, b: &CandidateMeta, dag: &dag::RefactorDag, pa: &Patch, pb: &Patch) -> bool {
    let basic_disjoint = a.finding_ids.is_disjoint(&b.finding_ids)
        && a.finding_keys.is_disjoint(&b.finding_keys)
        && !(a.changes_cycles && b.changes_cycles)
        && !dag.nodes[a.old].conflicts.contains(&b.old)
        && !dag.nodes[b.old].conflicts.contains(&a.old)
        && !dag.nodes[a.old].benefits_after.contains(&b.old)
        && !dag.nodes[b.old].benefits_after.contains(&a.old)
        && !intersect(pa, pb);
    if !basic_disjoint {
        return false;
    }
    // Non-overlapping pure syntax-rewrite semantic fixes can safely batch together across files,
    // and within the same file when neither introduces a top-level import/helper binding.
    if a.local_semantic && b.local_semantic {
        let inserts_binding = |p: &Patch| {
            p.ops.iter().any(|op| {
                matches!(op, FileOp::Replace(_, r, t) if r.is_empty() && (t.contains("import ") || t.contains("function ") || t.contains("const ")))
            })
        };
        if a.writes.is_disjoint(&b.writes) || (!inserts_binding(pa) && !inserts_binding(pb)) {
            return true;
        }
    }
    a.writes.is_disjoint(&b.writes) && a.writes.is_disjoint(&b.reads) && b.writes.is_disjoint(&a.reads) && a.decls.is_disjoint(&b.decls)
}

fn package_key(path: &RepoPath) -> &str {
    let s = path.as_str();
    match s.find('/') {
        Some(i) => match s[i + 1..].find('/') {
            Some(j) => &s[..i + 1 + j],
            None => &s[..i],
        },
        None => "",
    }
}

fn blast_radius(m: &CandidateMeta) -> usize {
    m.writes.len() + m.reads.len() + if m.changes_cycles { 50 } else { 0 }
}

#[derive(Clone, Copy)]
struct PackPolicy {
    quick_only: bool,
    prefer_structural: bool,
    lane_cap: usize,
}

fn pack_next_batch(
    remaining: &mut Vec<usize>,
    proposals: &[Scored],
    metas: &[CandidateMeta],
    dag: &dag::RefactorDag,
    patches: &[Patch],
    policy: PackPolicy,
) -> Vec<usize> {
    let PackPolicy { quick_only, prefer_structural, lane_cap } = policy;
    if remaining.is_empty() {
        return Vec::new();
    }
    let ordered: Vec<usize> = if quick_only || prefer_structural {
        // Prioritize quick moves (`Fast` and `ScopedCone`) ahead of `Full`, and when
        // `prefer_structural` is set give multi-file architectural refactors first-class slots
        // instead of starving them behind hundreds of local leaf edits.
        let mut by_cost: Vec<(bool, bool, std::cmp::Reverse<u64>, bool, usize, usize)> = remaining
            .iter()
            .enumerate()
            .map(|(pos, &id)| {
                let m = &metas[id];
                let band = search::score(&proposals[id].payoff).band.max(if m.is_structural { 25 } else { 0 });
                let full_pen = quick_only && m.needs_full_rebuild();
                let struct_pen = prefer_structural && !m.is_structural;
                (full_pen, struct_pen, std::cmp::Reverse(band), !m.is_structural, blast_radius(m), pos)
            })
            .collect();
        by_cost.sort_unstable();
        by_cost.into_iter().map(|(_, _, _, _, _, pos)| remaining[pos]).collect()
    } else {
        std::mem::take(remaining)
    };
    let mut batch = Vec::new();
    let mut taken = BTreeSet::new();
    let mut next_remaining = Vec::new();
    let mut batch_files = 0usize;
    let mut batch_lines = 0usize;
    let mut batch_pkg: Option<&str> = None;
    let mut batch_lane: Option<JudgeLane> = None;
    let mut deferred = Vec::new();
    let max_files_for = |lane: JudgeLane| match lane {
        JudgeLane::ScopedCone => recheck::SCOPED_CONE_MAX_TOUCHED.min(MAX_FILES),
        JudgeLane::Fast | JudgeLane::Full => MAX_FILES,
    };
    for id in ordered {
        let pkg = metas[id].writes.iter().next().map(package_key);
        let lane = metas[id].lane();
        let file_limit = max_files_for(batch_lane.unwrap_or(lane));
        let fits_size =
            batch.is_empty() || (batch_files + metas[id].file_count <= file_limit && batch_lines + metas[id].line_est <= MAX_LINES);
        let same_lane = batch_lane.is_none_or(|l| l == lane);
        let independent = batch.len() < lane_cap
            && fits_size
            && same_lane
            && batch.iter().all(|&other| independent_pair(&metas[id], &metas[other], dag, &patches[id], &patches[other]));
        if independent && (batch_pkg.is_none() || batch_pkg == pkg) {
            if batch_pkg.is_none() {
                batch_pkg = pkg;
            }
            if batch_lane.is_none() {
                batch_lane = Some(lane);
            }
            batch_files += metas[id].file_count;
            batch_lines += metas[id].line_est;
            taken.insert(id);
            batch.push(id);
        } else if independent {
            deferred.push(id);
        } else if !quick_only && !prefer_structural {
            next_remaining.push(id);
        }
    }
    // Keep a batch within one package/tsconfig once we have >= 4 moves so `tsrs` reuses 35/36 projects.
    let spill_allowed = batch.len() < 4;
    let file_limit = max_files_for(batch_lane.unwrap_or(JudgeLane::Fast));
    for id in deferred {
        if !spill_allowed {
            if !quick_only && !prefer_structural {
                next_remaining.push(id);
            }
            continue;
        }
        let fits_size =
            batch.is_empty() || (batch_files + metas[id].file_count <= file_limit && batch_lines + metas[id].line_est <= MAX_LINES);
        if batch.len() < lane_cap
            && fits_size
            && batch.iter().all(|&other| independent_pair(&metas[id], &metas[other], dag, &patches[id], &patches[other]))
        {
            batch_files += metas[id].file_count;
            batch_lines += metas[id].line_est;
            taken.insert(id);
            batch.push(id);
        } else if !quick_only && !prefer_structural {
            next_remaining.push(id);
        }
    }
    if quick_only || prefer_structural {
        remaining.retain(|id| !taken.contains(id));
    } else {
        *remaining = next_remaining;
    }
    batch
}

struct PoolState {
    remaining: Vec<usize>,
    bisect_queue: VecDeque<Vec<usize>>,
    seen: BTreeMap<Revision, Result<Observation, Blocker>>,
    verified: BTreeMap<usize, (Vec<usize>, i32)>,
    failed: BTreeMap<usize, Blocker>,
    verified_batches: Vec<Vec<usize>>,
    escrow: Escrow,
    target_batch: usize,
    dispatched: usize,
    in_flight: usize,
    full_in_flight: usize,
    deferred_not_reached: Vec<usize>,
    stopped: bool,
}

struct PoolView<'a> {
    cx: &'a PlanCx<'a>,
    proposals: &'a [Scored],
    patches: &'a [Patch],
    metas: &'a [CandidateMeta],
}

struct BatchOutcome {
    ids: Vec<usize>,
    observed: Result<Observation, Blocker>,
    reg_paths: BTreeMap<RepoPath, String>,
    partial_obs: Option<Observation>,
}

impl PoolState {
    fn commit_outcome(&mut self, view: &PoolView<'_>, outcome: BatchOutcome) {
        let PoolView { cx, proposals, patches, metas } = *view;
        let BatchOutcome { ids, observed, reg_paths, partial_obs } = outcome;
        let reg_paths = &reg_paths;
        let partial_obs = partial_obs.as_ref();
        let ok = match observed {
            Ok(obs) => {
                if let [id] = ids[..] {
                    let (gain, cycles) = obs.marginal(&Observation::default(), cx, &proposals[id]);
                    if !gain.is_empty() || cycles < 0 {
                        self.verified.insert(id, (gain, cycles));
                        self.verified_batches.push(vec![id]);
                        true
                    } else {
                        self.failed.insert(id, Blocker::NoBenefit);
                        false
                    }
                } else {
                    let cycle_owner = ids.iter().copied().find(|&id| metas[id].changes_cycles);
                    let mut credited = false;
                    if obs.cycles == 0 || cycle_owner.is_some() {
                        let mut per_move = Vec::with_capacity(ids.len());
                        let mut uncredited = Vec::new();
                        for &id in &ids {
                            let (gain, _) = obs.marginal(&Observation::default(), cx, &proposals[id]);
                            let cyc = if cycle_owner == Some(id) { obs.cycles } else { 0 };
                            if gain.is_empty() && cyc >= 0 {
                                uncredited.push(id);
                            } else {
                                per_move.push((id, gain, cyc));
                            }
                        }
                        if uncredited.is_empty() {
                            for (id, gain, cyc) in per_move {
                                self.verified.insert(id, (gain, cyc));
                            }
                            self.verified_batches.push(ids.clone());
                            credited = true;
                        } else if !per_move.is_empty() {
                            // Zero-regression batch where only a few moves had NoBenefit: if every
                            // NoBenefit move is write/read-isolated from every passing move, credit
                            // the passing moves immediately without re-running the whole batch.
                            let all_uncredited_isolated = uncredited.iter().all(|&uid| {
                                ids.iter().all(|&other| {
                                    other == uid
                                        || (metas[uid].writes.is_disjoint(&metas[other].writes)
                                            && metas[uid].writes.is_disjoint(&metas[other].reads)
                                            && metas[other].writes.is_disjoint(&metas[uid].reads))
                                })
                            });
                            if all_uncredited_isolated {
                                let passing_ids: Vec<usize> = per_move.iter().map(|&(id, _, _)| id).collect();
                                for (id, gain, cyc) in per_move {
                                    self.verified.insert(id, (gain, cyc));
                                }
                                self.verified_batches.push(passing_ids);
                                for uid in uncredited {
                                    self.failed.insert(uid, Blocker::NoBenefit);
                                }
                                credited = true;
                            } else {
                                let passing_ids: Vec<usize> = per_move.iter().map(|&(id, _, _)| id).collect();
                                self.bisect_queue.push_front(passing_ids);
                                for uid in uncredited {
                                    let shares_write =
                                        ids.iter().any(|&other| other != uid && !metas[uid].writes.is_disjoint(&metas[other].writes));
                                    if shares_write {
                                        self.bisect_queue.push_back(vec![uid]);
                                    } else {
                                        self.failed.insert(uid, Blocker::NoBenefit);
                                    }
                                }
                                return;
                            }
                        }
                    }
                    credited
                }
            }
            Err(why) => {
                if let [id] = ids[..] {
                    self.failed.insert(id, why);
                } else if !reg_paths.is_empty() {
                    // Per-path culprit attribution: for each failing path `p`, identify every move
                    // in the batch that could possibly affect `p` (writes `p`, writes a file
                    // imported by `p`, or reads `p`). When `owners(p)` has size 1 and the rule is
                    // not a cross-batch global rule, reject that move in 1 shot without re-running!
                    let mut proven_failed: BTreeMap<usize, String> = BTreeMap::new();
                    let mut ambiguous: BTreeSet<usize> = BTreeSet::new();
                    let mut all_culprits: BTreeSet<usize> = BTreeSet::new();
                    for (p, msg) in reg_paths {
                        let mut p_closure: BTreeSet<RepoPath> = BTreeSet::from([p.clone()]);
                        if let Some(bf) = cx.program.file(p) {
                            for (_, to, _) in cx.program.imports.of(bf) {
                                p_closure.insert(cx.program.files[to].path.clone());
                            }
                            for to in crate::program::dependencies::precise_file_deps(cx.program, bf) {
                                p_closure.insert(cx.program.files[to].path.clone());
                            }
                        }
                        let caller_usage_rule = [
                            "unused-export",
                            "test-only-export",
                            "unused-file",
                            "speculative-option",
                            "unpassed-prop",
                            "dead-default",
                            "phantom-option-member",
                            "write-only-field",
                            "constant-parameter",
                        ]
                        .iter()
                        .any(|k| msg.contains(k));
                        let owners: Vec<usize> = ids
                            .iter()
                            .copied()
                            .filter(|&id| {
                                patches[id].files.iter().any(|f| &f.path == p)
                                    || !metas[id].writes.is_disjoint(&p_closure)
                                    || (caller_usage_rule && metas[id].reads.contains(p))
                            })
                            .collect();
                        let cross_batch_rule =
                            ["duplicate-", "near-duplicate", "module-cycle", "package-cycle", "tangle"].iter().any(|k| msg.contains(k));
                        if owners.len() == 1 && !cross_batch_rule {
                            let c = owners[0];
                            let isolated = ids.iter().all(|&other| other == c || metas[c].writes.is_disjoint(&metas[other].writes));
                            all_culprits.insert(c);
                            if isolated {
                                proven_failed.entry(c).or_insert_with(|| msg.clone());
                            } else {
                                ambiguous.insert(c);
                            }
                        } else {
                            for &c in &owners {
                                all_culprits.insert(c);
                                ambiguous.insert(c);
                            }
                        }
                    }
                    let clean: Vec<usize> = ids.iter().copied().filter(|id| !all_culprits.contains(id)).collect();
                    let made_progress = !proven_failed.is_empty() || (!all_culprits.is_empty() && !clean.is_empty());
                    if made_progress {
                        for (c, msg) in proven_failed {
                            ambiguous.remove(&c);
                            self.failed.insert(c, Blocker::Regression(msg));
                        }
                        let mut clean_pass = Vec::with_capacity(clean.len());
                        for cid in clean {
                            if let Some(obs) = partial_obs {
                                let (gain, _) = obs.marginal(&Observation::default(), cx, &proposals[cid]);
                                if gain.is_empty() && !metas[cid].changes_cycles {
                                    let shares_write =
                                        ids.iter().any(|&other| other != cid && !metas[cid].writes.is_disjoint(&metas[other].writes));
                                    if !shares_write {
                                        self.failed.insert(cid, Blocker::NoBenefit);
                                        continue;
                                    }
                                }
                            }
                            clean_pass.push(cid);
                        }
                        if !clean_pass.is_empty() {
                            if clean_pass.len() < 8 && !self.remaining.is_empty() {
                                clean_pass.extend(std::mem::take(&mut self.remaining));
                                self.remaining = clean_pass;
                            } else {
                                self.bisect_queue.push_front(clean_pass);
                            }
                        }
                        if !ambiguous.is_empty() {
                            let amb: Vec<usize> = ambiguous.into_iter().collect();
                            if amb.len() <= 2 {
                                for id in amb {
                                    self.bisect_queue.push_back(vec![id]);
                                }
                            } else if amb.len() < ids.len() {
                                self.bisect_queue.push_back(amb);
                            } else {
                                let mid = amb.len() / 2;
                                self.bisect_queue.push_back(amb[..mid].to_vec());
                                self.bisect_queue.push_back(amb[mid..].to_vec());
                            }
                        }
                        return;
                    }
                }
                false
            }
        };
        if ok {
            self.target_batch = (self.target_batch + 8).min(64);
        } else {
            if ids.len() > 1 {
                let mid = ids.len() / 2;
                self.bisect_queue.push_back(ids[..mid].to_vec());
                self.bisect_queue.push_back(ids[mid..].to_vec());
            }
            self.target_batch = (self.target_batch / 2).max(1);
        }
    }
}

pub(super) fn finish(plan: &mut Plan, cx: &PlanCx, raw: Vec<crate::finding::Finding>, start: &Position) {
    if plan.moves.is_empty() {
        plan.endstate = endstate::compose(start, &mut plan.dag, &plan.moves, cx, &plan.links);
        plan.budget = Spent { complete: true, ..Default::default() };
        return;
    }
    let initial_found = plan.moves.len() as u32;
    let mut rejected_count: u32 = 0;
    let mut not_reached_count: u32 = 0;
    let model = Model::new(cx.program);
    let judge = Judge::at(cx.program, cx.policy, raw).with_delta_targets(cx.reported);

    #[cfg(feature = "profiling")]
    let t_mat = std::time::Instant::now();
    let mut indexed_raw: Vec<(usize, Scored)> = std::mem::take(&mut plan.moves).into_iter().enumerate().collect();
    // Rank candidates BEFORE materializing so under tight budgets we never spend seconds
    // parsing & local-checking thousands of P4 candidates before dispatching Judge batch #1.
    indexed_raw.sort_by(|a, b| {
        search::compare(&a.1.payoff, &b.1.payoff).then_with(|| a.1.mv.edits.cmp(&b.1.mv.edits)).then_with(|| a.0.cmp(&b.0))
    });
    let mat_cap = if cx.budget.is_limited() {
        let left_ms = cx.budget.left().map_or(0, |d| d.as_millis() as usize);
        if left_ms < 5_000 { 256 } else { 640 }
    } else {
        usize::MAX
    };
    let tail_raw = if indexed_raw.len() > mat_cap {
        // Never evict intricate multi-file structural refactors behind hundreds of leaf fixes.
        let (mut structural, mut local): (Vec<_>, Vec<_>) =
            indexed_raw.into_iter().partition(|(_, m)| endstate::is_structural_move(m.mv.kind));
        let local_keep = mat_cap.saturating_sub(structural.len());
        let tail = if local.len() > local_keep { local.split_off(local_keep) } else { Vec::new() };
        structural.extend(local);
        indexed_raw = structural;
        tail
    } else {
        Vec::new()
    };
    for (_, m) in tail_raw {
        let mut advice = search::advice(&m.mv, Unproven::NoGain);
        advice.classification = "not_reached";
        advice.reason = "budget reached before verification".into();
        plan.advice.push(advice);
        not_reached_count += 1;
    }
    let mat_results: Vec<(usize, Scored, Result<Patch, Blocker>)> = indexed_raw
        .into_par_iter()
        .map(|(old, m)| {
            let res = materialize_lazy(cx.program, &m.mv.edits).and_then(|p| {
                // Fast parallel per-move syntax & local-rule pre-filter (~0.2ms/move) so local
                // regressions never poison a multi-move Judge batch.
                if p.files.len() == 1 && p.mapping.is_empty() {
                    local_check(cx.program, cx, &p)?;
                }
                Ok(p)
            });
            (old, m, res)
        })
        .collect();
    let mut materialized = Vec::with_capacity(mat_results.len());
    for (old, m, res) in mat_results {
        match res {
            Ok(p) => materialized.push((old, m, p)),
            Err(e) => {
                reject(plan, &m.mv, e);
                rejected_count += 1;
            }
        }
    }
    #[cfg(feature = "profiling")]
    eprintln!(
        "{{\"stage\":\"verify-materialize\",\"ms\":{},\"ok\":{},\"rejected\":{},\"deferred\":{}}}",
        t_mat.elapsed().as_millis(),
        materialized.len(),
        rejected_count,
        not_reached_count
    );
    let mut origin = Vec::with_capacity(materialized.len());
    let mut proposals = Vec::with_capacity(materialized.len());
    let mut patches = Vec::with_capacity(materialized.len());
    for (old, m, p) in materialized {
        origin.push(old);
        proposals.push(m);
        patches.push(p);
    }

    let index: BTreeMap<_, _> = origin.iter().enumerate().map(|(i, &old)| (old, i)).collect();
    let before = cyclic_files(cx.program);
    let mut trials = Trials {
        judge,
        enforce_pr_size: cx.policy.enforce_pr_size_on_plan(),
        review: false,
        cycles: before,
        seen: BTreeMap::from([(Vec::new(), Ok(Observation::default()))]),
        last_regressions: Vec::new(),
        last_uncredited: Vec::new(),
        escrow: Escrow::new(cx.budget),
    };

    let (standalone_queue, dependent_queue): (Vec<usize>, Vec<usize>) =
        (0..proposals.len()).partition(|&i| plan.dag.nodes[origin[i]].requirements.is_empty());
    let metas = build_metas(cx, &trials.judge, &plan.dag, &origin, &proposals, &patches);

    // Phase 1: Parallel Judge worker pool. Signature-stable local batches run through
    // `try_judge_fast` and bounded structural moves run through `try_judge_scoped_cone`,
    // scaling cleanly across workers; only unguarded cross-program batches hit full `judge`.
    let cores = rayon::current_num_threads();
    let worker_ceiling = cores.clamp(4, 32);
    let max_workers = if !cx.budget.is_limited() {
        worker_ceiling
    } else if cx.budget.left().is_some_and(|l| l < Duration::from_millis(500)) {
        2
    } else {
        worker_ceiling.min(6)
    }
    .min(standalone_queue.len().max(1));
    let tight_budget = cx.budget.left().is_some_and(|l| l < Duration::from_secs(6));
    let initial_batch: usize = if tight_budget || standalone_queue.len() < 16 { 4 } else { 12 };
    let pool_state = Mutex::new(PoolState {
        remaining: standalone_queue,
        bisect_queue: VecDeque::new(),
        seen: std::mem::take(&mut trials.seen),
        verified: BTreeMap::new(),
        failed: BTreeMap::new(),
        verified_batches: Vec::new(),
        escrow: trials.escrow,
        target_batch: initial_batch,
        dispatched: 0,
        in_flight: 0,
        full_in_flight: 0,
        deferred_not_reached: Vec::new(),
        stopped: false,
    });
    let pool_cvar = Condvar::new();
    let judge_ref = &trials.judge;
    let base_cycles = trials.cycles;
    let dag_ref = &plan.dag;
    let pool_view = PoolView { cx, proposals: &proposals, patches: &patches, metas: &metas };
    let max_full_judges = full_judge_limit(cx);
    let run_judge = |ids: &[usize], patch: &Patch, allow_full: bool| {
        let started = Instant::now();
        let mut reg_paths: BTreeMap<RepoPath, String> = BTreeMap::new();
        let mut partial_obs = None;
        let batch_moves: Vec<&Scored> = ids.iter().map(|&i| &proposals[i]).collect();
        if batch_moves.iter().any(|m| matches!(m.mv.proof, super::Proof::Semantic { strategy: "consolidate-index-policy", .. }))
            && !crate::front::rewrite::index_policy::verify_composed_patch(cx.program, patch)
        {
            return Some((
                started.elapsed(),
                Err(Blocker::Regression("index policy 46-state symbolic DFA equivalence proof failed on candidate patch".into())),
                reg_paths,
                None,
                false,
            ));
        }
        if batch_moves.iter().any(|m| matches!(m.mv.proof, super::Proof::Semantic { strategy: "consolidate-import-emission", .. }))
            && !crate::front::rewrite::import_emission::verify_composed_patch(cx.program, patch)
        {
            return Some((
                started.elapsed(),
                Err(Blocker::Regression("import emission symbolic emitter oracle proof failed on candidate patch".into())),
                reg_paths,
                None,
                false,
            ));
        }
        if batch_moves.iter().any(|m| matches!(m.mv.proof, super::Proof::Semantic { strategy: "consolidate-response-encoding", .. }))
            && !crate::front::rewrite::response_encoding::verify_composed_patch(cx.program, patch)
        {
            return Some((
                started.elapsed(),
                Err(Blocker::Regression("response encoding symbolic trace-equivalence proof failed on candidate patch".into())),
                reg_paths,
                None,
                false,
            ));
        }
        if batch_moves.iter().any(|m| matches!(m.mv.proof, super::Proof::Semantic { strategy: "consolidate-generated-encoder", .. }))
            && !crate::front::rewrite::generated_encoder::verify_composed_patch(cx.program, patch)
        {
            return Some((
                started.elapsed(),
                Err(Blocker::Regression("generated encoder symbolic trace-equivalence proof failed on candidate patch".into())),
                reg_paths,
                None,
                false,
            ));
        }
        if batch_moves.iter().any(|m| matches!(m.mv.proof, super::Proof::Semantic { strategy: "consolidate-retry-snapshot", .. }))
            && !crate::front::rewrite::retry_snapshot::verify_composed_patch(cx.program, patch)
        {
            return Some((
                started.elapsed(),
                Err(Blocker::Regression("retry snapshot 800-trace symbolic equivalence proof failed on candidate patch".into())),
                reg_paths,
                None,
                false,
            ));
        }
        if batch_moves.iter().any(|m| matches!(m.mv.proof, super::Proof::Semantic { strategy: "consolidate-issue-path", .. }))
            && !crate::front::rewrite::issue_path::verify_composed_patch(cx.program, patch)
        {
            return Some((
                started.elapsed(),
                Err(Blocker::Regression("issue path symbolic and concrete equivalence proof failed on candidate patch".into())),
                reg_paths,
                None,
                false,
            ));
        }
        if batch_moves.iter().any(|m| matches!(m.mv.proof, super::Proof::Semantic { strategy: "consolidate-length-unit", .. }))
            && !crate::front::rewrite::length_unit::verify_composed_patch(cx.program, patch)
        {
            return Some((
                started.elapsed(),
                Err(Blocker::Regression("schema length-unit 2,376-trace symbolic equivalence proof failed on candidate patch".into())),
                reg_paths,
                None,
                false,
            ));
        }
        let mut used_full_rebuild = false;
        let res = if let Some(fast_res) = judge_ref.try_judge_fast(patch, &batch_moves, cx.reported) {
            fast_res.and_then(|checked| {
                let obs = Observation { closed: checked.closed, cycles: checked.cycles_delta };
                if let Some((_, why)) = checked.regressions.first() {
                    for (p, msg) in &checked.regressions {
                        reg_paths.entry(p.clone()).or_insert_with(|| msg.clone());
                    }
                    partial_obs = Some(obs);
                    return Err(Blocker::Regression(why.clone()));
                }
                Ok(obs)
            })
        } else if let Some(cone_res) = judge_ref.try_judge_scoped_cone(patch, &batch_moves, cx.reported) {
            cone_res.and_then(|checked| {
                let obs = Observation { closed: checked.closed, cycles: checked.cycles_delta };
                if let Some((_, why)) = checked.regressions.first() {
                    for (p, msg) in &checked.regressions {
                        reg_paths.entry(p.clone()).or_insert_with(|| msg.clone());
                    }
                    partial_obs = Some(obs);
                    return Err(Blocker::Regression(why.clone()));
                }
                Ok(obs)
            })
        } else if !allow_full {
            return None;
        } else {
            used_full_rebuild = true;
            let has_study_aim = batch_moves
                .iter()
                .any(|m| m.mv.aims.iter().any(|&a| crate::program::is_study_proof_rule(cx.reported[a].finding.rule.name())));
            let judged = if !has_study_aim {
                judge_ref.judge_semantic(patch, ids.len() > 1)
            } else if ids.len() > 1 {
                judge_ref.judge_batch(patch)
            } else {
                judge_ref.judge(patch)
            };
            judged.and_then(|checked| {
                let cycles = cyclic_files(&checked.program);
                let has_closed = !checked.closed.is_empty();
                let obs = Observation { closed: checked.closed, cycles: cycles - base_cycles };
                if let Some((_, why)) = checked.regressions.first() {
                    for (p, msg) in &checked.regressions {
                        reg_paths.entry(p.clone()).or_insert_with(|| msg.clone());
                    }
                    if has_closed {
                        partial_obs = Some(obs);
                    }
                    return Err(Blocker::Regression(why.clone()));
                }
                Ok(obs)
            })
        };
        let elapsed = started.elapsed();
        #[cfg(feature = "profiling")]
        eprintln!(
            "{{\"stage\":\"batch-outcome\",\"fast\":{},\"n\":{},\"ms\":{},\"ok\":{},\"reg_paths\":{},\"why\":{:?}}}",
            !used_full_rebuild,
            ids.len(),
            elapsed.as_millis(),
            res.is_ok(),
            reg_paths.len(),
            res.as_ref().err().map(Blocker::reason).unwrap_or_default()
        );
        let _ = ids;
        Some((elapsed, res, reg_paths, partial_obs, used_full_rebuild))
    };

    let PoolState { remaining, bisect_queue, seen, mut verified, mut failed, verified_batches, escrow, deferred_not_reached, .. } = if !cx
        .budget
        .is_limited()
    {
        // Unlimited mode runs a 3-tier deterministic parallel pipeline:
        //   Tier 1: 1-shot per-file independent batching for signature-stable single-file moves
        //           (one `tsrs` pass per package-wave, zero bisection).
        //   Tier 2: 1-shot per-cone independent batching for cone-disjoint `ScopedCone` moves
        //           (one `tsrs` pass per package-wave, zero bisection).
        //   Tier 3: Bounded-concurrency waves for remaining true cross-program `Full` moves.
        let mut st = pool_state.into_inner().unwrap_or_else(|e| e.into_inner());
        let has_custom_proof = |id: usize| {
            matches!(
                proposals[id].mv.proof,
                super::Proof::Semantic {
                    strategy: "consolidate-index-policy"
                        | "consolidate-import-emission"
                        | "consolidate-response-encoding"
                        | "consolidate-generated-encoder"
                        | "consolidate-retry-snapshot"
                        | "consolidate-issue-path"
                        | "consolidate-length-unit",
                    ..
                }
            )
        };
        let commit_independent = |st: &mut PoolState, id: usize, outcome: Result<recheck::FastChecked, Blocker>| {
            let rev: Revision = patches[id].files.iter().map(|f| (f.path.clone(), f.after.clone())).collect();
            let observed = outcome.and_then(|checked| {
                if let Some((_, why)) = checked.regressions.first() {
                    return Err(Blocker::Regression(why.clone()));
                }
                Ok(Observation { closed: checked.closed, cycles: checked.cycles_delta })
            });
            st.seen.insert(rev, observed.clone());
            match observed {
                Ok(obs) => {
                    let (gain, cycles) = obs.marginal(&Observation::default(), cx, &proposals[id]);
                    if !gain.is_empty() || cycles < 0 {
                        st.verified.insert(id, (gain, cycles));
                        st.verified_batches.push(vec![id]);
                    } else {
                        st.failed.insert(id, Blocker::NoBenefit);
                    }
                }
                Err(why) => {
                    st.failed.insert(id, why);
                }
            }
        };

        let project_keys = cx.program.checker.project_keys();
        fn proj_key_of<'a>(project_keys: &'a BTreeMap<RepoPath, String>, path: &'a RepoPath) -> &'a str {
            project_keys.get(path).map(String::as_str).unwrap_or_else(|| package_key(path))
        }

        // --- Tier 1: 1-shot per-file independent Fast batching ---
        #[cfg(feature = "profiling")]
        let t1_start = Instant::now();
        let (tier1_ids, rest_after_t1): (Vec<usize>, Vec<usize>) =
            st.remaining.drain(..).partition(|&id| metas[id].fast_eligible && patches[id].files.len() == 1 && !has_custom_proof(id));
        st.remaining = rest_after_t1;
        #[cfg(feature = "profiling")]
        let t1_entered = tier1_ids.len();
        #[cfg(feature = "profiling")]
        let mut t1_waves_count = 0usize;
        #[cfg(feature = "profiling")]
        let mut t1_done = 0usize;
        #[cfg(feature = "profiling")]
        let mut t1_fallback = 0usize;
        if !tier1_ids.is_empty() {
            let mut by_pkg: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
            for id in tier1_ids {
                by_pkg.entry(proj_key_of(&project_keys, &patches[id].files[0].path)).or_default().push(id);
            }
            let mut waves: Vec<Vec<usize>> = Vec::new();
            for (_, pkg_ids) in by_pkg {
                let mut pending = pkg_ids;
                while !pending.is_empty() {
                    let mut wave = Vec::new();
                    let mut wave_files: BTreeSet<&RepoPath> = BTreeSet::new();
                    let mut next = Vec::new();
                    for id in pending {
                        let p = &patches[id].files[0].path;
                        if wave.len() < 128 && wave_files.insert(p) {
                            wave.push(id);
                        } else {
                            next.push(id);
                        }
                    }
                    waves.push(wave);
                    pending = next;
                }
            }
            // LPT scheduling: launch largest waves first so smaller waves backfill the tail.
            waves.sort_by_key(|a| std::cmp::Reverse(a.len()));
            #[cfg(feature = "profiling")]
            {
                t1_waves_count = waves.len();
            }
            let ts_workers = cores.div_ceil(2).clamp(4, 16);
            let t1_outcomes: Vec<_> = run_scoped_pool(waves.len(), ts_workers, |idx| {
                let wave = &waves[idx];
                let started = Instant::now();
                let items: Vec<(usize, &Scored, &Patch)> = wave.iter().map(|&id| (id, &proposals[id], &patches[id])).collect();
                let res = judge_ref.judge_fast_independent(&items, cx.reported);
                (started.elapsed(), res)
            });
            for (elapsed, wave_res) in t1_outcomes {
                st.escrow.record_judge_kind(elapsed, false);
                for (id, maybe_res) in wave_res {
                    match maybe_res {
                        Some(res) => {
                            #[cfg(feature = "profiling")]
                            {
                                t1_done += 1;
                            }
                            commit_independent(&mut st, id, res);
                        }
                        None => {
                            #[cfg(feature = "profiling")]
                            {
                                t1_fallback += 1;
                            }
                            st.remaining.push(id);
                        }
                    }
                }
            }
        }
        #[cfg(feature = "profiling")]
        eprintln!(
            "{{\"stage\":\"tier1\",\"entered\":{t1_entered},\"waves\":{t1_waves_count},\"done\":{t1_done},\"fallback\":{t1_fallback},\"ms\":{}}}",
            t1_start.elapsed().as_millis()
        );

        // --- Tier 2A: Per-cone independent ScopedCone batching (exact surface-aware cones) ---
        #[cfg(feature = "profiling")]
        let t2_start = Instant::now();
        let mut tier2_mod_candidates: Vec<usize> = Vec::new();
        let mut tier2_create_delete: Vec<usize> = Vec::new();
        let mut rest_after_t2 = Vec::with_capacity(st.remaining.len());
        for id in st.remaining.drain(..) {
            let scoped = !has_custom_proof(id)
                && (metas[id].scoped_cone_eligible || judge_ref.is_scoped_cone_move(&proposals[id], &patches[id], cx.reported));
            if scoped && patches[id].files.iter().all(|f| f.after.is_some()) {
                tier2_mod_candidates.push(id);
            } else if scoped {
                tier2_create_delete.push(id);
            } else {
                rest_after_t2.push(id);
            }
        }
        let exact_cones: Vec<(usize, Option<BTreeSet<crate::model::FileId>>)> =
            tier2_mod_candidates.into_par_iter().map(|id| (id, judge_ref.exact_cone_files(&patches[id]))).collect();
        let mut tier2_items: Vec<(usize, BTreeSet<crate::model::FileId>)> = Vec::new();
        for (id, cone) in exact_cones {
            if let Some(cone) = cone {
                tier2_items.push((id, cone));
            } else {
                rest_after_t2.push(id);
            }
        }
        st.remaining = rest_after_t2;
        #[cfg(feature = "profiling")]
        let t2_entered = tier2_items.len();
        #[cfg(feature = "profiling")]
        let mut t2_waves_count = 0usize;
        #[cfg(feature = "profiling")]
        let mut t2_done = 0usize;
        #[cfg(feature = "profiling")]
        let mut t2_fallback = 0usize;
        if !tier2_items.is_empty() {
            let mut by_pkg: BTreeMap<&str, Vec<(usize, BTreeSet<crate::model::FileId>)>> = BTreeMap::new();
            for (id, cone) in tier2_items {
                by_pkg.entry(proj_key_of(&project_keys, &patches[id].files[0].path)).or_default().push((id, cone));
            }
            let mut cone_waves: Vec<Vec<usize>> = Vec::new();
            for (_, mut pkg_items) in by_pkg {
                pkg_items.sort_by_key(|(id, cone)| (cone.len(), *id));
                let mut pending = pkg_items;
                while !pending.is_empty() {
                    let mut wave = Vec::new();
                    let mut used_cone: BTreeSet<crate::model::FileId> = BTreeSet::new();
                    let mut next = Vec::new();
                    for (id, cone) in pending {
                        if wave.len() < 64 && cone.is_disjoint(&used_cone) {
                            used_cone.extend(cone);
                            wave.push(id);
                        } else {
                            next.push((id, cone));
                        }
                    }
                    cone_waves.push(wave);
                    pending = next;
                }
            }
            cone_waves.sort_by_key(|a| std::cmp::Reverse(a.len()));
            #[cfg(feature = "profiling")]
            {
                t2_waves_count = cone_waves.len();
            }
            let ts_workers = cores.div_ceil(2).clamp(4, 16);
            let t2_outcomes: Vec<_> = run_scoped_pool(cone_waves.len(), ts_workers, |idx| {
                let wave = &cone_waves[idx];
                let started = Instant::now();
                let items: Vec<(usize, &Scored, &Patch)> = wave.iter().map(|&id| (id, &proposals[id], &patches[id])).collect();
                let res = judge_ref.judge_scoped_cone_independent(&items, cx.reported);
                (started.elapsed(), res)
            });
            for (elapsed, wave_res) in t2_outcomes {
                st.escrow.record_judge_kind(elapsed, false);
                for (id, maybe_res) in wave_res {
                    match maybe_res {
                        Some(res) => {
                            #[cfg(feature = "profiling")]
                            {
                                t2_done += 1;
                            }
                            commit_independent(&mut st, id, res);
                        }
                        None => {
                            #[cfg(feature = "profiling")]
                            {
                                t2_fallback += 1;
                            }
                            st.remaining.push(id);
                        }
                    }
                }
            }
        }
        // --- Tier 2B: Parallel ScopedCone for create/delete structural moves ---
        #[cfg(feature = "profiling")]
        let t2b_entered = tier2_create_delete.len();
        #[cfg(feature = "profiling")]
        let mut t2b_done = 0usize;
        if !tier2_create_delete.is_empty() {
            let ts_workers = cores.div_ceil(2).clamp(4, 16);
            let t2b_outcomes: Vec<_> = run_scoped_pool(tier2_create_delete.len(), ts_workers, |idx| {
                let id = tier2_create_delete[idx];
                let started = Instant::now();
                let res = judge_ref.try_judge_scoped_cone(&patches[id], &[&proposals[id]], cx.reported);
                (id, started.elapsed(), res)
            });
            for (id, elapsed, maybe_res) in t2b_outcomes {
                st.escrow.record_judge_kind(elapsed, false);
                match maybe_res {
                    Some(res) => {
                        #[cfg(feature = "profiling")]
                        {
                            t2b_done += 1;
                        }
                        commit_independent(&mut st, id, res);
                    }
                    None => st.remaining.push(id),
                }
            }
        }
        #[cfg(feature = "profiling")]
        eprintln!(
            "{{\"stage\":\"tier2\",\"entered\":{t2_entered},\"waves\":{t2_waves_count},\"done\":{t2_done},\"fallback\":{t2_fallback},\"t2b_entered\":{t2b_entered},\"t2b_done\":{t2b_done},\"ms\":{}}}",
            t2_start.elapsed().as_millis()
        );

        // --- Tier 3A: Fast parallel parse/Delta + 1-hop touched/deps TS pre-filter ---
        #[cfg(feature = "profiling")]
        let t3a_start = Instant::now();
        #[cfg(feature = "profiling")]
        let mut t3a_rejected = 0usize;
        if !st.remaining.is_empty() {
            let mut rejected_ids = BTreeSet::new();
            // Step 1: 0.2ms Oxc parse + Run::Delta contract check in parallel before any `tsrs`.
            let quick_pre: Vec<(usize, Option<Blocker>)> = st
                .remaining
                .par_iter()
                .filter(|&&id| !has_custom_proof(id))
                .map(|&id| (id, judge_ref.prefilter_parse_and_delta(&patches[id])))
                .collect();
            for (id, maybe_err) in quick_pre {
                if let Some(err) = maybe_err {
                    let rev: Revision = patches[id].files.iter().map(|f| (f.path.clone(), f.after.clone())).collect();
                    st.seen.insert(rev, Err(err.clone()));
                    st.failed.insert(id, err);
                    rejected_ids.insert(id);
                    #[cfg(feature = "profiling")]
                    {
                        t3a_rejected += 1;
                    }
                }
            }
            if !rejected_ids.is_empty() {
                st.remaining.retain(|id| !rejected_ids.contains(id));
                rejected_ids.clear();
            }
            // Step 2: Batched pure-graph pre-filter (~250ms per 24-move wave, zero `tsrs`, zero
            // `externals`) — rejects every isolated pure-graph regression (`tangle`, `hub-module`,
            // `duplicate-code`, `unused-export`, `deps-bag`, `unpassed-prop`, `dead-default`,
            // `layer-inversion`, `hotspot-function`, unresolved imports) and pure-graph `NoBenefit`
            // in ~3 seconds total instead of 60+ seconds of 1-by-1 rebuilds.
            let mut graph_pending: Vec<usize> = st.remaining.iter().copied().filter(|&id| !has_custom_proof(id)).collect();
            let mut graph_waves: Vec<Vec<usize>> = Vec::new();
            while !graph_pending.is_empty() {
                let mut wave = Vec::new();
                let mut used_writes: BTreeSet<RepoPath> = BTreeSet::new();
                let mut next = Vec::new();
                for id in graph_pending {
                    if wave.len() < 24 && metas[id].writes.is_disjoint(&used_writes) {
                        used_writes.extend(metas[id].writes.iter().cloned());
                        wave.push(id);
                    } else {
                        next.push(id);
                    }
                }
                graph_waves.push(wave);
                graph_pending = next;
            }
            const SHADOWED_BY_TA: &[&str] = &["type-assertion", "ignored-pure-return", "misused-promise", "unsafe-template-value"];
            let mut graph_ambiguous: BTreeSet<usize> = BTreeSet::new();
            #[cfg(feature = "profiling")]
            let t3a_s2 = Instant::now();
            graph_waves.sort_by_key(|a| std::cmp::Reverse(a.len()));
            let outcomes: Vec<_> = graph_waves
                .par_iter()
                .map(|wave| {
                    let built = if let [id] = wave[..] { Ok(patches[id].clone()) } else { together(cx.program, &patches, wave) };
                    let Ok(merged) = built else { return (wave.clone(), None) };
                    (wave.clone(), judge_ref.prefilter_graph_batch(&merged).ok())
                })
                .collect();
            for (wave, res) in outcomes {
                let Some((reg_by_path, closed)) = res else { continue };
                let mut blamed = BTreeSet::new();
                for (p, msg) in &reg_by_path {
                    let mut p_closure = BTreeSet::from([p.clone()]);
                    if let Some(bf) = cx.program.file(p) {
                        for (_, to, _) in cx.program.imports.of(bf) {
                            p_closure.insert(cx.program.files[to].path.clone());
                        }
                        for to in crate::program::dependencies::precise_file_deps(cx.program, bf) {
                            p_closure.insert(cx.program.files[to].path.clone());
                        }
                    }
                    let caller_usage = [
                        "unused-export",
                        "test-only-export",
                        "unused-file",
                        "speculative-option",
                        "unpassed-prop",
                        "dead-default",
                        "phantom-option-member",
                        "write-only-field",
                        "constant-parameter",
                    ]
                    .iter()
                    .any(|k| msg.contains(k));
                    let owners: Vec<usize> = wave
                        .iter()
                        .copied()
                        .filter(|&id| {
                            patches[id].files.iter().any(|f| &f.path == p)
                                || !metas[id].writes.is_disjoint(&p_closure)
                                || (caller_usage && metas[id].reads.contains(p))
                        })
                        .collect();
                    let cross_batch =
                        ["duplicate-", "near-duplicate", "module-cycle", "package-cycle", "tangle"].iter().any(|k| msg.contains(k));
                    if owners.len() == 1 && (!cross_batch || wave.len() == 1) {
                        let c = owners[0];
                        if blamed.insert(c) {
                            let err = Blocker::Regression(msg.clone());
                            let rev: Revision = patches[c].files.iter().map(|f| (f.path.clone(), f.after.clone())).collect();
                            st.seen.insert(rev, Err(err.clone()));
                            st.failed.insert(c, err);
                            rejected_ids.insert(c);
                            #[cfg(feature = "profiling")]
                            {
                                t3a_rejected += 1;
                            }
                        }
                    } else {
                        for &c in &owners {
                            blamed.insert(c);
                            if wave.len() > 1
                                && (!cross_batch
                                    || patches[c].files.iter().any(|f| &f.path == p)
                                    || matches!(
                                        proposals[c].mv.kind,
                                        super::MoveKind::BreakCycle
                                            | super::MoveKind::SplitModule
                                            | super::MoveKind::Delete
                                            | super::MoveKind::Inline
                                            | super::MoveKind::Extract
                                    ))
                            {
                                graph_ambiguous.insert(c);
                            }
                        }
                    }
                }
                // Also reject clean pure-graph `NoBenefit` moves in the wave when all their
                // aims are pure non-heavy, non-TypeAware rules and none closed.
                if !closed.is_empty() || reg_by_path.is_empty() {
                    for &id in &wave {
                        if blamed.contains(&id) {
                            continue;
                        }
                        let mv = &proposals[id];
                        let all_graph_aims = !mv.mv.aims.is_empty()
                            && mv.payoff.cyclic_files >= 0
                            && mv.mv.aims.iter().all(|&a| {
                                let rule = cx.reported[a].finding.rule.rule();
                                matches!(
                                    rule.run,
                                    crate::rules::Run::Local(_)
                                        | crate::rules::Run::Pack(_)
                                        | crate::rules::Run::Program(_)
                                        | crate::rules::Run::LocalAndProgram(..)
                                ) && !crate::program::is_heavy_program_rule(rule.id)
                                    && !SHADOWED_BY_TA.contains(&rule.id)
                            });
                        if all_graph_aims
                            && mv
                                .mv
                                .aims
                                .iter()
                                .chain(&mv.clears)
                                .all(|&a| closed.get(&cx.reported[a].finding.key()).copied().unwrap_or(0) == 0)
                        {
                            let rev: Revision = patches[id].files.iter().map(|f| (f.path.clone(), f.after.clone())).collect();
                            st.seen.insert(rev, Err(Blocker::NoBenefit));
                            st.failed.insert(id, Blocker::NoBenefit);
                            rejected_ids.insert(id);
                            #[cfg(feature = "profiling")]
                            {
                                t3a_rejected += 1;
                            }
                        }
                    }
                }
            }
            #[cfg(feature = "profiling")]
            let t3a_s2_ms = t3a_s2.elapsed().as_millis();
            #[cfg(feature = "profiling")]
            let t3a_amb = Instant::now();
            // Solo pure-graph confirmation (~200ms each, zero `tsrs`) for the small handful of
            // multi-owner / cross-batch (`tangle`, `near-duplicate`, `hub-module`) culprits so
            // they are rejected before any TypeScript compilation or full rebuild.
            let amb_ids: Vec<usize> = graph_ambiguous.into_iter().filter(|id| !rejected_ids.contains(id)).collect();
            #[cfg(feature = "profiling")]
            let t3a_amb_len = amb_ids.len();
            let solo: Vec<_> = amb_ids.par_iter().map(|&id| (id, judge_ref.prefilter_graph_batch(&patches[id]).ok())).collect();
            for (id, res) in solo {
                let Some((reg_by_path, _)) = res else { continue };
                if let Some((_, msg)) = reg_by_path.into_iter().next() {
                    let err = Blocker::Regression(msg);
                    let rev: Revision = patches[id].files.iter().map(|f| (f.path.clone(), f.after.clone())).collect();
                    st.seen.insert(rev, Err(err.clone()));
                    st.failed.insert(id, err);
                    rejected_ids.insert(id);
                    #[cfg(feature = "profiling")]
                    {
                        t3a_rejected += 1;
                    }
                }
            }
            #[cfg(feature = "profiling")]
            eprintln!(
                "{{\"stage\":\"t3a-graph\",\"waves\":{},\"waves_ms\":{t3a_s2_ms},\"amb\":{t3a_amb_len},\"amb_ms\":{}}}",
                graph_waves.len(),
                t3a_amb.elapsed().as_millis()
            );
            if !rejected_ids.is_empty() {
                st.remaining.retain(|id| !rejected_ids.contains(id));
                rejected_ids.clear();
            }
            // Step 3: 1-hop `touched`/`deps`-disjoint TS pre-filter waves (`check_files_fast` on
            // ONLY the owning `tsconfig` project, bounded to `chunks(4)`) rejecting broken TS
            // edits in ~0.4s before `tier3-light` or `tier3-full`.
            type ModPreItem = (usize, BTreeSet<crate::model::FileId>, BTreeSet<crate::model::FileId>);
            let mut mod_pre: Vec<ModPreItem> = Vec::new();
            let mut create_pre: Vec<usize> = Vec::new();
            for &id in &st.remaining {
                if has_custom_proof(id) {
                    continue;
                }
                if patches[id].files.iter().all(|f| f.after.is_some() && cx.program.file(&f.path).is_some()) {
                    let touched: BTreeSet<crate::model::FileId> =
                        patches[id].files.iter().filter_map(|f| cx.program.file(&f.path)).collect();
                    let mut deps: BTreeSet<crate::model::FileId> = touched.clone();
                    for &fid in &touched {
                        deps.extend(crate::program::dependencies::precise_file_deps(cx.program, fid));
                    }
                    mod_pre.push((id, touched, deps));
                } else if patches[id].files.iter().any(|f| f.after.is_some() && cx.program.file(&f.path).is_some()) {
                    create_pre.push(id);
                }
            }
            if !mod_pre.is_empty() {
                let mut by_pkg: BTreeMap<&str, Vec<ModPreItem>> = BTreeMap::new();
                for item in mod_pre {
                    by_pkg.entry(proj_key_of(&project_keys, &patches[item.0].files[0].path)).or_default().push(item);
                }
                let mut pre_waves: Vec<Vec<(usize, BTreeSet<crate::model::FileId>)>> = Vec::new();
                for (_, mut pkg_items) in by_pkg {
                    pkg_items.sort_by_key(|(id, t, _)| (t.len(), *id));
                    let mut pending = pkg_items;
                    while !pending.is_empty() {
                        let mut wave: Vec<(usize, BTreeSet<crate::model::FileId>)> = Vec::new();
                        let mut wave_touched: BTreeSet<crate::model::FileId> = BTreeSet::new();
                        let mut wave_deps: BTreeSet<crate::model::FileId> = BTreeSet::new();
                        let mut next = Vec::new();
                        for (id, touched, deps) in pending {
                            if wave.len() < 48 && touched.is_disjoint(&wave_deps) && deps.is_disjoint(&wave_touched) {
                                wave_touched.extend(touched.iter().copied());
                                wave_deps.extend(deps);
                                wave.push((id, touched));
                            } else {
                                next.push((id, touched, deps));
                            }
                        }
                        pre_waves.push(wave);
                        pending = next;
                    }
                }
                pre_waves.sort_by_key(|a| std::cmp::Reverse(a.len()));
                let ts_workers = cores.div_ceil(2).clamp(4, 16);
                let pre_outcomes: Vec<_> = run_scoped_pool(pre_waves.len(), ts_workers, |idx| {
                    let wave = &pre_waves[idx];
                    let started = Instant::now();
                    let items: Vec<(usize, &Patch, &BTreeSet<crate::model::FileId>)> =
                        wave.iter().map(|(id, touched)| (*id, &patches[*id], touched)).collect();
                    let res = judge_ref.prefilter_type_errors(&items);
                    (started.elapsed(), res)
                });
                for (elapsed, wave_res) in pre_outcomes {
                    st.escrow.record_judge_kind(elapsed, false);
                    for (id, maybe_err) in wave_res {
                        if let Some(err) = maybe_err {
                            let rev: Revision = patches[id].files.iter().map(|f| (f.path.clone(), f.after.clone())).collect();
                            st.seen.insert(rev, Err(err.clone()));
                            st.failed.insert(id, err);
                            rejected_ids.insert(id);
                            #[cfg(feature = "profiling")]
                            {
                                t3a_rejected += 1;
                            }
                        }
                    }
                }
            }
            if !create_pre.is_empty() && create_pre.len() <= 8 {
                let ts_workers = cores.div_ceil(2).clamp(4, 16);
                let single_outcomes: Vec<_> = run_scoped_pool(create_pre.len(), ts_workers, |idx| {
                    let id = create_pre[idx];
                    let started = Instant::now();
                    let res = judge_ref.prefilter_single_type_errors(&patches[id]);
                    (id, started.elapsed(), res)
                });
                for (id, elapsed, maybe_err) in single_outcomes {
                    st.escrow.record_judge_kind(elapsed, false);
                    if let Some(err) = maybe_err {
                        let rev: Revision = patches[id].files.iter().map(|f| (f.path.clone(), f.after.clone())).collect();
                        st.seen.insert(rev, Err(err.clone()));
                        st.failed.insert(id, err);
                        rejected_ids.insert(id);
                        #[cfg(feature = "profiling")]
                        {
                            t3a_rejected += 1;
                        }
                    }
                }
            }
            if !rejected_ids.is_empty() {
                st.remaining.retain(|id| !rejected_ids.contains(id));
            }
        }
        #[cfg(feature = "profiling")]
        {
            let mut by_rule: BTreeMap<String, usize> = BTreeMap::new();
            for &id in &st.remaining {
                let kind = format!("{:?}", proposals[id].mv.kind);
                let rules: Vec<&str> = proposals[id].mv.aims.iter().map(|&a| cx.reported[a].finding.rule.name()).collect();
                let key = format!("{kind}:{}", rules.join("+"));
                *by_rule.entry(key).or_default() += 1;
            }
            eprintln!(
                "{{\"stage\":\"tier3-queue\",\"prefilter_rejected\":{t3a_rejected},\"prefilter_ms\":{},\"total\":{},\"by_rule\":{:?}}}",
                t3a_start.elapsed().as_millis(),
                st.remaining.len(),
                by_rule
            );
        }

        // --- Tier 3B: Lightweight whole-program Judge for non-flow/non-machine/non-study moves ---
        // Keeps each batch inside a single `tsconfig` project (so incremental `tsrs` stays ~0.3s)
        // and skips `semantics::solve`, `MachineIndex`, `flow::report`, and 57 `study/*` engines.
        let (mut tier3_light, mut tier3_full): (Vec<usize>, Vec<usize>) = st
            .remaining
            .drain(..)
            .partition(|&id| !has_custom_proof(id) && judge_ref.is_light_program_move(&proposals[id], &patches[id], cx.reported));
        let sort_by_proj = |list: &mut Vec<usize>| {
            list.sort_by(|&a, &b| {
                let pa = patches[a].files.first().map(|f| proj_key_of(&project_keys, &f.path)).unwrap_or("");
                let pb = patches[b].files.first().map(|f| proj_key_of(&project_keys, &f.path)).unwrap_or("");
                pa.cmp(pb).then_with(|| blast_radius(&metas[a]).cmp(&blast_radius(&metas[b]))).then_with(|| a.cmp(&b))
            });
        };
        sort_by_proj(&mut tier3_light);
        sort_by_proj(&mut tier3_full);
        #[cfg(feature = "profiling")]
        let t3b_start = Instant::now();
        #[cfg(feature = "profiling")]
        let t3b_entered = tier3_light.len();
        #[cfg(feature = "profiling")]
        let mut t3b_batches = 0usize;
        if !tier3_light.is_empty() {
            st.remaining = tier3_light;
            st.in_flight = 0;
            let light_workers = cores.div_ceil(4).clamp(2, 8).min(max_workers).max(1);
            let light_state = Mutex::new((st, tier3_full, 0usize));
            let light_cvar = Condvar::new();
            std::thread::scope(|scope| {
                for _ in 0..light_workers {
                    scope.spawn(|| {
                        let light_compatible = |a: usize, b: usize| {
                            metas[a].writes.is_disjoint(&metas[b].writes)
                                && metas[a].finding_ids.is_disjoint(&metas[b].finding_ids)
                                && metas[a].finding_keys.is_disjoint(&metas[b].finding_keys)
                                && !(metas[a].changes_cycles && metas[b].changes_cycles)
                                && !dag_ref.nodes[metas[a].old].conflicts.contains(&metas[b].old)
                                && !dag_ref.nodes[metas[b].old].conflicts.contains(&metas[a].old)
                                && !dag_ref.nodes[metas[a].old].benefits_after.contains(&metas[b].old)
                                && !dag_ref.nodes[metas[b].old].benefits_after.contains(&metas[a].old)
                                && !intersect(&patches[a], &patches[b])
                        };
                        let solo_fits_pr =
                            |id: usize| !cx.policy.enforce_pr_size_on_plan() || !endstate::review::exceeds_limits(&patches[id], cx);
                        loop {
                            let task = {
                                let mut guard = light_state.lock().unwrap_or_else(|e| e.into_inner());
                                loop {
                                    let ids = if let Some(half) = guard.0.bisect_queue.pop_front() {
                                        half
                                    } else if !guard.0.remaining.is_empty() {
                                        let mut batch = Vec::new();
                                        let mut deferred = Vec::new();
                                        let mut next = Vec::new();
                                        let mut batch_files = 0usize;
                                        let mut batch_projs: BTreeSet<&str> = BTreeSet::new();
                                        for id in std::mem::take(&mut guard.0.remaining) {
                                            let proj = patches[id].files.first().map(|f| proj_key_of(&project_keys, &f.path)).unwrap_or("");
                                            let fits = batch.is_empty()
                                                || (solo_fits_pr(id)
                                                    && batch.iter().all(|&other| solo_fits_pr(other))
                                                    && batch.len() < 24
                                                    && batch_files + metas[id].file_count <= 96
                                                    && batch.iter().all(|&other| light_compatible(id, other)));
                                            if fits && (batch_projs.is_empty() || batch_projs.contains(proj)) {
                                                batch_projs.insert(proj);
                                                batch_files += metas[id].file_count;
                                                batch.push(id);
                                            } else if fits {
                                                deferred.push((id, proj));
                                            } else {
                                                next.push(id);
                                            }
                                        }
                                        for (id, proj) in deferred {
                                            let proj_ok = batch_projs.contains(proj) || batch_projs.len() < 8;
                                            if proj_ok
                                                && solo_fits_pr(id)
                                                && batch.iter().all(|&other| solo_fits_pr(other))
                                                && batch.len() < 24
                                                && batch_files + metas[id].file_count <= 96
                                                && batch.iter().all(|&other| light_compatible(id, other))
                                            {
                                                batch_projs.insert(proj);
                                                batch_files += metas[id].file_count;
                                                batch.push(id);
                                            } else {
                                                next.push(id);
                                            }
                                        }
                                        guard.0.remaining = next;
                                        batch
                                    } else if guard.0.in_flight == 0 {
                                        light_cvar.notify_all();
                                        break None;
                                    } else {
                                        guard = light_cvar.wait(guard).unwrap_or_else(|e| e.into_inner());
                                        continue;
                                    };
                                    if ids.is_empty() {
                                        continue;
                                    }
                                    let built =
                                        if let [id] = ids[..] { Ok(patches[id].clone()) } else { together(cx.program, &patches, &ids) };
                                    let patch = match built {
                                        Ok(p) => p,
                                        Err(why) => {
                                            guard.0.commit_outcome(
                                                &pool_view,
                                                BatchOutcome { ids, observed: Err(why), reg_paths: BTreeMap::new(), partial_obs: None },
                                            );
                                            light_cvar.notify_all();
                                            continue;
                                        }
                                    };
                                    let rev: Revision = patch.files.iter().map(|f| (f.path.clone(), f.after.clone())).collect();
                                    if let Some(cached) = guard.0.seen.get(&rev).cloned() {
                                        guard.0.commit_outcome(
                                            &pool_view,
                                            BatchOutcome { ids, observed: cached, reg_paths: BTreeMap::new(), partial_obs: None },
                                        );
                                        light_cvar.notify_all();
                                        continue;
                                    }
                                    guard.0.dispatched += 1;
                                    guard.0.in_flight += 1;
                                    guard.2 += 1;
                                    break Some((ids, rev, patch));
                                }
                            };
                            let Some((ids, rev, patch)) = task else { break };
                            let started = Instant::now();
                            let batch_moves: Vec<&Scored> = ids.iter().map(|&id| &proposals[id]).collect();
                            let mut reg_paths: BTreeMap<RepoPath, String> = BTreeMap::new();
                            let mut partial_obs = None;
                            let maybe = judge_ref.try_judge_light(&patch, &batch_moves, cx.reported).map(|res| {
                                res.and_then(|checked| {
                                    let cycles = cyclic_files(&checked.program);
                                    let has_closed = !checked.closed.is_empty();
                                    let obs = Observation { closed: checked.closed, cycles: cycles - base_cycles };
                                    if let Some((_, why)) = checked.regressions.first() {
                                        for (p, msg) in &checked.regressions {
                                            reg_paths.entry(p.clone()).or_insert_with(|| msg.clone());
                                        }
                                        if has_closed {
                                            partial_obs = Some(obs);
                                        }
                                        return Err(Blocker::Regression(why.clone()));
                                    }
                                    Ok(obs)
                                })
                            });
                            let elapsed = started.elapsed();
                            #[cfg(feature = "profiling")]
                            eprintln!(
                                "{{\"stage\":\"light-batch\",\"n\":{},\"ms\":{},\"ok\":{},\"reg_paths\":{},\"why\":{:?}}}",
                                ids.len(),
                                elapsed.as_millis(),
                                maybe.as_ref().is_some_and(Result::is_ok),
                                reg_paths.len(),
                                maybe.as_ref().and_then(|r| r.as_ref().err()).map(Blocker::reason).unwrap_or_default()
                            );
                            let mut guard = light_state.lock().unwrap_or_else(|e| e.into_inner());
                            guard.0.in_flight = guard.0.in_flight.saturating_sub(1);
                            guard.0.escrow.record_judge_kind(elapsed, false);
                            match maybe {
                                Some(res) => {
                                    guard.0.seen.insert(rev, res.clone());
                                    guard.0.commit_outcome(&pool_view, BatchOutcome { ids, observed: res, reg_paths, partial_obs });
                                }
                                None => guard.1.extend(ids),
                            }
                            light_cvar.notify_all();
                        }
                    });
                }
            });
            let (st_back, full_back, _batches_run) = light_state.into_inner().unwrap_or_else(|e| e.into_inner());
            st = st_back;
            tier3_full = full_back;
            #[cfg(feature = "profiling")]
            {
                t3b_batches = _batches_run;
            }
        }
        #[cfg(feature = "profiling")]
        eprintln!(
            "{{\"stage\":\"tier3-light\",\"entered\":{t3b_entered},\"batches\":{t3b_batches},\"fallback_to_full\":{},\"ms\":{}}}",
            tier3_full.len(),
            t3b_start.elapsed().as_millis()
        );

        // --- Tier 3C: Remaining true semantic/flow/machine Full moves (continuous work-stealing pool) ---
        sort_by_proj(&mut tier3_full);
        st.remaining = tier3_full;
        st.in_flight = 0;
        #[cfg(feature = "profiling")]
        let t3_start = Instant::now();
        if !st.remaining.is_empty() || !st.bisect_queue.is_empty() {
            let full_workers = max_full_judges.min(max_workers).max(1);
            let full_state = Mutex::new(st);
            let full_cvar = Condvar::new();
            std::thread::scope(|scope| {
                for _ in 0..full_workers {
                    scope.spawn(|| {
                        let solo_fits_pr =
                            |id: usize| !cx.policy.enforce_pr_size_on_plan() || !endstate::review::exceeds_limits(&patches[id], cx);
                        loop {
                            let task = {
                                let mut guard = full_state.lock().unwrap_or_else(|e| e.into_inner());
                                loop {
                                    let ids = if let Some(half) = guard.bisect_queue.pop_front() {
                                        half
                                    } else if !guard.remaining.is_empty() {
                                        let mut batch = Vec::new();
                                        let mut deferred = Vec::new();
                                        let mut next = Vec::new();
                                        let mut batch_files = 0usize;
                                        let mut batch_proj: Option<&str> = None;
                                        for id in std::mem::take(&mut guard.remaining) {
                                            let proj = patches[id].files.first().map(|f| proj_key_of(&project_keys, &f.path)).unwrap_or("");
                                            let indep = batch.is_empty()
                                                || (solo_fits_pr(id)
                                                    && batch.iter().all(|&other| solo_fits_pr(other))
                                                    && batch.len() < 12
                                                    && batch_files + metas[id].file_count <= 96
                                                    && batch.iter().all(|&other| {
                                                        independent_pair(&metas[id], &metas[other], dag_ref, &patches[id], &patches[other])
                                                    }));
                                            if indep && (batch_proj.is_none() || batch_proj == Some(proj)) {
                                                batch_proj = Some(proj);
                                                batch_files += metas[id].file_count;
                                                batch.push(id);
                                            } else if indep {
                                                deferred.push(id);
                                            } else {
                                                next.push(id);
                                            }
                                        }
                                        for id in deferred {
                                            if solo_fits_pr(id)
                                                && batch.iter().all(|&other| solo_fits_pr(other))
                                                && batch.len() < 12
                                                && batch_files + metas[id].file_count <= 96
                                                && batch.iter().all(|&other| {
                                                    independent_pair(&metas[id], &metas[other], dag_ref, &patches[id], &patches[other])
                                                })
                                            {
                                                batch_files += metas[id].file_count;
                                                batch.push(id);
                                            } else {
                                                next.push(id);
                                            }
                                        }
                                        guard.remaining = next;
                                        batch
                                    } else if guard.in_flight == 0 {
                                        full_cvar.notify_all();
                                        break None;
                                    } else {
                                        guard = full_cvar.wait(guard).unwrap_or_else(|e| e.into_inner());
                                        continue;
                                    };
                                    if ids.is_empty() {
                                        continue;
                                    }
                                    let built =
                                        if let [id] = ids[..] { Ok(patches[id].clone()) } else { together(cx.program, &patches, &ids) };
                                    let patch = match built {
                                        Ok(p) => p,
                                        Err(why) => {
                                            guard.commit_outcome(
                                                &pool_view,
                                                BatchOutcome { ids, observed: Err(why), reg_paths: BTreeMap::new(), partial_obs: None },
                                            );
                                            full_cvar.notify_all();
                                            continue;
                                        }
                                    };
                                    let rev: Revision = patch.files.iter().map(|f| (f.path.clone(), f.after.clone())).collect();
                                    if let Some(cached) = guard.seen.get(&rev).cloned() {
                                        guard.commit_outcome(
                                            &pool_view,
                                            BatchOutcome { ids, observed: cached, reg_paths: BTreeMap::new(), partial_obs: None },
                                        );
                                        full_cvar.notify_all();
                                        continue;
                                    }
                                    guard.dispatched += 1;
                                    guard.in_flight += 1;
                                    break Some((ids, rev, patch));
                                }
                            };
                            let Some((ids, rev, patch)) = task else { break };
                            let (elapsed, res, reg_paths, partial_obs, used_full_rebuild) =
                                run_judge(&ids, &patch, true).expect("unlimited mode allows full rebuild");
                            let mut guard = full_state.lock().unwrap_or_else(|e| e.into_inner());
                            guard.in_flight = guard.in_flight.saturating_sub(1);
                            guard.escrow.record_judge_kind(elapsed, used_full_rebuild);
                            guard.seen.insert(rev, res.clone());
                            guard.commit_outcome(&pool_view, BatchOutcome { ids, observed: res, reg_paths, partial_obs });
                            full_cvar.notify_all();
                        }
                    });
                }
            });
            st = full_state.into_inner().unwrap_or_else(|e| e.into_inner());
        }
        #[cfg(feature = "profiling")]
        eprintln!(
            "{{\"stage\":\"tier3-done\",\"verified\":{},\"failed\":{},\"ms\":{}}}",
            st.verified.len(),
            st.failed.len(),
            t3_start.elapsed().as_millis()
        );
        let _ = pool_cvar;
        st
    } else {
        std::thread::scope(|scope| {
            for _ in 0..max_workers {
                scope.spawn(|| {
                    let PoolView { proposals: proposals_ref, patches: patches_ref, metas: metas_ref, .. } = pool_view;
                    loop {
                        let (ids, rev, patch, allow_full) = {
                            let mut st = pool_state.lock().unwrap_or_else(|e| e.into_inner());
                            loop {
                                let reserve = st.escrow.endstate_escrow(st.verified.len(), !st.verified.is_empty());
                                let admit_margin = if st.verified.is_empty() {
                                    Duration::from_millis(250)
                                } else {
                                    st.escrow.ema_judge().max(Duration::from_millis(400))
                                };
                                let budget_ok =
                                    st.dispatched == 0 || cx.budget.left().is_some_and(|left| left > reserve.saturating_add(admit_margin));
                                if st.stopped || !budget_ok {
                                    st.stopped = true;
                                    pool_cvar.notify_all();
                                    return;
                                }
                                let full_cost = st.escrow.ema_full_judge().max(Duration::from_millis(2500));
                                let full_fits =
                                    st.dispatched == 0 || cx.budget.left().is_some_and(|left| left > reserve.saturating_add(full_cost));
                                let bisect_pos = st.bisect_queue.iter().position(|half| {
                                    let half_full = half.iter().any(|&id| metas_ref[id].needs_full_rebuild());
                                    !half_full || (full_fits && st.full_in_flight < max_full_judges)
                                });
                                let ids = if let Some(pos) = bisect_pos {
                                    st.bisect_queue.remove(pos).unwrap_or_default()
                                } else if !st.remaining.is_empty() {
                                    // Schedule high-impact scoped-cone structural refactors and fast leaf batches
                                    // early; only true full-rebuild candidates are gated by `full_fits`.
                                    let must_quick = !full_fits || st.full_in_flight >= max_full_judges;
                                    let has_quick = st.remaining.iter().any(|&id| !metas_ref[id].needs_full_rebuild());
                                    if must_quick && !has_quick {
                                        if !full_fits {
                                            st.stopped = true;
                                            pool_cvar.notify_all();
                                            return;
                                        }
                                        st = pool_cvar.wait_timeout(st, Duration::from_millis(150)).unwrap_or_else(|e| e.into_inner()).0;
                                        continue;
                                    }
                                    let has_structural = st
                                        .remaining
                                        .iter()
                                        .any(|&id| metas_ref[id].is_structural && (!must_quick || !metas_ref[id].needs_full_rebuild()));
                                    let prefer_structural = has_structural && st.dispatched.is_multiple_of(3);
                                    let quick_lane =
                                        must_quick || (!prefer_structural && ((tight_budget && has_quick) || (st.dispatched % 2 == 1)));
                                    let lane_cap = if prefer_structural {
                                        2
                                    } else if tight_budget {
                                        st.target_batch.min(4)
                                    } else if quick_lane && cx.budget.left().is_some_and(|l| l < Duration::from_secs(12)) {
                                        st.target_batch.min(3)
                                    } else {
                                        st.target_batch
                                    };
                                    pack_next_batch(
                                        &mut st.remaining,
                                        proposals_ref,
                                        metas_ref,
                                        dag_ref,
                                        patches_ref,
                                        PackPolicy { quick_only: quick_lane, prefer_structural, lane_cap },
                                    )
                                } else if st.in_flight > 0 {
                                    st = pool_cvar.wait_timeout(st, Duration::from_millis(150)).unwrap_or_else(|e| e.into_inner()).0;
                                    continue;
                                } else {
                                    st.stopped = true;
                                    pool_cvar.notify_all();
                                    return;
                                };
                                if ids.is_empty() {
                                    continue;
                                }
                                let is_full = ids.iter().any(|&id| metas_ref[id].needs_full_rebuild());
                                let built =
                                    if let [id] = ids[..] { Ok(patches_ref[id].clone()) } else { together(cx.program, patches_ref, &ids) };
                                let patch = match built {
                                    Ok(p) => p,
                                    Err(why) => {
                                        st.commit_outcome(
                                            &pool_view,
                                            BatchOutcome { ids, observed: Err(why), reg_paths: BTreeMap::new(), partial_obs: None },
                                        );
                                        pool_cvar.notify_all();
                                        continue;
                                    }
                                };
                                let rev: Revision = patch.files.iter().map(|f| (f.path.clone(), f.after.clone())).collect();
                                if let Some(cached) = st.seen.get(&rev).cloned() {
                                    st.commit_outcome(
                                        &pool_view,
                                        BatchOutcome { ids, observed: cached, reg_paths: BTreeMap::new(), partial_obs: None },
                                    );
                                    pool_cvar.notify_all();
                                    continue;
                                }
                                let allow_full = is_full || (full_fits && st.full_in_flight < max_full_judges);
                                st.dispatched += 1;
                                st.in_flight += 1;
                                if allow_full {
                                    st.full_in_flight += 1;
                                }
                                break (ids, rev, patch, allow_full);
                            }
                        };
                        let outcome = run_judge(&ids, &patch, allow_full);
                        let mut st = pool_state.lock().unwrap_or_else(|e| e.into_inner());
                        st.in_flight -= 1;
                        if allow_full {
                            st.full_in_flight -= 1;
                        }
                        if let Some((elapsed, res, reg_paths, partial_obs, used_full_rebuild)) = outcome {
                            st.escrow.record_judge_kind(elapsed, used_full_rebuild);
                            st.seen.insert(rev, res.clone());
                            st.commit_outcome(&pool_view, BatchOutcome { ids, observed: res, reg_paths, partial_obs });
                        } else {
                            st.deferred_not_reached.extend(ids);
                        }
                        pool_cvar.notify_all();
                    }
                });
            }
        });
        pool_state.into_inner().unwrap_or_else(|e| e.into_inner())
    };
    trials.seen = seen;
    trials.escrow = escrow;
    let mut not_reached: BTreeSet<usize> = BTreeSet::new();
    not_reached.extend(bisect_queue.into_iter().flatten());
    not_reached.extend(remaining);
    not_reached.extend(deferred_not_reached);

    // Phase 2: Dependent moves proved with bounded `dag::prove_terms_bounded` in remaining budget.
    let mut cache = BTreeMap::from([(Vec::new(), Ok(Observation::default()))]);
    for i in dependent_queue {
        let old = origin[i];
        let verified_so_far = verified.len();
        let needs_compose = verified_so_far > 0;
        if !trials.escrow.admits_trial(verified_so_far, needs_compose) {
            not_reached.insert(i);
            continue;
        }
        let providers: Vec<Vec<_>> = plan.dag.nodes[old]
            .requirements
            .iter()
            .filter_map(|term| term.iter().map(|n| index.get(n).copied()).collect::<Option<Vec<_>>>())
            .filter(|term| {
                // Drop terms containing a provider that already failed with a non-NoBenefit
                // error (cannot be rescued and will be pruned below anyway).
                term.iter().all(|p| !failed.get(p).is_some_and(|e| !matches!(e, Blocker::NoBenefit)))
            })
            .collect();
        if providers.is_empty() {
            failed.insert(i, Blocker::Unsupported("no verified prerequisite set remains".into()));
            continue;
        }
        let mut credit: Option<(Vec<usize>, i32)> = None;
        let mut reason = Blocker::NoBenefit;
        let mut hit_budget = false;
        let terms = dag::prove_terms_bounded(&providers, |term| {
            if !term.is_empty() && !trials.escrow.admits_refinement(verified_so_far, needs_compose) {
                hit_budget = true;
                return None;
            }
            let mut assess = |mut ids: Vec<usize>| {
                ids.sort_unstable();
                cache
                    .entry(ids.clone())
                    .or_insert_with(|| {
                        let patch = if let [id] = ids[..] {
                            patches[id].clone()
                        } else {
                            match together(cx.program, &patches, &ids) {
                                Ok(p) => p,
                                Err(why) => return Err(why),
                            }
                        };
                        let rev: Revision = patch.files.iter().map(|f| (f.path.clone(), f.after.clone())).collect();
                        if let Some(cached) = trials.seen.get(&rev) {
                            return cached.clone();
                        }
                        if let Some(err) = trials.judge.prefilter_parse_and_delta(&patch) {
                            trials.seen.insert(rev, Err(err.clone()));
                            return Err(err);
                        }
                        let batch_moves: Vec<&Scored> = ids.iter().map(|&id| &proposals[id]).collect();
                        if let Some(fast) = trials
                            .judge
                            .try_judge_fast(&patch, &batch_moves, cx.reported)
                            .or_else(|| trials.judge.try_judge_scoped_cone(&patch, &batch_moves, cx.reported))
                        {
                            let res = fast.and_then(|c| {
                                if let Some((_, why)) = c.regressions.first() {
                                    return Err(Blocker::Regression(why.clone()));
                                }
                                Ok(Observation { closed: c.closed, cycles: c.cycles_delta })
                            });
                            trials.seen.insert(rev, res.clone());
                            return res;
                        }
                        if let Some(light) = trials.judge.try_judge_light(&patch, &batch_moves, cx.reported) {
                            let res = light.and_then(|c| {
                                if let Some((_, why)) = c.regressions.first() {
                                    return Err(Blocker::Regression(why.clone()));
                                }
                                Ok(Observation { closed: c.closed, cycles: cyclic_files(&c.program) - trials.cycles })
                            });
                            trials.seen.insert(rev, res.clone());
                            return res;
                        }
                        trials.observe(&patch)
                    })
                    .clone()
            };
            let Ok(prefix) = assess(term.to_vec()) else {
                return Some(false);
            };
            let mut ids = term.to_vec();
            ids.push(i);
            let after = match assess(ids) {
                Ok(result) => result,
                Err(why) => {
                    if term.is_empty() {
                        reason = why;
                    }
                    return Some(false);
                }
            };
            let (gain, cycles) = after.marginal(&prefix, cx, &proposals[i]);
            if gain.is_empty() && cycles >= 0 {
                return Some(false);
            }
            if let Some((guaranteed, delta)) = &mut credit {
                // A disjunction may only promise credit earned by every term.
                let common: Vec<_> = guaranteed.iter().copied().filter(|n| gain.contains(n)).collect();
                if common.is_empty() && cycles.max(*delta) >= 0 {
                    return Some(false);
                }
                *guaranteed = common;
                *delta = cycles.max(*delta);
            } else {
                credit = Some((gain, cycles));
            }
            Some(true)
        });
        if let Some((gain, cycles)) = credit {
            verified.insert(i, (gain, cycles));
            plan.dag.nodes[old].requirements =
                terms.into_iter().filter(|t| !t.is_empty()).map(|term| term.into_iter().map(|n| origin[n]).collect()).collect();
        } else if hit_budget {
            not_reached.insert(i);
        } else {
            failed.insert(i, reason);
        }
    }

    // A verified, zero-credit provider can be indispensable. Keep it only
    // when an independently checked term actually required its presence.
    let mut needed: Vec<_> = verified.keys().copied().collect();
    while let Some(i) = needed.pop() {
        for &provider in plan.dag.nodes[origin[i]].requirements.iter().flatten() {
            let Some(&j) = index.get(&provider) else {
                continue;
            };
            if failed.get(&j) == Some(&Blocker::NoBenefit) {
                failed.remove(&j);
                verified.insert(j, (Vec::new(), 0));
                proposals[j].payoff.states_cut = Default::default();
                needed.push(j);
            }
        }
    }
    loop {
        let prev_bad = failed.len() + not_reached.len();
        for (i, &old) in origin.iter().enumerate() {
            if !verified.contains_key(&i) {
                continue;
            }
            let terms = &plan.dag.nodes[old].requirements;
            if !terms.is_empty()
                && terms
                    .iter()
                    .all(|term| term.iter().any(|id| index.get(id).is_none_or(|j| failed.contains_key(j) || not_reached.contains(j))))
            {
                let only_budget = terms.iter().any(|term| term.iter().all(|id| index.get(id).is_some_and(|j| !failed.contains_key(j))));
                verified.remove(&i);
                if only_budget {
                    not_reached.insert(i);
                } else {
                    failed.insert(i, Blocker::Unsupported("no verified prerequisite set remains".into()));
                }
            }
        }
        if prev_bad == failed.len() + not_reached.len() {
            break;
        }
    }

    debug_assert_eq!(verified.len() + failed.len() + not_reached.len(), proposals.len());
    let mut available = Vec::new();
    for (i, (mut m, patch)) in proposals.into_iter().zip(patches).enumerate() {
        if let Some(e) = failed.remove(&i) {
            reject(plan, &m.mv, e);
            rejected_count += 1;
            continue;
        }
        if not_reached.contains(&i) {
            let mut advice = search::advice(&m.mv, Unproven::NoGain);
            advice.classification = "not_reached";
            advice.reason = "budget reached before verification".into();
            plan.advice.push(advice);
            not_reached_count += 1;
            continue;
        }
        let (gain, cycles) = verified.remove(&i).unwrap();
        m.clears = gain;
        m.payoff.cyclic_files = cycles;
        describe(&mut m, &patch, cx, &model, &start.impacts);
        available.push((m, patch, origin[i], i));
    }
    available.sort_by(|a, b| search::compare(&a.0.payoff, &b.0.payoff).then_with(|| a.0.mv.edits.cmp(&b.0.mv.edits)));
    let prop_to_final: BTreeMap<usize, usize> = available.iter().enumerate().map(|(new_id, a)| (a.3, new_id)).collect();
    let final_batches: Vec<Vec<usize>> = verified_batches
        .into_iter()
        .filter_map(|batch| {
            let mapped: Option<Vec<usize>> = batch.into_iter().map(|i| prop_to_final.get(&i).copied()).collect();
            mapped.filter(|b| !b.is_empty())
        })
        .collect();
    let order: Vec<_> = available.iter().map(|a| a.2).collect();
    (plan.moves, plan.patches) = available.into_iter().map(|(m, p, _, _)| (m, p)).unzip();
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

    // Phase 3: Final composed endstate selection + spare-time `discover` rounds.
    const MAX_DISCOVER_ROUNDS: u32 = 3;
    let mut tried = BTreeSet::new();
    let mut after_first = false;
    let mut rounds: u32 = 1;
    let mut discovered_added: u32 = 0;
    loop {
        let will_discover =
            !plan.moves.is_empty() && rounds < MAX_DISCOVER_ROUNDS && trials.escrow.admits_refinement(plan.moves.len(), true);
        let Some(checked) = choose(plan, cx, &mut trials, start, after_first, will_discover, &final_batches) else {
            break;
        };
        if rounds >= MAX_DISCOVER_ROUNDS || !trials.escrow.admits_refinement(plan.moves.len(), true) {
            break;
        }
        rounds += 1;
        let before_discover = plan.moves.len();
        let found_more = discover(plan, cx, &mut trials, &checked, &mut tried, &model, &start.impacts);
        discovered_added += (plan.moves.len() - before_discover) as u32;
        if !found_more {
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
    plan.patches.par_iter_mut().for_each(|patch| patch.ensure_unified());
    plan.endstate.patch.ensure_unified();

    let checked_count = plan.moves.len() as u32;
    let total_found = initial_found + discovered_added;
    plan.budget = Spent {
        limit_ms: cx.budget.limit_ms(),
        analysis_ms: 0,
        planning_ms: 0,
        complete: not_reached_count == 0,
        rounds,
        judge_runs: trials.escrow.judge_runs(),
        found: total_found,
        checked: checked_count,
        rejected: rejected_count,
        not_reached: not_reached_count,
    };
    assert_eq!(plan.budget.found, plan.budget.checked + plan.budget.rejected + plan.budget.not_reached);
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
fn regression_kind(msg: &str) -> &str {
    if let Some((head, _)) = msg.rsplit_once(':') { head } else { msg }
}

fn local_conflict(plan: &Plan, cx: &PlanCx, ids: &[usize], failure: &Blocker) -> Option<(dag::Conflict, Vec<usize>)> {
    let Blocker::Regression(why) = failure else {
        return None;
    };
    let kind = regression_kind(why);
    let patch = together(cx.program, &plan.patches, ids).ok()?;
    let reproduces = |f: &super::patch::FileChange| {
        let file = Patch { files: vec![f.clone()], ..Default::default() };
        matches!(local_check(cx.program, cx, &file), Err(Blocker::Regression(m)) if regression_kind(&m).eq_ignore_ascii_case(kind))
    };
    let path = &patch.files.iter().find(|f| reproduces(f))?.path;
    let (all, absent): (Vec<_>, Vec<_>) =
        (0..plan.patches.len()).filter(|&i| plan.patches[i].files.iter().any(|f| &f.path == path)).partition(|i| ids.contains(i));
    if all.is_empty() {
        return None;
    }
    let minimal = bisect_culprit(&all, |trial| {
        together(cx.program, &plan.patches, trial).is_ok_and(|delta| delta.files.iter().any(|f| &f.path == path && reproduces(f)))
    });
    Some((dag::Conflict { all: minimal.clone(), absent }, minimal))
}

fn choose(
    plan: &mut Plan,
    cx: &PlanCx,
    trials: &mut Trials,
    start: &Position,
    after_first: bool,
    need_program: bool,
    verified_batches: &[Vec<usize>],
) -> Option<Checked> {
    let mut exclusions = std::mem::take(&mut plan.endstate.excluded_for_regression);
    let mut choose_attempts = 0usize;
    #[cfg(feature = "profiling")]
    let t_choose = Instant::now();
    let checked = loop {
        choose_attempts += 1;
        let mut greedy_fallback = false;
        // Proactive `pr-oversized` check (only when `pr-oversized` is explicitly enforced on the
        // plan) before `compose_with` replays hundreds of moves on the Board.
        if trials.enforce_pr_size && !trials.review && !after_first {
            let probe_ids = endstate::select_with_budget(&plan.dag, &plan.moves, cx.budget).0;
            if !probe_ids.is_empty()
                && let Ok(probe) = together(cx.program, &plan.patches, &probe_ids)
                && endstate::review::exceeds_limits(&probe, cx)
            {
                trials.review = true;
            }
        }
        let select = |dag: &dag::RefactorDag| {
            if trials.review {
                endstate::review::select(dag, &plan.moves, &plan.patches, cx)
            } else {
                endstate::select_with_budget(dag, &plan.moves, cx.budget).0
            }
        };
        let mut end = if after_first {
            let selected = if trials.review {
                endstate::review::select(&plan.dag, &plan.moves, &plan.patches, cx)
            } else {
                let (sel, fb) = endstate::select_with_budget(&plan.dag, &plan.moves, cx.budget);
                greedy_fallback = fb;
                sel
            };
            plan.dag.waves = plan.dag.layers(&selected);
            endstate::EndState {
                included: plan.dag.waves.concat(),
                cyclic_files_before: start.cyclic_files() as usize,
                states_cut: selected.iter().map(|&id| plan.moves[id].payoff.states_cut.clone()).sum(),
                greedy_fallback,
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
        if trials.enforce_pr_size
            && !reviewing
            && let Ok(probe) = together(cx.program, &plan.patches, ids)
            && endstate::review::exceeds_limits(&probe, cx)
        {
            trials.review = true;
            continue;
        }
        // If a limited budget is already spent and this selection requires a slow full rebuild
        // (neither fast- nor scoped-cone-certifiable), compose mixed verified structural + fast
        // moves immediately instead of overshooting the wall-time budget.
        let selection_needs_full = ids.iter().any(|&id| {
            !trials.judge.is_fast_move(&plan.moves[id], &plan.patches[id], cx.reported)
                && !trials.judge.is_scoped_cone_move(&plan.moves[id], &plan.patches[id], cx.reported)
        }) || {
            let structural_files: BTreeSet<&RepoPath> = ids
                .iter()
                .filter(|&&id| !trials.judge.is_fast_move(&plan.moves[id], &plan.patches[id], cx.reported))
                .flat_map(|&id| plan.patches[id].files.iter().map(|f| &f.path))
                .collect();
            structural_files.len() > recheck::SCOPED_CONE_MAX_TOUCHED
        };
        let budget_tight = cx.budget.is_limited() && (cx.budget.expired() || !trials.escrow.admits_refinement(plan.moves.len(), true));
        if budget_tight
            && (selection_needs_full || choose_attempts > 6)
            && let Some(fallback) = compose_mixed_endstate(plan, cx, trials, start, verified_batches)
                .or_else(|| best_cached_verified_batch(plan, cx, trials, start, verified_batches))
        {
            exclusions.extend(
                ids.iter()
                    .filter(|id| !fallback.included.contains(id))
                    .map(|&id| (id, "not included in combined patch (time limit reached)".to_string())),
            );
            plan.endstate = fallback;
            break None;
        }
        let run_need_program = need_program && !budget_tight;
        #[cfg(feature = "profiling")]
        eprintln!(
            "{{\"stage\":\"choose-attempt\",\"attempt\":{choose_attempts},\"ids\":{},\"review\":{},\"after_first\":{after_first},\"ms\":{}}}",
            ids.len(),
            trials.review,
            t_choose.elapsed().as_millis()
        );
        match check_selection(plan, cx, trials, ids, run_need_program) {
            Ok((checked, patch, evidence)) => {
                end.findings_cured = evidence.closed.values().sum();
                end.cyclic_files_after = (end.cyclic_files_before as i32 + evidence.cycles) as usize;
                end.patch = patch;
                end.verified_zero_regressions = true;
                plan.endstate = end;
                break checked;
            }
            Err(failure) => {
                let why = failure.reason();
                #[cfg(feature = "profiling")]
                eprintln!(
                    "{{\"stage\":\"choose-fail\",\"attempt\":{choose_attempts},\"ids\":{},\"why\":{:?},\"ms\":{}}}",
                    ids.len(),
                    why,
                    t_choose.elapsed().as_millis()
                );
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
                let max_choose_attempts = if cx.budget.is_limited() { 8 } else { 40 };
                if choose_attempts >= max_choose_attempts
                    || (cx.budget.is_limited() && (cx.budget.expired() || !trials.escrow.admits_refinement(plan.moves.len(), true)))
                {
                    // Conflict recovery cap or budget expired: compose verified
                    // structural + disjoint fast moves cleanly, else pick the best cached batch.
                    let fallback = compose_mixed_endstate(plan, cx, trials, start, verified_batches)
                        .or_else(|| best_cached_verified_batch(plan, cx, trials, start, verified_batches));
                    if let Some(fallback) = fallback {
                        exclusions.extend(ids.iter().filter(|id| !fallback.included.contains(id)).map(|&id| (id, why.clone())));
                        plan.endstate = fallback;
                    } else {
                        exclusions.extend(ids.iter().map(|&id| (id, why.clone())));
                        plan.endstate = endstate::EndState {
                            cyclic_files_before: start.cyclic_files() as usize,
                            cyclic_files_after: start.cyclic_files() as usize,
                            verified_zero_regressions: true,
                            greedy_fallback: true,
                            ..Default::default()
                        };
                    }
                    break None;
                }
                if matches!(failure, Blocker::NoBenefit) && !trials.last_uncredited.is_empty() && ids.len() > 1 {
                    let uncredited = std::mem::take(&mut trials.last_uncredited);
                    for id in uncredited {
                        exclusions.push((id, why.clone()));
                        plan.dag.forbid(&[id]);
                    }
                    continue;
                }
                // Fast parallel exact culprit isolation:
                // 1) For EVERY regressed path `rp` in `trials.last_regressions` (regardless of
                //    how many moves touch `rp` — even 5–20 moves!), isolate the exact 1–2 culprit
                //    moves inside `direct` (via 2ms `local_check`, 0.2s `prefilter_graph_batch`,
                //    or 0.25s single-tsconfig `has_ts_regression_in_file`) instead of running
                //    O(N) `dag::isolate` across 550+ moves!
                // 2) For non-direct TS errors, binary-search in parallel via `run_scoped_pool`
                //    using `bisect_culprit` (O(log N) steps, never exponential).
                if !trials.last_regressions.is_empty() && ids.len() > 2 {
                    let mut by_path: BTreeMap<RepoPath, String> = BTreeMap::new();
                    for (rp, msg) in &trials.last_regressions {
                        by_path.entry(rp.clone()).or_insert_with(|| msg.clone());
                    }
                    let mut pruned_any = false;
                    let mut ts_jobs: Vec<(RepoPath, String, Vec<usize>)> = Vec::new();
                    let mut graph_jobs: Vec<(RepoPath, String, Vec<usize>)> = Vec::new();
                    for (rp, msg) in &by_path {
                        let direct: Vec<usize> =
                            ids.iter().copied().filter(|&id| plan.patches[id].files.iter().any(|f| &f.path == rp)).collect();
                        if !direct.is_empty() && direct.len() < ids.len() {
                            if direct.len() == 1 {
                                exclusions.push((direct[0], msg.clone()));
                                plan.dag.forbid(&direct);
                                pruned_any = true;
                            } else if msg.starts_with("new TS") {
                                ts_jobs.push((rp.clone(), msg.clone(), direct));
                            } else {
                                let kind = regression_kind(msg);
                                let local_repro = |subset: &[usize]| -> bool {
                                    together(cx.program, &plan.patches, subset).is_ok_and(|delta| {
                                        delta.files.iter().any(|f| {
                                            &f.path == rp
                                                && matches!(
                                                    local_check(cx.program, cx, &Patch { files: vec![f.clone()], ..Default::default() }),
                                                    Err(Blocker::Regression(m)) if regression_kind(&m).eq_ignore_ascii_case(kind)
                                                )
                                        })
                                    })
                                };
                                if local_repro(&direct) {
                                    let culprits = bisect_culprit(&direct, local_repro);
                                    for &id in &culprits {
                                        exclusions.push((id, msg.clone()));
                                    }
                                    plan.dag.forbid(&culprits);
                                    pruned_any = true;
                                } else {
                                    graph_jobs.push((rp.clone(), msg.clone(), direct));
                                }
                            }
                        } else if msg.starts_with("new TS") {
                            let p_closure = transitive_import_closure(cx.program, rp);
                            let closure_ids: Vec<usize> = ids
                                .iter()
                                .copied()
                                .filter(|&id| plan.patches[id].files.iter().any(|f| p_closure.contains(&f.path)))
                                .collect();
                            ts_jobs.push((rp.clone(), msg.clone(), closure_ids));
                        } else {
                            let p_closure = transitive_import_closure(cx.program, rp);
                            let scoped: Vec<usize> = ids
                                .iter()
                                .copied()
                                .filter(|&id| plan.patches[id].files.iter().any(|f| p_closure.contains(&f.path)))
                                .collect();
                            if !scoped.is_empty() && scoped.len() < ids.len() {
                                let culprit = if scoped.len() <= 2 { scoped } else { vec![*scoped.last().unwrap()] };
                                for &id in &culprit {
                                    exclusions.push((id, msg.clone()));
                                }
                                plan.dag.forbid(&culprit);
                                pruned_any = true;
                            }
                        }
                    }
                    if !graph_jobs.is_empty() {
                        let judge_ref = &trials.judge;
                        let patches_ref = &plan.patches;
                        let moves_ref = &plan.moves;
                        let workers = rayon::current_num_threads().div_ceil(2).clamp(2, 16);
                        let graph_isolated: Vec<(String, Vec<usize>)> = run_scoped_pool(graph_jobs.len(), workers, |idx| {
                            let (rp, msg, direct) = &graph_jobs[idx];
                            let kind = regression_kind(msg);
                            let graph_repro = |subset: &[usize]| -> bool {
                                together(cx.program, patches_ref, subset).is_ok_and(|p| {
                                    judge_ref
                                        .prefilter_graph_batch(&p)
                                        .is_ok_and(|(regs, _)| regs.get(rp).is_some_and(|m| regression_kind(m).eq_ignore_ascii_case(kind)))
                                })
                            };
                            let culprits = if graph_repro(direct) {
                                bisect_culprit(direct, graph_repro)
                            } else {
                                let target_line: Option<u32> = msg.rsplit_once(':').and_then(|(_, l)| l.trim().parse().ok());
                                let picked = target_line
                                    .and_then(|line| {
                                        direct.iter().copied().min_by_key(|&id| {
                                            let dist = moves_ref[id]
                                                .mv
                                                .steps
                                                .iter()
                                                .filter_map(|s| s.at)
                                                .filter(|(f, _)| &cx.program.files[*f].path == rp)
                                                .map(|(_, span)| span.line.abs_diff(line))
                                                .chain(moves_ref[id].mv.edits.iter().filter_map(|e| match e {
                                                    Edit::Rewrite { file, span, .. } if &cx.program.files[*file].path == rp => {
                                                        Some(span.line.abs_diff(line))
                                                    }
                                                    _ => None,
                                                }))
                                                .min()
                                                .unwrap_or(u32::MAX);
                                            (dist, std::cmp::Reverse(id))
                                        })
                                    })
                                    .unwrap_or_else(|| *direct.last().unwrap());
                                vec![picked]
                            };
                            (msg.clone(), culprits)
                        });
                        for (msg, culprits) in graph_isolated {
                            if !culprits.is_empty() && culprits.len() < ids.len() {
                                for &id in &culprits {
                                    exclusions.push((id, msg.clone()));
                                }
                                plan.dag.forbid(&culprits);
                                pruned_any = true;
                            }
                        }
                    }
                    if !ts_jobs.is_empty() {
                        let project_keys = cx.program.checker.project_keys();
                        let mut seen_proj: BTreeSet<&str> = BTreeSet::new();
                        let mut dedup_jobs = Vec::with_capacity(ts_jobs.len().min(8));
                        for job in ts_jobs {
                            if dedup_jobs.len() >= 8 {
                                break;
                            }
                            let pk = project_keys.get(&job.0).map(String::as_str).unwrap_or("");
                            if job.2.len() <= 4 || seen_proj.insert(pk) {
                                dedup_jobs.push(job);
                            }
                        }
                        let judge_ref = &trials.judge;
                        let patches_ref = &plan.patches;
                        let workers = rayon::current_num_threads().div_ceil(4).clamp(2, 8);
                        let isolated: Vec<(String, Vec<usize>)> = run_scoped_pool(dedup_jobs.len(), workers, |idx| {
                            let (rp, msg, closure_ids) = &dedup_jobs[idx];
                            let candidates = if !closure_ids.is_empty()
                                && together(cx.program, patches_ref, closure_ids).is_ok_and(|p| judge_ref.has_ts_regression_in_file(&p, rp))
                            {
                                closure_ids.as_slice()
                            } else {
                                ids
                            };
                            (msg.clone(), isolate_ts_culprit(judge_ref, cx.program, patches_ref, candidates, rp))
                        });
                        let mut forbidden_sets: BTreeSet<Vec<usize>> = BTreeSet::new();
                        for (msg, culprits) in isolated {
                            if !culprits.is_empty() && culprits.len() < ids.len() && forbidden_sets.insert(culprits.clone()) {
                                for &id in &culprits {
                                    exclusions.push((id, msg.clone()));
                                }
                                plan.dag.forbid(&culprits);
                                pruned_any = true;
                            }
                        }
                    }
                    if pruned_any {
                        continue;
                    }
                }
                let reg_path = why
                    .rsplit_once(" at ")
                    .map(|(_, rest)| rest.split(':').next().unwrap_or(rest))
                    .or_else(|| why.rsplit_once(" in ").map(|(_, rest)| rest.trim()))
                    .map(RepoPath::new);
                if let Some(rp) = reg_path
                    && ids.len() > 2
                {
                    let p_closure = transitive_import_closure(cx.program, &rp);
                    let scoped: Vec<usize> =
                        ids.iter().copied().filter(|&id| plan.patches[id].files.iter().any(|f| p_closure.contains(&f.path))).collect();
                    if !scoped.is_empty() && scoped.len() < ids.len() {
                        let culprit = if scoped.len() <= 2 { scoped } else { vec![*scoped.last().unwrap()] };
                        for &id in &culprit {
                            exclusions.push((id, why.clone()));
                        }
                        plan.dag.forbid(&culprit);
                        continue;
                    }
                }
                // Guard against O(N) `dag::isolate` explosion on huge selections (`ids.len() > 24`):
                // use O(log N) `bisect_culprit` matching the regression rule kind instead of exact
                // line numbers.
                if ids.len() > 24 {
                    let kind = regression_kind(&why).to_owned();
                    let failing = bisect_culprit(ids, |trial| {
                        if cx.budget.is_limited() && cx.budget.expired() {
                            return false;
                        }
                        check_selection(plan, cx, trials, trial, false)
                            .is_err_and(|e| regression_kind(&e.reason()).eq_ignore_ascii_case(&kind))
                    });
                    let to_forbid = if failing.is_empty() || failing.len() >= ids.len() {
                        vec![*ids.last().unwrap()]
                    } else if failing.len() > 2 {
                        vec![*failing.last().unwrap()]
                    } else {
                        failing
                    };
                    for &id in &to_forbid {
                        exclusions.push((id, why.clone()));
                    }
                    plan.dag.forbid(&to_forbid);
                    continue;
                }
                // Match the oracle that produced `failure` directly (bypassing `trials.seen`,
                // which already cached the full-judge error for `ids`): when a Program-level rule
                // failed under `run_need_program == true`, isolating with `need_program = false`
                // misses the failure on every subset and causes 2^N clause explosion.
                let isolate_full = if !run_need_program {
                    false
                } else if let Ok(patch) = together(cx.program, &plan.patches, ids) {
                    let selected_moves: Vec<&Scored> = ids.iter().map(|&id| &plan.moves[id]).collect();
                    let fast_err = trials
                        .judge
                        .try_judge_fast(&patch, &selected_moves, cx.reported)
                        .or_else(|| trials.judge.try_judge_scoped_cone(&patch, &selected_moves, cx.reported))
                        .and_then(|res| {
                            res.and_then(|checked| {
                                if let Some((_, why)) = checked.regressions.first() {
                                    return Err(Blocker::Regression(why.clone()));
                                }
                                Ok(())
                            })
                            .err()
                        });
                    fast_err.as_ref() != Some(&failure)
                } else {
                    false
                };
                let failing = dag::isolate(ids.clone(), |trial| {
                    if cx.budget.is_limited() && cx.budget.expired() {
                        return false;
                    }
                    check_selection(plan, cx, trials, trial, isolate_full).is_err_and(|e| e == failure)
                });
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
    #[cfg(feature = "profiling")]
    eprintln!(
        "{{\"stage\":\"choose-done\",\"attempts\":{choose_attempts},\"included\":{},\"review\":{},\"ms\":{}}}",
        plan.endstate.included.len(),
        trials.review,
        t_choose.elapsed().as_millis()
    );
    checked
}

fn check_selection(
    plan: &Plan,
    cx: &PlanCx,
    trials: &mut Trials,
    ids: &[usize],
    need_program: bool,
) -> Result<(Option<Checked>, Patch, Observation), Blocker> {
    trials.last_uncredited.clear();
    let patch = together(cx.program, &plan.patches, ids)?;
    if ids
        .iter()
        .any(|&id| matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-constructor-projection", .. }))
        && !crate::front::rewrite::constructor_projection::verify_composed_patch(cx.program, &patch)
    {
        return Err(Blocker::Regression("constructor projection slot-destination proof failed on composed patch".into()));
    }
    if ids.iter().any(|&id| matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-regexp-language", .. }))
        && !crate::front::rewrite::regexp_language::verify_composed_patch(cx.program, &patch)
    {
        return Err(Blocker::Regression("regexp language DFA equivalence proof failed on composed patch".into()));
    }
    if ids.iter().any(|&id| matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-index-policy", .. }))
        && !crate::front::rewrite::index_policy::verify_composed_patch(cx.program, &patch)
    {
        return Err(Blocker::Regression("index policy 46-state symbolic DFA equivalence proof failed on composed patch".into()));
    }
    if ids.iter().any(|&id| matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-import-emission", .. }))
        && !crate::front::rewrite::import_emission::verify_composed_patch(cx.program, &patch)
    {
        return Err(Blocker::Regression("import emission symbolic emitter oracle proof failed on composed patch".into()));
    }
    if ids.iter().any(|&id| matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-response-encoding", .. }))
        && !crate::front::rewrite::response_encoding::verify_composed_patch(cx.program, &patch)
    {
        return Err(Blocker::Regression("response encoding symbolic trace-equivalence proof failed on composed patch".into()));
    }
    if ids.iter().any(|&id| matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-generated-encoder", .. }))
        && !crate::front::rewrite::generated_encoder::verify_composed_patch(cx.program, &patch)
    {
        return Err(Blocker::Regression("generated encoder symbolic trace-equivalence proof failed on composed patch".into()));
    }
    if ids.iter().any(|&id| matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-retry-snapshot", .. }))
        && !crate::front::rewrite::retry_snapshot::verify_composed_patch(cx.program, &patch)
    {
        return Err(Blocker::Regression("retry snapshot 800-trace symbolic equivalence proof failed on composed patch".into()));
    }
    if ids.iter().any(|&id| matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-issue-path", .. }))
        && !crate::front::rewrite::issue_path::verify_composed_patch(cx.program, &patch)
    {
        return Err(Blocker::Regression("issue path symbolic and concrete equivalence proof failed on composed patch".into()));
    }
    if ids.iter().any(|&id| matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-length-unit", .. }))
        && !crate::front::rewrite::length_unit::verify_composed_patch(cx.program, &patch)
    {
        return Err(Blocker::Regression("schema length-unit 2,376-trace symbolic equivalence proof failed on composed patch".into()));
    }
    if !need_program {
        let rev: Revision = patch.files.iter().map(|f| (f.path.clone(), f.after.clone())).collect();
        if !trials.seen.contains_key(&rev) {
            let selected_moves: Vec<&Scored> = ids.iter().map(|&id| &plan.moves[id]).collect();
            let quick_res = trials
                .judge
                .try_judge_fast(&patch, &selected_moves, cx.reported)
                .or_else(|| trials.judge.try_judge_scoped_cone(&patch, &selected_moves, cx.reported));
            if let Some(fast_res) = quick_res {
                let obs_res = fast_res.and_then(|checked| {
                    if let Some((_, why)) = checked.regressions.first() {
                        return Err(Blocker::Regression(why.clone()));
                    }
                    Ok(Observation { closed: checked.closed, cycles: checked.cycles_delta })
                });
                trials.seen.insert(rev, obs_res.clone());
                let evidence = obs_res?;
                let uncredited = uncredited_moves(plan, cx, ids, &evidence.closed);
                if !uncredited.is_empty() {
                    trials.last_uncredited = uncredited;
                    return Err(Blocker::NoBenefit);
                }
                return Ok((None, patch, evidence));
            }
            if cx.budget.is_limited() && !trials.escrow.admits_refinement(plan.moves.len(), true) {
                return Err(Blocker::Regression("not included in combined patch (time limit reached)".into()));
            }
        }
    }
    let (evidence, checked) = trials.check(&patch, need_program)?;
    let uncredited = uncredited_moves(plan, cx, ids, &evidence.closed);
    if !uncredited.is_empty() {
        trials.last_uncredited = uncredited;
        return Err(Blocker::NoBenefit);
    }
    Ok((checked, patch, evidence))
}

/// Identifies the exact move(s) in `ids` whose claimed `clears` were not closed in `closed`
/// (returning empty when every claimed finding across `ids` is covered by `closed`).
fn uncredited_moves(plan: &Plan, cx: &PlanCx, ids: &[usize], closed: &BTreeMap<Key, usize>) -> Vec<usize> {
    let claims: BTreeSet<_> = ids.iter().flat_map(|&id| plan.moves[id].clears.iter().copied()).collect();
    let mut rem = closed.clone();
    let mut missing_claims: BTreeSet<usize> = BTreeSet::new();
    for i in claims {
        if let Some(count) = rem.get_mut(&cx.reported[i].finding.key()).filter(|n| **n > 0) {
            *count -= 1;
        } else {
            missing_claims.insert(i);
        }
    }
    if missing_claims.is_empty() {
        return Vec::new();
    }
    ids.iter().copied().filter(|&id| plan.moves[id].clears.iter().any(|c| missing_claims.contains(c))).collect()
}

/// Composes verified structural refactors (prioritized by impact/leverage so architectural fixes
/// win file overlaps over trivial leaf edits) together with disjoint verified fast/local moves
/// into one conflict-free end-state, certifying via `try_judge_fast` / `try_judge_scoped_cone`
/// with 1-step conflict/regression pruning.
fn compose_mixed_endstate(
    plan: &mut Plan,
    cx: &PlanCx,
    trials: &mut Trials,
    start: &Position,
    verified_batches: &[Vec<usize>],
) -> Option<endstate::EndState> {
    let candidates: Vec<usize> = verified_batches.iter().flatten().copied().collect();
    let mut selected = endstate::select_mixed_disjoint(&plan.dag, &plan.moves, &plan.patches, &candidates);
    if selected.is_empty() {
        return None;
    }
    for _attempt in 0..4 {
        if selected.is_empty() {
            return None;
        }
        let waves = plan.dag.layers(&selected);
        if waves.is_empty() {
            selected.pop();
            continue;
        }
        let ordered = waves.concat();
        let patch = match together(cx.program, &plan.patches, &ordered) {
            Ok(p) => p,
            Err(Blocker::Source(bad) | Blocker::Overlap(bad) | Blocker::Collision(bad)) => {
                // Drop the lowest-priority move touching the colliding file first.
                let idx = selected.iter().rposition(|&id| plan.patches[id].files.iter().any(|f| f.path == bad))?;
                selected.remove(idx);
                continue;
            }
            Err(_) => return None,
        };
        if trials.review && endstate::review::exceeds_limits(&patch, cx) {
            selected.pop();
            continue;
        }
        if ordered
            .iter()
            .any(|&id| matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-regexp-language", .. }))
            && !crate::front::rewrite::regexp_language::verify_composed_patch(cx.program, &patch)
        {
            selected
                .retain(|&id| !matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-regexp-language", .. }));
            continue;
        }
        if ordered.iter().any(|&id| matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-index-policy", .. }))
            && !crate::front::rewrite::index_policy::verify_composed_patch(cx.program, &patch)
        {
            selected.retain(|&id| !matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-index-policy", .. }));
            continue;
        }
        if ordered
            .iter()
            .any(|&id| matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-import-emission", .. }))
            && !crate::front::rewrite::import_emission::verify_composed_patch(cx.program, &patch)
        {
            selected
                .retain(|&id| !matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-import-emission", .. }));
            continue;
        }
        if ordered
            .iter()
            .any(|&id| matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-response-encoding", .. }))
            && !crate::front::rewrite::response_encoding::verify_composed_patch(cx.program, &patch)
        {
            selected
                .retain(|&id| !matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-response-encoding", .. }));
            continue;
        }
        if ordered
            .iter()
            .any(|&id| matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-generated-encoder", .. }))
            && !crate::front::rewrite::generated_encoder::verify_composed_patch(cx.program, &patch)
        {
            selected
                .retain(|&id| !matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-generated-encoder", .. }));
            continue;
        }
        if ordered
            .iter()
            .any(|&id| matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-retry-snapshot", .. }))
            && !crate::front::rewrite::retry_snapshot::verify_composed_patch(cx.program, &patch)
        {
            selected
                .retain(|&id| !matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-retry-snapshot", .. }));
            continue;
        }
        if ordered.iter().any(|&id| matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-issue-path", .. }))
            && !crate::front::rewrite::issue_path::verify_composed_patch(cx.program, &patch)
        {
            selected.retain(|&id| !matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-issue-path", .. }));
            continue;
        }
        if ordered.iter().any(|&id| matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-length-unit", .. }))
            && !crate::front::rewrite::length_unit::verify_composed_patch(cx.program, &patch)
        {
            selected.retain(|&id| !matches!(plan.moves[id].mv.proof, super::Proof::Semantic { strategy: "consolidate-length-unit", .. }));
            continue;
        }
        let selected_moves: Vec<&Scored> = ordered.iter().map(|&id| &plan.moves[id]).collect();
        let judged = if let Some(res) = trials.judge.try_judge_fast(&patch, &selected_moves, cx.reported) {
            res
        } else if let Some(res) = trials.judge.try_judge_scoped_cone(&patch, &selected_moves, cx.reported) {
            res
        } else if !cx.budget.is_limited() || trials.escrow.admits_trial(ordered.len(), false) {
            trials.judge.judge(&patch).map(|checked| recheck::FastChecked {
                closed: checked.closed,
                cycles_delta: cyclic_files(&checked.program) - trials.cycles,
                regressions: checked.regressions,
            })
        } else {
            // Trim a non-scoped-cone move so the remaining structural + fast set certifies cheaply.
            let pos = selected.iter().rposition(|&id| {
                !trials.judge.is_fast_move(&plan.moves[id], &plan.patches[id], cx.reported)
                    && !trials.judge.is_scoped_cone_move(&plan.moves[id], &plan.patches[id], cx.reported)
            });
            match pos {
                Some(idx) => {
                    selected.remove(idx);
                    continue;
                }
                None => {
                    // Trim tail structural file if combined structural files exceeded cone cap.
                    selected.pop();
                    continue;
                }
            }
        };
        match judged {
            Ok(checked) if checked.regressions.is_empty() => {
                let findings_cured: usize = checked.closed.values().sum();
                if findings_cured == 0 && checked.cycles_delta >= 0 {
                    return None;
                }
                let states_cut = ordered.iter().map(|&id| plan.moves[id].payoff.states_cut.clone()).sum();
                let before_cycles = start.cyclic_files() as usize;
                let after_cycles = (before_cycles as i32 + checked.cycles_delta).max(0) as usize;
                plan.dag.waves = waves;
                return Some(endstate::EndState {
                    included: ordered,
                    patch,
                    findings_cured,
                    cyclic_files_before: before_cycles,
                    cyclic_files_after: after_cycles,
                    states_cut,
                    verified_zero_regressions: true,
                    greedy_fallback: true,
                    ..Default::default()
                });
            }
            Ok(checked) => {
                // 1-step regression pruning: first drop only moves directly touching a regressed
                // path; if the regression landed in an untouched importer, expand one hop to its
                // imported dependencies so the culprit move is pruned cleanly.
                let direct_bad: BTreeSet<RepoPath> = checked.regressions.iter().map(|(p, _)| p.clone()).collect();
                let before = selected.len();
                selected.retain(|&id| !plan.patches[id].files.iter().any(|f| direct_bad.contains(&f.path)));
                if selected.len() == before {
                    let mut dep_bad = direct_bad;
                    for (p, _) in &checked.regressions {
                        if let Some(bf) = cx.program.file(p) {
                            for (_, to, _) in cx.program.imports.of(bf) {
                                dep_bad.insert(cx.program.files[to].path.clone());
                            }
                        }
                    }
                    selected.retain(|&id| !plan.patches[id].files.iter().any(|f| dep_bad.contains(&f.path)));
                }
                if selected.len() == before {
                    selected.pop();
                }
            }
            Err(_) => {
                selected.pop();
            }
        }
    }
    None
}

fn best_cached_verified_batch(
    plan: &mut Plan,
    cx: &PlanCx,
    trials: &Trials,
    start: &Position,
    verified_batches: &[Vec<usize>],
) -> Option<endstate::EndState> {
    let mut best: Option<(usize, endstate::EndState, Vec<Vec<usize>>)> = None;
    for batch in verified_batches {
        let Ok(patch) = together(cx.program, &plan.patches, batch) else { continue };
        if trials.review && endstate::review::exceeds_limits(&patch, cx) {
            continue;
        }
        let Some(Ok(evidence)) = trials.cached(&patch) else { continue };
        let waves = plan.dag.layers(batch);
        if waves.is_empty() {
            continue;
        }
        let cured: usize = evidence.closed.values().sum();
        if best.as_ref().is_none_or(|(prev, ..)| cured > *prev) {
            let before = start.cyclic_files() as usize;
            let end = endstate::EndState {
                patch,
                included: waves.concat(),
                excluded_for_regression: Vec::new(),
                cyclic_files_before: before,
                cyclic_files_after: (before as i32 + evidence.cycles) as usize,
                findings_cured: cured,
                states_cut: batch.iter().map(|&id| plan.moves[id].payoff.states_cut.clone()).sum(),
                verified_zero_regressions: true,
                greedy_fallback: true,
            };
            best = Some((cured, end, waves));
        }
    }
    best.map(|(_, end, waves)| {
        plan.dag.waves = waves;
        end
    })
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
    let patch_paths: BTreeSet<&RepoPath> = patch.files.iter().map(|f| &f.path).collect();
    let needs_study = aims.iter().any(|&a| crate::program::is_study_proof_rule(cx.reported[a].finding.rule.name()));
    let expand_ancestry = |mut set: BTreeSet<usize>| -> Vec<usize> {
        let mut pending: Vec<_> = set.iter().copied().collect();
        while let Some(i) = pending.pop() {
            for &id in plan.dag.nodes[i].requirements.iter().flatten() {
                if set.insert(id) {
                    pending.push(id);
                }
            }
        }
        set.into_iter().collect()
    };
    let mut direct_set = BTreeSet::new();
    for &id in &plan.endstate.included {
        if plan.patches[id].files.iter().any(|f| patch_paths.contains(&f.path)) {
            direct_set.insert(id);
        }
    }
    for (id, p) in plan.patches.iter().enumerate() {
        if p.files.iter().any(|f| patch.files.iter().any(|g| f.path == g.path && f.after == g.before)) {
            direct_set.insert(id);
        }
    }
    let direct_providers = expand_ancestry(direct_set.clone());

    let observe_for_prereq = |trials: &mut Trials, p: &Patch| -> Result<Observation, Blocker> {
        let rev: Revision = p.files.iter().map(|f| (f.path.clone(), f.after.clone())).collect();
        if let Some(cached) = trials.seen.get(&rev) {
            return cached.clone();
        }
        let started = Instant::now();
        let judged = if !needs_study {
            trials.judge.judge_semantic(p, !trials.enforce_pr_size)
        } else if trials.enforce_pr_size {
            trials.judge.judge(p)
        } else {
            trials.judge.judge_batch(p)
        };
        trials.escrow.record_judge(started.elapsed());
        let res = judged.and_then(|checked| {
            if let Some((_, why)) = checked.regressions.first() {
                return Err(Blocker::Regression(why.clone()));
            }
            let cycles = cyclic_files(&checked.program);
            Ok(Observation { closed: checked.closed, cycles: cycles - trials.cycles })
        });
        trials.seen.insert(rev, res.clone());
        res
    };

    let check_term = |trials: &mut Trials, term: &[usize]| -> Option<bool> {
        if !term.is_empty() && !trials.escrow.admits_refinement(plan.moves.len(), true) {
            return None;
        }
        if term.iter().any(|&i| plan.dag.nodes[i].conflicts.iter().any(|j| term.contains(j))) {
            return Some(false);
        }
        if !term.is_empty() && plan.dag.layers(term).is_empty() {
            return Some(false);
        }
        let Ok(prefix) = together(cx.program, &plan.patches, term) else {
            return Some(false);
        };
        let Ok(base) = prefix.apply(&cx.program.snapshot) else {
            return Some(false);
        };
        let Ok(head) = patch.apply(&base) else {
            return Some(false);
        };
        let Ok(combined) = Patch::between_lazy(&cx.program.snapshot, &head) else {
            return Some(false);
        };
        let Ok(after) = observe_for_prereq(trials, &combined) else {
            return Some(false);
        };
        let mut closed = after.closed;
        if !term.is_empty() {
            let Ok(before) = observe_for_prereq(trials, &prefix) else {
                return Some(false);
            };
            for (k, n) in before.closed {
                let Some(count) = closed.get_mut(&k).filter(|v| **v >= n) else {
                    return Some(false);
                };
                *count -= n;
            }
        }
        for &i in aims {
            let Some(n) = closed.get_mut(&cx.reported[i].finding.key()).filter(|v| **v > 0) else {
                return Some(false);
            };
            *n -= 1;
        }
        Some(true)
    };

    // Fast path 1: no prerequisites needed (applies cleanly on `base`).
    if check_term(trials, &[]) == Some(true) {
        return vec![Vec::new()];
    }
    // Fast path 2: same-file direct providers suffice (minimizes 1–3 moves instead of 50+ reads).
    if !direct_providers.is_empty() && check_term(trials, &direct_providers) == Some(true) {
        if direct_providers.len() > 4 {
            return vec![direct_providers];
        }
        return dag::prove_terms_bounded(&[direct_providers], |term| check_term(trials, term));
    }
    // Fallback: include cross-file providers in `reads`.
    let mut all_set = direct_set;
    for &id in &plan.endstate.included {
        if plan.patches[id].files.iter().any(|f| reads.contains(&f.path)) {
            all_set.insert(id);
        }
    }
    let all_providers = expand_ancestry(all_set);
    if all_providers.len() > 4 {
        // Avoid O(N) sequential rebuild proof explosion when many included moves touch `reads`:
        // verify the full provider set once and accept it as-is if valid.
        return if check_term(trials, &all_providers) == Some(true) { vec![all_providers] } else { Vec::new() };
    }
    dag::prove_terms_bounded(&[all_providers], |term| check_term(trials, term))
}

fn transitive_import_closure(program: &Program, start: &RepoPath) -> BTreeSet<RepoPath> {
    let mut visited_paths = BTreeSet::from([start.clone()]);
    let Some(start_id) = program.file(start) else { return visited_paths };
    let mut visited_ids = BTreeSet::from([start_id]);
    let mut queue = VecDeque::from([start_id]);
    while let Some(fid) = queue.pop_front() {
        for (_, to, _) in program.imports.of(fid) {
            if visited_ids.insert(to) {
                visited_paths.insert(program.files[to].path.clone());
                queue.push_back(to);
            }
        }
        for to in crate::program::dependencies::precise_file_deps(program, fid) {
            if visited_ids.insert(to) {
                visited_paths.insert(program.files[to].path.clone());
                queue.push_back(to);
            }
        }
    }
    visited_paths
}

/// Strict `O(log N)` binary search for 1 single culprit (or minimal pair when two halves
/// interact). Never degrades into `O(N)` sequential probes across hundreds of moves.
fn bisect_culprit(candidates: &[usize], mut fails: impl FnMut(&[usize]) -> bool) -> Vec<usize> {
    if candidates.len() <= 1 {
        return candidates.to_vec();
    }
    let mut active = candidates.to_vec();
    let mut fixed = Vec::new();
    let mut steps = 0usize;
    while active.len() > 1 && steps < 18 {
        steps += 1;
        let mid = active.len() / 2;
        let (left, right) = active.split_at(mid);
        let mut try_left = fixed.clone();
        try_left.extend_from_slice(left);
        if fails(&try_left) {
            active = left.to_vec();
            continue;
        }
        let mut try_right = fixed.clone();
        try_right.extend_from_slice(right);
        if fails(&try_right) {
            active = right.to_vec();
            continue;
        }
        // Interaction spans both halves: pin `left` to isolate the interacting partner in `right`
        // (1 element), then pin that partner to isolate its partner in `left` -> exact 2-move pair!
        if fixed.is_empty() {
            let mut r = right.to_vec();
            while r.len() > 1 && steps < 22 {
                steps += 1;
                let rm = r.len() / 2;
                let mut probe = left.to_vec();
                probe.extend_from_slice(&r[..rm]);
                if fails(&probe) {
                    r.truncate(rm);
                } else {
                    r = r[rm..].to_vec();
                }
            }
            let partner = r[0];
            let mut l = left.to_vec();
            while l.len() > 1 && steps < 28 {
                steps += 1;
                let lm = l.len() / 2;
                let mut probe = l[..lm].to_vec();
                probe.push(partner);
                if fails(&probe) {
                    l.truncate(lm);
                } else {
                    l = l[lm..].to_vec();
                }
            }
            return vec![l[0], partner];
        }
        fixed.push(left[0]);
        active = right.to_vec();
    }
    fixed.extend(active);
    fixed
}

/// Fast `O(log N)` binary search over `candidates` using single-tsconfig `has_ts_regression_in_file`
/// (~0.25s per probe) to pinpoint the exact culprit move (or 2-move pair) causing a TS error in
/// `target`. Always finishes in `<= 28` probes (typically `<= 9`).
fn isolate_ts_culprit(judge: &Judge<'_>, program: &Program, patches: &[Patch], candidates: &[usize], target: &RepoPath) -> Vec<usize> {
    let breaks = |subset: &[usize]| -> bool {
        !subset.is_empty() && together(program, patches, subset).is_ok_and(|p| judge.has_ts_regression_in_file(&p, target))
    };
    if candidates.is_empty() || !breaks(candidates) {
        return Vec::new();
    }
    bisect_culprit(candidates, breaks)
}

fn run_scoped_pool<T: Send>(count: usize, max_workers: usize, work: impl Fn(usize) -> T + Sync) -> Vec<T> {
    if count == 0 {
        return Vec::new();
    }
    let workers = count.min(max_workers.max(1));
    if workers <= 1 {
        return (0..count).map(work).collect();
    }
    let next = std::sync::atomic::AtomicUsize::new(0);
    let slots: Vec<Mutex<Option<T>>> = (0..count).map(|_| Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let idx = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if idx >= count {
                        break;
                    }
                    let out = work(idx);
                    *slots[idx].lock().unwrap_or_else(|e| e.into_inner()) = Some(out);
                }
            });
        }
    });
    slots.into_iter().map(|s| s.into_inner().unwrap_or_else(|e| e.into_inner()).expect("every slot populated")).collect()
}

fn full_judge_limit(cx: &PlanCx) -> usize {
    if cx.budget.is_limited() { 2 } else { rayon::current_num_threads().div_ceil(5).clamp(2, 6) }
}

type Attempt = (Vec<usize>, BTreeMap<RepoPath, u128>, Vec<Edit>);

/// Generate on the committed candidate revision. Re-open selection with all
/// alternatives whenever an additional observed cause can be cured.
fn discover(
    plan: &mut Plan,
    cx: &PlanCx,
    trials: &mut Trials,
    checked: &Checked,
    tried: &mut BTreeSet<Attempt>,
    base_model: &Model,
    base_impacts: &[u64],
) -> bool {
    let count = plan.moves.len();
    let keys: BTreeMap<Key, usize> = cx.reported.iter().enumerate().map(|(i, f)| (f.finding.key(), i)).collect();

    // Always probe newly generated follow-up candidates incrementally against `checked.follow_up`
    // (reusing 99% of the already-compiled endstate program instead of rebuilding hundreds of
    // combined-patch files per candidate). The final `choose()` still verifies from `base`.
    let follow_up = Some(checked.follow_up(cx.policy));
    let after = &checked.program;
    let mut changed_files: BTreeSet<RepoPath> = BTreeSet::new();
    for (p, text) in after.snapshot.texts() {
        if cx.program.snapshot.text(p) != Some(text) {
            changed_files.insert(p.clone());
        }
    }
    for (p, _) in cx.program.snapshot.texts() {
        if after.snapshot.text(p).is_none() {
            changed_files.insert(p.clone());
        }
    }
    for (af, facts) in after.files.iter().enumerate() {
        if let Some(bf) = cx.program.file(&facts.path)
            && after.liveness.get(af) != cx.program.liveness.get(bf)
        {
            changed_files.insert(facts.path.clone());
        }
    }
    if changed_files.is_empty() {
        return false;
    }
    #[cfg(feature = "profiling")]
    let t_disc = Instant::now();
    // Precompute the 1-hop neighborhood of `changed_files` (files changed, their imports, and
    // their symbol users in both `base` and `after`) so `discover()` skips 98% of unchanged-file
    // moves BEFORE calling `materialize_lazy` or `Patch::between_lazy`.
    let mut changed_neighborhood = changed_files.clone();
    let mut add_neighbors = |prog: &Program| {
        for (fid, facts) in prog.files.iter().enumerate() {
            if changed_files.contains(&facts.path) {
                for (_, dep, _) in prog.imports.of(fid) {
                    changed_neighborhood.insert(prog.files[dep].path.clone());
                }
                for d in prog.decls_of(fid) {
                    for &u in &prog.symbols.users[d] {
                        changed_neighborhood.insert(prog.files[prog.symbols.decls[u].0].path.clone());
                    }
                }
            } else {
                let imports_changed = prog.imports.of(fid).any(|(_, dep, _)| changed_files.contains(&prog.files[dep].path));
                let uses_changed = prog
                    .decls_of(fid)
                    .any(|d| prog.symbols.users[d].iter().any(|&u| changed_files.contains(&prog.files[prog.symbols.decls[u].0].path)));
                if imports_changed || uses_changed {
                    changed_neighborhood.insert(facts.path.clone());
                }
            }
        }
    };
    add_neighbors(after);
    add_neighbors(cx.program);

    let reported = diff::full_scan(after, checked.findings.clone(), cx.policy);
    let empty_targets = targets::Targets { list: Vec::new(), of: Vec::new(), health: None };
    let next = PlanCx { program: after, policy: cx.policy, reported: &reported, targets: &empty_targets, budget: cx.budget };
    let board = Board::new(after);
    let existing_patches: BTreeSet<Vec<(RepoPath, Option<std::sync::Arc<str>>)>> =
        plan.patches.iter().map(|p| p.files.iter().map(|f| (f.path.clone(), f.after.clone())).collect()).collect();
    let covered_aims: BTreeSet<usize> = plan.moves.iter().flat_map(|m| m.clears.iter().copied()).collect();
    let known_move_keys: BTreeSet<(super::MoveKind, Vec<usize>)> =
        plan.moves.iter().map(|m| (m.mv.kind, m.mv.aims.clone())).chain(plan.advice.iter().map(|a| (a.kind, a.aims.clone()))).collect();
    struct Candidate {
        mv: Move,
        aims: Vec<usize>,
        patch: Patch,
        reads: BTreeSet<RepoPath>,
        total: Option<(Patch, Revision)>,
    }
    let raw_moves: Vec<Move> =
        super::GENERATORS.par_iter().flat_map_iter(|g| g.seeds(&next).into_iter().chain(g.on(&board, &next))).collect();
    let decl_in_nh = |d: DeclId| after.symbols.decls.get(d).is_some_and(|&(f, _)| changed_neighborhood.contains(&after.files[f].path));
    let mut candidates = Vec::new();
    for mv in raw_moves {
        if !trials.escrow.admits_refinement(plan.moves.len(), true) {
            break;
        }
        let aims: Vec<_> = mv.aims.iter().filter_map(|&i| keys.get(&reported[i].finding.key()).copied()).collect();
        if aims.is_empty() || mv.edits.is_empty() || aims.iter().all(|i| checked.closed.contains_key(&cx.reported[*i].finding.key())) {
            continue;
        }
        let aim_touches = aims.iter().any(|&i| changed_neighborhood.contains(&cx.reported[i].finding.path));
        let edit_touches = mv.edits.iter().any(|e| match e {
            Edit::Rewrite { file, .. } | Edit::CutImport { file, .. } | Edit::Unite { file, .. } => {
                after.files.get(*file).is_some_and(|f| changed_neighborhood.contains(&f.path))
            }
            Edit::Move { decls, from, to } => {
                after.files.get(*from).is_some_and(|f| changed_neighborhood.contains(&f.path))
                    || after.files.get(*to).is_some_and(|f| changed_neighborhood.contains(&f.path))
                    || decls.iter().any(|&d| decl_in_nh(d))
            }
            Edit::Retarget { importer, via, decls } => {
                after.files.get(*importer).is_some_and(|f| changed_neighborhood.contains(&f.path))
                    || after.files.get(*via).is_some_and(|f| changed_neighborhood.contains(&f.path))
                    || decls.iter().any(|&d| decl_in_nh(d))
            }
            Edit::Invert { user, target } => decl_in_nh(*user) || decl_in_nh(*target),
            Edit::Delete { decls } => decls.iter().any(|&d| decl_in_nh(d)),
            Edit::Create { path, .. } => changed_neighborhood.contains(path),
        });
        if !aim_touches && !edit_touches {
            continue;
        }
        let Ok(patch) = materialize_lazy(after, &mv.edits) else { continue };
        let patch_sig: Vec<(RepoPath, Option<std::sync::Arc<str>>)> =
            patch.files.iter().map(|f| (f.path.clone(), f.after.clone())).collect();
        if existing_patches.contains(&patch_sig) || !tried.insert((aims.clone(), patch.preimage.clone(), mv.edits.clone())) {
            continue;
        }
        // Only probe candidates that cure at least one aim not already solved by a verified move
        // in `plan.moves` (discovering newly unlocked causes without re-probing already-solved
        // aims), and skip unchanged-file candidates already evaluated in Phase 1.
        if aims.iter().all(|a| covered_aims.contains(a)) {
            continue;
        }
        let edits_changed = patch.files.iter().any(|f| changed_files.contains(&f.path));
        if !edits_changed && (trials.seen.contains_key(&patch_sig) || known_move_keys.contains(&(mv.kind, aims.clone()))) {
            continue;
        }
        let mut reads = BTreeSet::new();
        for f in &patch.files {
            reads.insert(f.path.clone());
            if let Some(file) = after.file(&f.path) {
                for (_, dep, _) in after.imports.of(file) {
                    reads.insert(after.files[dep].path.clone());
                }
                for d in after.decls_of(file) {
                    for &u in &after.symbols.users[d] {
                        reads.insert(after.files[after.symbols.decls[u].0].path.clone());
                    }
                }
            }
            if let Some(file) = cx.program.file(&f.path) {
                for (_, dep, _) in cx.program.imports.of(file) {
                    reads.insert(cx.program.files[dep].path.clone());
                }
                for d in cx.program.decls_of(file) {
                    for &u in &cx.program.symbols.users[d] {
                        reads.insert(cx.program.files[cx.program.symbols.decls[u].0].path.clone());
                    }
                }
            }
        }
        // Only probe candidates whose neighborhood (own files, imports, or callers in base
        // or after, or liveness) actually changed under the committed endstate patch.
        if !reads.iter().any(|p| changed_files.contains(p)) {
            continue;
        }
        if known_move_keys.contains(&(mv.kind, aims.clone())) {
            // Only re-probe a candidate whose `(kind, aims)` already failed in Phase 1 when one
            // of its OWN edited files had a structural/export/import/liveness change (not merely
            // because some transitive import elsewhere in the repo changed).
            let own_surface_changed = patch.files.iter().any(|f| match (cx.program.file(&f.path), after.file(&f.path)) {
                (Some(bf), Some(af)) => {
                    after.liveness.get(af) != cx.program.liveness.get(bf)
                        || after.files[af].exports.len() != cx.program.files[bf].exports.len()
                        || after.files[af].imports.len() != cx.program.files[bf].imports.len()
                }
                _ => true,
            });
            if !own_surface_changed {
                continue;
            }
        }
        let total = if follow_up.is_some() {
            None
        } else {
            let Ok(snapshot) = patch.apply(&after.snapshot) else { continue };
            let Ok(total_patch) = Patch::between_lazy(&cx.program.snapshot, &snapshot) else { continue };
            let rev: Revision = total_patch.files.iter().map(|f| (f.path.clone(), f.after.clone())).collect();
            Some((total_patch, rev))
        };
        candidates.push(Candidate { mv, aims, patch, reads, total });
    }
    #[cfg(feature = "profiling")]
    eprintln!(
        "{{\"stage\":\"discover-candidates\",\"changed_files\":{},\"candidates\":{},\"gen_ms\":{}}}",
        changed_files.len(),
        candidates.len(),
        t_disc.elapsed().as_millis()
    );

    struct JudgedCandidate {
        elapsed: Option<Duration>,
        cache_entry: Option<(Revision, Result<Observation, Blocker>)>,
        clears: Vec<usize>,
    }
    let mut judged: Vec<Option<JudgedCandidate>> = (0..candidates.len()).map(|_| None).collect();
    let cand_scoreds: Vec<Scored> = candidates
        .iter()
        .map(|cand| Scored {
            mv: cand.mv.clone(),
            clears: Vec::new(),
            payoff: Default::default(),
            touches: vec![],
            carries: vec![],
            explanation: String::new(),
        })
        .collect();
    let mut remaining_indices: Vec<usize> = (0..candidates.len()).collect();
    if let Some(judge) = &follow_up
        && candidates.len() > 2
    {
        // Batch single-file fast candidates into per-tsconfig waves (matching Tier 1) so
        // hundreds of discover candidates finish in ~1–2s instead of N solo compilations.
        let mut fast_by_proj: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        let project_keys = after.checker.project_keys();
        let mut rest = Vec::new();
        for idx in remaining_indices {
            let cand = &candidates[idx];
            if cand.patch.files.len() == 1
                && judge.prefilter_parse_and_delta(&cand.patch).is_none()
                && judge.is_fast_move(&cand_scoreds[idx], &cand.patch, &reported)
            {
                let key = project_keys
                    .get(&cand.patch.files[0].path)
                    .cloned()
                    .unwrap_or_else(|| package_key(&cand.patch.files[0].path).to_owned());
                fast_by_proj.entry(key).or_default().push(idx);
            } else {
                rest.push(idx);
            }
        }
        let mut fast_waves: Vec<Vec<usize>> = Vec::new();
        for (_, mut pkg_ids) in fast_by_proj {
            while !pkg_ids.is_empty() {
                let mut wave = Vec::new();
                let mut used_files: BTreeSet<&RepoPath> = BTreeSet::new();
                let mut next = Vec::new();
                for idx in pkg_ids {
                    if wave.len() < 128 && used_files.insert(&candidates[idx].patch.files[0].path) {
                        wave.push(idx);
                    } else {
                        next.push(idx);
                    }
                }
                fast_waves.push(wave);
                pkg_ids = next;
            }
        }
        fast_waves.sort_by_key(|a| std::cmp::Reverse(a.len()));
        let ts_workers = rayon::current_num_threads().div_ceil(2).clamp(4, 16);
        let wave_results = run_scoped_pool(fast_waves.len(), ts_workers, |w| {
            let started = Instant::now();
            let items: Vec<(usize, &Scored, &Patch)> =
                fast_waves[w].iter().map(|&idx| (idx, &cand_scoreds[idx], &candidates[idx].patch)).collect();
            let res = judge.judge_fast_independent(&items, &reported);
            (started.elapsed(), res)
        });
        for (elapsed, wave_res) in wave_results {
            let mut first = true;
            for (idx, maybe_res) in wave_res {
                match maybe_res {
                    Some(res) => {
                        let clears = match res {
                            Ok(c) if c.regressions.is_empty() => candidates[idx]
                                .aims
                                .iter()
                                .copied()
                                .filter(|&i| c.closed.contains_key(&cx.reported[i].finding.key()))
                                .collect(),
                            _ => Vec::new(),
                        };
                        judged[idx] = Some(JudgedCandidate { elapsed: first.then_some(elapsed), cache_entry: None, clears });
                        first = false;
                    }
                    None => rest.push(idx),
                }
            }
        }
        remaining_indices = rest;
        // Pre-filter remaining discover candidates with 0.2ms Oxc parse/Delta + batched pure-graph
        // + batched single-tsconfig TS check before running any expensive semantic/full rebuilds!
        if !remaining_indices.is_empty() {
            let mut survived = Vec::with_capacity(remaining_indices.len());
            for idx in remaining_indices {
                let started = Instant::now();
                if judge.prefilter_parse_and_delta(&candidates[idx].patch).is_some() {
                    judged[idx] = Some(JudgedCandidate { elapsed: Some(started.elapsed()), cache_entry: None, clears: Vec::new() });
                } else {
                    survived.push(idx);
                }
            }
            // Fast batched TS pre-filter for modify-only candidates in `survived`.
            type DiscoverModPre = (usize, BTreeSet<crate::model::FileId>, BTreeSet<crate::model::FileId>);
            let mut mod_pre: Vec<DiscoverModPre> = Vec::new();
            for &idx in &survived {
                let patch = &candidates[idx].patch;
                if patch.files.iter().all(|f| f.after.is_some() && after.file(&f.path).is_some()) {
                    let touched: BTreeSet<crate::model::FileId> = patch.files.iter().filter_map(|f| after.file(&f.path)).collect();
                    let mut deps = touched.clone();
                    for &fid in &touched {
                        deps.extend(crate::program::dependencies::precise_file_deps(after, fid));
                    }
                    mod_pre.push((idx, touched, deps));
                }
            }
            let mut ts_rejected: BTreeSet<usize> = BTreeSet::new();
            if !mod_pre.is_empty() {
                let mut by_pkg: BTreeMap<String, Vec<DiscoverModPre>> = BTreeMap::new();
                for item in mod_pre {
                    let key = project_keys
                        .get(&candidates[item.0].patch.files[0].path)
                        .cloned()
                        .unwrap_or_else(|| package_key(&candidates[item.0].patch.files[0].path).to_owned());
                    by_pkg.entry(key).or_default().push(item);
                }
                let mut pre_waves: Vec<Vec<(usize, BTreeSet<crate::model::FileId>)>> = Vec::new();
                for (_, mut pkg_items) in by_pkg {
                    while !pkg_items.is_empty() {
                        let mut wave = Vec::new();
                        let mut wave_touched: BTreeSet<crate::model::FileId> = BTreeSet::new();
                        let mut wave_deps: BTreeSet<crate::model::FileId> = BTreeSet::new();
                        let mut next = Vec::new();
                        for (idx, touched, deps) in pkg_items {
                            if wave.len() < 48 && touched.is_disjoint(&wave_deps) && deps.is_disjoint(&wave_touched) {
                                wave_touched.extend(touched.iter().copied());
                                wave_deps.extend(deps);
                                wave.push((idx, touched));
                            } else {
                                next.push((idx, touched, deps));
                            }
                        }
                        pre_waves.push(wave);
                        pkg_items = next;
                    }
                }
                let ts_workers = rayon::current_num_threads().div_ceil(2).clamp(4, 16);
                let pre_outcomes = run_scoped_pool(pre_waves.len(), ts_workers, |w| {
                    let started = Instant::now();
                    let items: Vec<(usize, &Patch, &BTreeSet<crate::model::FileId>)> =
                        pre_waves[w].iter().map(|(idx, touched)| (*idx, &candidates[*idx].patch, touched)).collect();
                    (started.elapsed(), judge.prefilter_type_errors(&items))
                });
                for (elapsed, wave_res) in pre_outcomes {
                    let mut first = true;
                    for (idx, err) in wave_res {
                        if err.is_some() {
                            ts_rejected.insert(idx);
                            judged[idx] =
                                Some(JudgedCandidate { elapsed: first.then_some(elapsed), cache_entry: None, clears: Vec::new() });
                            first = false;
                        }
                    }
                }
            }
            survived.retain(|idx| !ts_rejected.contains(idx));
            // Parallel pure-graph pre-filter (~0.2s each, zero `tsrs`) rejecting broken
            // structural/graph/duplicate candidates before any semantic rebuild.
            if !survived.is_empty() {
                let g_workers = rayon::current_num_threads().div_ceil(2).clamp(4, 16);
                let g_outcomes = run_scoped_pool(survived.len(), g_workers, |pos| {
                    let idx = survived[pos];
                    let started = Instant::now();
                    let bad = judge.prefilter_graph_batch(&candidates[idx].patch).is_ok_and(|(regs, _)| !regs.is_empty());
                    (idx, started.elapsed(), bad)
                });
                let mut final_rest = Vec::with_capacity(survived.len());
                for (idx, elapsed, bad) in g_outcomes {
                    if bad {
                        judged[idx] = Some(JudgedCandidate { elapsed: Some(elapsed), cache_entry: None, clears: Vec::new() });
                    } else {
                        final_rest.push(idx);
                    }
                }
                remaining_indices = final_rest;
            } else {
                remaining_indices = Vec::new();
            }
        }
    }

    let judge_ref = &trials.judge;
    let enforce_pr_size = trials.enforce_pr_size;
    let base_cycles = trials.cycles;
    let seen_ref = &trials.seen;
    let slow_results = run_scoped_pool(remaining_indices.len(), full_judge_limit(cx), |pos| {
        let idx = remaining_indices[pos];
        let cand = &candidates[idx];
        let res = if cx.budget.expired() {
            JudgedCandidate { elapsed: None, cache_entry: None, clears: Vec::new() }
        } else if let Some(judge) = &follow_up {
            let started = Instant::now();
            let cand_scored = &cand_scoreds[idx];
            let needs_study = cand.aims.iter().any(|&a| crate::program::is_study_proof_rule(cx.reported[a].finding.rule.name()));
            let clears = if let Some(fast) = judge
                .try_judge_fast(&cand.patch, &[cand_scored], &reported)
                .or_else(|| judge.try_judge_scoped_cone(&cand.patch, &[cand_scored], &reported))
            {
                match fast {
                    Ok(c) if c.regressions.is_empty() => {
                        cand.aims.iter().copied().filter(|&i| c.closed.contains_key(&cx.reported[i].finding.key())).collect()
                    }
                    _ => Vec::new(),
                }
            } else if let Some(light) = judge.try_judge_light(&cand.patch, &[cand_scored], &reported) {
                match light {
                    Ok(c) if c.regressions.is_empty() => {
                        cand.aims.iter().copied().filter(|&i| c.closed.contains_key(&cx.reported[i].finding.key())).collect()
                    }
                    _ => Vec::new(),
                }
            } else {
                let res = if !needs_study {
                    judge.judge_semantic(&cand.patch, !enforce_pr_size)
                } else if enforce_pr_size {
                    judge.judge(&cand.patch)
                } else {
                    judge.judge_batch(&cand.patch)
                };
                match res {
                    Ok(candidate) if candidate.regressions.is_empty() => {
                        cand.aims.iter().copied().filter(|&i| candidate.closed.contains_key(&cx.reported[i].finding.key())).collect()
                    }
                    _ => Vec::new(),
                }
            };
            JudgedCandidate { elapsed: Some(started.elapsed()), cache_entry: None, clears }
        } else {
            let (total_patch, rev) = cand.total.as_ref().unwrap();
            let (elapsed, obs_res) = if let Some(cached) = seen_ref.get(rev) {
                (None, cached.clone())
            } else {
                let started = Instant::now();
                let judged = if enforce_pr_size { judge_ref.judge(total_patch) } else { judge_ref.judge_batch(total_patch) };
                let res = judged.and_then(|c| {
                    if let Some((_, why)) = c.regressions.first() {
                        return Err(Blocker::Regression(why.clone()));
                    }
                    let cycles = cyclic_files(&c.program);
                    Ok(Observation { closed: c.closed, cycles: cycles - base_cycles })
                });
                (Some(started.elapsed()), res)
            };
            let clears = match &obs_res {
                Ok(candidate) if checked.closed.iter().all(|(k, n)| candidate.closed.get(k) >= Some(n)) => cand
                    .aims
                    .iter()
                    .copied()
                    .filter(|&i| {
                        let key = cx.reported[i].finding.key();
                        candidate.closed.get(&key) > checked.closed.get(&key)
                    })
                    .collect(),
                _ => Vec::new(),
            };
            let cache_entry = elapsed.map(|_| (rev.clone(), obs_res));
            JudgedCandidate { elapsed, cache_entry, clears }
        };
        (idx, res)
    });
    for (idx, res) in slow_results {
        judged[idx] = Some(res);
    }
    let judged: Vec<JudgedCandidate> = judged.into_iter().map(|slot| slot.expect("every candidate judged")).collect();
    #[cfg(feature = "profiling")]
    eprintln!(
        "{{\"stage\":\"discover-judged\",\"passed\":{},\"ms\":{}}}",
        judged.iter().filter(|j| !j.clears.is_empty()).count(),
        t_disc.elapsed().as_millis()
    );

    for (cand, JudgedCandidate { elapsed, cache_entry, clears }) in candidates.into_iter().zip(judged) {
        if let Some(d) = elapsed {
            trials.escrow.record_judge(d);
        }
        if let Some((rev, res)) = cache_entry {
            trials.seen.insert(rev, res);
        }
        if clears.is_empty() {
            continue;
        }
        let Candidate { mut mv, patch, reads, .. } = cand;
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
        let mut scored = Scored { mv, clears, payoff: Default::default(), touches: vec![], carries: vec![], explanation: String::new() };
        describe(&mut scored, &patch, cx, base_model, base_impacts);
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
            let overlaps =
                f.all.iter().any(|&other| plan.patches.get(other).is_some_and(|p| p.files.iter().any(|pf| patch_paths.contains(&pf.path))));
            if overlaps {
                f.absent.push(id);
            }
        }
        plan.dag.nodes.push(dag::DagNode { id, move_index: id, requirements, conflicts, footprint, requires, ..Default::default() });
        plan.moves.push(scored);
        plan.patches.push(patch);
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

    #[test]
    fn compose_mixed_endstate_combines_structural_and_disjoint_fast_moves_prioritizes_structural_and_prunes_clash() {
        let a_src = "import { y } from './b'\nexport const z: number = 1\nexport function x(v: unknown): number { return y() + (v as unknown as number) }\n";
        let b_src = "import { z } from './a'\nexport function y(): number { return z }\n";
        let leaf_src = "export function leaf(v: unknown): number { return typeof v === 'number' ? v : (v as unknown as number) }\n";
        let clash_src = "export function clash(v: unknown): number { return typeof v === 'number' ? v : (v as unknown as number) }\n";
        let main_src = "import { x } from './a'\nimport { leaf } from './leaf'\nimport { clash } from './clash'\nconsole.log(x(1), leaf(2), clash(3))\n";
        let snapshot = Snapshot::from_texts(&[
            ("package.json", r#"{"name":"app","private":true,"type":"module","main":"src/main.ts"}"#),
            ("src/main.ts", main_src),
            ("src/a.ts", a_src),
            ("src/b.ts", b_src),
            ("src/leaf.ts", leaf_src),
            ("src/clash.ts", clash_src),
        ]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let (program, raw) = crate::program::build(&snapshot, &policy).unwrap();
        let reported = diff::full_scan(&program, crate::gate::gate(&program, raw.clone(), &policy), &policy);

        let cycle_aim = reported.iter().position(|r| r.finding.rule.name() == "module-cycle").expect("module-cycle");
        let a_cast_aim = reported
            .iter()
            .position(|r| r.finding.rule.name() == "double-cast" && r.finding.path.as_str() == "src/a.ts")
            .expect("double-cast in src/a.ts");
        let leaf_cast_aim = reported
            .iter()
            .position(|r| r.finding.rule.name() == "double-cast" && r.finding.path.as_str() == "src/leaf.ts")
            .expect("double-cast in src/leaf.ts");
        let clash_cast_aim = reported
            .iter()
            .position(|r| r.finding.rule.name() == "double-cast" && r.finding.path.as_str() == "src/clash.ts")
            .expect("double-cast in src/clash.ts");

        let model = Model::new(&program);
        let impacts: Vec<u64> = reported.iter().map(|r| model.impact(r)).collect();
        let targets = targets::Targets { list: vec![], of: vec![None; reported.len()], health: None };
        let expired_budget = crate::plan::Budget::of(Duration::from_millis(1), Instant::now() - Duration::from_secs(1));
        let cx = PlanCx { program: &program, policy: &policy, reported: &reported, targets: &targets, budget: expired_budget };
        let start = Position::new(Board::new(&program)).with_impacts(&cx, impacts.clone());

        // Move 0: leaf edit on `src/a.ts` (overlaps structural BreakCycle on `src/a.ts`).
        let p0 = Patch::from_ops(
            &snapshot,
            vec![FileOp::Replace(
                RepoPath::new("src/a.ts"),
                0..a_src.len(),
                "import { y } from './b'\nexport const z: number = 1\nexport function x(v: unknown): number { return y() + (typeof v === 'number' ? v : 0) }\n".into(),
            )],
        )
        .unwrap();
        let mut m0 = Scored {
            mv: Move {
                kind: MoveKind::TightenTypes,
                edits: Vec::new(),
                aims: vec![a_cast_aim],
                proof: Proof::Semantic { strategy: "narrow-cast", cascading: false },
                steps: Vec::new(),
                text: None,
            },
            clears: vec![a_cast_aim],
            payoff: Default::default(),
            touches: Vec::new(),
            carries: Vec::new(),
            explanation: String::new(),
        };
        describe(&mut m0, &p0, &cx, &model, &impacts);

        // Move 1: high-impact structural BreakCycle touching `src/a.ts`, `src/b.ts`, creating `src/shared.ts`.
        let p1 = Patch::from_ops(
            &snapshot,
            vec![
                FileOp::Create(RepoPath::new("src/shared.ts"), "export const z: number = 1\n".into()),
                FileOp::Replace(
                    RepoPath::new("src/a.ts"),
                    0..a_src.len(),
                    "import { y } from './b'\nexport function x(v: unknown): number { return y() + (v as unknown as number) }\n".into(),
                ),
                FileOp::Replace(
                    RepoPath::new("src/b.ts"),
                    0..b_src.len(),
                    "import { z } from './shared'\nexport function y(): number { return z }\n".into(),
                ),
            ],
        )
        .unwrap();
        let mut m1 = Scored {
            mv: Move {
                kind: MoveKind::BreakCycle,
                edits: Vec::new(),
                aims: vec![cycle_aim],
                proof: Proof::Acyclic { before: 2, after: 0, searched: 1, exhaustive: true },
                steps: Vec::new(),
                text: None,
            },
            clears: vec![cycle_aim],
            payoff: crate::plan::Payoff { cyclic_files: -2, ..Default::default() },
            touches: Vec::new(),
            carries: Vec::new(),
            explanation: String::new(),
        };
        describe(&mut m1, &p1, &cx, &model, &impacts);

        // Move 2: disjoint fast leaf move on `src/leaf.ts`.
        let p2 = Patch::from_ops(
            &snapshot,
            vec![FileOp::Replace(
                RepoPath::new("src/leaf.ts"),
                0..leaf_src.len(),
                "export function leaf(v: unknown): number { return typeof v === 'number' ? v : 0 }\n".into(),
            )],
        )
        .unwrap();
        let mut m2 = Scored {
            mv: Move {
                kind: MoveKind::TightenTypes,
                edits: Vec::new(),
                aims: vec![leaf_cast_aim],
                proof: Proof::Semantic { strategy: "narrow-cast", cascading: false },
                steps: Vec::new(),
                text: None,
            },
            clears: vec![leaf_cast_aim],
            payoff: Default::default(),
            touches: Vec::new(),
            carries: Vec::new(),
            explanation: String::new(),
        };
        describe(&mut m2, &p2, &cx, &model, &impacts);

        // Move 3: clashing move on `src/clash.ts` that introduces a TS2322 type error and must be pruned.
        let p3 = Patch::from_ops(
            &snapshot,
            vec![FileOp::Replace(
                RepoPath::new("src/clash.ts"),
                0..clash_src.len(),
                "export function clash(v: unknown): number { return typeof v === 'number' ? v : 'bad' }\n".into(),
            )],
        )
        .unwrap();
        let mut m3 = Scored {
            mv: Move {
                kind: MoveKind::TightenTypes,
                edits: Vec::new(),
                aims: vec![clash_cast_aim],
                proof: Proof::Semantic { strategy: "narrow-cast", cascading: false },
                steps: Vec::new(),
                text: None,
            },
            clears: vec![clash_cast_aim],
            payoff: Default::default(),
            touches: Vec::new(),
            carries: Vec::new(),
            explanation: String::new(),
        };
        describe(&mut m3, &p3, &cx, &model, &impacts);

        let mut plan = Plan { moves: vec![m0, m1, m2, m3], patches: vec![p0, p1, p2, p3], ..Default::default() };
        plan.dag.nodes = (0..4).map(|id| dag::DagNode { id, move_index: id, ..Default::default() }).collect();

        let mut escrow = Escrow::new(cx.budget);
        escrow.record_judge(Duration::from_millis(50));
        assert!(!escrow.admits_trial(4, false), "budget must be expired so full Judge::judge cannot run");
        let mut trials = Trials {
            judge: Judge::at(&program, &policy, raw),
            enforce_pr_size: false,
            review: false,
            cycles: cyclic_files(&program),
            seen: BTreeMap::new(),
            last_regressions: Vec::new(),
            last_uncredited: Vec::new(),
            escrow,
        };
        let end = compose_mixed_endstate(&mut plan, &cx, &mut trials, &start, &[vec![0, 2], vec![1], vec![3]])
            .expect("compose_mixed_endstate should compose structural + disjoint fast moves");

        assert!(end.verified_zero_regressions);
        assert!(end.included.contains(&1), "must include high-impact BreakCycle structural move: {:?}", end.included);
        assert!(end.included.contains(&2), "must include disjoint fast move on src/leaf.ts: {:?}", end.included);
        assert!(!end.included.contains(&0), "overlapping lower-impact leaf edit on src/a.ts must yield to BreakCycle: {:?}", end.included);
        assert!(!end.included.contains(&3), "clashing move on src/clash.ts must be pruned cleanly: {:?}", end.included);
        assert_eq!(end.cyclic_files_before, 2);
        assert_eq!(end.cyclic_files_after, 0);
        assert!(end.findings_cured >= 2, "expected both cycle and leaf double-cast cured, got {}", end.findings_cured);
        assert!(end.patch.apply(&snapshot).is_ok());
    }
}
