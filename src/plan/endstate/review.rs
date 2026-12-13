//! Exact selection after the delta judge rejects an oversized change.
//! Combine disjoint sets of writers, charging the final bytes of each set once.

use super::{Conflict, Cost, Effects, PlanCx, RefactorDag, Scored, Solver, components, impact};
use crate::finding::RuleId;
use crate::front::{self, FilePolicy};
use crate::model::{FileKind, JsxRuntime, RepoPath};
use crate::plan::patch::{FileOp, Patch};
use crate::plan::verify::together;
use crate::rules::pr_oversized::{MAX_FILES, MAX_LINES, RULE, changed_lines};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};

/// When all possible edits together fit the line budget, only paths matter.
/// Each replacement can affect at most the lines it spans on either side.
fn line_bound(patch: &Patch) -> usize {
    let old = |p| patch.files.iter().find(|f| &f.path == p).and_then(|f| f.before.as_deref()).unwrap_or_default();
    let touched = |text: &str| 1 + text.matches('\n').count();
    patch
        .ops
        .iter()
        .map(|op| match op {
            FileOp::Replace(p, range, text) => old(p).get(range.clone()).map_or(MAX_LINES + 1, |s| touched(s) + touched(text)),
            FileOp::Remove(p) => old(p).lines().count(),
            FileOp::Create(_, text) => text.lines().count(),
            FileOp::Rename(p, _) => 2 * old(p).lines().count(),
        })
        .sum()
}

fn enabled(cx: &PlanCx, path: &RepoPath) -> bool {
    cx.policy.priority(RuleId::of(&RULE), path, cx.program.profile(path)).is_some()
}

#[derive(Clone, Default, PartialEq, Eq, PartialOrd, Ord)]
struct Usage {
    // A wide learned conflict does not couple every writer. Record which
    // conflicts already have a missing premise or a present remedy.
    refuted: BTreeSet<usize>,
    files: usize,
    lines: usize,
    // Package filters can disable the rule at its reporting path. The rule
    // picks the largest surviving production change, then the earliest path.
    largest: Option<(usize, Reverse<RepoPath>)>,
    first: Option<Reverse<RepoPath>>,
}

impl Usage {
    fn plus(&self, b: &Self) -> Self {
        Self {
            refuted: self.refuted.union(&b.refuted).copied().collect(),
            files: self.files + b.files,
            lines: self.lines + b.lines,
            largest: std::cmp::max(&self.largest, &b.largest).clone(),
            first: std::cmp::max(&self.first, &b.first).clone(),
        }
    }

    fn dominates(&self, b: &Self) -> bool {
        self.files <= b.files
            && self.lines <= b.lines
            && self.largest == b.largest
            && self.first == b.first
            && self.refuted.is_superset(&b.refuted)
    }

    fn fits(&self) -> bool {
        self.files <= MAX_FILES && self.lines <= MAX_LINES
    }
}

struct Budget<'a> {
    cx: &'a PlanCx<'a>,
    patches: &'a [Patch],
    forbidden: &'a [Conflict],
    lines: bool,
    per_path: bool,
}

impl Budget<'_> {
    fn accepts(&self, used: &Usage) -> bool {
        used.refuted.len() == self.forbidden.len()
            && (used.fits()
                || self.per_path && used.largest.as_ref().map(|(_, p)| p).or(used.first.as_ref()).is_none_or(|p| !enabled(self.cx, &p.0)))
    }

    fn measure(&self, patch: &Patch, paths: &BTreeSet<&RepoPath>) -> Usage {
        let base = self.cx.program;
        let mut size = Usage::default();
        for f in &patch.files {
            let kind = if let Some(after) = &f.after {
                let kind = base.workspace.kind(&f.path, after);
                if self.lines && kind == FileKind::Source {
                    let package = base.workspace.package_of(&f.path);
                    let policy = FilePolicy {
                        kind,
                        jsx: package.map_or(JsxRuntime::Unknown, |p| p.jsx),
                        released: package.is_some_and(|p| p.released()),
                        bin: base.workspace.is_bin(&f.path),
                        policy: self.cx.policy,
                    };
                    front::analyze_file(&f.path, after, &policy).facts.kind
                } else {
                    kind
                }
            } else if let Some(file) = base.file(&f.path) {
                base.files[file].kind
            } else {
                continue;
            };
            if kind == FileKind::Generated {
                continue;
            }
            size.files += 1;
            if self.lines && matches!(kind, FileKind::Source | FileKind::Config) {
                let n = changed_lines(f.before.as_deref().unwrap_or_default(), f.after.as_deref().unwrap_or_default());
                size.lines += n;
                if self.per_path && f.after.is_some() {
                    size.largest = size.largest.max(Some((n, Reverse(f.path.clone()))));
                }
            }
        }
        if self.per_path {
            size.first = paths
                .iter()
                .find(|path| {
                    patch.files.iter().find(|f| &f.path == **path).map_or_else(|| base.file(path).is_some(), |f| f.after.is_some())
                })
                .map(|p| Reverse((**p).clone()));
        }
        size
    }
}

/// The footprint of a partial solution and the Pareto frontier of all its
/// strict extensions. A finished plan is maximal iff none of them fits.
/// An extra writer can *reduce* changed lines, so include joint extensions.
#[derive(Clone, Default, PartialEq, Eq, PartialOrd, Ord)]
struct Space {
    used: Usage,
    larger: Vec<Usage>,
}

impl Space {
    fn offer(&mut self, size: Usage) {
        if self.larger.iter().any(|other| other.dominates(&size)) {
            return;
        }
        self.larger.retain(|other| !size.dominates(other));
        self.larger.push(size);
        self.larger.sort();
    }

    fn combine(&self, b: &Self, budget: &Budget) -> Option<Self> {
        let mut result = Self { used: self.used.plus(&b.used), larger: Vec::new() };
        if !budget.per_path && !result.used.fits() {
            return None;
        }
        for left in &self.larger {
            result.offer(left.plus(&b.used));
            for right in &b.larger {
                result.offer(left.plus(right));
            }
        }
        for right in &b.larger {
            result.offer(self.used.plus(right));
        }
        if !budget.per_path {
            result.larger.retain(Usage::fits);
        }
        Some(result)
    }
}

impl Solver<'_> {
    /// Enumerate legal component choices, including leaving the component out.
    /// A zero-credit provider has to be indispensable to a selected term.
    fn options(&self, budget: &Budget) -> Vec<(Space, BTreeSet<usize>)> {
        let paths = self.order.iter().flat_map(|&id| &budget.patches[id].files).map(|f| &f.path).collect();
        let mut all = Vec::new();
        self.subsets(&mut BTreeSet::new(), self.order, &mut |set| {
            if !self.admissible(set) {
                return;
            }
            for &id in set {
                if self.provider_only(id) {
                    let mut without = set.clone();
                    without.remove(&id);
                    if self.admissible(&without) {
                        return;
                    }
                }
            }
            let ids = set.iter().copied().collect::<Vec<_>>();
            if let Ok(patch) = together(budget.cx.program, budget.patches, &ids) {
                let mut size = budget.measure(&patch, &paths);
                for (i, conflict) in budget.forbidden.iter().enumerate() {
                    let missing = conflict.all.iter().any(|id| self.order.contains(id) && !set.contains(id));
                    if missing || conflict.absent.iter().any(|id| set.contains(id)) {
                        size.refuted.insert(i);
                    }
                }
                if budget.per_path || size.fits() {
                    all.push((size, set.clone()));
                }
            }
        });
        let mut options = Vec::new();
        'choice: for (size, ids) in &all {
            let mut space = Space { used: size.clone(), larger: Vec::new() };
            for (more, superset) in &all {
                if ids.len() < superset.len() && ids.is_subset(superset) {
                    if more.dominates(size) {
                        continue 'choice;
                    }
                    space.offer(more.clone());
                }
            }
            options.push((space, ids.clone()));
        }
        options
    }

    fn subsets(&self, set: &mut BTreeSet<usize>, left: &[usize], visit: &mut impl FnMut(&BTreeSet<usize>)) {
        let Some((&id, tail)) = left.split_first() else {
            return visit(set);
        };
        if !self.dag.nodes[id].conflicts.iter().any(|j| set.contains(j)) {
            set.insert(id);
            self.subsets(set, tail, visit);
            set.remove(&id);
        }
        self.subsets(set, tail, visit);
    }
}

#[derive(Default)]
struct Candidate {
    causes: impact::CauseSet,
    effects: Effects,
    work: Cost,
    ids: Vec<usize>,
}

impl Candidate {
    fn append(&self, b: &Self) -> Self {
        let a = &self.causes;
        let other = &b.causes;
        let source = if a.source.is_empty() || !other.source.is_empty() && other.source < a.source { &other.source } else { &a.source };
        let mut effects = self.effects;
        effects.cycles = effects.cycles.saturating_add(b.effects.cycles);
        effects.states = effects.states.saturating_add(b.effects.states);
        let mut work = self.work.clone();
        work.files_edited += b.work.files_edited;
        work.callers += b.work.callers;
        work.inverted += b.work.inverted;
        work.newly_exported += b.work.newly_exported;
        work.lines_moved += b.work.lines_moved;
        Self {
            causes: impact::CauseSet {
                value: a.value.saturating_add(other.value),
                band: a.band.max(other.band),
                source: source.clone(),
                ..Default::default()
            },
            effects,
            work,
            ids: self.ids.iter().chain(&b.ids).copied().collect(),
        }
    }

    /// Compare only equal budgets, extension frontiers, bands and effects.
    /// The remaining moves can carry a partial line unit into the next one.
    fn dominates(&self, b: &Self) -> bool {
        let remainder = |c: &Cost| c.lines_moved % impact::LINES_PER_UNIT;
        let worst = impact::cost(&self.work) + u64::from(remainder(&self.work) > remainder(&b.work));
        worst <= impact::cost(&b.work)
            && (self.causes.value > b.causes.value || self.causes.value == b.causes.value && self.causes.source <= b.causes.source)
    }
}

pub(crate) fn select(dag: &RefactorDag, moves: &[Scored], patches: &[Patch], cx: &PlanCx) -> Vec<usize> {
    let paths = patches.iter().flat_map(|p| &p.files).map(|f| &f.path).collect::<BTreeSet<_>>();
    let first = cx.program.files.iter().find(|f| !paths.contains(&f.path)).map(|f| &f.path);
    let may_empty = first.is_none()
        && cx.program.files.iter().all(|f| patches.iter().any(|p| p.files.iter().any(|c| c.path == f.path && c.after.is_none())));
    let per_path = may_empty || paths.iter().copied().chain(first).any(|p| !enabled(cx, p));
    let lines = per_path || patches.iter().map(line_bound).sum::<usize>() > MAX_LINES;
    // Check cross-component exclusions in the DP. Joining all their absent
    // alternatives up front would turn one rejected revision into a power set.
    let mut independent = dag.clone();
    let forbidden = std::mem::take(&mut independent.forbidden);
    let dag = &independent;
    let budget = Budget { cx, patches, lines, per_path, forbidden: &forbidden };
    let mut initial = Space::default();
    if per_path {
        initial.used.first = first.cloned().map(Reverse);
    }
    let mut states = vec![(initial, Candidate::default())];
    for group in components(dag, moves, patches) {
        let solver = Solver { dag, moves, order: &group, best: None };
        let mut next = BTreeMap::<_, Vec<Candidate>>::new();
        for (space, ids) in solver.options(&budget) {
            let (causes, effects, work) = solver.totals(&ids, &[]);
            let option = Candidate { causes, effects, work, ids: ids.into_iter().collect() };
            for (prev, candidate) in &states {
                let Some(combined) = prev.combine(&space, &budget) else { continue };
                let new = candidate.append(&option);
                let key = (combined, new.causes.band, new.effects.cycles, new.effects.states);
                let best = next.entry(key).or_default();
                if !best.iter().any(|b| b.dominates(&new)) {
                    best.retain(|b| !new.dominates(b));
                    best.push(new);
                }
            }
        }
        states = next.into_iter().flat_map(|((s, ..), v)| v.into_iter().map(move |c| (s.clone(), c))).collect();
    }
    let mut chosen = states
        .into_iter()
        .filter(|(s, _)| budget.accepts(&s.used) && !s.larger.iter().any(|e| budget.accepts(e)))
        .max_by_key(|(_, c)| impact::score(&c.causes, &c.effects, &c.work))
        .map_or_else(Vec::new, |(_, c)| c.ids);
    chosen.sort_unstable();
    chosen
}
