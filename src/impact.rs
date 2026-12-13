//! One currency for every list: a finding's impact, a target's and a cluster's score as the sum of
//! their findings' impacts, and a refactor's return on the person's cost.
//!
//! `impact = severity × proof × blast × measure_term`, in integer fixed point so every run ranks
//! the same.

use crate::diff::Reported;
use crate::finding::MODULE_ANCHOR;
use crate::model::{DeclId, FileId, FileKind, Liveness, Program};
use crate::plan::{Cost, Plan};
use crate::rules::{Category, Priority, Run};
use std::collections::BTreeMap;

use std::cmp::Ordering;
use std::collections::BTreeSet;

#[derive(Clone, Debug, Default)]
pub struct CauseSet {
    pub band: u64,
    pub value: u64,
    pub source: String,
    pub count: usize,
    /// Per source instance, used to charge shared causes once in a composed plan.
    pub weights: BTreeMap<usize, u64>,
}

impl CauseSet {
    pub fn from_ids(reported: &[Reported], impacts: &[u64], ids: impl IntoIterator<Item = usize>) -> Self {
        let mut out = Self::default();
        let mut seen = BTreeSet::new();
        for i in ids {
            let f = &reported[i].finding;
            if !seen.insert((f.key(), f.span)) {
                continue;
            }
            let key = format!("{}:{:010}:{}", f.path, f.span.start, f.rule.name());
            if out.count == 0 || key < out.source {
                out.source = key;
            }
            out.band = out.band.max(severity(reported[i].priority));
            out.value += impacts[i];
            out.count += 1;
            out.weights.insert(i, impacts[i]);
        }
        out
    }
}

#[derive(Default, Clone)]
pub struct Effects {
    pub cycles: u32,
    pub states: crate::program::relations::Count,
    pub leverage: u64,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Score {
    pub band: u64,
    pub value: u64,
    pub expense: u64,
    pub source: String,
}

impl Ord for Score {
    fn cmp(&self, other: &Self) -> Ordering {
        self.band
            .cmp(&other.band)
            .then_with(|| (u128::from(self.value) * u128::from(other.expense)).cmp(&(u128::from(other.value) * u128::from(self.expense))))
            .then_with(|| self.value.cmp(&other.value))
            .then_with(|| other.expense.cmp(&self.expense))
            .then_with(|| other.source.cmp(&self.source))
    }
}
impl PartialOrd for Score {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

pub fn score(causes: &CauseSet, effects: &Effects, work: &Cost) -> Score {
    let band = causes.band.max(if effects.cycles > 0 {
        100
    } else if !effects.states.is_zero() {
        10
    } else {
        0
    });
    let (leading, exponent) = effects.states.leading_successor();
    let value = causes
        .value
        .saturating_add(effects.leverage)
        .saturating_add(100 * log2(1 + u64::from(effects.cycles)) / ONE)
        .saturating_add(10 * (exponent * ONE + log2(leading)) / ONE);
    Score { band, value, expense: 1 + cost(work), source: causes.source.clone() }
}

/// Fixed-point fraction bits of `blast` and `measure_term`.
const FRACTION: u32 = 8;
const ONE: u64 = 1 << FRACTION;

/// How a finding's impact is computed from the program it was found in.
pub struct Model<'p> {
    program: &'p Program,
    /// Per file, its top-level declarations' ids, in the file's order.
    decls: BTreeMap<FileId, Vec<DeclId>>,
}

impl<'p> Model<'p> {
    pub fn new(program: &'p Program) -> Self {
        let mut decls: BTreeMap<FileId, Vec<DeclId>> = BTreeMap::new();
        for (id, &(file, _)) in program.symbols.decls.iter().enumerate() {
            decls.entry(file).or_default().push(id);
        }
        Model { program, decls }
    }

    pub fn score(&self, r: &Reported) -> Score {
        let f = &r.finding;
        score(
            &CauseSet {
                band: severity(r.priority),
                value: self.impact(r),
                source: format!("{}:{:010}:{}", f.path, f.span.start, f.rule.name()),
                count: 1,
                ..Default::default()
            },
            &Effects::default(),
            &Cost::default(),
        )
    }

    /// `severity × proof × blast × measure_term`, at least 1.
    pub fn impact(&self, r: &Reported) -> u64 {
        let raw = severity(r.priority) * proof(r) * self.blast(r) * measure_term(r.finding.measure);
        (raw >> (2 * FRACTION)).max(1)
    }

    /// `1 + log2(1 + production users)`, doubled when a production root reaches the file, halved in
    /// test-only code and in example scripts.
    fn blast(&self, r: &Reported) -> u64 {
        let Some(file) = self.program.file(&r.finding.path) else { return ONE };
        let blast = ONE + log2(1 + self.production_users(file, r).len() as u64);
        let example = r.finding.path.as_str().split('/').any(|part| part == "examples" || part == "example");
        let test = matches!(self.program.files[file].kind, FileKind::Test | FileKind::Story);
        match self.program.liveness.get(file) {
            _ if test || example => blast / 2,
            Some(Liveness::TestOnly) => blast / 2,
            Some(Liveness::Production) => blast * 2,
            _ => blast,
        }
    }

    /// Declarations in production files outside `file` that use the finding's declaration, or any
    /// declaration of the file when the finding is about the whole module.
    pub fn production_users(&self, file: FileId, r: &Reported) -> BTreeSet<DeclId> {
        let Some(ids) = self.decls.get(&file) else { return BTreeSet::new() };
        let facts = &self.program.files[file];
        let decl = |d: DeclId| &facts.decls[self.program.symbols.decls[d].1];
        let anchor = r.finding.anchor.split('.').next().unwrap_or(MODULE_ANCHOR);
        // A module-level export still identifies a specific binding. An importer
        // of a different export in the same file does not use this one.
        let export = facts.exports.iter().position(|e| e.span == r.finding.span);
        let own: Vec<_> = if let Some(index) = export {
            ids.iter().copied().filter(|&d| decl(d).exports.contains(&index)).collect()
        } else if anchor == MODULE_ANCHOR {
            ids.clone()
        } else {
            let around: Vec<_> = ids.iter().copied().filter(|&d| decl(d).span.contains(r.finding.span)).collect();
            if around.is_empty() { ids.iter().copied().filter(|&d| decl(d).names.iter().any(|n| n == anchor)).collect() } else { around }
        };
        own.iter()
            .flat_map(|&d| self.program.symbols.users.get(d).into_iter().flatten().copied())
            .filter(|&u| {
                let at = self.program.symbols.decls[u].0;
                at != file && matches!(self.program.liveness.get(at), Some(Liveness::Production))
            })
            .collect()
    }
}

pub fn severity(priority: Priority) -> u64 {
    match priority {
        Priority::P1 => 1000,
        Priority::P2 => 100,
        Priority::P3 => 10,
        Priority::P4 => 1,
    }
}

/// A witnessed path or an exact graph fact 4, the type checker 3, a count over a closed world or a
/// correctness check 2, a heuristic shape 1.
fn proof(r: &Reported) -> u64 {
    let rule = r.finding.rule.rule();

    let behavior = matches!(rule.category, Category::Correctness | Category::Errors | Category::Async | Category::Lifecycle);
    match rule.run {
        Run::TypeAware(_) => 3,
        Run::Program(_) | Run::Findings(_) | Run::Delta(_) if rule.category == Category::Architecture => 4,
        Run::Program(_) | Run::Findings(_) | Run::Delta(_) => 2,
        _ if behavior => 2,
        _ => 1,
    }
}

/// `1 + log2(measure)`, in fixed point.
fn measure_term(measure: u32) -> u64 {
    ONE + log2(u64::from(measure.max(1)))
}

/// `log2(n)` in fixed point with [`FRACTION`] bits, exact on powers of two.
fn log2(n: u64) -> u64 {
    if n <= 1 {
        return 0;
    }
    let whole = n.ilog2();
    // The mantissa in [1, 2) as a 1.31 fixed-point number; each squaring yields one fraction bit.
    let mut mantissa = ((u128::from(n) << 31) >> whole) as u64;
    let mut fraction = 0;
    for bit in (0..FRACTION).rev() {
        mantissa = ((u128::from(mantissa) * u128::from(mantissa)) >> 31) as u64;
        if mantissa >= 1 << 32 {
            mantissa >>= 1;
            fraction |= 1 << bit;
        }
    }
    (u64::from(whole) << FRACTION) | fraction
}

/// What a plan's moves are worth, in the findings' currency, by index into the plan's moves.
pub struct Rank {
    /// `Σ impact(cured)`; every move passed the blunder filter, so nothing it does is worse.
    pub value: Vec<u64>,
    /// `Σ value` of the moves it unlocks, halved per hop.
    pub leverage: Vec<u64>,
    /// `(value + leverage) / (1 + cost)`.
    pub roi: Vec<u64>,
}

impl Rank {
    /// Output comparisons use the same exact order as search, with the
    /// downstream credit earned by each provider in this particular DAG.
    /// Higher is better. The rounded ROI is for display only.
    pub fn score(&self, plan: &Plan, move_index: usize) -> Score {
        let p = &plan.moves[move_index].payoff;
        let effects =
            Effects { cycles: p.cyclic_files.min(0).unsigned_abs(), states: p.states_cut.clone(), leverage: self.leverage[move_index] };
        let mut causes = p.causes.clone();
        if causes.count == 0 {
            causes.value = self.value[move_index];
        }
        score(&causes, &effects, &p.cost)
    }
}

pub fn rank(plan: &Plan, impacts: &[u64]) -> Rank {
    let value: Vec<u64> = plan.moves.iter().map(|m| m.clears.iter().map(|&i| impacts[i]).sum()).collect();
    let mut node_of = vec![None; plan.moves.len()];
    for node in &plan.dag.nodes {
        node_of[node.move_index] = Some(node.id);
    }
    let leverage: Vec<u64> = node_of
        .iter()
        .map(|&start| {
            let Some(start) = start else { return 0 };
            let mut seen = vec![false; plan.dag.nodes.len()];
            seen[start] = true;
            let (mut frontier, mut total, mut hop) = (vec![start], 0, 1);
            let mut cured: BTreeSet<_> = plan.moves[plan.dag.nodes[start].move_index].clears.iter().copied().collect();
            while !frontier.is_empty() {
                let mut next = Vec::new();
                for n in frontier {
                    for &u in &plan.dag.nodes[n].unlocks {
                        if !std::mem::replace(&mut seen[u], true) {
                            let move_index = plan.dag.nodes[u].move_index;
                            let gain: u64 =
                                plan.moves[move_index].clears.iter().filter(|&&id| cured.insert(id)).map(|&id| impacts[id]).sum();
                            total += gain.checked_shr(hop).unwrap_or_default();
                            next.push(u);
                        }
                    }
                }
                frontier = next;
                hop += 1;
            }
            total
        })
        .collect();
    let mut rank = Rank { value, leverage, roi: Vec::new() };
    rank.roi = (0..plan.moves.len())
        .map(|i| {
            let score = rank.score(plan, i);
            score.value / score.expense
        })
        .collect();
    rank
}

pub(crate) const LINES_PER_UNIT: u32 = 50;

/// Files edited + callers + lines moved / 50 + 3 per inversion + 2 per new export.
pub fn cost(c: &Cost) -> u64 {
    let moved = u64::from(c.lines_moved / LINES_PER_UNIT);
    u64::from(c.files_edited) + u64::from(c.callers) + moved + 3 * u64::from(c.inverted) + 2 * u64::from(c.newly_exported)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn log2_is_exact_on_powers_of_two_and_monotone() {
        assert_eq!(log2(1), 0);
        assert_eq!(log2(2), ONE);
        assert_eq!(log2(1024), 10 * ONE);
        assert!((1..5000).all(|n| log2(n) <= log2(n + 1)));
        // log2(20) = 4.3219, and 0.3219 × 256 = 82.4.
        assert_eq!(log2(20), (4 << FRACTION) + 82);
    }
}
