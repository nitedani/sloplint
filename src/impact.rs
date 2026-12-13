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

    /// `severity × proof × blast × measure_term`, at least 1.
    pub fn impact(&self, r: &Reported) -> u64 {
        let raw = severity(r.priority) * proof(r) * self.blast(r) * measure_term(r.finding.measure);
        (raw >> (2 * FRACTION)).max(1)
    }

    /// `1 + log2(1 + production users)`, doubled when a production root reaches the file, halved in
    /// test-only code and in example scripts.
    fn blast(&self, r: &Reported) -> u64 {
        let Some(file) = self.program.file(&r.finding.path) else { return ONE };
        let blast = ONE + log2(1 + self.production_users(file, r));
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
    fn production_users(&self, file: FileId, r: &Reported) -> u64 {
        let Some(ids) = self.decls.get(&file) else { return 0 };
        let facts = &self.program.files[file];
        let decl = |d: DeclId| &facts.decls[self.program.symbols.decls[d].1];
        let own: Vec<DeclId> = match r.finding.anchor.split('.').next().unwrap_or(MODULE_ANCHOR) {
            MODULE_ANCHOR => ids.clone(),
            name => {
                let around: Vec<DeclId> = ids.iter().copied().filter(|&d| decl(d).span.contains(r.finding.span)).collect();
                match around.is_empty() {
                    true => ids.iter().copied().filter(|&d| decl(d).names.iter().any(|n| n == name)).collect(),
                    false => around,
                }
            }
        };
        let mut users: Vec<DeclId> = own
            .iter()
            .flat_map(|&d| self.program.symbols.users.get(d).into_iter().flatten().copied())
            .filter(|&u| {
                let at = self.program.symbols.decls[u].0;
                at != file && matches!(self.program.liveness.get(at), Some(Liveness::Production))
            })
            .collect();
        users.sort_unstable();
        users.dedup();
        users.len() as u64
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
    if !r.finding.trace.is_empty() {
        return 4;
    }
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
            while !frontier.is_empty() && hop < 64 {
                let mut next = Vec::new();
                for n in frontier {
                    for &u in &plan.dag.nodes[n].unlocks {
                        if !std::mem::replace(&mut seen[u], true) {
                            total += value[plan.dag.nodes[u].move_index] >> hop;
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
    let roi = plan.moves.iter().enumerate().map(|(m, s)| (value[m] + leverage[m]) / (1 + cost(&s.payoff.cost))).collect();
    Rank { value, leverage, roi }
}

/// Files edited + callers + lines moved / 50 + 3 per inversion + 2 per new export.
pub fn cost(c: &Cost) -> u64 {
    let moved = u64::from(c.lines_moved) / 50;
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
