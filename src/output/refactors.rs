//! The plan as a person reads it: each independent root problem once, with the refactors it
//! unlocks and its genuine alternatives under it, best return first.

use super::Report;
use crate::plan::{Move, Payoff};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Relation {
    /// The recommended first move of a group.
    Root,
    /// Pays more, or becomes legal, after the move above it.
    Then,
    /// Pays more when made before the move above it.
    First,
    /// Only one of it and the move above it can be made.
    OrInstead,
}

impl Relation {
    pub fn label(self) -> &'static str {
        match self {
            Relation::Root => "",
            Relation::Then => "Unlocks",
            Relation::First => "Do first",
            Relation::OrInstead => "Or instead",
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Entry {
    /// Index into the plan's moves.
    pub mv: usize,
    /// The entry it hangs under, by index into the group; `None` for the root.
    pub parent: Option<usize>,
    pub depth: usize,
    pub relation: Relation,
}

/// Every move of the plan, once, in groups no move of another group interacts with. Groups by the
/// impact their first move cures and unlocks, the highest first, like targets and clusters; inside
/// a group, siblings by return on cost. `--top n` keeps the first `n` groups.
pub fn groups(report: &Report) -> Vec<Vec<Entry>> {
    let mut groups = all_groups(report);
    groups.truncate(report.top.unwrap_or(usize::MAX));
    groups
}

pub(super) fn all_groups(report: &Report) -> Vec<Vec<Entry>> {
    let plan = report.plan;
    let dag = &plan.dag;
    let rank = &report.rank;
    let roi = |n: usize| rank.roi[dag.nodes[n].move_index];
    let worth = |n: usize| rank.value[dag.nodes[n].move_index] + rank.leverage[dag.nodes[n].move_index];
    let mut by_return: Vec<usize> = (0..dag.nodes.len()).collect();
    by_return.sort_by_key(|&n| (std::cmp::Reverse(roi(n)), dag.nodes[n].move_index));
    let mut by_worth = by_return.clone();
    by_worth.sort_by_key(|&n| (std::cmp::Reverse(worth(n)), std::cmp::Reverse(roi(n)), dag.nodes[n].move_index));
    let mut before: Vec<Vec<usize>> = vec![Vec::new(); dag.nodes.len()];
    for node in &dag.nodes {
        for &u in &node.unlocks {
            before[u].push(node.id);
        }
    }
    let mut placed = vec![false; dag.nodes.len()];
    let mut groups = Vec::new();
    for pass in [false, true] {
        for &root in &by_worth {
            if placed[root] || (!pass && !dag.nodes[root].requires.is_empty()) {
                continue;
            }
            placed[root] = true;
            let mut group = vec![Entry { mv: dag.nodes[root].move_index, parent: None, depth: 0, relation: Relation::Root }];
            grow(report, &before, &by_return, &mut placed, &mut group, root, 0);
            groups.push(group);
        }
    }
    groups
}

fn grow(report: &Report, before: &[Vec<usize>], by_return: &[usize], placed: &mut [bool], group: &mut Vec<Entry>, node: usize, at: usize) {
    let dag = &report.plan.dag;
    let n = &dag.nodes[node];
    let related = |m: usize| {
        if n.unlocks.contains(&m) {
            Some(Relation::Then)
        } else if n.conflicts.contains(&m) {
            Some(Relation::OrInstead)
        } else if n.requires.contains(&m) || before[node].contains(&m) {
            Some(Relation::First)
        } else {
            None
        }
    };
    let children: Vec<(usize, Relation)> = by_return.iter().filter_map(|&m| related(m).map(|r| (m, r))).collect();
    for (child, relation) in children {
        if std::mem::replace(&mut placed[child], true) {
            continue;
        }
        group.push(Entry { mv: dag.nodes[child].move_index, parent: Some(at), depth: group[at].depth + 1, relation });
        let index = group.len() - 1;
        grow(report, before, by_return, placed, group, child, index);
    }
}

/// How an alternative differs from the move it replaces: only what changes.
pub fn delta(ours: &Payoff, theirs: &Payoff) -> String {
    let mut parts = Vec::new();
    let cleared = |p: &Payoff| p.cleared.iter().sum::<u32>() as i64;
    let mut more_fewer = |n: i64, noun: &str| match n {
        0 => {}
        n if n > 0 => parts.push(format!("{n} more {noun}")),
        n => parts.push(format!("{} fewer {noun}", -n)),
    };
    more_fewer(cleared(ours) - cleared(theirs), "finding(s) cleared");
    more_fewer(i64::from(theirs.cyclic_files) - i64::from(ours.cyclic_files), "file(s) out of a cycle");
    more_fewer(ours.states_cut as i64 - theirs.states_cut as i64, "impossible state(s) cut");
    more_fewer(i64::from(ours.cost.files_edited) - i64::from(theirs.cost.files_edited), "file(s) edited");
    more_fewer(i64::from(ours.cost.lines_moved) - i64::from(theirs.cost.lines_moved), "line(s) moved");
    match parts.is_empty() {
        true => "the same effect by other edits".to_string(),
        false => parts.join(", "),
    }
}

/// The steps of `ours` that `theirs` does not have, word for word.
pub fn own_steps<'m>(ours: &'m Move, theirs: &Move) -> Vec<&'m str> {
    ours.steps.iter().map(|s| s.text.as_str()).filter(|text| !theirs.steps.iter().any(|t| t.text == *text)).collect()
}

/// `Applying all 14 non-conflicting moves together: …`, from the composed end state.
pub fn endstate_line(report: &Report) -> Option<String> {
    let end = &report.plan.endstate;
    if end.included.is_empty() {
        return None;
    }
    let mut parts = Vec::new();
    if end.cyclic_files_before != end.cyclic_files_after {
        parts.push(format!("files in a cycle {} → {}", end.cyclic_files_before, end.cyclic_files_after));
    }
    parts.push(format!("cures {} finding(s)", end.findings_cured));
    if end.states_cut > 0 {
        parts.push(format!("cuts {} impossible state(s)", end.states_cut));
    }
    parts.push(match end.verified_zero_regressions {
        true => "0 regressions".to_string(),
        false => "regressions remain".to_string(),
    });
    Some(format!("Applying all {} non-conflicting move(s) together: {}", end.included.len(), parts.join(", ")))
}
