//! The plan as a person reads it: each independent root problem once, with the refactors it
//! unlocks and its genuine alternatives under it, best return first.

use super::{Report, count};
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

/// Group related edits once for reading. Only the combined patch has been checked as a whole.
pub fn groups(report: &Report) -> Vec<Vec<Entry>> {
    let mut groups = all_groups(report);
    groups.truncate(report.top.unwrap_or(usize::MAX));
    groups
}

pub(super) fn all_groups(report: &Report) -> Vec<Vec<Entry>> {
    let plan = report.plan;
    let dag = &plan.dag;
    let mut ordered: Vec<usize> = (0..dag.nodes.len()).collect();
    ordered.sort_by_cached_key(|&n| {
        let i = dag.nodes[n].move_index;
        (std::cmp::Reverse(report.rank.score(plan, i)), i)
    });
    let mut rank = vec![0; ordered.len()];
    for (i, &id) in ordered.iter().enumerate() {
        rank[id] = i;
    }
    let mut selected = vec![false; ordered.len()];
    for &id in &plan.endstate.included {
        selected[id] = true;
    }
    let mut neighbors = vec![Vec::new(); ordered.len()];
    for node in &dag.nodes {
        for &u in &node.unlocks {
            neighbors[node.id].push((u, Relation::Then));
            neighbors[u].push((node.id, Relation::First));
        }
        neighbors[node.id].extend(node.conflicts.iter().map(|&i| (i, Relation::OrInstead)));
        neighbors[node.id].extend(node.requires.iter().map(|&i| (i, Relation::First)));
    }
    for edges in &mut neighbors {
        edges.sort_by_key(|&(id, _)| rank[id]);
        edges.dedup_by_key(|e| e.0);
    }

    // Prefer a selected root over an incompatible alternative, even when the
    // other edit has a better individual score. Preserve the ranking across groups.
    let mut roots = ordered;
    roots.sort_by_key(|&id| {
        let node = &dag.nodes[id];
        (!node.requires.is_empty(), !selected[id] && node.conflicts.iter().any(|&i| selected[i]))
    });
    let mut placed = vec![false; roots.len()];
    let mut groups = Vec::new();
    for root in roots {
        if placed[root] {
            continue;
        }
        let mut group = Vec::new();
        let mut stack = vec![(root, None, 0, Relation::Root)];
        while let Some((id, parent, depth, relation)) = stack.pop() {
            if std::mem::replace(&mut placed[id], true) {
                continue;
            }
            let at = group.len();
            group.push(Entry { mv: dag.nodes[id].move_index, parent, depth, relation });
            stack.extend(neighbors[id].iter().rev().map(|&(i, rel)| (i, Some(at), depth + 1, rel)));
        }
        groups.push((rank[root], group));
    }
    groups.sort_by_key(|g| g.0);
    groups.into_iter().map(|(_, group)| group).collect()
}

/// Only the differences between two alternatives.
pub fn delta(ours: &Payoff, theirs: &Payoff) -> String {
    let mut parts = Vec::new();
    let cleared = |p: &Payoff| p.cleared.iter().copied().map(i64::from).sum::<i64>();
    for (n, noun, action) in [
        (cleared(ours) - cleared(theirs), "finding", "resolved"),
        (i64::from(theirs.cyclic_files) - i64::from(ours.cyclic_files), "file", "out of a cycle"),
        (i64::from(ours.cost.files_edited) - i64::from(theirs.cost.files_edited), "file", "edited"),
        (i64::from(ours.cost.lines_moved) - i64::from(theirs.cost.lines_moved), "line", "moved"),
    ] {
        if n != 0 {
            let direction = if n > 0 { "more" } else { "fewer" };
            parts.push(format!("{} {action}", count(n.unsigned_abs(), &format!("{direction} {noun}"))));
        }
    }
    if ours.states_cut != theirs.states_cut {
        let (n, direction) = if ours.states_cut > theirs.states_cut {
            (ours.states_cut.difference(&theirs.states_cut), "more")
        } else {
            (theirs.states_cut.difference(&ours.states_cut), "fewer")
        };
        parts.push(format!("{} removed", count(n, &format!("{direction} impossible state"))));
    }
    if parts.is_empty() { "same measured outcome".to_string() } else { parts.join(", ") }
}

/// The steps of `ours` that `theirs` does not have, word for word.
pub fn own_steps<'m>(ours: &'m Move, theirs: &Move) -> Vec<&'m str> {
    ours.steps.iter().map(|s| s.text.as_str()).filter(|text| !theirs.steps.iter().any(|t| t.text == *text)).collect()
}

/// Report the checked selection, which can exclude individually useful edits.
pub fn endstate_line(report: &Report) -> Option<String> {
    let end = &report.plan.endstate;
    if end.included.is_empty() {
        return None;
    }
    let mut parts =
        vec![format!("{} selected", count(end.included.len(), "refactor")), format!("{} resolved", count(end.findings_cured, "finding"))];
    if end.cyclic_files_before != end.cyclic_files_after {
        parts.push(format!("files in cycles {} → {}", end.cyclic_files_before, end.cyclic_files_after));
    }
    if !end.states_cut.is_zero() {
        parts.push(format!("{} removed", count(&end.states_cut, "impossible state")));
    }
    parts.push(if end.verified_zero_regressions { "no new or worsened findings" } else { "regression check incomplete" }.to_owned());
    Some(parts.join(" · "))
}
