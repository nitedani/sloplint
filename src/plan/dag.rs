//! The Refactor DAG: one node per proven move, with the declarations, modules and files it reaches.
//! Moves whose footprints do not interact are independent; an interacting pair is played in both
//! orders on the Board, which says whether one is an alternative to the other (`conflicts`), needs
//! it first (`requires`) or pays more after it (`unlocks`).

use super::search::{self, Position, compare, edited_modules};
use super::{Edit, Link, ModuleId, Move, PlanCx, Scored};
use crate::model::{DeclId, FileId};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

/// Interacting pairs played in both orders, in all; past it, a pair gets no edge and the composed
/// end state's proof is what catches a bad combination.
const PAIRS: usize = 2_000;

/// What a move edits and what its judged effect reads.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Footprint {
    /// Declarations it moves, retargets, deletes or inverts.
    pub decls: BTreeSet<DeclId>,
    /// Existing modules whose members or imports it changes.
    pub modules: BTreeSet<ModuleId>,
    /// Files it edits, and the files of the findings it clears, carries or touches.
    pub files: BTreeSet<FileId>,
}

#[derive(Clone, Debug, Default)]
pub struct DagNode {
    pub id: usize,
    /// Index into the plan's moves.
    pub move_index: usize,
    pub footprint: Footprint,
    /// Nodes it is an alternative to: after either, the other is illegal or gains nothing.
    pub conflicts: Vec<usize>,
    /// Nodes each of which, made first, makes it legal with a gain; on the start it is not.
    pub requires: Vec<usize>,
    /// Nodes that require it, or pay strictly more after it.
    pub unlocks: Vec<usize>,
}

#[derive(Clone, Debug, Default)]
pub struct RefactorDag {
    pub nodes: Vec<DagNode>,
    /// Nodes that require nothing.
    pub roots: Vec<usize>,
    /// The composed end state's nodes in layers: no node orders another of its layer, so each
    /// layer's moves can be made in parallel.
    pub waves: Vec<Vec<usize>>,
    /// Interacting pairs left unplayed at the [`PAIRS`] bound.
    pub unplayed: usize,
}

impl RefactorDag {
    /// Order edges, `(before, after)`: each `requires`, and each `unlocks` the other way.
    pub fn orders(&self) -> BTreeSet<(usize, usize)> {
        let mut edges = BTreeSet::new();
        for node in &self.nodes {
            edges.extend(node.requires.iter().map(|&r| (r, node.id)));
            edges.extend(node.unlocks.iter().map(|&u| (node.id, u)));
        }
        edges
    }

    /// `of`, in layers by the order edges among them; a node on a cycle of edges goes last.
    pub fn layers(&self, of: &[usize]) -> Vec<Vec<usize>> {
        let members: BTreeSet<usize> = of.iter().copied().collect();
        let edges: Vec<(usize, usize)> = self.orders().into_iter().filter(|(a, b)| members.contains(a) && members.contains(b)).collect();
        let mut left = members;
        let mut layers = Vec::new();
        while !left.is_empty() {
            let mut layer: Vec<usize> = left.iter().copied().filter(|&n| !edges.iter().any(|(a, b)| *b == n && left.contains(a))).collect();
            if layer.is_empty() {
                layer = left.iter().copied().take(1).collect();
            }
            for n in &layer {
                left.remove(n);
            }
            layers.push(layer);
        }
        layers
    }
}

/// The DAG of `moves`, each a proven move of the plan.
pub fn build(start: &Position, moves: &[Scored], cx: &PlanCx, links: &[Link], cluster_of: &BTreeMap<usize, Vec<usize>>) -> RefactorDag {
    let mut nodes: Vec<DagNode> = moves
        .iter()
        .enumerate()
        .map(|(id, scored)| DagNode { id, move_index: id, footprint: footprint(start, scored, cx), ..DagNode::default() })
        .collect();
    let mut dag = RefactorDag::default();
    let mut legal: BTreeMap<usize, Option<Played>> = BTreeMap::new();
    let mut played = 0;
    for a in 0..moves.len() {
        for b in a + 1..moves.len() {
            match relation(&moves[a], &moves[b], (&nodes[a].footprint, &nodes[b].footprint), cluster_of) {
                Relation::Independent => continue,
                Relation::Exclusive => {
                    nodes[a].conflicts.push(b);
                    nodes[b].conflicts.push(a);
                    continue;
                }
                Relation::Interacts if played >= PAIRS => {
                    dag.unplayed += 1;
                    continue;
                }
                Relation::Interacts => played += 1,
            }
            for i in [a, b] {
                legal.entry(i).or_insert_with(|| Played::on(start, &moves[i].mv, cx, links));
            }
            let (head_a, head_b) = (&legal[&a], &legal[&b]);
            let b_after_a = head_a.as_ref().and_then(|p| Played::on(&p.position, &moves[b].mv, cx, links));
            let a_after_b = head_b.as_ref().and_then(|p| Played::on(&p.position, &moves[a].mv, cx, links));
            match (head_a, head_b) {
                (Some(_), Some(_)) if b_after_a.is_none() || a_after_b.is_none() => {
                    nodes[a].conflicts.push(b);
                    nodes[b].conflicts.push(a);
                }
                (Some(on_a), Some(on_b)) => {
                    let (b_more, a_more) = (pays_more(&b_after_a, on_b), pays_more(&a_after_b, on_a));
                    if b_more && !a_more {
                        nodes[a].unlocks.push(b);
                    } else if a_more && !b_more {
                        nodes[b].unlocks.push(a);
                    }
                }
                (Some(_), None) if b_after_a.is_some() => requires(&mut nodes, b, a),
                (None, Some(_)) if a_after_b.is_some() => requires(&mut nodes, a, b),
                _ => {}
            }
        }
    }
    dag.roots = nodes.iter().filter(|n| n.requires.is_empty()).map(|n| n.id).collect();
    dag.nodes = nodes;
    dag
}

/// `node` is illegal or gains nothing on the start, and legal with a gain after `first`.
fn requires(nodes: &mut [DagNode], node: usize, first: usize) {
    nodes[node].requires.push(first);
    nodes[first].unlocks.push(node);
}

/// A move played legally and with a gain on a position.
#[derive(Clone)]
struct Played<'p> {
    position: Position<'p>,
    payoff: super::Payoff,
}

impl<'p> Played<'p> {
    fn on(at: &Position<'p>, mv: &Move, cx: &PlanCx, links: &[Link]) -> Option<Self> {
        let mv = search::rebased(&at.board, mv)?;
        let (position, outcome) = search::step(at, &mv, cx, links).ok()?;
        outcome.gains().then_some(Played { position, payoff: outcome.payoff })
    }
}

/// The move pays strictly more after the other than on the start.
fn pays_more(after: &Option<Played>, on_head: &Played) -> bool {
    after.as_ref().is_some_and(|p| compare(&p.payoff, &on_head.payoff) == Ordering::Less)
}

enum Relation {
    /// Nothing one edits is anything the other edits or reads.
    Independent,
    /// Both rewrite one span, or both unite slots of one machine: only one can be made.
    Exclusive,
    /// They share a declaration, a module, a finding or a cluster: the Board decides.
    Interacts,
}

fn relation(a: &Scored, b: &Scored, footprints: (&Footprint, &Footprint), cluster_of: &BTreeMap<usize, Vec<usize>>) -> Relation {
    let (fa, fb) = footprints;
    let exclusive = a.mv.edits.iter().any(|x| b.mv.edits.iter().any(|y| overlap(x, y)));
    if exclusive {
        return Relation::Exclusive;
    }
    let findings = |s: &Scored| -> BTreeSet<usize> { s.clears.iter().chain(&s.touches).chain(&s.mv.aims).copied().collect() };
    let clusters = |s: &Scored| -> BTreeSet<usize> { s.mv.aims.iter().filter_map(|i| cluster_of.get(i)).flatten().copied().collect() };
    let shares = !fa.decls.is_disjoint(&fb.decls)
        || !fa.modules.is_disjoint(&fb.modules)
        || !findings(a).is_disjoint(&findings(b))
        || !clusters(a).is_disjoint(&clusters(b));
    if shares { Relation::Interacts } else { Relation::Independent }
}

/// Two edits of one text or one machine that cannot both be made.
fn overlap(x: &Edit, y: &Edit) -> bool {
    match (x, y) {
        (Edit::Rewrite { file: f, span: s, .. }, Edit::Rewrite { file: g, span: t, .. }) => f == g && s.start < t.end && t.start < s.end,
        (Edit::Unite { file: f, machine: m, slots: s, .. }, Edit::Unite { file: g, machine: n, slots: t, .. }) => {
            f == g && m == n && s.iter().any(|slot| t.contains(slot))
        }
        _ => false,
    }
}

/// What `scored`'s edits reach on the start, and the files its judged effect reads.
fn footprint(start: &Position, scored: &Scored, cx: &PlanCx) -> Footprint {
    let program = cx.program;
    let files = program.files.len();
    let mut footprint = Footprint::default();
    let mut graph = Vec::new();
    for edit in &scored.mv.edits {
        match edit {
            Edit::Move { decls, .. } | Edit::Retarget { decls, .. } | Edit::Delete { decls } => footprint.decls.extend(decls),
            Edit::Invert { user, target } => footprint.decls.extend([*user, *target]),
            Edit::CutImport { .. } => {}
            Edit::Unite { file, .. } | Edit::Rewrite { file, .. } => {
                footprint.files.insert(*file);
                continue;
            }
        }
        graph.push(edit.clone());
    }
    let only_graph = Move { edits: graph, ..scored.mv.clone() };
    footprint.modules = edited_modules(&start.board, &[&only_graph]).into_iter().filter(|&m| m < files).collect();
    footprint.files.extend(&footprint.modules);
    let findings = scored.clears.iter().chain(&scored.carries).chain(&scored.touches);
    footprint.files.extend(findings.filter_map(|&i| program.file(&cx.reported[i].finding.path)));
    footprint
}
