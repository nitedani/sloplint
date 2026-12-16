//! The Refactor DAG: one node per proven move, with the declarations, modules and files it reaches.
//! Moves whose footprints do not interact are independent; an interacting pair is played in both
//! orders on the Board, which says whether one is an alternative to the other (`conflicts`), needs
//! it first (`requires`) or pays more after it (`unlocks`).

use super::search::{self, Position, compare, edited_modules};
use super::{Edit, Link, ModuleId, Move, PlanCx, Scored};
use crate::model::{DeclId, FileId};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

/// What a move edits and what its judged effect reads.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Footprint {
    /// Absent bindings whose introduction would invalidate a read.
    pub negative: BTreeSet<(FileId, String)>,
    /// Aggregate rule keys shared by all contributors.
    pub aggregates: BTreeSet<(FileId, &'static str)>,
    pub reads: BTreeSet<FileId>,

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
    /// Each inner list must be applied together. Any complete list suffices.
    pub requirements: Vec<Vec<usize>>,
    pub benefits_after: Vec<usize>,
    /// The providers across all terms, for the flat output format.
    pub requires: Vec<usize>,
    /// Nodes that require it in at least one term.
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
    pub forbidden: Vec<Conflict>,
    /// Number of interactions left unexamined.
    pub unplayed: usize,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Conflict {
    pub all: Vec<usize>,
    /// Only exclude this choice while all potential remedies remain absent.
    pub absent: Vec<usize>,
}

impl Conflict {
    #[allow(dead_code, reason = "called by closure and verify tests")]
    pub fn excludes(&self, set: &BTreeSet<usize>) -> bool {
        self.all.iter().all(|i| set.contains(i)) && self.absent.iter().all(|i| !set.contains(i))
    }
}

impl DagNode {
    pub fn ready(&self, done: &BTreeSet<usize>) -> bool {
        self.requirements.is_empty() || self.requirements.iter().any(|term| term.iter().all(|i| done.contains(i)))
    }
}

impl RefactorDag {
    /// A wave needs a complete earlier term and disjoint writes. A hard cycle has no first member.
    pub fn layers(&self, of: &[usize]) -> Vec<Vec<usize>> {
        let mut left: BTreeSet<_> = of.iter().copied().collect();
        let mut done = BTreeSet::new();
        let mut layers = Vec::new();
        while !left.is_empty() {
            let mut wave = Vec::new();
            for &id in &left {
                let n = &self.nodes[id];
                let independent = |&other: &usize| {
                    let a = &n.footprint;
                    let b = &self.nodes[other].footprint;
                    a.files.is_disjoint(&b.files)
                        && a.files.is_disjoint(&b.reads)
                        && b.files.is_disjoint(&a.reads)
                        && a.negative.is_disjoint(&b.negative)
                        && a.aggregates.is_disjoint(&b.aggregates)
                };
                if n.ready(&done) && wave.iter().all(independent) {
                    wave.push(id);
                }
            }
            if wave.is_empty() {
                return Vec::new();
            }
            for id in &wave {
                left.remove(id);
                done.insert(*id);
            }
            layers.push(wave);
        }
        layers
    }
}

pub fn minimal_terms(mut terms: Vec<Vec<usize>>) -> Vec<Vec<usize>> {
    for term in &mut terms {
        term.sort_unstable();
        term.dedup();
    }
    terms.sort_by_key(|t| (t.len(), t.clone()));
    let mut minimal: Vec<Vec<usize>> = Vec::new();
    for term in terms {
        if !minimal.iter().any(|t| t.iter().all(|i| term.binary_search(i).is_ok())) {
            minimal.push(term);
        }
    }
    minimal
}

/// Shrink a failing composition by deleting chunks, ending with every
/// single-premise withdrawal. Replay each candidate, even for higher-order
/// conflicts that no pair exposed. A single failure need not be monotone.
pub fn isolate(mut ids: Vec<usize>, mut fails: impl FnMut(&[usize]) -> bool) -> Vec<usize> {
    let mut width = ids.len().div_ceil(2);
    while width > 0 && ids.len() > 1 {
        let mut start = 0;
        while start < ids.len() && ids.len() > 1 {
            let end = (start + width).min(ids.len());
            let trial: Vec<_> = ids[..start].iter().chain(&ids[end..]).copied().collect();
            if !trial.is_empty() && fails(&trial) {
                ids = trial;
                start = 0;
            } else {
                start = end;
            }
        }
        width /= 2;
    }
    ids
}

/// Every inclusion-minimal sufficient conjunction among the observed providers.
/// Breadth-first order tests every proper subset (including each withdrawal)
/// before admitting a term. No superset of an accepted term can be minimal.
#[allow(dead_code, reason = "called by closure tests")]
pub fn prove_terms(providers: &[Vec<usize>], mut sufficient: impl FnMut(&[usize]) -> bool) -> Vec<Vec<usize>> {
    prove_terms_bounded(providers, |term| Some(sufficient(term)))
}

/// Same as `prove_terms`, stopping immediately when `probe` returns `None` (e.g. budget spent).
pub fn prove_terms_bounded(providers: &[Vec<usize>], mut probe: impl FnMut(&[usize]) -> Option<bool>) -> Vec<Vec<usize>> {
    let mut minimal = Vec::<Vec<usize>>::new();
    let mut pending = BTreeSet::from([Vec::<usize>::new()]);
    while !pending.is_empty() {
        let mut next = BTreeSet::new();
        for term in pending {
            if minimal.iter().any(|t| t.iter().all(|i| term.binary_search(i).is_ok())) {
                continue;
            }
            match probe(&term) {
                None => return minimal,
                Some(true) => {
                    minimal.push(term);
                    continue;
                }
                Some(false) => {}
            }
            for group in providers.iter().filter(|g| term.iter().all(|i| g.contains(i))) {
                for &id in group {
                    if term.last().is_some_and(|last| *last >= id) {
                        continue;
                    }
                    let mut longer = term.clone();
                    longer.push(id);
                    next.insert(longer);
                }
            }
        }
        pending = next;
    }
    minimal
}

/// The DAG of `moves`, each a proven move of the plan.
pub fn build(start: &Position, moves: &[Scored], cx: &PlanCx, links: &[Link], cluster_of: &BTreeMap<usize, Vec<usize>>) -> RefactorDag {
    use rayon::prelude::*;
    let mut nodes: Vec<DagNode> = moves
        .par_iter()
        .enumerate()
        .map(|(id, scored)| DagNode { id, move_index: id, footprint: footprint(start, scored, cx), ..DagNode::default() })
        .collect();
    let mut dag = RefactorDag::default();

    let mut by_key = BTreeMap::<(u8, usize), Vec<usize>>::new();
    for n in &nodes {
        let mv = &moves[n.id];
        for &f in &n.footprint.files {
            by_key.entry((0, f)).or_default().push(n.id);
        }
        for &d in &n.footprint.decls {
            by_key.entry((1, d)).or_default().push(n.id);
        }
        for &i in mv.clears.iter().chain(&mv.touches).chain(&mv.mv.aims) {
            by_key.entry((2, i)).or_default().push(n.id);
            for &c in cluster_of.get(&i).into_iter().flatten() {
                by_key.entry((3, c)).or_default().push(n.id);
            }
        }
    }
    let mut pairs = BTreeSet::new();
    for ids in by_key.values_mut() {
        ids.dedup();
        for (i, &a) in ids.iter().enumerate() {
            for &b in &ids[i + 1..] {
                pairs.insert((a, b));
            }
        }
    }
    let mut interacting = Vec::new();
    let mut need_legal = BTreeSet::new();
    for (a, b) in pairs {
        match relation(&moves[a], &moves[b], (&nodes[a].footprint, &nodes[b].footprint), cluster_of) {
            Relation::Independent => continue,
            Relation::Exclusive => {
                nodes[a].conflicts.push(b);
                nodes[b].conflicts.push(a);
            }
            Relation::Interacts => {
                need_legal.insert(a);
                need_legal.insert(b);
                interacting.push((a, b));
            }
        }
    }
    let need_vec: Vec<usize> = need_legal.into_iter().collect();
    let legal: BTreeMap<usize, Option<Played>> =
        need_vec.into_par_iter().map(|i| (i, Played::on(start, &moves[i].mv, cx, links))).collect();
    enum PairEdge {
        None,
        Conflict,
        Benefits(usize, usize),
        Requires(usize, usize),
    }
    let edges: Vec<(usize, usize, PairEdge)> = interacting
        .into_par_iter()
        .map(|(a, b)| {
            let (head_a, head_b) = (&legal[&a], &legal[&b]);
            let b_after_a = head_a.as_ref().and_then(|p| Played::on(&p.position, &moves[b].mv, cx, links));
            let a_after_b = head_b.as_ref().and_then(|p| Played::on(&p.position, &moves[a].mv, cx, links));
            let edge = match (head_a, head_b) {
                (Some(_), Some(_)) if b_after_a.is_none() || a_after_b.is_none() => PairEdge::Conflict,
                (Some(on_a), Some(on_b)) => {
                    let (b_more, a_more) = (pays_more(&b_after_a, on_b), pays_more(&a_after_b, on_a));
                    if b_more && !a_more {
                        PairEdge::Benefits(b, a)
                    } else if a_more && !b_more {
                        PairEdge::Benefits(a, b)
                    } else {
                        PairEdge::None
                    }
                }
                (Some(_), None) if b_after_a.is_some() => PairEdge::Requires(b, a),
                (None, Some(_)) if a_after_b.is_some() => PairEdge::Requires(a, b),
                _ => PairEdge::None,
            };
            (a, b, edge)
        })
        .collect();
    for (a, b, edge) in edges {
        match edge {
            PairEdge::None => {}
            PairEdge::Conflict => {
                nodes[a].conflicts.push(b);
                nodes[b].conflicts.push(a);
            }
            PairEdge::Benefits(target, dep) => nodes[target].benefits_after.push(dep),
            PairEdge::Requires(target, dep) => requires(&mut nodes, target, dep),
        }
    }
    dag.roots = nodes.iter().filter(|n| n.requires.is_empty()).map(|n| n.id).collect();
    dag.nodes = nodes;
    dag
}

/// `node` is illegal or gains nothing on the start, and legal with a gain after `first`.
fn requires(nodes: &mut [DagNode], node: usize, first: usize) {
    nodes[node].requirements.push(vec![first]);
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
    if a.mv.kind == super::MoveKind::BreakCycle
        && b.mv.kind == super::MoveKind::BreakCycle
        && a.mv.aims.iter().any(|i| b.mv.aims.contains(i))
        && a.payoff.cyclic_files < 0
        && b.payoff.cyclic_files < 0
    {
        return Relation::Exclusive;
    }
    let exclusive = a.mv.edits.iter().any(|x| b.mv.edits.iter().any(|y| overlap(x, y)));
    if exclusive {
        return Relation::Exclusive;
    }
    // Disjoint syntax replacements commute on the graph; competing rewrites for the same finding
    // are mutually exclusive tournament alternatives. Graph-vs-rewrite compatibility is proved by Judge.
    let a_rewrite = a.mv.edits.iter().all(|e| matches!(e, Edit::Rewrite { .. } | Edit::Create { .. }));
    let b_rewrite = b.mv.edits.iter().all(|e| matches!(e, Edit::Rewrite { .. } | Edit::Create { .. }));
    if a_rewrite && b_rewrite {
        return if a.mv.aims.iter().any(|i| b.mv.aims.contains(i)) { Relation::Exclusive } else { Relation::Independent };
    }
    if (a_rewrite || b_rewrite)
        && a.mv.aims.iter().all(|i| !b.mv.aims.contains(i))
        && fa.decls.is_disjoint(&fb.decls)
        && fa.modules.is_disjoint(&fb.modules)
    {
        return Relation::Independent;
    }
    let findings = |s: &Scored| -> BTreeSet<usize> { s.clears.iter().chain(&s.touches).chain(&s.mv.aims).copied().collect() };
    let clusters = |s: &Scored| -> BTreeSet<usize> { s.mv.aims.iter().filter_map(|i| cluster_of.get(i)).flatten().copied().collect() };
    let shares = !fa.negative.is_disjoint(&fb.negative)
        || !fa.aggregates.is_disjoint(&fb.aggregates)
        || !fa.decls.is_disjoint(&fb.decls)
        || !fa.modules.is_disjoint(&fb.modules)
        || !findings(a).is_disjoint(&findings(b))
        || !clusters(a).is_disjoint(&clusters(b));
    if shares { Relation::Interacts } else { Relation::Independent }
}

/// Two edits of one text or one machine that cannot both be made.
fn overlap(x: &Edit, y: &Edit) -> bool {
    match (x, y) {
        (Edit::Rewrite { file: f, span: s, .. }, Edit::Rewrite { file: g, span: t, .. }) => f == g && s.start < t.end && t.start < s.end,
        (Edit::Create { path: p, .. }, Edit::Create { path: q, .. }) => p == q,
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
            Edit::Create { .. } => continue,
        }
        graph.push(edit.clone());
    }
    let only_graph = Move { edits: graph, ..scored.mv.clone() };
    footprint.modules = edited_modules(&start.board, &[&only_graph]).into_iter().filter(|&m| m < files).collect();
    footprint.files.extend(&footprint.modules);
    let findings = scored.clears.iter().chain(&scored.carries).chain(&scored.touches);
    footprint.files.extend(findings.filter_map(|&i| program.file(&cx.reported[i].finding.path)));
    for &file in &footprint.files {
        for (_, to, _) in program.imports.of(file) {
            footprint.reads.insert(to);
        }
        for import in &program.files[file].imports {
            footprint.negative.insert((file, import.specifier.clone()));
        }
        for &aim in &scored.mv.aims {
            footprint.aggregates.insert((file, cx.reported[aim].finding.rule.name()));
        }
    }
    footprint
}

impl RefactorDag {
    /// Keep the proofs for surviving proposals when the judge reorders them.
    /// A term is lost as a whole if any of its premises failed verification.
    pub(super) fn project(&self, order: &[usize]) -> Self {
        let remap: BTreeMap<_, _> = order.iter().enumerate().map(|(i, &old)| (old, i)).collect();
        let indices = |ids: &[usize]| ids.iter().filter_map(|i| remap.get(i).copied()).collect();
        let mut dag = Self::default();
        for (i, &old) in order.iter().enumerate() {
            let n = &self.nodes[old];
            let requirements =
                n.requirements.iter().filter_map(|term| term.iter().map(|id| remap.get(id).copied()).collect::<Option<Vec<_>>>()).collect();
            dag.nodes.push(DagNode {
                id: i,
                move_index: i,
                footprint: n.footprint.clone(),
                conflicts: indices(&n.conflicts),
                benefits_after: indices(&n.benefits_after),
                requirements,
                ..DagNode::default()
            });
        }
        dag.record(BTreeMap::new());
        dag
    }

    pub fn record(&mut self, providers: BTreeMap<usize, Vec<Vec<usize>>>) {
        for (id, mut terms) in providers {
            terms.append(&mut self.nodes[id].requirements);
            let mut minimal = minimal_terms(terms);
            if minimal.first().is_some_and(Vec::is_empty) {
                minimal.clear();
            }
            self.nodes[id].requirements = minimal;
        }
        for node in &mut self.nodes {
            node.requires = node.requirements.iter().flatten().copied().collect::<BTreeSet<_>>().into_iter().collect();
            node.unlocks.clear();
        }
        for id in 0..self.nodes.len() {
            for parent in self.nodes[id].requires.clone() {
                self.nodes[parent].unlocks.push(id);
            }
        }
        self.roots = self.nodes.iter().filter(|n| n.requirements.is_empty()).map(|n| n.id).collect();
    }
}
