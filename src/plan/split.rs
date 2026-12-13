//! `split-module`: a module's declarations cut into parts along single-entry regions of
//! their reference graph, merged and refined under a hard no-cycle check, and checked on the Board.

use super::board::ModuleId;
use super::{Board, Edit, Generator, Move, MoveKind, PlanCx, Proof, Step, legality};
use crate::finding::MODULE_ANCHOR;
use crate::model::{DeclId, DeclKind, Init, Program, Use};
use crate::rules::module_cycle;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};

pub struct SplitModule;

/// The rules about a whole module that a split answers.
const RULES: [&str; 3] = ["god-module", "low-cohesion-module", "hub-module"];
/// A split that takes its module out of a runtime cycle, or shrinks the cycle, answers this one too.
const CYCLE: &str = "module-cycle";
const NONE: usize = usize::MAX;

impl Generator for SplitModule {
    fn on(&self, board: &Board, cx: &PlanCx) -> Vec<Move> {
        self.generate(board, cx, None)
    }

    fn on_line(&self, board: &Board, cx: &PlanCx, line: &super::search::Continuation) -> Vec<Move> {
        self.generate(board, cx, Some(line))
    }
}

impl SplitModule {
    fn generate(&self, board: &Board, cx: &PlanCx, line: Option<&super::search::Continuation>) -> Vec<Move> {
        let program = board.program();
        let mut aims: BTreeMap<ModuleId, Vec<usize>> = BTreeMap::new();
        let mut cycle_aims: BTreeMap<ModuleId, Vec<usize>> = BTreeMap::new();
        for (index, reported) in cx.reported.iter().enumerate() {
            let finding = &reported.finding;
            let Some(file) = program.file(&finding.path).filter(|_| finding.anchor == MODULE_ANCHOR) else { continue };
            match finding.rule.name() {
                CYCLE => cycle_aims.entry(file).or_default().push(index),
                rule if RULES.contains(&rule) => aims.entry(file).or_default().push(index),
                _ => {}
            }
        }
        let initial;
        let components = if let Some(line) = line {
            line.cycles
        } else {
            initial = board.components();
            &initial
        };
        let cyclic = components.iter().flatten().filter(|m| **m < program.files.len());
        let modules: BTreeSet<ModuleId> = aims.keys().chain(cyclic).copied().collect();
        if modules.is_empty() {
            return Vec::new();
        }
        let reexported = reexported(program);
        let mut moves = Vec::new();
        for module in modules {
            let component = components.iter().find(|c| c.contains(&module)).map_or(&[][..], Vec::as_slice);
            // Every part other than the retained one is a fresh module.
            // A split can therefore only interact at its source or by aim.
            if let Some(line) = line {
                let mut possible =
                    aims.get(&module).into_iter().flatten().chain(component.iter().filter_map(|m| cycle_aims.get(m)).flatten());
                if !line.modules.contains(&module) && !possible.any(|&i| line.related(i)) {
                    continue;
                }
            }
            for split in splits(board, module, component, &reexported) {
                let mut move_aims = aims.get(&module).cloned().unwrap_or_default();
                if !component.is_empty() {
                    let around: BTreeSet<ModuleId> = component.iter().copied().chain(split.modules(module)).collect();
                    let around: Vec<ModuleId> = around.into_iter().collect();
                    let left: usize = applied(board, &split.edits).components_among(&around).iter().map(Vec::len).sum();
                    if left < component.len() {
                        move_aims.extend(component.iter().filter_map(|m| cycle_aims.get(m)).flatten());
                    }
                }
                if !move_aims.is_empty() {
                    move_aims.sort_unstable();
                    moves.push(split.into_move(board, module, move_aims));
                }
            }
        }
        moves
    }
}

/// The declarations some file re-exports.
fn reexported(program: &Program) -> BTreeSet<DeclId> {
    program.symbols.file_uses.iter().flatten().filter_map(|u| u.target).collect()
}

/// A module's declarations, by local index, and the references among them.
struct Graph {
    ids: Vec<DeclId>,
    lines: Vec<u32>,
    /// Per declaration, what it references in the module, once per target.
    refs: Vec<Vec<Ref>>,
    /// Types, enums and inert constants that reference only leaves: placed after the parts are cut.
    leaf: Vec<bool>,
    /// Bare statements, and the exports of a module loaded from outside the program, stay where they are.
    pinned: Vec<bool>,
    /// A `let` the module reassigns or mutates: an import of it could not be assigned.
    state: Vec<bool>,
    exported: Vec<bool>,
    /// Some other module uses it.
    imported: Vec<bool>,
    /// Loads, or is loaded by, another module of the runtime cycle the module is in.
    to_cycle: Vec<bool>,
    from_cycle: Vec<bool>,
    /// Other declarations of the same name: overloads, and a type and a value merged under one name.
    twins: Vec<Vec<usize>>,
}

#[derive(Clone, Copy)]
struct Ref {
    to: usize,
    value: bool,
    /// It reads code that runs at load, or a `let`, while its module loads: it stays beside it.
    load_order: bool,
}

fn graph(board: &Board, module: ModuleId, component: &[ModuleId], reexported: &BTreeSet<DeclId>) -> Graph {
    let program = board.program();
    let symbols = &program.symbols;
    let ids = board.members(module);
    let local: BTreeMap<DeclId, usize> = ids.iter().enumerate().map(|(i, d)| (*d, i)).collect();
    let n = ids.len();
    let cycle: BTreeSet<ModuleId> = component.iter().copied().filter(|m| *m != module).collect();
    let decl_of = |d: DeclId| {
        let (file, index) = symbols.decls[d];
        &program.files[file].decls[index]
    };
    let reexported_in_cycle: BTreeSet<DeclId> = cycle
        .iter()
        .flat_map(|m| symbols.file_uses.get(*m).into_iter().flatten().map(move |u| (*m, u)))
        .filter(|(m, u)| board.loads(None, *m, *m, u) == Some(module))
        .filter_map(|(_, u)| u.target)
        .collect();
    let mut g = Graph {
        ids: Vec::new(),
        lines: Vec::with_capacity(n),
        refs: Vec::with_capacity(n),
        leaf: Vec::with_capacity(n),
        pinned: Vec::with_capacity(n),
        state: Vec::with_capacity(n),
        exported: Vec::with_capacity(n),
        imported: Vec::with_capacity(n),
        to_cycle: Vec::with_capacity(n),
        from_cycle: Vec::with_capacity(n),
        twins: vec![Vec::new(); n],
    };
    let mut named: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (i, id) in ids.iter().enumerate() {
        let (file, index) = symbols.decls[*id];
        let facts = &program.files[file];
        let decl = &facts.decls[index];
        g.lines.push(board.lines(*id));
        let mut refs: BTreeMap<usize, Ref> = BTreeMap::new();
        for u in &symbols.uses[*id] {
            let Some(target) = u.target else { continue };
            let Some(&to) = local.get(&target).filter(|to| **to != i) else { continue };
            let r = refs.entry(to).or_insert(Ref { to, value: false, load_order: false });
            r.value |= u.value;
            r.load_order |= legality::load_order_blocks(decl_of(target), u);
        }
        g.refs.push(refs.into_values().collect());
        let exported = !decl.exports.is_empty();
        let pinned = decl.kind == DeclKind::Statement || (exported && program.roots.contains(&module));
        let to_cycle = symbols.uses[*id].iter().any(|u| board.loads(Some(*id), file, module, u).is_some_and(|to| cycle.contains(&to)));
        let loaded_by_cycle = |user: &DeclId| {
            let (from, file) = (board.home(*user), symbols.decls[*user].0);
            let loads = |u: &Use| u.target == Some(*id) && board.loads(Some(*user), file, from, u) == Some(module);
            cycle.contains(&from) && symbols.uses[*user].iter().any(loads)
        };
        g.pinned.push(pinned);
        let inert = matches!(decl.kind, DeclKind::Type | DeclKind::Enum)
            || (decl.kind == DeclKind::Const && decl.init == Init::Inert && decl.function.is_none());
        g.leaf.push(inert && !pinned && !to_cycle);
        g.state.push(decl.kind == DeclKind::Let && facts.module_state_slots.iter().any(|s| decl.names.contains(&s.name)));
        g.exported.push(exported);
        g.imported.push(symbols.users[*id].iter().any(|u| board.home(*u) != module) || reexported.contains(id));
        g.to_cycle.push(to_cycle);
        g.from_cycle.push(symbols.users[*id].iter().any(loaded_by_cycle) || reexported_in_cycle.contains(id));
        for name in &decl.names {
            named.entry(name).or_default().push(i);
        }
    }
    for same in named.values().filter(|same| same.len() > 1) {
        for i in same {
            g.twins[*i].extend(same.iter().filter(|j| *j != i));
        }
    }
    g.ids = ids;
    while let Some(i) =
        (0..n).find(|i| g.leaf[*i] && g.refs[*i].iter().map(|r| r.to).chain(g.twins[*i].iter().copied()).any(|j| !g.leaf[j]))
    {
        g.leaf[i] = false;
    }
    g
}

/// The declarations that move together, leaves aside, and the references between them.
struct Blocks {
    members: Vec<Vec<usize>>,
    lines: Vec<u32>,
    pinned: Vec<bool>,
    /// Exported, used from another module, or used by no other block.
    entry: Vec<bool>,
    /// Per block, the blocks it references: how many references, and whether one is a value.
    edges: Vec<BTreeMap<usize, (u32, bool)>>,
    /// Per block, the references to and from each other block.
    shared: Vec<BTreeMap<usize, u32>>,
    /// Per block, whether it loads, or is loaded by, the rest of the module's runtime cycle.
    to_cycle: Vec<bool>,
    from_cycle: Vec<bool>,
    /// The block whose part stays in the cycle: the rest of the cycle reaches it and it reaches the rest.
    knot: Option<usize>,
}

/// A block is a runtime reference cycle plus what must stay beside it: a reassigned `let` with every
/// reader, an ordered declaration with its readers at load, its twins, and all pinned declarations
/// together. The rest of the module's runtime cycle is one more node, so whatever both loads it and
/// is loaded by it forms one block, the knot.
fn blocks(g: &Graph) -> Blocks {
    let n = g.ids.len();
    let rest = n;
    let mut glued: Vec<Vec<usize>> = vec![Vec::new(); n + 1];
    let mut last_pinned: Option<usize> = None;
    for i in (0..n).filter(|i| !g.leaf[*i]) {
        for r in g.refs[i].iter().filter(|r| !g.leaf[r.to]) {
            if r.value {
                glued[i].push(r.to);
            }
            if (g.state[r.to] && r.value) || r.load_order || (g.pinned[i] && r.value && !g.imported[r.to]) {
                glued[r.to].push(i);
            }
        }
        glued[i].extend(&g.twins[i]);
        if g.pinned[i] {
            if let Some(previous) = last_pinned {
                glued[previous].push(i);
                glued[i].push(previous);
            }
            last_pinned = Some(i);
        }
        if g.to_cycle[i] {
            glued[i].push(rest);
        }
        if g.from_cycle[i] {
            glued[rest].push(i);
        }
    }
    let mut knot = Vec::new();
    let mut members: Vec<Vec<usize>> = Vec::new();
    for mut component in module_cycle::components(&glued, |e| *e) {
        if component.contains(&rest) {
            component.retain(|i| *i != rest);
            knot.clone_from(&component);
        }
        if component.first().is_some_and(|i| !g.leaf[*i]) {
            component.sort_unstable();
            members.push(component);
        }
    }
    members.sort_unstable();
    knot.sort_unstable();
    let knot = members.iter().position(|b| !knot.is_empty() && *b == knot);
    let mut of = vec![NONE; n];
    for (b, block) in members.iter().enumerate() {
        for d in block {
            of[*d] = b;
        }
    }
    let k = members.len();
    let mut edges: Vec<BTreeMap<usize, (u32, bool)>> = vec![BTreeMap::new(); k];
    let mut shared: Vec<BTreeMap<usize, u32>> = vec![BTreeMap::new(); k];
    let mut used = vec![false; k];
    for i in (0..n).filter(|i| !g.leaf[*i]) {
        for r in g.refs[i].iter().filter(|r| !g.leaf[r.to] && of[r.to] != of[i]) {
            let (from, to) = (of[i], of[r.to]);
            let edge = edges[from].entry(to).or_default();
            edge.0 += 1;
            edge.1 |= r.value;
            *shared[from].entry(to).or_default() += 1;
            *shared[to].entry(from).or_default() += 1;
            used[to] = true;
        }
    }
    let lines = members.iter().map(|b| b.iter().map(|d| g.lines[*d]).sum()).collect();
    let pinned = members.iter().map(|b| b.iter().any(|d| g.pinned[*d])).collect();
    let entry = members.iter().enumerate().map(|(b, m)| !used[b] || m.iter().any(|d| g.exported[*d] || g.imported[*d])).collect();
    let to_cycle = members.iter().map(|b| b.iter().any(|d| g.to_cycle[*d])).collect();
    let from_cycle = members.iter().map(|b| b.iter().any(|d| g.from_cycle[*d])).collect();
    Blocks { members, lines, pinned, entry, edges, shared, to_cycle, from_cycle, knot }
}

/// The units: each child of a virtual root over the entries in the dominator tree, with its subtree.
/// A unit above the largest share is opened into its entry and its children's subtrees, and units
/// in a runtime cycle, with each other or through the rest of the module's cycle, are merged, so the
/// quotient is acyclic. Per block, its unit.
fn units(b: &mut Blocks) -> Vec<usize> {
    let n = b.members.len();
    let root = n;
    let mut succ: Vec<Vec<usize>> = b.edges.iter().map(|e| e.keys().copied().collect()).collect();
    succ.push(Vec::new());
    let mut entry = b.entry.clone();
    loop {
        succ[root] = (0..n).filter(|x| entry[*x]).collect();
        let mut seen = vec![false; n + 1];
        for x in postorder(&succ, root) {
            seen[x] = true;
        }
        match (0..n).find(|x| !seen[*x]) {
            Some(x) => entry[x] = true,
            None => break,
        }
    }
    let idom = idoms(&succ, root);
    let mut children: Vec<Vec<usize>> = vec![Vec::new(); n + 1];
    for x in 0..n {
        children[idom[x]].push(x);
    }
    let subtree = |head: usize| {
        let mut out = vec![head];
        let mut i = 0;
        while i < out.len() {
            out.extend(&children[out[i]]);
            i += 1;
        }
        out
    };
    let units: Vec<Vec<usize>> = children[root].iter().map(|c| subtree(*c)).collect();
    let mut part = vec![0; n];
    for (u, unit) in units.iter().enumerate() {
        for x in unit {
            part[*x] = u;
        }
    }
    let k = units.len();
    let quotient: Vec<Vec<usize>> = quotient(b, &part, k).into_iter().map(|s| s.into_iter().collect()).collect();
    for mut component in module_cycle::components(&quotient, |e| *e) {
        let rest = component.contains(&k);
        component.retain(|u| *u != k);
        let Some(first) = component.iter().copied().min() else { continue };
        for p in &mut part {
            if component.contains(p) {
                *p = first;
            }
        }
        if rest && b.knot.is_none() {
            b.knot = part.iter().position(|p| *p == first);
        }
    }
    compact(&mut part);
    part
}

/// The nodes reachable from `root`, each after everything it reaches first.
fn postorder(succ: &[Vec<usize>], root: usize) -> Vec<usize> {
    let mut seen = vec![false; succ.len()];
    let mut out = Vec::with_capacity(succ.len());
    let mut stack = vec![(root, 0)];
    seen[root] = true;
    while let Some(top) = stack.last_mut() {
        let (node, next) = *top;
        match succ[node].get(next) {
            Some(&to) => {
                top.1 += 1;
                if !seen[to] {
                    seen[to] = true;
                    stack.push((to, 0));
                }
            }
            None => {
                out.push(node);
                stack.pop();
            }
        }
    }
    out
}

/// Immediate dominators by Cooper, Harvey and Kennedy's iteration; every node is reachable from `root`.
fn idoms(succ: &[Vec<usize>], root: usize) -> Vec<usize> {
    let order = postorder(succ, root);
    let mut rank = vec![0; succ.len()];
    for (i, node) in order.iter().enumerate() {
        rank[*node] = i;
    }
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); succ.len()];
    for (from, out) in succ.iter().enumerate() {
        for to in out {
            preds[*to].push(from);
        }
    }
    let mut idom = vec![NONE; succ.len()];
    idom[root] = root;
    let mut changed = true;
    while changed {
        changed = false;
        for &node in order.iter().rev().filter(|n| **n != root) {
            let mut new = NONE;
            for &p in preds[node].iter().filter(|p| idom[**p] != NONE) {
                new = if new == NONE { p } else { intersect(&idom, &rank, p, new) };
            }
            if idom[node] != new {
                idom[node] = new;
                changed = true;
            }
        }
    }
    idom
}

fn intersect(idom: &[usize], rank: &[usize], mut a: usize, mut b: usize) -> usize {
    while a != b {
        while rank[a] < rank[b] {
            a = idom[a];
        }
        while rank[b] < rank[a] {
            b = idom[b];
        }
    }
    a
}

/// Renumbers the parts by first appearance; the count.
fn compact(part: &mut [usize]) -> usize {
    let mut ids: BTreeMap<usize, usize> = BTreeMap::new();
    for p in part.iter_mut() {
        let next = ids.len();
        *p = *ids.entry(*p).or_insert(next);
    }
    ids.len()
}

/// Per part, the parts its blocks reference as a value; one more node, last, stands for the rest of
/// the module's runtime cycle, or is empty when the knot's part stands for it.
fn quotient(b: &Blocks, part: &[usize], k: usize) -> Vec<BTreeSet<usize>> {
    let rest = b.knot.map_or(k, |x| part[x]);
    let mut out = vec![BTreeSet::new(); k + 1];
    for (from, edges) in b.edges.iter().enumerate() {
        for (to, (_, value)) in edges {
            if *value && part[from] != part[*to] {
                out[part[from]].insert(part[*to]);
            }
        }
        if b.to_cycle[from] && part[from] != rest {
            out[part[from]].insert(rest);
        }
        if b.from_cycle[from] && part[from] != rest {
            out[rest].insert(part[from]);
        }
    }
    out
}

fn acyclic(edges: &[BTreeSet<usize>]) -> bool {
    let mut incoming = vec![0; edges.len()];
    for to in edges.iter().flatten() {
        incoming[*to] += 1;
    }
    let mut ready: Vec<usize> = (0..edges.len()).filter(|x| incoming[*x] == 0).collect();
    let mut done = 0;
    while let Some(x) = ready.pop() {
        done += 1;
        for to in &edges[x] {
            incoming[*to] -= 1;
            if incoming[*to] == 0 {
                ready.push(*to);
            }
        }
    }
    done == edges.len()
}

/// `edges` with `from` contracted into `into`.
fn contracted(edges: &[BTreeSet<usize>], from: usize, into: usize) -> Vec<BTreeSet<usize>> {
    let map = |x: usize| if x == from { into } else { x };
    let mut out = vec![BTreeSet::new(); edges.len()];
    for (x, tos) in edges.iter().enumerate() {
        out[map(x)].extend(tos.iter().map(|t| map(*t)).filter(|t| *t != map(x)));
    }
    out
}

fn reaches(edges: &[BTreeSet<usize>], from: usize, to: usize) -> bool {
    let mut seen = vec![false; edges.len()];
    let mut stack = vec![from];
    while let Some(x) = stack.pop() {
        for next in &edges[x] {
            if *next == to {
                return true;
            }
            if !seen[*next] {
                seen[*next] = true;
                stack.push(*next);
            }
        }
    }
    false
}

/// The order in which a small part picks the neighbour it joins.
#[derive(Clone, Copy)]
enum Start {
    /// The neighbour it shares the most references with.
    Shared,
    /// The smallest neighbour.
    Size,
    /// The neighbour on the nearest layer of the runtime order.
    Layer,
}

/// Attach private parts to a consumer without introducing a runtime cycle.
fn merge(b: &Blocks, mut part: Vec<usize>, start: Start) -> Vec<usize> {
    loop {
        let k = compact(&mut part);
        if k <= 1 {
            return part;
        }
        let mut lines = vec![0u32; k];
        let mut shared = vec![BTreeMap::<usize, u32>::new(); k];
        for (x, p) in part.iter().enumerate() {
            lines[*p] += b.lines[x];
            for (y, count) in &b.shared[x] {
                if part[*y] != *p {
                    *shared[*p].entry(part[*y]).or_default() += count;
                }
            }
        }
        let q = quotient(b, &part, k);
        let layer = layers(&q);
        let mut small: Vec<usize> =
            (0..k).filter(|p| !part.iter().enumerate().any(|(i, id)| id == p && (b.entry[i] || b.pinned[i]))).collect();
        small.sort_by_key(|p| (lines[*p], *p));
        let partner = |u: usize| {
            let key = |v: usize| {
                let (fewer, size) = (u32::MAX - shared[u][&v], lines[v]);
                match start {
                    Start::Shared => (fewer as usize, size as usize, v),
                    Start::Size => (size as usize, fewer as usize, v),
                    Start::Layer => (layer[u].abs_diff(layer[v]), fewer as usize, v),
                }
            };
            let mut neighbours: Vec<usize> = shared[u].keys().copied().collect();
            neighbours.sort_by_key(|v| key(*v));
            neighbours.into_iter().find(|v| acyclic(&contracted(&q, *v, u))).or_else(|| {
                let apart = (0..k).filter(|v| *v != u && !reaches(&q, u, *v) && !reaches(&q, *v, u));
                apart.min_by_key(|v| (lines[*v], *v))
            })
        };
        let Some((u, v)) = small.iter().find_map(|u| partner(*u).map(|v| (*u, v))) else { return part };
        for p in &mut part {
            if *p == v {
                *p = u;
            }
        }
    }
}

/// Per part, its longest path from a part nothing references.
fn layers(edges: &[BTreeSet<usize>]) -> Vec<usize> {
    let mut layer = vec![0; edges.len()];
    for _ in 0..edges.len() {
        let mut changed = false;
        for (x, tos) in edges.iter().enumerate() {
            for to in tos {
                if layer[*to] < layer[x] + 1 {
                    layer[*to] = layer[x] + 1;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    layer
}

/// Fiduccia–Mattheyses passes, one block at a time: a block moves to the part it shares more
/// references with than its own, when its part keeps `min` lines and no runtime cycle closes.
fn refine(b: &Blocks, part: &mut [usize], min: u32) {
    let k = part.iter().max().map_or(0, |p| p + 1);
    let mut lines = vec![0u32; k];
    for (x, p) in part.iter().enumerate() {
        lines[*p] += b.lines[x];
    }
    loop {
        let mut moved = false;
        for x in 0..part.len() {
            let from = part[x];
            if b.pinned[x] || lines[from] < min + b.lines[x] {
                continue;
            }
            let mut into: BTreeMap<usize, u32> = BTreeMap::new();
            for (y, count) in &b.shared[x] {
                *into.entry(part[*y]).or_default() += count;
            }
            let own = into.get(&from).copied().unwrap_or(0);
            // A tie moves toward balance: the block references both parts alike and the two end closer in size.
            let better = |p: usize, count: u32| count > own || (count == own && count > 0 && lines[p] + b.lines[x] < lines[from]);
            let best =
                into.iter().filter(|(p, count)| **p != from && better(**p, **count)).max_by_key(|(p, count)| (**count, Reverse(**p)));
            let Some((&to, _)) = best else { continue };
            part[x] = to;
            if acyclic(&quotient(b, part, k)) {
                lines[from] -= b.lines[x];
                lines[to] += b.lines[x];
                moved = true;
            } else {
                part[x] = from;
            }
        }
        if !moved {
            break;
        }
    }
}

/// A module cut into parts, its leaves placed.
struct Cut {
    /// Local declaration indexes per part, in source order; the shared leaves last.
    parts: Vec<Vec<usize>>,
    lines: Vec<u32>,
    /// The part that stays in the module.
    kept: usize,
    shared: Option<usize>,
    /// Declarations another part references, in source order; the shared leaves aside.
    crossing: Vec<usize>,
}

impl Cut {
    /// Order proposals by the largest part plus an import and its separator
    /// on each side of a new boundary. Keep both layouts for the linked judge.
    fn rank(&self) -> (usize, usize, &[Vec<usize>]) {
        let longest = self.lines.iter().copied().max().unwrap_or(0) as usize;
        (longest + 4 * self.parts.len(), self.crossing.len(), &self.parts)
    }
}

/// Place the leaves and reject a mere relocation into private satellites.
/// Consider sharing them separately as well as attaching them to a safe host.
fn finish(g: &Graph, b: &Blocks, part: &[usize], total: u32, min: u32, attach: bool) -> Option<Cut> {
    let n = g.ids.len();
    let k = part.iter().max().map_or(0, |p| p + 1);
    let mut of = vec![NONE; n];
    let mut lines = vec![0u32; k + 1];
    for (x, block) in b.members.iter().enumerate() {
        for d in block {
            of[*d] = part[x];
        }
        lines[part[x]] += b.lines[x];
    }
    let kept = match (0..b.members.len()).find(|x| b.pinned[*x]) {
        Some(x) => part[x],
        None => (0..k).max_by_key(|p| (lines[*p], Reverse(*p)))?,
    };
    let shared = k;
    let mut users: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (i, refs) in g.refs.iter().enumerate() {
        for r in refs {
            users[r.to].push(i);
        }
    }
    let among_leaves: Vec<Vec<usize>> =
        (0..n).map(|i| if g.leaf[i] { g.refs[i].iter().map(|r| r.to).collect() } else { Vec::new() }).collect();
    // Tarjan yields what is referenced first, so in reverse every user is placed before what it uses.
    for group in module_cycle::components(&among_leaves, |e| *e).into_iter().rev().filter(|c| g.leaf[c[0]]) {
        let mut parts: BTreeSet<usize> = group.iter().flat_map(|l| &users[*l]).filter(|u| !group.contains(u)).map(|u| of[*u]).collect();
        if group.iter().any(|l| g.from_cycle[*l]) {
            // The rest of the cycle loads it: only the knot's part or the shared leaves are safe homes.
            parts.insert(b.knot.map_or(shared, |x| part[x]));
        }
        let to = match parts.len() {
            0 => kept,
            1 => parts.into_iter().next().unwrap_or(kept),
            _ => shared,
        };
        for l in &group {
            of[*l] = to;
            lines[to] += g.lines[*l];
        }
    }
    if attach && lines[shared] > 0 {
        let rest = b.knot.map_or(k + 1, |x| part[x]);
        let mut edges = vec![BTreeSet::new(); k + 2];
        for (i, refs) in g.refs.iter().enumerate() {
            edges[of[i]].extend(refs.iter().filter(|r| r.value && of[r.to] != of[i]).map(|r| of[r.to]));
            if g.to_cycle[i] && of[i] != rest {
                edges[of[i]].insert(rest);
            }
            if g.from_cycle[i] && of[i] != rest {
                edges[rest].insert(of[i]);
            }
        }
        if let Some(host) = std::iter::once(kept).chain(0..k).find(|p| acyclic(&contracted(&edges, shared, *p))) {
            for p in &mut of {
                if *p == shared {
                    *p = host;
                }
            }
            lines[host] += lines[shared];
            lines[shared] = 0;
        }
    }
    let count = lines.iter().filter(|l| **l > 0).count();
    let small = (0..k).any(|p| lines[p] < min);
    if count < 2 || small {
        return None;
    }
    // The audit's members: the kept part, and each new part that no other module imports and only members import.
    let mut members = BTreeSet::from([kept]);
    let mut grew = true;
    while grew {
        grew = false;
        for (p, size) in lines.iter().enumerate() {
            let outside =
                (0..n).any(|i| of[i] == p && (g.imported[i] || users[i].iter().any(|u| of[*u] != p && !members.contains(&of[*u]))));
            if *size > 0 && !outside && members.insert(p) {
                grew = true;
            }
        }
    }
    if legality::relocates(members.iter().map(|p| lines[*p]).sum(), total) {
        return None;
    }
    let mut order: Vec<usize> = (0..k).collect();
    order.sort_by_key(|p| (0..n).find(|i| of[*i] == *p));
    order.push(shared);
    order.retain(|p| lines[*p] > 0);
    let index = |p: usize| order.iter().position(|q| *q == p);
    Some(Cut {
        parts: order.iter().map(|p| (0..n).filter(|i| of[*i] == *p).collect()).collect(),
        lines: order.iter().map(|p| lines[*p]).collect(),
        kept: index(kept)?,
        shared: index(shared),
        crossing: (0..n).filter(|t| of[*t] != shared && users[*t].iter().any(|u| of[*u] != of[*t])).collect(),
    })
}

/// Keep distinct cuts. The cheapest local cut may conflict with a caller
/// rewrite or fail validation, while another partition still works.
fn splits(board: &Board, module: ModuleId, component: &[ModuleId], reexported: &BTreeSet<DeclId>) -> Vec<Split> {
    let graph = std::sync::Arc::new(graph(board, module, component, reexported));
    let total: u32 = graph.lines.iter().sum();
    let mut b = blocks(&graph);
    if b.members.len() < 2 {
        return Vec::new();
    }
    let units = units(&mut b);
    let mut cuts = Vec::new();
    for start in [Start::Shared, Start::Size, Start::Layer] {
        let mut part = merge(&b, units.clone(), start);
        refine(&b, &mut part, 1);
        for attach in [true, false] {
            cuts.extend(finish(&graph, &b, &part, total, 1, attach));
        }
    }
    cuts.sort_by(|a, b| a.rank().cmp(&b.rank()));
    cuts.dedup_by(|a, b| a.parts == b.parts && a.kept == b.kept);
    cuts.into_iter()
        .map(|cut| {
            let edits = edits(board, module, &graph, &cut);
            Split { graph: graph.clone(), cut, edits }
        })
        .collect()
}

/// Every part but the kept one goes to a new module, in order.
fn edits(board: &Board, module: ModuleId, g: &Graph, cut: &Cut) -> Vec<Edit> {
    let others = cut.parts.iter().enumerate().filter(|(p, _)| *p != cut.kept).map(|(_, part)| part);
    let decls = |part: &Vec<usize>| part.iter().map(|i| g.ids[*i]).collect();
    others.enumerate().map(|(n, part)| Edit::Move { decls: decls(part), from: module, to: board.modules() + n }).collect()
}

fn applied<'p>(board: &Board<'p>, edits: &[Edit]) -> Board<'p> {
    let mut after = board.clone();
    for edit in edits {
        after.apply(edit.clone());
    }
    after
}

/// A split of one module, checked on the Board.
struct Split {
    graph: std::sync::Arc<Graph>,
    cut: Cut,
    edits: Vec<Edit>,
}

impl Split {
    /// The module and the modules the split creates.
    fn modules(&self, module: ModuleId) -> Vec<ModuleId> {
        let created = self.edits.iter().filter_map(|e| if let Edit::Move { to, .. } = e { Some(*to) } else { None });
        std::iter::once(module).chain(created).collect()
    }

    fn into_move(self, board: &Board, module: ModuleId, aims: Vec<usize>) -> Move {
        let program = board.program();
        let (g, cut) = (&self.graph, &self.cut);
        let file = program.files.get(module).map_or("the module", |f| f.path.file_name());
        let decl = |i: usize| {
            let (file, index) = program.symbols.decls[g.ids[i]];
            (file, &program.files[file].decls[index])
        };
        let names = |decls: &[usize]| {
            let mut names: Vec<String> = Vec::new();
            for name in decls.iter().flat_map(|i| decl(*i).1.names.iter().map(|n| format!("`{n}`"))) {
                if !names.contains(&name) {
                    names.push(name);
                }
            }
            names.join(", ")
        };
        let mut steps = Vec::new();
        for (p, part) in cut.parts.iter().enumerate() {
            let (listed, lines) = (names(part), cut.lines[p]);
            let text = if p == cut.kept {
                let statements = match part.iter().filter(|i| decl(**i).1.kind == DeclKind::Statement).count() {
                    0 => String::new(),
                    1 => " and its top-level statement".to_string(),
                    n => format!(" and its {n} top-level statements"),
                };
                format!("keep {listed}{statements} in {file} ({lines} lines)")
            } else if Some(p) == cut.shared {
                format!("move {listed}, which several parts use, into a new module of shared declarations ({lines} lines)")
            } else {
                let entries = part.iter().copied().filter(|i| g.imported[*i] || g.exported[*i]);
                let label = entries.max_by_key(|i| (g.lines[*i], Reverse(*i))).unwrap_or(part[0]);
                let label = decl(label).1.names.first().map_or("", String::as_str);
                format!("move {listed} into a new module beside {file} named for `{label}` ({lines} lines)")
            };
            let (first_file, first) = decl(part[0]);
            steps.push(Step { text, at: Some((first_file, first.span)) });
        }
        if !cut.crossing.is_empty() {
            let mut text = format!("the parts import {} from each other", names(&cut.crossing));
            let private: Vec<usize> = cut.crossing.iter().copied().filter(|i| !g.exported[*i]).collect();
            if !private.is_empty() {
                text.push_str(&format!("; export {} where each now lives", names(&private)));
            }
            steps.push(Step { text, at: None });
        }
        let proof = Proof::Split {
            parts: cut.parts.len(),
            largest_lines: cut.lines.iter().copied().max().unwrap_or(0),
            crossing_names: cut.crossing.len(),
        };
        Move { kind: MoveKind::SplitModule, edits: self.edits, aims, proof, steps, text: None }
    }
}

#[cfg(test)]
mod tests {
    use super::{Blocks, Board, Edit, Split, applied, blocks, graph, reexported, refine, splits};
    use crate::config::{Filters, Policy};
    use crate::model::{Program, RepoPath};
    use crate::snapshot::Snapshot;
    use std::collections::BTreeMap;

    const PACKAGE: (&str, &str) =
        ("package.json", "{ \"name\": \"app\", \"private\": true, \"type\": \"module\", \"main\": \"src/main.ts\" }\n");

    fn program(files: &[(&str, &str)]) -> Program {
        let files: Vec<(&str, &str)> = std::iter::once(PACKAGE).chain(files.iter().copied()).collect();
        let snapshot = Snapshot::from_texts(&files);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        crate::program::analyze(&snapshot, &policy).unwrap().program
    }

    /// A function of `lines` lines whose body calls `calls`.
    fn function(name: &str, exported: bool, calls: &[&str], lines: usize) -> String {
        let mut text = format!("{}function {name}() {{\n", if exported { "export " } else { "" });
        for call in calls {
            text.push_str(&format!("  {call}()\n"));
        }
        for _ in calls.len() + 2..lines {
            text.push_str("  void 0\n");
        }
        text.push_str("}\n");
        text
    }

    fn module(path: &str, program: &Program) -> usize {
        program.file(&RepoPath::new(path)).unwrap()
    }

    /// The best split of `path`, after checking its parts load each other in no cycle on the Board.
    fn split_of(board: &Board, path: &str) -> Option<Split> {
        let program = board.program();
        let module = module(path, program);
        let component = board.components().into_iter().find(|c| c.contains(&module)).unwrap_or_default();
        let split = splits(board, module, &component, &reexported(program)).into_iter().next()?;
        assert!(applied(board, &split.edits).components_among(&split.modules(module)).is_empty(), "the parts load each other");
        Some(split)
    }

    /// Each part's declarations by name, in source order; a statement as `;`.
    fn parts(board: &Board, split: &Split) -> Vec<Vec<String>> {
        let program = board.program();
        let name = |i: &usize| {
            let (file, index) = program.symbols.decls[split.graph.ids[*i]];
            program.files[file].decls[index].names.first().cloned().unwrap_or_else(|| ";".to_string())
        };
        split.cut.parts.iter().map(|part| part.iter().map(name).collect()).collect()
    }

    #[test]
    fn every_independent_entry_has_a_part() {
        for (groups, expected) in [(2, 2), (3, 3), (4, 4), (7, 7), (9, 9)] {
            let mut big = String::new();
            let mut main = String::new();
            for g in 0..groups {
                big.push_str(&function(&format!("e{g}"), true, &[&format!("h{g}")], 60));
                big.push_str(&function(&format!("h{g}"), false, &[], 30));
                main.push_str(&format!("import {{ e{g} }} from './big'\ne{g}()\n"));
            }
            let program = program(&[("src/main.ts", &main), ("src/big.ts", &big)]);
            let board = Board::new(&program);
            let split = split_of(&board, "src/big.ts").unwrap();
            assert_eq!(split.cut.parts.len(), expected, "{groups} groups");
            if groups <= 4 {
                let each: Vec<Vec<String>> = (0..groups).map(|g| vec![format!("e{g}"), format!("h{g}")]).collect();
                assert_eq!((parts(&board, &split), split.cut.crossing.len()), (each, 0));
            }
        }
    }

    const MAIN: &str = "import { a, b, c } from './big'\na(); b(); c()\n";

    #[test]
    fn mutually_recursive_declarations_form_one_block_and_share_a_part() {
        let big = [function("a", true, &["b"], 60), function("b", true, &["a"], 60), function("c", true, &[], 60)].concat();
        let program = program(&[("src/main.ts", MAIN), ("src/big.ts", &big)]);
        let board = Board::new(&program);
        let g = graph(&board, module("src/big.ts", &program), &[], &reexported(&program));
        assert_eq!(blocks(&g).members, [vec![0, 1], vec![2]]);
        let split = split_of(&board, "src/big.ts").unwrap();
        assert_eq!(parts(&board, &split), [vec!["a", "b"], vec!["c"]]);
    }

    #[test]
    fn overloads_stay_with_their_implementation() {
        let big = format!(
            "{}export function a(x: string): string\nexport function a(x: number): number\n{}",
            function("b", true, &[], 60),
            function("a", true, &[], 60).replace("a()", "a(x: any)")
        );
        let program = program(&[("src/main.ts", "import { a, b } from './big'\na(1); b()\n"), ("src/big.ts", &big)]);
        let board = Board::new(&program);
        let split = split_of(&board, "src/big.ts").unwrap();
        assert_eq!(parts(&board, &split), [vec!["b"], vec!["a", "a", "a"]]);
    }

    #[test]
    fn a_reassigned_let_and_a_value_read_at_load_stay_beside_their_users() {
        let mut inc = function("inc", true, &[], 60);
        inc = inc.replacen("  void 0", "  count++", 1);
        let mut read = function("read", true, &[], 60);
        read = read.replacen("  void 0", "  void count", 1);
        let big = format!(
            "let count = 0\n{inc}{read}export const config = load()\nexport const derived = config.name\n{}{}{}",
            function("useConfig", true, &["helper"], 60).replacen("  void 0", "  void config", 1),
            function("helper", false, &[], 30).replacen("  void 0", "  void config", 1),
            function("useDerived", true, &[], 60).replacen("  void 0", "  void derived", 1),
        );
        let main = "import { inc, read, useConfig, useDerived } from './big'\ninc(); read(); useConfig(); useDerived()\n";
        let program = program(&[("src/main.ts", main), ("src/big.ts", &format!("declare function load(): {{ name: string }}\n{big}"))]);
        let board = Board::new(&program);
        let split = split_of(&board, "src/big.ts").unwrap();
        let parts = parts(&board, &split);
        let part_of = |name: &str| parts.iter().position(|p| p.iter().any(|n| n == name)).unwrap();
        assert_eq!((part_of("count"), part_of("count")), (part_of("inc"), part_of("read")));
        assert_eq!(part_of("config"), part_of("derived"));
    }

    #[test]
    fn a_top_level_statement_keeps_its_part_in_the_module() {
        let big =
            [function("e0", true, &[], 80), function("e1", true, &[], 60), function("e2", true, &[], 45), "e2()\n".to_string()].concat();
        let program = program(&[("src/main.ts", "import { e0, e1 } from './big'\ne0(); e1()\n"), ("src/big.ts", &big)]);
        let board = Board::new(&program);
        let split = split_of(&board, "src/big.ts").unwrap();
        assert_eq!(parts(&board, &split)[split.cut.kept], [";", "e2"].map(String::from).to_vec().into_iter().rev().collect::<Vec<_>>());
    }

    #[test]
    fn a_satellite_is_no_part() {
        let big = [function("run", true, &["first", "second"], 70), function("first", false, &[], 70), function("second", false, &[], 70)]
            .concat();
        let main = "import { run } from './big'\nrun()\n";
        let program_alone = program(&[("src/main.ts", main), ("src/big.ts", &big)]);
        assert!(split_of(&Board::new(&program_alone), "src/big.ts").is_none());
        let shared = big.replace("function second", "export function second");
        let main = "import { run, second } from './big'\nrun(); second()\n";
        let program = program(&[("src/main.ts", main), ("src/big.ts", &shared)]);
        let board = Board::new(&program);
        assert_eq!(parts(&board, &split_of(&board, "src/big.ts").unwrap()), [vec!["run", "first"], vec!["second"]]);
    }

    #[test]
    fn a_tiny_shared_type_joins_a_part_and_a_larger_one_gets_a_module() {
        let typed = |name: &str| function(name, true, &[], 60).replace(&format!("{name}()"), &format!("{name}(t: T)"));
        let main = "import { e0, e1 } from './big'\ne0({ a: '' }); e1({ a: '' })\n";
        let tiny = format!("type T = {{\n  a: string\n}}\n{}{}", typed("e0"), typed("e1"));
        let program_tiny = program(&[("src/main.ts", main), ("src/big.ts", &tiny)]);
        let board = Board::new(&program_tiny);
        assert_eq!(parts(&board, &split_of(&board, "src/big.ts").unwrap()), [vec!["T", "e0"], vec!["e1"]]);
        let fields: String = (0..20).map(|i| format!("  f{i}?: string\n")).collect();
        let large = tiny.replace("  a: string\n", &format!("  a: string\n{fields}"));
        let program = program(&[("src/main.ts", main), ("src/big.ts", &large)]);
        let board = Board::new(&program);
        let split = split_of(&board, "src/big.ts").unwrap();
        assert_eq!(
            (parts(&board, &split), split.cut.shared),
            (vec![vec!["e0".to_string()], vec!["e1".to_string()], vec!["T".to_string()]], Some(2))
        );
    }

    #[test]
    fn a_split_never_grows_its_cycle_and_breaks_it_when_it_can() {
        let main = "import { a1, b1 } from './big'\nimport { o } from './other'\na1(); b1(); o()\n";
        let other = "import { a1 } from './big'\nexport function o() {\n  a1()\n}\n";
        let knotted = format!(
            "import {{ o }} from './other'\n{}{}{}",
            function("a1", true, &["c"], 60),
            function("c", true, &["o"], 60),
            function("b1", true, &["c"], 60)
        );
        let program_knotted = program(&[("src/main.ts", main), ("src/other.ts", other), ("src/big.ts", &knotted)]);
        let board = Board::new(&program_knotted);
        let big = module("src/big.ts", &program_knotted);
        let split = split_of(&board, "src/big.ts").unwrap();
        assert_eq!(parts(&board, &split), [vec!["a1", "c"], vec!["b1"]]);
        let around: Vec<usize> = board.components().concat().into_iter().chain(split.modules(big)).collect();
        assert_eq!(applied(&board, &split.edits).components_among(&around), [vec![big, module("src/other.ts", &program_knotted)]]);
        let loose = format!("import {{ o }} from './other'\n{}{}", function("a1", true, &[], 60), function("b1", true, &["o"], 60));
        let program = program(&[("src/main.ts", main), ("src/other.ts", other), ("src/big.ts", &loose)]);
        let board = Board::new(&program);
        let split = split_of(&board, "src/big.ts").unwrap();
        assert_eq!(parts(&board, &split), [vec!["a1"], vec!["b1"]]);
        assert!(!board.components().is_empty() && applied(&board, &split.edits).components().is_empty());
    }

    #[test]
    fn the_same_program_splits_the_same_way() {
        let big = [function("a", true, &["b"], 60), function("b", true, &["a"], 60), function("c", true, &[], 60)].concat();
        let run = || {
            let program = program(&[("src/main.ts", MAIN), ("src/big.ts", &big)]);
            let split = split_of(&Board::new(&program), "src/big.ts").unwrap();
            let moved: Vec<Edit> = split.edits.clone();
            (moved, split.cut.parts, split.cut.crossing)
        };
        assert_eq!(run(), run());
    }

    /// Six blocks of 50 lines: 0, 1 and 2 in part 0, the rest in part 1, which reference each other.
    /// Block 1 is referenced by 0 and by 3, 4 and 5, and references 2 as a value or only as a type.
    fn tug(value: bool) -> (Blocks, Vec<usize>) {
        let mut b = Blocks {
            members: (0..6).map(|x| vec![x]).collect(),
            lines: vec![50; 6],
            pinned: vec![false; 6],
            entry: vec![false; 6],
            edges: vec![BTreeMap::new(); 6],
            shared: vec![BTreeMap::new(); 6],
            to_cycle: vec![false; 6],
            from_cycle: vec![false; 6],
            knot: None,
        };
        let edges = [
            (0, 1, true),
            (1, 2, value),
            (0, 2, false),
            (3, 1, true),
            (4, 1, true),
            (5, 1, true),
            (3, 4, true),
            (3, 5, true),
            (4, 5, true),
        ];
        for (from, to, value) in edges {
            b.edges[from].insert(to, (1, value));
            *b.shared[from].entry(to).or_default() += 1;
            *b.shared[to].entry(from).or_default() += 1;
        }
        (b, vec![0, 0, 0, 1, 1, 1])
    }

    #[test]
    fn refinement_moves_a_block_to_the_part_it_shares_more_with() {
        let (b, mut part) = tug(false);
        refine(&b, &mut part, 40);
        assert_eq!(part, [0, 1, 0, 1, 1, 1]);
    }

    #[test]
    fn refinement_never_closes_a_cycle() {
        let (b, mut part) = tug(true);
        refine(&b, &mut part, 40);
        assert_eq!(part, [0, 0, 0, 1, 1, 1]);
    }

    #[test]
    fn a_split_on_a_position_with_a_retargeted_import_reads_the_import_where_it_now_leads() {
        let main = "import { a1, b1 } from './big'\nimport { o } from './other'\na1(); b1(); o()\n";
        let other = "import { a1 } from './index'\nexport function o() {\n  a1()\n}\n";
        let big = format!(
            "import {{ o }} from './other'\n{}{}{}",
            function("a1", true, &["c"], 60),
            function("c", true, &["o"], 60),
            function("b1", true, &["c"], 60)
        );
        let program = program(&[
            ("src/main.ts", main),
            ("src/other.ts", other),
            ("src/index.ts", "export { a1 } from './big'\n"),
            ("src/big.ts", &big),
        ]);
        let (big, index, other) = (module("src/big.ts", &program), module("src/index.ts", &program), module("src/other.ts", &program));
        let a1 = program.symbols.decls.iter().position(|(f, i)| *f == big && program.files[big].decls[*i].names == ["a1"]).unwrap();
        let mut board = Board::new(&program);
        board.apply(Edit::Retarget { importer: other, via: index, decls: vec![a1] });
        assert_eq!(board.components(), [vec![big, other]]);
        let split = split_of(&board, "src/big.ts").unwrap();
        assert_eq!(parts(&board, &split), [vec!["a1", "c"], vec!["b1"]]);
        let around: Vec<usize> = std::iter::once(other).chain(split.modules(big)).collect();
        assert_eq!(applied(&board, &split.edits).components_among(&around), [vec![big, other]]);
    }

    #[test]
    fn a_small_independent_entry_is_still_its_own_part() {
        let big = |x: usize| {
            let run = function("run", true, &["first", "second"], 130);
            [run, function("first", false, &[], 120), function("second", false, &[], 120), function("x", true, &[], x)].concat()
        };
        let main = "import { run, x } from './big'\nrun(); x()\n";
        let kept_nine_tenths = program(&[("src/main.ts", main), ("src/big.ts", &big(40))]);
        assert!(split_of(&Board::new(&kept_nine_tenths), "src/big.ts").is_some());
        let kept_less = program(&[("src/main.ts", main), ("src/big.ts", &big(45))]);
        let board = Board::new(&kept_less);
        assert_eq!(parts(&board, &split_of(&board, "src/big.ts").unwrap()), [vec!["run", "first", "second"], vec!["x"]]);
    }
}
