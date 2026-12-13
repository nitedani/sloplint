//! `break-cycle`: each runtime cycle classified accidental or essential, and cut by a search of residual cycles over symbol moves, retargets and inversions; package cycles by an exact minimum feedback arc set.

use super::board::ModuleId;
use super::{Board, Budget, Edit, Generator, Move, MoveKind, PlanCx, Proof, Step, legality};
use crate::finding::{Finding, Span};
use crate::front::rewrite::{FileRewriteCx, arch};
use crate::model::{DeclId, DeclKind, FileId, FileKind, ImportKind, Program, TopDecl, Use, Uses};
use crate::rules::module_cycle;
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// Per-SCC node expansion ceiling (always enforced so pathological graphs never explode).
const MAX_NODES: u32 = 4_000;

pub struct BreakCycle;

impl Generator for BreakCycle {
    fn on(&self, board: &Board, cx: &PlanCx) -> Vec<Move> {
        self.generate(board, cx, None)
    }

    fn on_line(&self, board: &Board, cx: &PlanCx, line: &super::search::Continuation) -> Vec<Move> {
        self.generate(board, cx, Some(line))
    }
}

impl BreakCycle {
    fn generate(&self, board: &Board, cx: &PlanCx, line: Option<&super::search::Continuation>) -> Vec<Move> {
        let program = cx.program;
        let initial;
        let components = if let Some(line) = line {
            line.cycles
        } else {
            initial = board.components();
            &initial
        };
        let mut cycles = Vec::new();
        let mut packages = Vec::new();
        for (aim, reported) in cx.reported.iter().enumerate() {
            let finding = &reported.finding;
            if line.is_some_and(|l| l.solved.contains(&aim)) {
                continue;
            }
            if finding.rule.name() == module_cycle::RULE.id {
                let first = components.iter().find(|c| c[0] < program.files.len() && program.files[c[0]].path == finding.path);
                // A cut edits the cycle, a freshly allocated leaf, or a
                // neighboring destination loaded directly from the cycle.
                let related = |c: &&Vec<ModuleId>| {
                    line.is_none_or(|l| {
                        l.related(aim) || c.iter().any(|m| l.modules.contains(m) || board.heads(*m).iter().any(|to| l.modules.contains(to)))
                    })
                };
                cycles.extend(first.filter(related).map(|component| (aim, component)));
            } else if finding.rule.name() == "package-cycle" {
                packages.extend(package_cut(board, finding, aim, cx.budget));
            }
        }
        let searched: Vec<Vec<Move>> = cycles
            .par_iter()
            .map(|(aim, component)| {
                let mut out = type_only_cycle_demotions(board, component, *aim);
                out.extend(Search::new(board, component, cx.budget).run(*aim));
                out
            })
            .collect();
        searched.into_iter().flatten().chain(packages).collect()
    }
}

/// Where moved declarations go.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Dest {
    /// A module the move creates.
    Leaf,
    Into(ModuleId),
}

/// An edit before it is placed on a Board: a new leaf gets its module id when it is applied.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Cand {
    Retarget { importer: ModuleId, via: ModuleId, decls: Vec<DeclId> },
    Move { decls: Vec<DeclId>, from: ModuleId, to: Dest },
    Invert { user: DeclId, target: DeclId },
}

/// A module named the same whatever order the moves were made in: a leaf by its first declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Home {
    File(ModuleId),
    Leaf(DeclId),
}

/// A position without the order of the moves that reached it.
type Sig = (Vec<(DeclId, Home)>, Vec<(Home, Home, DeclId)>, Vec<(DeclId, DeclId)>);

/// The order of cuts, lexicographic, lower first: the derived `Ord` follows the field order.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
struct Key {
    cyclic: u32,
    inverted: u32,
    /// Inversions that change the parameters of a function a root exports.
    root_inverted: u32,
    /// Runtime imports of each module whose function takes a parameter in place of an import: an
    /// orchestrator imports many, a utility few.
    inverted_fanout: u32,
    callers: u32,
    /// Moved declarations that run code at load or are a `let`.
    order_sensitive: u32,
    newly_exported: u32,
    decls_moved: u32,
    lines_moved: u32,
    new_modules: u32,
    files_edited: u32,
    edits: u32,
}

impl Key {
    /// Sound lower bound for any complete cut descending from a node with this key.
    fn lower_bound(self) -> Self {
        Self { cyclic: 0, newly_exported: 0, files_edited: 0, ..self }
    }
}

/// What inverting a knot edge costs, by its user.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
struct Rank {
    root: u32,
    fanout: u32,
    callers: u32,
}

#[derive(Clone)]
struct Pos<'p> {
    board: Board<'p>,
    /// The candidates applied, in order: one per edit past the start Board's.
    path: Vec<Cand>,
}

impl<'p> Pos<'p> {
    fn start(board: &Board<'p>) -> Pos<'p> {
        Pos { board: board.clone(), path: Vec::new() }
    }

    fn then(&self, cand: &Cand) -> Pos<'p> {
        let mut next = self.clone();
        let edit = match cand {
            Cand::Retarget { importer, via, decls } => Edit::Retarget { importer: *importer, via: *via, decls: decls.clone() },
            Cand::Move { decls, from, to } => {
                let to = match to {
                    Dest::Leaf => next.board.modules(),
                    Dest::Into(module) => *module,
                };
                Edit::Move { decls: decls.clone(), from: *from, to }
            }
            Cand::Invert { user, target } => Edit::Invert { user: *user, target: *target },
        };
        next.board.apply(edit);
        next.path.push(cand.clone());
        next
    }

    /// The edits the candidates became.
    fn edits(&self) -> &[Edit] {
        let edits = self.board.edits();
        &edits[edits.len() - self.path.len()..]
    }

    /// The declarations the candidates moved.
    fn moved(&self) -> BTreeSet<DeclId> {
        let moved = self.path.iter().filter_map(|c| if let Cand::Move { decls, .. } = c { Some(decls) } else { None });
        moved.flatten().copied().collect()
    }
}

/// An evaluated position.
struct Node<'p> {
    pos: Pos<'p>,
    key: Key,
    cyclic: Vec<Vec<ModuleId>>,
    /// No module outside the cycle that took declarations joined a cycle.
    legal: bool,
    /// Its legal children, best first, once every one is evaluated.
    children: Option<Vec<Sig>>,
}

/// One runtime cycle's search.
struct Search<'b, 'p> {
    start: &'b Board<'p>,
    program: &'p Program,
    component: Vec<ModuleId>,
    /// The groups of declarations that call each other across files.
    knots: Vec<Vec<DeclId>>,
    /// The edges of the knots between files, and what inverting each costs; purest first.
    knot_edges: Vec<((DeclId, DeclId), Rank)>,
    /// Per module of the cycle, modules beside it that it loads and that load nothing of the cycle.
    near: BTreeMap<ModuleId, Vec<ModuleId>>,
    /// Per declaration of the cycle, the files whose own import names its file and reaches it.
    reexporters: BTreeMap<DeclId, Vec<FileId>>,
    /// Existing source modules already at or above the `god-module` threshold: moving declarations
    /// into them would worsen `god-module`, so prefer extracting a clean `Dest::Leaf` instead.
    god_modules: BTreeSet<ModuleId>,
    /// Lines of each declaration of the cycle: the only ones a move takes.
    lines: BTreeMap<DeclId, u32>,
    seen: BTreeMap<Sig, Node<'p>>,
    searched: u32,
    kept: Vec<(Key, Sig)>,
    partial: Option<(Key, Sig)>,
    budget: Budget,
}

impl<'b, 'p> Search<'b, 'p> {
    fn new(start: &'b Board<'p>, component: &[ModuleId], budget: Budget) -> Self {
        let program = start.program();
        let mut search = Search {
            start,
            program,
            component: component.to_vec(),
            knots: Vec::new(),
            knot_edges: Vec::new(),
            near: BTreeMap::new(),
            reexporters: BTreeMap::new(),
            god_modules: god_modules(program),
            lines: BTreeMap::new(),
            seen: BTreeMap::new(),
            searched: 0,
            kept: Vec::new(),
            partial: None,
            budget,
        };
        let symbols = &program.symbols;
        for decl in component.iter().flat_map(|m| start.members(*m)) {
            let file = symbols.decls[decl].0;
            let names_its_file = |f: &FileId| symbols.file_uses[*f].iter().any(|u| u.target == Some(decl) && u.via == file);
            let reexporters: Vec<FileId> = start.file_users(decl).iter().copied().filter(names_its_file).collect();
            if !reexporters.is_empty() {
                search.reexporters.insert(decl, reexporters);
            }
            search.lines.insert(decl, start.lines(decl));
        }
        search.classify();
        search.find_near();
        search
    }

    fn decl(&self, decl: DeclId) -> &'p TopDecl {
        let (file, index) = self.program.symbols.decls[decl];
        &self.program.files[file].decls[index]
    }

    fn lines(&self, decl: DeclId) -> u32 {
        self.lines[&decl]
    }

    /// Tarjan over the value references among the cycle's declarations: a group that spans files is a knot.
    fn classify(&mut self) {
        let symbols = &self.program.symbols;
        let inside: BTreeSet<ModuleId> = self.component.iter().copied().collect();
        let decls: Vec<DeclId> = self.component.iter().flat_map(|m| self.start.members(*m)).collect();
        let index: BTreeMap<DeclId, usize> = decls.iter().enumerate().map(|(i, d)| (*d, i)).collect();
        let edges: Vec<Vec<usize>> = decls
            .iter()
            .map(|d| {
                let targets = symbols.uses[*d].iter().filter(|u| u.value).filter_map(|u| u.target);
                let inside = targets.filter(|t| t != d && inside.contains(&self.start.home(*t)));
                let mut out: Vec<usize> = inside.filter_map(|t| index.get(&t).copied()).collect();
                out.sort_unstable();
                out.dedup();
                out
            })
            .collect();
        for group in module_cycle::components(&edges, |i| *i) {
            let homes: BTreeSet<ModuleId> = group.iter().map(|i| self.start.home(decls[*i])).collect();
            if homes.len() > 1 {
                let mut knot: Vec<DeclId> = group.iter().map(|i| decls[*i]).collect();
                knot.sort_unstable();
                self.knots.push(knot);
            }
        }
        self.knots.sort();
        let mut knot_edges = Vec::new();
        for knot in &self.knots {
            for &user in knot {
                for target in edges[index[&user]].iter().map(|i| decls[*i]).filter(|t| knot.contains(t)) {
                    if self.start.home(user) != self.start.home(target) {
                        knot_edges.push(((user, target), self.rank(user)));
                    }
                }
            }
        }
        knot_edges.sort_by_key(|((user, target), rank)| (*rank, *user, *target));
        self.knot_edges = knot_edges;
    }

    /// An inversion is purest in a module that imports little, on a function no root exports, with few callers.
    fn rank(&self, user: DeclId) -> Rank {
        let (file, _) = self.program.symbols.decls[user];
        let root = self.program.roots.contains(&file) && !self.decl(user).exports.is_empty();
        let fanout = self.start.heads(self.start.home(user)).len() as u32;
        Rank { root: root as u32, fanout, callers: self.program.symbols.users[user].len() as u32 }
    }

    /// Modules beside each cyclic module, in its directory, that it loads and that reach nothing of the cycle.
    fn find_near(&mut self) {
        let edges = self.start.runtime_edges();
        let mut reverse: Vec<Vec<ModuleId>> = vec![Vec::new(); edges.len()];
        for (from, heads) in edges.iter().enumerate() {
            for to in heads {
                reverse[*to].push(from);
            }
        }
        let mut reaches = vec![false; edges.len()];
        let mut queue: VecDeque<ModuleId> = self.component.iter().copied().collect();
        for m in &self.component {
            reaches[*m] = true;
        }
        while let Some(m) = queue.pop_front() {
            for from in &reverse[m] {
                if !reaches[*from] {
                    reaches[*from] = true;
                    queue.push_back(*from);
                }
            }
        }
        let files = &self.program.files;
        let dir = |m: ModuleId| files[m].path.as_str().rsplit_once('/').map_or("", |(d, _)| d);
        for &m in self.component.iter().filter(|m| **m < files.len()) {
            let near: Vec<ModuleId> = edges[m]
                .iter()
                .copied()
                .filter(|l| *l < files.len() && !reaches[*l] && files[*l].kind == FileKind::Source && dir(*l) == dir(m))
                .collect();
            if !near.is_empty() {
                self.near.insert(m, near);
            }
        }
    }

    fn sig(&self, pos: &Pos) -> Sig {
        let moved = pos.moved();
        // A module this search created holds only moved declarations; the first names it.
        let mut first: BTreeMap<ModuleId, DeclId> = BTreeMap::new();
        for decl in &moved {
            first.entry(pos.board.home(*decl)).or_insert(*decl);
        }
        let home = |m: ModuleId| match m < self.start.modules() {
            true => Home::File(m),
            false => Home::Leaf(first[&m]),
        };
        let mut retargets = BTreeSet::new();
        let mut inverted = BTreeSet::new();
        for cand in &pos.path {
            match cand {
                Cand::Retarget { importer, via, decls } => retargets.extend(decls.iter().map(|d| (*importer, *via, *d))),
                Cand::Invert { user, target } => {
                    inverted.insert((*user, *target));
                }
                Cand::Move { .. } => {}
            }
        }
        let moved = moved.iter().map(|d| (*d, home(pos.board.home(*d)))).collect();
        let retargets = retargets.into_iter().map(|(i, v, d)| (home(i), home(v), d)).collect();
        (moved, retargets, inverted.into_iter().collect())
    }

    /// The modules a cycle through the component can pass through on the position.
    fn modules(&self, board: &Board) -> Vec<ModuleId> {
        let mut modules = self.component.clone();
        modules.extend(self.start.modules()..board.modules());
        modules
    }

    /// Evaluates a position: its cycles are read on its Board, which reads again only the modules its edits touched.
    fn evaluate(&mut self, pos: Pos<'p>) -> Node<'p> {
        self.searched += 1;
        let cyclic = pos.board.components_among(&self.modules(&pos.board));
        let key = self.key(&pos, cyclic.iter().map(|c| c.len() as u32).sum());
        let legal = self.outside_acyclic(&pos);
        Node { pos, key, cyclic, legal, children: None }
    }

    /// A module outside the cycle that takes declarations must not join a cycle.
    fn outside_acyclic(&self, pos: &Pos) -> bool {
        pos.path.iter().all(|c| match c {
            Cand::Move { to: Dest::Into(m), .. } if !self.component.contains(m) => !pos.board.in_cycle(*m),
            _ => true,
        })
    }

    fn key(&self, pos: &Pos, cyclic: u32) -> Key {
        let mut key = Key { cyclic, edits: pos.path.len() as u32, ..Key::default() };
        for cand in &pos.path {
            if let Cand::Invert { user, target } = cand {
                let rank = self.knot_edges.iter().find(|(e, _)| *e == (*user, *target)).map(|(_, r)| *r).unwrap_or_default();
                key.inverted += 1;
                key.root_inverted += rank.root;
                key.inverted_fanout += rank.fanout;
                key.callers += rank.callers;
            }
        }
        for decl in pos.moved() {
            key.order_sensitive += legality::ordered(self.decl(decl)) as u32;
            key.decls_moved += 1;
            key.lines_moved += self.lines(decl);
        }
        key.new_modules = (pos.board.modules() - self.start.modules()) as u32;
        key.newly_exported = self.newly_exported(pos).len() as u32;
        key.files_edited = self.files_edited(pos).len() as u32;
        key
    }

    /// Private declarations the position makes another module use.
    fn newly_exported(&self, pos: &Pos) -> BTreeSet<DeclId> {
        let symbols = &self.program.symbols;
        let private = |d: DeclId| self.decl(d).exports.is_empty() && !self.decl(d).names.is_empty();
        let mut out = BTreeSet::new();
        for moved in pos.moved() {
            let home = pos.board.home(moved);
            if private(moved) && symbols.users[moved].iter().any(|u| pos.board.home(*u) != home) {
                out.insert(moved);
            }
            out.extend(symbols.uses[moved].iter().filter_map(|u| u.target).filter(|t| private(*t) && pos.board.home(*t) != home));
        }
        out
    }

    /// The files a person edits: where code leaves and lands, the importers that name its old file,
    /// the retargeted importers, and each inverted function's module and callers.
    fn files_edited(&self, pos: &Pos) -> BTreeSet<FileId> {
        let symbols = &self.program.symbols;
        let mut out = BTreeSet::new();
        for cand in &pos.path {
            match cand {
                Cand::Retarget { importer, .. } => {
                    out.insert(*importer);
                }
                Cand::Move { from, to, .. } => {
                    out.insert(*from);
                    if let Dest::Into(module) = to {
                        out.insert(*module);
                    }
                }
                Cand::Invert { user, .. } => {
                    out.insert(pos.board.home(*user));
                    out.extend(symbols.users[*user].iter().map(|c| pos.board.home(*c)));
                }
            }
        }
        for moved in pos.moved() {
            let (file, home) = (symbols.decls[moved].0, pos.board.home(moved));
            for &user in &symbols.users[moved] {
                let named = symbols.uses[user].iter().any(|u| u.target == Some(moved) && (u.import.is_none() || u.via == file));
                if named && pos.board.home(user) != home {
                    out.insert(pos.board.home(user));
                }
            }
            out.extend(self.reexporters.get(&moved).into_iter().flatten());
        }
        out.retain(|m| *m < self.program.files.len());
        out
    }

    /// The candidates on a position, per runtime edge `x → g` inside a cycle that is left.
    fn candidates(&self, pos: &Pos, cyclic: &[Vec<ModuleId>]) -> BTreeSet<Cand> {
        let mut out = BTreeSet::new();
        for set in cyclic {
            let edges: BTreeMap<_, _> = set
                .iter()
                .flat_map(|&f| pos.board.heads(f).into_iter().filter(|to| set.contains(to)).map(move |to| ((f, to), 1)))
                .collect();
            let cycle = shortest_cycle(&edges).unwrap_or_default();
            let inside: BTreeSet<ModuleId> = set.iter().copied().collect();
            for &x in set {
                let mut through: BTreeMap<ModuleId, Vec<&Use>> = BTreeMap::new();
                for (user, file, u) in pos.board.uses(x) {
                    if let Some(g) = pos.board.loads(user, file, x, u).filter(|g| *g != x && inside.contains(g)) {
                        through.entry(g).or_default().push(u);
                    }
                }
                for (g, uses) in through.into_iter().filter(|(g, _)| *g < self.program.files.len()) {
                    if cycle.contains(&(x, g)) {
                        self.edge_candidates(pos, x, g, &uses, &mut out);
                    }
                }
            }
            for ((user, target), _) in &self.knot_edges {
                let both = inside.contains(&pos.board.home(*user)) && inside.contains(&pos.board.home(*target));
                let cand = Cand::Invert { user: *user, target: *target };
                if both && cycle.contains(&(pos.board.home(*user), pos.board.home(*target))) && !pos.path.contains(&cand) {
                    out.insert(cand);
                }
            }
            if !out.is_empty() {
                break;
            }
        }
        out
    }

    /// The cuts of `x → g`: past `g` when it only passes the names on, else what `x` takes from it,
    /// with its closure, to a new leaf, into `x` when `g` keeps no user of it and every other user
    /// already imports `x`, or, for a closure too small for a file of its own, into a module beside
    /// either side.
    fn edge_candidates(&self, pos: &Pos, x: ModuleId, g: ModuleId, uses: &[&Use], out: &mut BTreeSet<Cand>) {
        if uses.iter().any(|u| u.target.is_none()) {
            return;
        }
        let targets: BTreeSet<DeclId> = uses.iter().filter_map(|u| u.target).collect();
        if uses.iter().all(|u| u.via == g && u.target.is_some_and(|t| pos.board.home(t) != g)) {
            out.insert(Cand::Retarget { importer: x, via: g, decls: targets.into_iter().collect() });
            return;
        }
        if !targets.iter().all(|t| pos.board.home(*t) == g) {
            return;
        }
        let closure = self.closure(pos, g, targets);
        if !closure.is_disjoint(&pos.moved()) {
            return;
        }
        let users = closure.iter().flat_map(|d| &self.program.symbols.users[*d]).filter(|u| !closure.contains(u));
        let homes: BTreeSet<ModuleId> = users.map(|u| pos.board.home(*u)).filter(|m| *m != x).collect();
        let into_x = !homes.contains(&g) && homes.iter().all(|m| pos.board.heads(*m).contains(&x));
        let near = [g, x].into_iter().flat_map(|m| self.near.get(&m).into_iter().flatten()).map(|m| Dest::Into(*m));
        let dests = [Some(Dest::Leaf), into_x.then_some(Dest::Into(x))].into_iter().flatten().chain(near);
        let decls: Vec<DeclId> = closure.iter().copied().collect();
        for to in dests {
            if matches!(to, Dest::Into(m) if self.would_worsen_god_module(m, &closure)) {
                continue;
            }
            if !self.order_blocks(pos, &closure, g, to) {
                out.insert(Cand::Move { decls: decls.clone(), from: g, to });
            }
        }
    }

    fn would_worsen_god_module(&self, dest: ModuleId, closure: &BTreeSet<DeclId>) -> bool {
        if dest >= self.program.files.len() {
            return false;
        }
        if self.god_modules.contains(&dest) {
            return true;
        }
        let facts = &self.program.files[dest];
        let (lines, literals) = facts.lines;
        let added_lines: usize = closure.iter().map(|d| self.lines(*d) as usize).sum();
        let total_lines = lines + added_lines;
        if total_lines < 600 || literals > total_lines / 2 {
            return false;
        }
        let callables: usize = self.program.geometry.clusters[dest].iter().map(|c| c.size).sum();
        let added_callables = closure.iter().filter(|d| self.decl(**d).function.is_some()).count();
        let large_groups = self.program.geometry.clusters[dest].iter().filter(|c| c.size >= 3).count();
        callables + added_callables >= 25 && (large_groups >= 2 || facts.exports.len() + closure.len() >= 15)
    }

    /// The declarations `g` must give up with `takes`: everything in `g` they read as a value.
    /// Type references stay behind as `import type`.
    fn closure(&self, pos: &Pos, g: ModuleId, takes: BTreeSet<DeclId>) -> BTreeSet<DeclId> {
        let symbols = &self.program.symbols;
        let mut closure = takes.clone();
        let mut queue: Vec<DeclId> = takes.into_iter().collect();
        while let Some(decl) = queue.pop() {
            for u in &symbols.uses[decl] {
                if let Some(target) = u.target
                    && pos.board.resolve(Some(decl), symbols.decls[decl].0, g, u) == Some(g)
                    && closure.insert(target)
                {
                    queue.push(target);
                }
            }
        }
        closure
    }

    /// A declaration that runs code at load, or a `let`, moves only when nothing left in another
    /// production module reads it at load; a `let` also takes every user in its module along,
    /// since an importer cannot assign it.
    fn order_blocks(&self, pos: &Pos, closure: &BTreeSet<DeclId>, g: ModuleId, to: Dest) -> bool {
        let symbols = &self.program.symbols;
        let production = |u: DeclId| self.program.files[symbols.decls[u].0].kind == FileKind::Source;
        closure.iter().filter(|d| legality::ordered(self.decl(**d))).any(|&decl| {
            let mut staying = symbols.users[decl].iter().filter(|u| !closure.contains(u));
            staying.any(|u| {
                let writes = self.decl(decl).kind == DeclKind::Let && pos.board.home(*u) == g;
                let reads = production(*u)
                    && symbols.uses[*u].iter().any(|r| r.target == Some(decl) && legality::load_order_blocks(self.decl(decl), r));
                writes || (reads && Dest::Into(pos.board.home(*u)) != to)
            })
        })
    }

    fn stopped(&self) -> bool {
        self.budget.expired() || self.searched >= MAX_NODES
    }

    fn pruned(&self, key: &Key) -> bool {
        (self.budget.is_limited() || self.seen.len() >= MAX_NODES as usize)
            && self.kept.first().is_some_and(|(best, _)| key.lower_bound() > *best)
    }

    /// The legal children of an evaluated position, best first, each evaluated once.
    fn expand(&mut self, sig: &Sig) -> (Vec<Sig>, bool) {
        let node = &self.seen[sig];
        if let Some(children) = &node.children {
            return (children.clone(), false);
        }
        let (pos, cyclic) = (node.pos.clone(), node.cyclic.clone());
        let mut out: Vec<Sig> = Vec::new();
        let mut interrupted = false;
        for cand in self.candidates(&pos, &cyclic) {
            if self.stopped() {
                interrupted = true;
                break;
            }
            let child = pos.then(&cand);
            let child_sig = self.sig(&child);
            if !self.seen.contains_key(&child_sig) {
                let node = self.evaluate(child);
                self.seen.insert(child_sig.clone(), node);
            }
            if self.seen[&child_sig].legal && !out.contains(&child_sig) {
                out.push(child_sig);
            }
        }
        out.sort_by(|a, b| (self.seen[a].key, a).cmp(&(self.seen[b].key, b)));
        if !interrupted {
            self.seen.get_mut(sig).expect("an expanded position is evaluated").children = Some(out.clone());
        }
        (out, interrupted)
    }

    /// Every candidate on `part`'s line is on `whole`'s.
    fn within(&self, part: &Sig, whole: &Sig) -> bool {
        let whole = &self.seen[whole].pos.path;
        self.seen[part].pos.path.iter().all(|c| whole.contains(c))
    }

    /// Keeps a complete cut unless a kept one is part of it; drops the kept cuts it is part of.
    fn keep(&mut self, sig: &Sig) {
        if self.kept.iter().any(|(_, s)| s == sig || self.within(s, sig)) {
            return;
        }
        let mut kept: Vec<(Key, Sig)> = std::mem::take(&mut self.kept).into_iter().filter(|(_, s)| !self.within(sig, s)).collect();
        kept.push((self.seen[sig].key, sig.clone()));
        kept.sort();
        self.kept = kept;
    }

    /// The best position that leaves fewer cyclic modules, for a cycle no cut is found for.
    fn note(&mut self, sig: &Sig) {
        let key = self.seen[sig].key;
        if key.cyclic < self.component.len() as u32 && self.partial.as_ref().is_none_or(|best| (key, sig) < (best.0, &best.1)) {
            self.partial = Some((key, sig.clone()));
        }
    }

    fn run(mut self, aim: usize) -> Vec<Move> {
        let (before, exhaustive) = self.search();
        let chosen: Vec<Sig> = match self.kept.is_empty() {
            true => self.partial.iter().map(|(_, s)| s.clone()).collect(),
            false => self.kept.iter().map(|(_, s)| s.clone()).collect(),
        };
        let mut moves = Vec::new();
        for sig in chosen {
            let node = &self.seen[&sig];
            let after = node.key.cyclic;
            if after < before {
                let proof = Proof::Acyclic { before, after, searched: self.searched, exhaustive };
                let steps = self.steps(&node.pos);
                moves.push(Move {
                    kind: MoveKind::BreakCycle,
                    edits: node.pos.edits().to_vec(),
                    aims: vec![aim],
                    proof,
                    steps,
                    text: None,
                });
            }
        }
        moves
    }

    /// Searches the cuts, keeping the best; returns the cyclic modules before and whether the
    /// search was exhaustive.
    fn search(&mut self) -> (u32, bool) {
        let root = self.evaluate(Pos::start(self.start));
        let (before, root_sig) = (root.key.cyclic, self.sig(&root.pos));
        self.seen.insert(root_sig.clone(), root);
        if self.stopped() {
            return (before, false);
        }
        let mut pending = vec![root_sig];
        let mut expanded = BTreeSet::new();
        while let Some(at) = pending.pop() {
            if self.stopped() {
                return (before, false);
            }
            if !expanded.insert(at.clone()) || self.kept.iter().any(|(_, s)| self.within(s, &at)) || self.pruned(&self.seen[&at].key) {
                continue;
            }
            let (children, interrupted) = self.expand(&at);
            for child in children.into_iter().rev() {
                if self.seen[&child].key.cyclic == 0 {
                    self.keep(&child);
                } else {
                    self.note(&child);
                    if !interrupted && !self.pruned(&self.seen[&child].key) {
                        pending.push(child);
                    }
                }
            }
            if interrupted {
                return (before, false);
            }
        }
        (before, true)
    }

    fn path(&self, module: ModuleId) -> String {
        match module < self.program.files.len() {
            true => self.program.files[module].path.as_str().to_string(),
            false => format!("new module {}", module - self.start.modules() + 1),
        }
    }

    fn name(&self, decl: DeclId) -> String {
        let top = self.decl(decl);
        match top.names.first() {
            Some(name) => format!("`{name}`"),
            None => format!("the statement at line {}", top.span.line),
        }
    }

    fn at(&self, decl: DeclId) -> Option<(FileId, Span)> {
        Some((self.program.symbols.decls[decl].0, self.decl(decl).span))
    }

    fn names(&self, decls: &[DeclId]) -> String {
        decls.iter().map(|d| self.name(*d)).collect::<Vec<_>>().join(", ")
    }

    fn knot_text(&self, (user, target): (DeclId, DeclId)) -> String {
        let file = |d: DeclId| self.path(self.program.symbols.decls[d].0);
        format!("{} ({}) → {} ({})", self.name(user), file(user), self.name(target), file(target))
    }

    fn steps(&self, pos: &Pos) -> Vec<Step> {
        let symbols = &self.program.symbols;
        let first_user = self.knot_edges.first().and_then(|((user, _), _)| self.at(*user));
        let mut steps = Vec::new();
        if !self.knots.is_empty() {
            let decls = self.knots.iter().flatten();
            let files: BTreeSet<FileId> = decls.clone().map(|d| symbols.decls[*d].0).collect();
            let edges: Vec<String> = self.knot_edges.iter().map(|(e, _)| self.knot_text(*e)).collect();
            let text = format!(
                "essential: {} declarations in {} files call each other, so moving code alone leaves this knot; its edges between files: {}",
                decls.count(),
                files.len(),
                edges.join("; ")
            );
            steps.push(Step { text, at: first_user });
        }
        let mut board = self.start.clone();
        for (cand, edit) in pos.path.iter().zip(pos.edits()) {
            steps.push(self.step(&board, cand, edit));
            board.apply(edit.clone());
        }
        let exported: Vec<DeclId> = self.newly_exported(pos).into_iter().collect();
        if let Some(first) = exported.first() {
            steps.push(Step {
                text: format!("export {} from where they now live: private until now", self.names(&exported)),
                at: self.at(*first),
            });
        }
        if !self.knot_edges.is_empty() {
            let options: Vec<String> = self
                .knot_edges
                .iter()
                .enumerate()
                .map(|(i, ((user, target), rank))| {
                    let root = if rank.root > 0 { ", a root's export" } else { "" };
                    let module = self.path(symbols.decls[*user].0);
                    let (target, user) = (self.name(*target), self.name(*user));
                    let (fanout, callers) = (plural(rank.fanout as usize, "module"), plural(rank.callers as usize, "caller"));
                    format!("{}. pass {target} into {user} ({module} loads {fanout}{root}; {callers})", i + 1)
                })
                .collect();
            steps.push(Step {
                text: format!("to cut the knot, invert one edge, the purest module first: {}", options.join("; ")),
                at: first_user,
            });
        }
        steps
    }

    fn step(&self, board: &Board, cand: &Cand, edit: &Edit) -> Step {
        let symbols = &self.program.symbols;
        match (cand, edit) {
            (Cand::Retarget { importer, via, decls }, _) => {
                let mut from: BTreeMap<ModuleId, Vec<DeclId>> = BTreeMap::new();
                for d in decls {
                    from.entry(board.home(*d)).or_default().push(*d);
                }
                let parts: Vec<String> = from.iter().map(|(m, ds)| format!("{} from {}", self.names(ds), self.path(*m))).collect();
                let own = board.members(*importer).into_iter().flat_map(|d| symbols.uses[d].iter().map(move |u| (symbols.decls[d].0, u)));
                let file_uses = symbols.file_uses.get(*importer).into_iter().flatten().map(|u| (*importer, u));
                let site = own.chain(file_uses).find(|(_, u)| u.via == *via && u.target.is_some_and(|t| decls.contains(&t)));
                let at = site.and_then(|(file, u)| u.import.map(|i| (file, self.program.files[file].imports[i].span)));
                let text = format!("in {}, import {} instead of {}", self.path(*importer), parts.join(" and "), self.path(*via));
                Step { text, at }
            }
            (Cand::Move { decls, from, to }, Edit::Move { to: module, .. }) => {
                let lines: u32 = decls.iter().map(|d| self.lines(*d)).sum();
                let dest = match to {
                    Dest::Leaf => format!("{}, beside {}", self.path(*module), self.path(*from)),
                    Dest::Into(m) if *m >= self.program.files.len() => self.path(*m),
                    Dest::Into(m) => {
                        let mut users = decls.iter().flat_map(|d| &symbols.users[*d]).filter(|u| !decls.contains(u));
                        match users.any(|u| board.home(*u) == *m) {
                            true => format!("{}, which uses them", self.path(*m)),
                            false => self.path(*m),
                        }
                    }
                };
                let sensitive: Vec<DeclId> = decls.iter().copied().filter(|d| legality::ordered(self.decl(*d))).collect();
                let note = match sensitive.len() {
                    0 => String::new(),
                    1 => format!("; {} runs code at load, now when its new module loads", self.names(&sensitive)),
                    _ => format!("; {} run code at load, now when their new module loads", self.names(&sensitive)),
                };
                let (count, from) = (plural(decls.len(), "declaration"), self.path(*from));
                let text = format!("move {} ({count}, {}) from {from} to {dest}{note}", self.names(decls), plural(lines as usize, "line"));
                Step { text, at: decls.first().and_then(|d| self.at(*d)) }
            }
            (Cand::Invert { user, target }, _) => {
                let count = symbols.users[*user].len();
                let callers = format!("{} {}", plural(count, "caller"), if count == 1 { "passes" } else { "pass" });
                let (edge, user_name, target_name) = (self.knot_text((*user, *target)), self.name(*user), self.name(*target));
                let text =
                    format!("invert {edge}: {user_name} takes {target_name} as a parameter instead of importing it; its {callers} it in");
                Step { text, at: self.at(*user) }
            }
            (Cand::Move { .. }, _) => unreachable!("a move candidate becomes a move edit"),
        }
    }
}

fn plural(count: usize, noun: &str) -> String {
    format!("{count} {noun}{}", if count == 1 { "" } else { "s" })
}

/// Source modules that currently satisfy the `god-module` criteria.
fn god_modules(program: &Program) -> BTreeSet<ModuleId> {
    let mut out = BTreeSet::new();
    for (file, (facts, clusters)) in program.files.iter().zip(&program.geometry.clusters).enumerate() {
        if facts.kind != FileKind::Source {
            continue;
        }
        let callables: usize = clusters.iter().map(|c| c.size).sum();
        let large_groups = clusters.iter().filter(|c| c.size >= 3).count();
        let (lines, literals) = facts.lines;
        if callables >= 25 && (large_groups >= 2 || facts.exports.len() >= 15) && lines >= 600 && literals <= lines / 2 {
            out.insert(file);
        }
    }
    out
}

/// Emit `import type` demotion candidates for value imports inside `component` whose bindings are
/// only read in type positions, breaking runtime cycles with zero code motion.
fn type_only_cycle_demotions(board: &Board, component: &[ModuleId], aim: usize) -> Vec<Move> {
    let program = board.program();
    let inside: BTreeSet<ModuleId> = component.iter().copied().collect();
    let mut out = Vec::new();
    for &from in component {
        if from >= program.files.len() {
            continue;
        }
        let facts = &program.files[from];
        let Some(text) = program.snapshot.text(&facts.path) else { continue };
        let verbatim = program.workspace.package_of(&facts.path).is_some_and(|p| p.verbatim);
        for (idx, import) in facts.imports.iter().enumerate() {
            if import.kind != ImportKind::Static || import.type_only {
                continue;
            }
            let Some(to) = program.imports.target(from, idx) else { continue };
            if to == from || !inside.contains(&to) {
                continue;
            }
            let (type_only_names, all_type_only) = match &import.uses {
                Uses::Names(names) if !names.is_empty() => {
                    let only: Vec<String> = names.iter().filter(|n| !n.value).map(|n| n.name.clone()).collect();
                    let all = only.len() == names.len();
                    (only, all)
                }
                Uses::All { type_only: true } => (Vec::new(), true),
                _ => continue,
            };
            if !all_type_only && !(verbatim && !type_only_names.is_empty()) {
                continue;
            }
            let fcx = FileRewriteCx { file: from, path: &facts.path, text: text.as_ref(), facts };
            if let Some(cand) = arch::demote_import_type(&fcx, import.span, &type_only_names, all_type_only, "demote-cycle-import-type")
                && let Some(mv) = super::semantic_move(program, MoveKind::BreakCycle, vec![aim], cand)
            {
                out.push(mv);
            }
        }
    }
    out
}

/// The fewest import statements whose removal leaves the finding's packages acyclic: an exact
/// minimum feedback arc set, weighted by the statements that make each package edge.
fn package_cut(board: &Board, finding: &Finding, aim: usize, budget: Budget) -> Option<Move> {
    let program = board.program();
    let sites = board.package_sites();
    let start = board.package(program.file(&finding.path)?)?;
    let mut adjacency: Vec<Vec<usize>> = vec![Vec::new(); program.workspace.packages.len()];
    for (from, to) in sites.keys() {
        adjacency[*from].push(*to);
    }
    let group: BTreeSet<usize> =
        module_cycle::components(&adjacency, |to| *to).into_iter().find(|c| c.contains(&start))?.into_iter().collect();
    if group.len() < 2 {
        return None;
    }
    let edges: BTreeMap<(usize, usize), u32> =
        sites.iter().filter(|((f, t), _)| group.contains(f) && group.contains(t)).map(|(e, s)| (*e, s.len() as u32)).collect();
    let mut fas = Fas { edges: &edges, best: None, nodes: 0, budget, interrupted: false };
    fas.branch(&mut Vec::new(), 0);
    let (_, removed) = fas.best?;
    let left: BTreeMap<(usize, usize), u32> = edges.iter().filter(|(e, _)| !removed.contains(e)).map(|(e, w)| (*e, *w)).collect();
    debug_assert!(shortest_cycle(&left).is_none(), "the cut leaves the packages acyclic");
    let name = |p: usize| {
        let package = &program.workspace.packages[p];
        package.name.clone().unwrap_or_else(|| if package.dir.is_empty() { "<root>".to_string() } else { package.dir.clone() })
    };
    let mut edits = Vec::new();
    let mut steps = Vec::new();
    for edge in &removed {
        for &(file, import) in &sites[edge] {
            let facts = &program.files[file];
            let statement = &facts.imports[import];
            let names = match &statement.uses {
                Uses::Names(names) => names.iter().filter(|n| n.value).map(|n| format!("`{}`", n.name)).collect::<Vec<_>>().join(", "),
                Uses::All { .. } => "the whole module".to_string(),
                Uses::Nothing => "nothing, for its side effects".to_string(),
            };
            let (path, line, specifier) = (&facts.path, statement.span.line, &statement.specifier);
            let text = format!(
                "{path}:{line}: stop importing {names} from `{specifier}` at runtime, an import that takes {} into {}",
                name(edge.0),
                name(edge.1)
            );
            steps.push(Step { text, at: Some((file, statement.span)) });
            edits.push(Edit::CutImport { file, import });
        }
    }
    let proof = Proof::Acyclic { before: group.len() as u32, after: 0, searched: fas.nodes, exhaustive: !fas.interrupted };
    Some(Move { kind: MoveKind::BreakCycle, edits, aims: vec![aim], proof, steps, text: None })
}

struct Fas<'a> {
    /// Package edges, by the number of import statements that make each.
    edges: &'a BTreeMap<(usize, usize), u32>,
    best: Option<(u32, Vec<(usize, usize)>)>,
    nodes: u32,
    budget: Budget,
    interrupted: bool,
}

impl Fas<'_> {
    /// Every acyclic remainder removes an edge of each cycle left, so branching on one shortest
    /// cycle's edges is exhaustive; the weight so far bounds it.
    fn branch(&mut self, removed: &mut Vec<(usize, usize)>, weight: u32) {
        if self.interrupted || self.budget.expired() || self.nodes >= MAX_NODES {
            self.interrupted = true;
            return;
        }
        self.nodes += 1;
        let left: BTreeMap<(usize, usize), u32> = self.edges.iter().filter(|(e, _)| !removed.contains(e)).map(|(e, w)| (*e, *w)).collect();
        let Some(cycle) = shortest_cycle(&left) else {
            if self.best.as_ref().is_none_or(|(best, _)| weight < *best) {
                let mut cut = removed.clone();
                cut.sort_unstable();
                self.best = Some((weight, cut));
            }
            return;
        };
        for edge in cycle {
            if self.interrupted {
                return;
            }
            let weight = weight + self.edges[&edge];
            if self.best.as_ref().is_some_and(|(best, _)| weight >= *best) {
                continue;
            }
            removed.push(edge);
            self.branch(removed, weight);
            removed.pop();
        }
    }
}

/// The shortest cycle of the graph, the first by its edges among the shortest.
fn shortest_cycle(edges: &BTreeMap<(usize, usize), u32>) -> Option<Vec<(usize, usize)>> {
    let mut out: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (from, to) in edges.keys() {
        out.entry(*from).or_default().push(*to);
    }
    let mut shortest: Option<Vec<(usize, usize)>> = None;
    for &start in out.keys() {
        let mut previous = BTreeMap::from([(start, start)]);
        let mut queue = VecDeque::from([start]);
        'search: while let Some(from) = queue.pop_front() {
            for &to in out.get(&from).into_iter().flatten() {
                if to == start {
                    let mut cycle = vec![(from, start)];
                    let mut at = from;
                    while at != start {
                        cycle.push((previous[&at], at));
                        at = previous[&at];
                    }
                    cycle.reverse();
                    if shortest.as_ref().is_none_or(|old| (cycle.len(), &cycle) < (old.len(), old)) {
                        shortest = Some(cycle);
                    }
                    break 'search;
                }
                if let std::collections::btree_map::Entry::Vacant(entry) = previous.entry(to) {
                    entry.insert(from);
                    queue.push_back(to);
                }
            }
        }
    }
    shortest
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{Filters, Policy};
    use crate::diff::Reported;
    use crate::snapshot::Snapshot;
    use crate::targets::{self, Extents};

    fn analyzed(files: &[(&str, &str)]) -> (Program, Policy, Vec<Reported>) {
        let snapshot = Snapshot::from_texts(files);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let analysis = crate::program::analyze(&snapshot, &policy).unwrap();
        let reported = crate::diff::full_scan(&analysis.program, analysis.findings, &policy);
        (analysis.program, policy, reported)
    }

    fn moves(files: &[(&str, &str)]) -> Vec<Move> {
        let (program, policy, reported) = analyzed(files);
        let targets = targets::synthesize(&reported, &vec![1; reported.len()], &Extents::default(), &program.snapshot);
        BreakCycle.on(
            &Board::new(&program),
            &PlanCx {
                program: &program,
                policy: &policy,
                reported: &reported,
                targets: &targets,
                budget: crate::plan::Budget::unlimited(),
            },
        )
    }

    fn steps(m: &Move) -> Vec<&str> {
        m.steps.iter().map(|s| s.text.as_str()).collect()
    }

    fn decl(program: &Program, name: &str) -> DeclId {
        let symbols = &program.symbols;
        (0..symbols.decls.len())
            .find(|d| program.files[symbols.decls[*d].0].decls[symbols.decls[*d].1].names.iter().any(|n| n == name))
            .unwrap()
    }

    /// Every cut of at most `depth` moves, without bound or order: the cheapest by the search's order.
    fn brute_force(board: &Board, component: &[ModuleId], depth: usize) -> Option<(Key, Sig)> {
        let mut search = Search::new(board, component, Budget::unlimited());
        let root = search.evaluate(Pos::start(board));
        let mut seen = BTreeSet::from([search.sig(&root.pos)]);
        let (mut level, mut best) = (vec![root], None::<(Key, Sig)>);
        for _ in 0..depth {
            let mut next = Vec::new();
            for node in &level {
                for cand in search.candidates(&node.pos, &node.cyclic) {
                    let child = search.evaluate(node.pos.then(&cand));
                    let sig = search.sig(&child.pos);
                    if !child.legal || !seen.insert(sig.clone()) {
                        continue;
                    }
                    match child.key.cyclic {
                        0 if best.as_ref().is_none_or(|(k, s)| (child.key, &sig) < (*k, s)) => best = Some((child.key, sig)),
                        0 => {}
                        _ => next.push(child),
                    }
                }
            }
            level = next;
        }
        best
    }

    /// Two helpers' worth of code `left-running.ts` takes from `host.ts`, one of them with a private
    /// helper of its own, while `host.ts` and `left-running.ts` keep using what they have.
    const HOST: [(&str, &str); 2] = [
        (
            "src/host.ts",
            "import { stopLeft } from './left-running'\n\n\
             export function cardOf(id: string) {\n  const card = { id, kind: 'card' }\n  return card\n}\n\
             export function processOf(id: string) {\n  const process = { id, kind: 'process' }\n  return process\n}\n\
             function label(id: string) {\n  return id.toUpperCase()\n}\n\
             export function checkoutOf(id: string) {\n  return { id: label(id), kind: 'checkout' }\n}\n\
             export function run(id: string) {\n  stopLeft(id)\n  return cardOf(id)\n}\n",
        ),
        (
            "src/left-running.ts",
            "import { cardOf, checkoutOf, processOf } from './host'\n\n\
             export function stopLeft(id: string) {\n  return [cardOf(id), processOf(id), checkoutOf(id)]\n}\n\
             export function sweep(ids: string[]) {\n  return ids.map(stopLeft)\n}\n",
        ),
    ];

    #[test]
    fn an_accidental_cycle_moves_what_one_side_takes_with_its_closure_to_a_new_module() {
        let moves = moves(&HOST);
        assert_eq!(moves.len(), 1, "one cut, and no cut that keeps a new module in the cycle: {moves:#?}");
        assert_eq!(
            steps(&moves[0]),
            [
                "move `cardOf`, `processOf`, `label`, `checkoutOf` (4 declarations, 14 lines) from src/host.ts to new module 1, beside src/host.ts"
            ]
        );
        assert!(matches!(moves[0].proof, Proof::Acyclic { before: 2, after: 0, exhaustive: true, .. }));
        assert!(moves[0].edits.iter().all(|e| matches!(e, Edit::Move { .. })), "an accidental cycle is cut without inversion");
        assert_eq!(format!("{:?}", self::moves(&HOST)), format!("{moves:?}"), "the same moves on every run");
    }

    #[test]
    fn a_cycle_through_a_barrel_is_cut_by_importing_past_it() {
        let files = [
            ("src/index.ts", "export { A } from './a'\nexport { B } from './b'\nexport { C } from './c'\nexport { D } from './d'\n"),
            ("src/a.ts", "export function A() {\n  return 'a'\n}\n"),
            ("src/b.ts", "import { A } from './index'\n\nexport function B() {\n  return A() + 'b'\n}\n"),
            ("src/c.ts", "import { A, D } from './index'\n\nexport function C() {\n  return A() + D()\n}\n"),
            ("src/d.ts", "export function D() {\n  return 'd'\n}\n"),
        ];
        let moves = moves(&files);
        assert_eq!(
            steps(&moves[0]),
            [
                "in src/b.ts, import `A` from src/a.ts instead of src/index.ts",
                "in src/c.ts, import `A` from src/a.ts and `D` from src/d.ts instead of src/index.ts"
            ]
        );
        assert!(matches!(moves[0].proof, Proof::Acyclic { before: 3, after: 0, exhaustive: true, .. }));
    }

    /// `x.ts` reads `registry` while it loads, so `registry` stays where it is evaluated.
    const LOAD_ORDER: [(&str, &str); 2] = [
        (
            "src/g.ts",
            "import { format } from './x'\n\nexport const registry = makeRegistry()\n\
             function makeRegistry() {\n  return new Map<string, string>()\n}\n\
             export function show(key: string) {\n  return format(registry.get(key) ?? '')\n}\n",
        ),
        (
            "src/x.ts",
            "import { registry } from './g'\n\nexport const entry = registry.set('a', 'b')\nexport function format(value: string) {\n  return `[${value}]`\n}\n",
        ),
    ];

    #[test]
    fn code_that_runs_at_load_and_is_read_at_load_does_not_move() {
        let (program, _, _) = analyzed(&LOAD_ORDER);
        let registry = decl(&program, "registry");
        let moves = moves(&LOAD_ORDER);
        assert_eq!(steps(&moves[0]), ["move `format` (1 declaration, 3 lines) from src/x.ts to src/g.ts, which uses them"]);
        let moved = |m: &Move| m.edits.iter().any(|e| matches!(e, Edit::Move { decls, .. } if decls.contains(&registry)));
        assert!(!moves.iter().any(moved), "{moves:#?}");
    }

    /// `a` and `b` call each other; `a.ts` also loads three modules, `b.ts` nothing else, and `b`
    /// has more callers than `a`.
    const KNOT: [(&str, &str); 7] = [
        ("src/main.ts", "import { b } from './b'\nimport { start } from './a'\n\nconsole.log(b(3), start())\n"),
        (
            "src/a.ts",
            "import { b } from './b'\nimport { one } from './u1'\nimport { two } from './u2'\nimport { three } from './u3'\n\n\
             export function a(n: number): number {\n  return n > 0 ? b(n - 1) + one + two + three : 0\n}\n\
             export function start() {\n  return a(1)\n}\n",
        ),
        ("src/b.ts", "import { a } from './a'\n\nexport function b(n: number): number {\n  return n > 0 ? a(n - 1) : 1\n}\n"),
        ("src/c.ts", "import { b } from './b'\n\nexport const c = () => b(2)\n"),
        ("src/u1.ts", "export const one = 1\n"),
        ("src/u2.ts", "export const two = 2\n"),
        ("src/u3.ts", "export const three = 3\n"),
    ];

    #[test]
    fn an_essential_cycle_names_its_knot_and_inverts_the_edge_that_leaves_the_purer_module() {
        let (program, _, _) = analyzed(&KNOT);
        let (a, b) = (decl(&program, "a"), decl(&program, "b"));
        let moves = moves(&KNOT);
        let steps = steps(&moves[0]);
        assert_eq!(
            steps[0],
            "essential: 2 declarations in 2 files call each other, so moving code alone leaves this knot; its edges between files: `b` (src/b.ts) → `a` (src/a.ts); `a` (src/a.ts) → `b` (src/b.ts)"
        );
        assert_eq!(moves[0].edits, [Edit::Invert { user: b, target: a }]);
        assert!(
            steps[2]
                .starts_with("to cut the knot, invert one edge, the purest module first: 1. pass `a` into `b` (src/b.ts loads 1 module"),
            "{steps:#?}"
        );
    }

    #[test]
    fn a_package_cycle_is_cut_at_its_fewest_imports() {
        let files = [
            ("packages/api/package.json", "{\"name\":\"api\",\"main\":\"index.ts\"}\n"),
            ("packages/api/index.ts", "import { ui } from '../ui/index'\n\nexport const api = () => ui()\n"),
            ("packages/api/more.ts", "import { ui } from '../ui/index'\n\nexport const more = () => ui()\n"),
            ("packages/ui/package.json", "{\"name\":\"ui\",\"main\":\"index.ts\"}\n"),
            ("packages/ui/index.ts", "import { api } from '../api/index'\n\nexport const ui = () => 1\nexport const back = () => api()\n"),
        ];
        let moves = moves(&files);
        let cut: Vec<&Move> = moves.iter().filter(|m| m.edits.iter().all(|e| matches!(e, Edit::CutImport { .. }))).collect();
        assert_eq!(cut.len(), 1, "{moves:#?}");
        assert_eq!(
            steps(cut[0]),
            ["packages/ui/index.ts:1: stop importing `api` from `../api/index` at runtime, an import that takes ui into api"]
        );
        assert!(matches!(cut[0].proof, Proof::Acyclic { before: 2, after: 0, exhaustive: true, .. }));
    }

    /// `tiny` is three lines; `g.ts` already loads `util.ts` beside it, which loads nothing of the cycle.
    const MICRO: [(&str, &str); 4] = [
        ("src/main.ts", "import { view } from './x'\n\nconsole.log(view('m'))\n"),
        (
            "src/g.ts",
            "import { view } from './x'\nimport { pad } from './util'\n\n\
             export function tiny(s: string) {\n  return s.trim()\n}\n\
             export function render() {\n  return pad(view(tiny(' a ')))\n}\n",
        ),
        ("src/x.ts", "import { tiny } from './g'\n\nexport function view(s: string) {\n  return tiny(s) + '!'\n}\n"),
        ("src/util.ts", "export function pad(s: string) {\n  return ` ${s} `\n}\n"),
    ];

    #[test]
    fn a_helper_too_small_for_a_file_joins_a_module_beside_it() {
        let moves = moves(&MICRO);
        assert_eq!(steps(&moves[0]), ["move `tiny` (1 declaration, 3 lines) from src/g.ts to src/util.ts"]);
    }

    /// `h.ts` calls each spoke, and each spoke calls back a helper of its own.
    fn spokes() -> Vec<(String, String)> {
        let mut h = String::new();
        let mut files = Vec::new();
        for i in 1..=4 {
            h.push_str(&format!("import {{ f{i} }} from './s{i}'\n"));
            files.push((
                format!("src/s{i}.ts"),
                format!("import {{ helper{i} }} from './h'\n\nexport function f{i}(n: number) {{\n  return helper{i}(n) * 2\n}}\n"),
            ));
        }
        for i in 1..=4 {
            h.push_str(&format!("\nexport function helper{i}(n: number) {{\n  return n + {i}\n}}\n"));
        }
        h.push_str(
            "\nexport function main() {\n  return f1(1) + f2(2) + f3(3) + f4(4) + helper1(0) + helper2(0) + helper3(0) + helper4(0)\n}\n",
        );
        files.push(("src/h.ts".to_string(), h));
        files
    }

    #[test]
    fn the_search_deepens_past_three_moves_to_a_complete_cut() {
        let files = spokes();
        let files: Vec<(&str, &str)> = files.iter().map(|(p, t)| (p.as_str(), t.as_str())).collect();
        let moves = moves(&files);
        assert_eq!(moves[0].edits.len(), 4, "{:#?}", moves[0]);
        assert!(matches!(moves[0].proof, Proof::Acyclic { before: 5, after: 0, exhaustive: true, .. }));
    }

    #[test]
    fn keeps_longer_independent_cuts_beside_the_small_shared_cut() {
        let body = |i: usize| (1..=8).map(|n| format!("  const v{n} = {i} + {n}\n")).collect::<String>();
        let mut files = vec![(
            "src/h.ts".to_string(),
            "import { f1 } from './s1'\nimport { f2 } from './s2'\nimport { f3 } from './s3'\nimport { f4 } from './s4'\n\n\
             export function log(message: string) {\n  const parts = message.split(' ')\n  const first = parts[0]\n  const rest = parts.slice(1)\n\
               const joined = rest.join(' ')\n  const line = `${first} ${joined}`\n  console.log(line)\n  const done = true\n  return done && line\n}\n\
             export function main() {\n  return [f1(), f2(), f3(), f4()]\n}\n"
                .to_string(),
        )];
        for i in 1..=4 {
            files.push((
                format!("src/s{i}.ts"),
                format!("import {{ log }} from './h'\n\nexport function f{i}() {{\n{}  return log(String(v8))\n}}\n", body(i)),
            ));
        }
        let files: Vec<(&str, &str)> = files.iter().map(|(p, t)| (p.as_str(), t.as_str())).collect();
        let moves = moves(&files);
        assert_eq!(steps(&moves[0]), ["move `log` (1 declaration, 10 lines) from src/h.ts to new module 1, beside src/h.ts"]);
        assert!(moves.iter().any(|m| m.edits.len() == 4));
        assert!(matches!(moves[0].proof, Proof::Acyclic { before: 5, after: 0, searched: _, exhaustive: true }), "{:?}", moves[0].proof);
    }

    #[test]
    fn the_first_cut_is_the_cheapest_a_brute_force_finds() {
        let spokes = spokes();
        let spokes: Vec<(&str, &str)> = spokes.iter().map(|(p, t)| (p.as_str(), t.as_str())).collect();
        let barrel = [
            ("src/index.ts", "export { A } from './a'\nexport { B } from './b'\n"),
            (
                "src/a.ts",
                "import { B } from './index'\n\nexport function A() {\n  return B() + 'a'\n}\nexport function A2() {\n  return 'a2'\n}\n",
            ),
            ("src/b.ts", "import { A2 } from './a'\n\nexport function B() {\n  return A2() + 'b'\n}\n"),
        ];
        for files in [&HOST[..], &LOAD_ORDER, &KNOT, &MICRO, &spokes, &barrel] {
            let (program, _, _) = analyzed(files);
            let board = Board::new(&program);
            for component in board.components() {
                let mut search = Search::new(&board, &component, Budget::unlimited());
                let (_, exhaustive) = search.search();
                assert!(exhaustive, "{files:?}");
                let found = search.kept.first().map(|(k, s)| (*k, s.clone()));
                assert!(found.is_some(), "{files:?}");
                assert_eq!(found, brute_force(&board, &component, 5), "{files:?}");
            }
        }
    }

    #[test]
    fn every_cut_leaves_what_its_proof_says_when_replayed_on_a_fresh_board() {
        let spokes = spokes();
        let spokes: Vec<(&str, &str)> = spokes.iter().map(|(p, t)| (p.as_str(), t.as_str())).collect();
        for files in [&HOST[..], &LOAD_ORDER, &KNOT, &MICRO, &spokes] {
            let (program, _, _) = analyzed(files);
            let moves = moves(files);
            assert!(!moves.is_empty(), "{files:?}");
            for m in moves {
                let mut board = Board::new(&program);
                for edit in &m.edits {
                    board.apply(edit.clone());
                }
                let Proof::Acyclic { after, .. } = m.proof else { panic!("{m:?}") };
                assert_eq!(board.components().iter().map(|c| c.len() as u32).sum::<u32>(), after, "{files:?}: {m:#?}");
            }
        }
    }

    #[test]
    fn expired_budget_interrupts_search_and_unlimited_finishes_exhaustively() {
        use std::time::{Duration, Instant};

        let spokes = spokes();
        let files: Vec<(&str, &str)> = spokes.iter().map(|(p, t)| (p.as_str(), t.as_str())).collect();
        let (program, _, _) = analyzed(&files);
        let board = Board::new(&program);
        let component = &board.components()[0];

        let expired = Budget::of(Duration::ZERO, Instant::now());
        let mut bounded = Search::new(&board, component, expired);
        let (before, exhaustive) = bounded.search();
        assert_eq!(before, 5);
        assert!(!exhaustive, "expired budget must mark search non-exhaustive");
        assert_eq!(bounded.searched, 1, "expired budget must interrupt search promptly");

        let mut unlimited = Search::new(&board, component, Budget::unlimited());
        let (before_unlim, exhaustive_unlim) = unlimited.search();
        assert_eq!(before_unlim, 5);
        assert!(exhaustive_unlim, "unlimited budget must finish exhaustively");
        assert!(!unlimited.kept.is_empty());

        let edges = BTreeMap::from([((0, 1), 2), ((1, 0), 1)]);
        let mut fas_expired = Fas { edges: &edges, best: None, nodes: 0, budget: expired, interrupted: false };
        fas_expired.branch(&mut Vec::new(), 0);
        assert!(fas_expired.interrupted);
        assert_eq!(fas_expired.nodes, 0);

        let mut fas_unlim = Fas { edges: &edges, best: None, nodes: 0, budget: Budget::unlimited(), interrupted: false };
        fas_unlim.branch(&mut Vec::new(), 0);
        assert!(!fas_unlim.interrupted);
        assert_eq!(fas_unlim.best, Some((1, vec![(1, 0)])));
    }

    #[test]
    fn a_cycle_with_a_god_module_extracts_a_shared_leaf_instead_of_growing_it() {
        let mut god = String::from("import { helper } from './spoke'\n\nexport function entry() {\n  return helper() + g0()\n}\n");
        for i in 0..30 {
            god.push_str(&format!("\nexport function g{i}() {{\n"));
            for j in 0..20 {
                god.push_str(&format!("  const v{j} = {i} + {j}\n"));
            }
            god.push_str("  return v19\n}\n");
        }
        let spoke = "import { g0 } from './god'\n\nexport function helper() {\n  return g0() + 1\n}\n\
                     export function runSpoke() {\n  return helper()\n}\n";
        let files = [("src/god.ts", god.as_str()), ("src/spoke.ts", spoke)];
        let (program, _, _) = analyzed(&files);
        let god_id = program.file(&crate::model::RepoPath::new("src/god.ts")).unwrap();
        assert!(god_modules(&program).contains(&god_id), "fixture must trigger god-module threshold");
        let moves = moves(&files);
        assert!(!moves.is_empty(), "expected a break-cycle cut");
        // No move may move declarations INTO `src/god.ts`.
        let moves_into_god = |m: &Move| m.edits.iter().any(|e| matches!(e, Edit::Move { to, .. } if *to == god_id));
        assert!(!moves.iter().any(moves_into_god), "must not move declarations into existing god-module: {moves:#?}");
        assert!(
            moves.iter().any(|m| m.edits.iter().any(|e| matches!(e, Edit::Move { to, .. } if *to >= program.files.len()))),
            "expected shared leaf extraction: {moves:#?}"
        );
    }
}
