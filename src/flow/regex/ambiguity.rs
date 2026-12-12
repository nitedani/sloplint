//! Exponential and polynomial ambiguity, after Weideman et al. 2016: in the product of the automaton
//! with itself, a component holding `(q, q)` and a pair of different states means two paths read
//! the same word from `q` back to `q` (exponential); in the triple product, a path `(p, p, q)` to
//! `(p, q, q)` means a word that loops at `p`, loops at `q` and leads from one to the other
//! (polynomial). Each finding becomes an input `prefix + pump × n + suffix` that the pattern
//! rejects, checked by counting the paths a backtracking matcher walks on it.

use super::charset::Atoms;
use super::nfa::{Automaton, End, Policy};
use std::collections::{HashMap, HashSet, VecDeque};

/// State pairs one component of the product may hold before it is skipped.
const MAX_PAIRS: usize = 20_000;
/// State triples the polynomial search may visit for one pattern.
const MAX_TRIPLES: usize = 200_000;
const CANDIDATES: usize = 8;
/// The steps an attack input must cost.
const STEPS: f64 = 1e6;
const MAX_REPEATS: usize = 100_000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Growth {
    Exponential,
    /// Steps grow as the input's length to this power.
    Polynomial(u32),
}

/// An input that makes a backtracking matcher take over a million steps and then fail.
#[derive(Clone, Debug)]
pub struct Attack {
    pub growth: Growth,
    pub prefix: Vec<u32>,
    pub pump: Vec<u32>,
    pub suffix: Vec<u32>,
    pub repeats: usize,
}

impl Attack {
    /// The input as a JavaScript expression: `'<' + 'a'.repeat(25) + '!'`.
    pub fn input(&self) -> String {
        let mut parts = Vec::new();
        if !self.prefix.is_empty() {
            parts.push(quote(&self.prefix));
        }
        parts.push(format!("{}.repeat({})", quote(&self.pump), self.repeats));
        if !self.suffix.is_empty() {
            parts.push(quote(&self.suffix));
        }
        parts.join(" + ")
    }
}

fn quote(text: &[u32]) -> String {
    let mut out = String::from("'");
    for &c in text {
        match c {
            0x27 => out.push_str("\\'"),
            0x5C => out.push_str("\\\\"),
            0x0A => out.push_str("\\n"),
            0x09 => out.push_str("\\t"),
            0x0D => out.push_str("\\r"),
            0x20..=0x7E => out.push(char::from_u32(c).unwrap_or('?')),
            0..=0xFFFF => out.push_str(&format!("\\u{c:04X}")),
            _ => out.push_str(&format!("\\u{{{c:X}}}")),
        }
    }
    out.push('\'');
    out
}

/// A move of the automaton: from an entry, one character of a set, to an entry.
struct Move {
    /// The path's index in its entry's closure: two moves of one entry are two choices.
    id: usize,
    atoms: Atoms,
    to: usize,
    ways: f64,
}

struct Search<'a> {
    a: &'a Automaton,
    moves: Vec<Vec<Move>>,
    /// Each entry's strongly connected component.
    component: Vec<usize>,
    /// The components with a cycle, as lists of their entries.
    cyclic: Vec<Vec<usize>>,
}

pub fn attack(a: &Automaton) -> Option<Attack> {
    let moves: Vec<Vec<Move>> = a
        .paths
        .iter()
        .map(|paths| {
            paths
                .iter()
                .enumerate()
                .filter_map(|(id, p)| match &p.end {
                    End::Move { atoms, to } => atoms.first().map(|_| Move { id, atoms: atoms.clone(), to: *to, ways: p.ways }),
                    End::Done => None,
                })
                .collect()
        })
        .collect();
    let reachable = reach(&moves, a.start);
    let component = components(a.len(), |x| moves[x].iter().map(|m| m.to).collect());
    let mut members: HashMap<usize, Vec<usize>> = HashMap::new();
    for x in (0..a.len()).filter(|x| reachable.contains(x)) {
        members.entry(component[x]).or_default().push(x);
    }
    let mut cyclic: Vec<Vec<usize>> = members.into_values().filter(|m| m.len() > 1 || moves[m[0]].iter().any(|mv| mv.to == m[0])).collect();
    cyclic.sort();
    let search = Search { a, moves, component, cyclic };
    let exponential = search.exponential();
    if let Some(found) = exponential.into_iter().take(CANDIDATES).find_map(|(at, pump)| search.verify(at, pump)) {
        return Some(found);
    }
    search.polynomial().into_iter().take(CANDIDATES).find_map(|(at, pump)| search.verify(at, pump))
}

impl Search<'_> {
    fn rep(&self, atoms: &Atoms) -> Option<u32> {
        atoms.first().map(|atom| self.a.alphabet.rep(atom))
    }

    /// A word leading from pair `from` to pair `to` in `graph`; empty when they are the same.
    fn walk(from: usize, to: usize, graph: impl Fn(usize) -> Vec<(usize, u32)>) -> Option<Vec<u32>> {
        if from == to { Some(Vec::new()) } else { bfs(from, |x| x == to, graph) }
    }

    /// Per component with a cycle, an entry `q` and a word with two paths from `q` back to `q`.
    fn exponential(&self) -> Vec<(usize, Vec<u32>)> {
        let mut out = Vec::new();
        for members in &self.cyclic {
            let m = members.len();
            if m * m > MAX_PAIRS {
                continue;
            }
            let local: HashMap<usize, usize> = members.iter().enumerate().map(|(i, x)| (*x, i)).collect();
            // Per pair `i * m + j`: the pairs one common character leads to, and whether the step
            // stays on the diagonal through two different choices.
            let mut edges: Vec<Vec<(usize, u32, bool)>> = vec![Vec::new(); m * m];
            for (i, &x) in members.iter().enumerate() {
                for (j, &y) in members.iter().enumerate() {
                    for mx in self.moves[x].iter().filter(|mv| local.contains_key(&mv.to)) {
                        for my in self.moves[y].iter().filter(|mv| local.contains_key(&mv.to)) {
                            let Some(c) = self.rep(&mx.atoms.and(&my.atoms)) else { continue };
                            let branch = i == j && mx.to == my.to && (mx.id != my.id || mx.ways >= 2.0);
                            edges[i * m + j].push((local[&mx.to] * m + local[&my.to], c, branch));
                        }
                    }
                }
            }
            let pair_component = components(m * m, |v| edges[v].iter().map(|e| e.0).collect());
            let mut back: Vec<Vec<(usize, u32)>> = vec![Vec::new(); m * m];
            for (v, out) in edges.iter().enumerate() {
                for &(to, c, _) in out.iter().filter(|e| pair_component[e.0] == pair_component[v]) {
                    back[to].push((v, c));
                }
            }
            // A pair component is ambiguous when it holds an off-diagonal pair or a step with two choices.
            let mut ambiguous = vec![false; m * m];
            for (v, out) in edges.iter().enumerate() {
                if v / m != v % m || out.iter().any(|e| e.2 && pair_component[e.0] == pair_component[v]) {
                    ambiguous[pair_component[v]] = true;
                }
            }
            let mut best: Option<(usize, usize, Vec<u32>)> = None;
            for (i, &q) in members.iter().enumerate() {
                let diagonal = i * m + i;
                let component = pair_component[diagonal];
                if !ambiguous[component] {
                    continue;
                }
                let forward =
                    tree(diagonal, |v| edges[v].iter().filter(|e| pair_component[e.0] == component).map(|e| (e.0, e.1)).collect());
                let backward = tree(diagonal, |v| back[v].clone());
                // Leave the diagonal at an off-diagonal pair, or through two choices of one step.
                let off = forward
                    .keys()
                    .filter(|v| *v / m != *v % m && backward.contains_key(v))
                    .map(|&v| (path(&forward, v), path(&backward, v).into_iter().rev().collect()));
                let split =
                    forward.keys().flat_map(|&v| edges[v].iter().filter(|e| e.2 && backward.contains_key(&e.0)).map(move |e| (v, e)));
                let split =
                    split.map(|(v, &(to, c, _))| ([path(&forward, v), vec![c]].concat(), path(&backward, to).into_iter().rev().collect()));
                let Some(pump) = off.chain(split).map(|(a, b): (Vec<u32>, Vec<u32>)| [a, b].concat()).min_by_key(Vec::len) else {
                    continue;
                };
                let Some(prefix) = self.prefix(q) else { continue };
                if best.as_ref().is_none_or(|(_, cost, _)| prefix.len() + pump.len() < *cost) {
                    best = Some((q, prefix.len() + pump.len(), pump));
                }
            }
            out.extend(best.map(|(at, _, pump)| (at, pump)));
        }
        out
    }

    /// Per pair of components with cycles, one reaching the other, an entry `p` of the first and a
    /// word that loops at `p`, loops at some `q` of the second and leads from `p` to `q`.
    fn polynomial(&self) -> Vec<(usize, Vec<u32>)> {
        let mut out = Vec::new();
        let mut budget = MAX_TRIPLES;
        let reaches: Vec<HashSet<usize>> = self.cyclic.iter().map(|m| reach(&self.moves, m[0])).collect();
        let mut back: Vec<Vec<usize>> = vec![Vec::new(); self.moves.len()];
        for (x, moves) in self.moves.iter().enumerate() {
            for m in moves {
                back[m.to].push(x);
            }
        }
        for (c1, first) in self.cyclic.iter().enumerate() {
            'pair: for (c2, second) in self.cyclic.iter().enumerate() {
                if c1 == c2 || !reaches[c1].contains(&second[0]) {
                    continue;
                }
                let (home, away) = (self.component[first[0]], self.component[second[0]]);
                let leads_back = reached(second[0], |x| back[x].clone());
                let between: HashSet<usize> = reaches[c1].intersection(&leads_back).copied().collect();
                for &p in first {
                    for &q in second {
                        let graph = |(x, y, z): (usize, usize, usize)| {
                            let mut next = Vec::new();
                            for mx in self.moves[x].iter().filter(|mv| self.component[mv.to] == home) {
                                for my in self.moves[y].iter().filter(|mv| between.contains(&mv.to)) {
                                    for mz in self.moves[z].iter().filter(|mv| self.component[mv.to] == away) {
                                        if let Some(c) = self.rep(&mx.atoms.and(&my.atoms).and(&mz.atoms)) {
                                            next.push(((mx.to, my.to, mz.to), c));
                                        }
                                    }
                                }
                            }
                            next
                        };
                        let found = bfs_bounded((p, p, q), |t| t == (p, q, q), graph, &mut budget);
                        if budget == 0 {
                            return out;
                        }
                        if let Some(pump) = found {
                            out.push((p, pump));
                            continue 'pair;
                        }
                    }
                }
            }
        }
        out
    }

    /// The shortest word from the start to `to`.
    fn prefix(&self, to: usize) -> Option<Vec<u32>> {
        Self::walk(self.a.start, to, |x| self.moves[x].iter().filter_map(|m| Some((m.to, self.rep(&m.atoms)?))).collect())
    }

    /// Whether a match attempt at the start of `input` fails, however its lookarounds turn out.
    fn fails(&self, input: &[u32]) -> bool {
        !self.a.matches(self.a.start, input, 0, Policy::May)
    }

    /// The pump at `at` as an attack: a suffix the pattern rejects, the growth the step count shows,
    /// and the repeat count past a million steps. `None` when no suffix makes the match fail.
    fn verify(&self, at: usize, pump: Vec<u32>) -> Option<Attack> {
        let prefix = self.prefix(at)?;
        let input = |k: usize, suffix: &[u32]| [prefix.clone(), pump.repeat(k), suffix.to_vec()].concat();
        let reps: Vec<u32> = (0..self.a.alphabet.len()).map(|x| self.a.alphabet.rep(x)).collect();
        let suffixes = std::iter::once(Vec::new())
            .chain(reps.iter().map(|c| vec![*c]))
            .chain(reps.iter().flat_map(|a| reps.iter().map(|b| vec![*a, *b])).take(256));
        let suffix = suffixes.into_iter().find(|s| [4, 5].iter().all(|k| self.fails(&input(*k, s))))?;
        let steps = |k: usize| self.a.steps(&input(k, &suffix));
        let growth = if steps(16) > 64.0 * steps(8) {
            Growth::Exponential
        } else {
            let degree = (steps(64) / steps(32)).log2().round();
            if degree < 2.0 {
                return None;
            }
            Growth::Polynomial(degree.min(4.0) as u32)
        };
        let mut high = 1;
        while steps(high) < STEPS {
            high *= 2;
            if high > MAX_REPEATS {
                return None;
            }
        }
        let mut low = high / 2;
        while high - low > 1 {
            let mid = (low + high) / 2;
            if steps(mid) >= STEPS { high = mid } else { low = mid }
        }
        self.fails(&input(high, &suffix)).then(|| Attack { growth, prefix: prefix.clone(), pump: pump.clone(), suffix, repeats: high })
    }
}

/// A breadth-first tree from `root`: each reached node's parent and the character leading to it.
fn tree(root: usize, next: impl Fn(usize) -> Vec<(usize, u32)>) -> HashMap<usize, Option<(usize, u32)>> {
    let mut parent = HashMap::from([(root, None)]);
    let mut queue = VecDeque::from([root]);
    while let Some(node) = queue.pop_front() {
        for (to, c) in next(node) {
            if let std::collections::hash_map::Entry::Vacant(slot) = parent.entry(to) {
                slot.insert(Some((node, c)));
                queue.push_back(to);
            }
        }
    }
    parent
}

/// The characters from a tree's root to `node`.
fn path(tree: &HashMap<usize, Option<(usize, u32)>>, mut node: usize) -> Vec<u32> {
    let mut word = Vec::new();
    while let Some(Some((parent, c))) = tree.get(&node) {
        word.push(*c);
        node = *parent;
    }
    word.reverse();
    word
}

/// The entries reachable from `from`, itself included.
fn reach(moves: &[Vec<Move>], from: usize) -> HashSet<usize> {
    reached(from, |x| moves[x].iter().map(|m| m.to).collect())
}

fn reached(from: usize, next: impl Fn(usize) -> Vec<usize>) -> HashSet<usize> {
    let mut seen = HashSet::from([from]);
    let mut stack = vec![from];
    while let Some(x) = stack.pop() {
        for to in next(x) {
            if seen.insert(to) {
                stack.push(to);
            }
        }
    }
    seen
}

/// The characters along a shortest path from `from` to a node `done` accepts.
fn bfs(from: usize, done: impl Fn(usize) -> bool, next: impl Fn(usize) -> Vec<(usize, u32)>) -> Option<Vec<u32>> {
    let mut budget = usize::MAX;
    bfs_bounded(from, done, next, &mut budget)
}

/// `bfs` over any node type, visiting at most `budget` nodes (shared across calls). The start
/// counts as reached only through at least one step when it is also the goal.
fn bfs_bounded<N: Copy + Eq + std::hash::Hash>(
    from: N,
    done: impl Fn(N) -> bool,
    next: impl Fn(N) -> Vec<(N, u32)>,
    budget: &mut usize,
) -> Option<Vec<u32>> {
    let mut parent: HashMap<N, Option<(N, u32)>> = HashMap::from([(from, None)]);
    let mut queue = VecDeque::from([from]);
    let mut goal = None;
    'search: while let Some(node) = queue.pop_front() {
        for (to, c) in next(node) {
            if done(to) {
                goal = Some((to, node, c));
                break 'search;
            }
            if *budget == 0 {
                return None;
            }
            if let std::collections::hash_map::Entry::Vacant(slot) = parent.entry(to) {
                *budget -= 1;
                slot.insert(Some((node, c)));
                queue.push_back(to);
            }
        }
    }
    let (_, mut node, c) = goal?;
    let mut word = vec![c];
    while let Some(Some((previous, c))) = parent.get(&node) {
        word.push(*c);
        node = *previous;
    }
    word.reverse();
    Some(word)
}

/// Tarjan's strongly connected components, iteratively: each node's component number.
fn components(n: usize, successors: impl Fn(usize) -> Vec<usize>) -> Vec<usize> {
    let adjacency: Vec<Vec<usize>> = (0..n).map(successors).collect();
    let (mut index, mut low, mut on_stack) = (vec![usize::MAX; n], vec![0; n], vec![false; n]);
    let (mut component, mut stack, mut next_index, mut next_component) = (vec![usize::MAX; n], Vec::new(), 0, 0);
    for root in 0..n {
        if index[root] != usize::MAX {
            continue;
        }
        let mut frames = vec![(root, 0)];
        index[root] = next_index;
        low[root] = next_index;
        next_index += 1;
        stack.push(root);
        on_stack[root] = true;
        while let Some(&mut (v, ref mut child)) = frames.last_mut() {
            if let Some(&w) = adjacency[v].get(*child) {
                *child += 1;
                if index[w] == usize::MAX {
                    index[w] = next_index;
                    low[w] = next_index;
                    next_index += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    frames.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
                continue;
            }
            frames.pop();
            if let Some(&(parent, _)) = frames.last() {
                low[parent] = low[parent].min(low[v]);
            }
            if low[v] == index[v] {
                while let Some(w) = stack.pop() {
                    on_stack[w] = false;
                    component[w] = next_component;
                    if w == v {
                        break;
                    }
                }
                next_component += 1;
            }
        }
    }
    component
}
