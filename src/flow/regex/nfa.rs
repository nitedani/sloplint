//! Thompson's construction with the language's rule for empty iterations, then each state's closure
//! over its empty moves: the automaton the ambiguity search walks and the step counter runs.
//!
//! An iteration past a quantifier's minimum that consumes nothing fails (ECMA-262 `RepeatMatcher`),
//! so every optional iteration is bracketed by `Enter` and `Leave`, and a closure may only `Leave`
//! an iteration it did not `Enter` itself.

use super::charset::{self, Alphabet, Atoms, LINE_TERMINATORS, Set};
use super::syntax::{Anchor, Flags, Node};
use std::collections::HashMap;

const MAX_STATES: usize = 4_000;
const MAX_UNROLLED: u32 = 100;
/// Edges one closure may follow before the automaton is given up as too large to read.
const MAX_CLOSURE: usize = 4_000;

/// A way through a closure as the walk finds it: its guards, and the character edge it ends in as
/// `(set, target)`, or `None` at the end of the match.
type RawPath = (Vec<usize>, Option<(usize, usize)>);

enum Edge {
    Eps(usize),
    /// A character of `sets[_]`.
    Char(usize, usize),
    Guard(usize, usize),
    Enter(u32, usize),
    Leave(u32, usize),
    /// The match, or the lookahead holding this state, is complete.
    Done,
}

/// A zero-width test of the position.
#[derive(Clone, Copy)]
pub enum Guard {
    Start,
    End,
    LineStart,
    LineEnd,
    Word,
    NotWord,
    /// A lookahead whose body starts at entry `start`.
    Ahead {
        start: usize,
        negate: bool,
    },
    /// A lookbehind: never evaluated, so it holds for `May` and fails for `Must`.
    Behind,
}

/// How a guard the automaton cannot decide is taken: as passing (`May`, to over-approximate what
/// matches) or as failing (`Must`, to under-approximate the paths a matcher walks).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Policy {
    May,
    Must,
}

impl Policy {
    fn flip(self) -> Policy {
        match self {
            Policy::May => Policy::Must,
            Policy::Must => Policy::May,
        }
    }
}

/// One way through a closure: the guards it passes and what it ends in, with how many distinct
/// choice sequences of a backtracking matcher lead the same way.
pub struct Path {
    pub guards: Vec<usize>,
    pub end: End,
    pub ways: f64,
}

pub enum End {
    /// Read a character of `atoms`, then continue from entry `to`.
    Move {
        atoms: Atoms,
        to: usize,
    },
    Done,
}

/// The automaton over entries: the main start, each lookahead's start and every state a character
/// leads to. Each entry has the paths its closure takes to the next character or to the end.
pub struct Automaton {
    pub alphabet: Alphabet,
    pub guards: Vec<Guard>,
    pub paths: Vec<Vec<Path>>,
    pub start: usize,
}

struct Builder {
    states: Vec<Vec<Edge>>,
    sets: Vec<Set>,
    guards: Vec<Guard>,
    loops: u32,
    multiline: bool,
    readable: bool,
}

/// The automaton of a pattern, or `None` for one with a backreference or past the size bounds.
pub fn build(node: &Node, flags: Flags) -> Option<Automaton> {
    let mut b = Builder { states: Vec::new(), sets: Vec::new(), guards: Vec::new(), loops: 0, multiline: flags.multiline, readable: true };
    let done = b.state(vec![Edge::Done]);
    let start = b.compile(node, done);
    if !b.readable {
        return None;
    }
    let alphabet = Alphabet::new(&b.sets.iter().collect::<Vec<_>>(), flags.max());
    let atoms: Vec<Atoms> = b.sets.iter().map(|s| alphabet.atoms(s)).collect();
    let lookaheads = b.guards.iter().filter_map(|g| if let Guard::Ahead { start, .. } = g { Some(*start) } else { None });
    let targets = b.states.iter().flatten().filter_map(|e| if let Edge::Char(_, to) = e { Some(*to) } else { None });
    let (mut entries, mut index) = (Vec::new(), HashMap::new());
    for state in std::iter::once(start).chain(lookaheads).chain(targets) {
        index.entry(state).or_insert_with(|| {
            entries.push(state);
            entries.len() - 1
        });
    }
    let guards = b
        .guards
        .iter()
        .map(|g| if let Guard::Ahead { start, negate } = *g { Guard::Ahead { start: index[&start], negate } } else { *g })
        .collect();
    let mut paths = Vec::with_capacity(entries.len());
    for &entry in &entries {
        let mut raw = Vec::new();
        let mut budget = MAX_CLOSURE;
        b.walk(entry, &mut Vec::new(), &mut Vec::new(), &mut raw, &mut budget);
        if budget == 0 {
            return None;
        }
        let mut merged: Vec<(RawPath, f64)> = Vec::new();
        for (mut guards, end) in raw {
            guards.sort_unstable();
            guards.dedup();
            let path = (guards, end);
            match merged.iter_mut().find(|(p, _)| *p == path) {
                Some(found) => found.1 += 1.0,
                None => merged.push((path, 1.0)),
            }
        }
        paths.push(
            merged
                .into_iter()
                .map(|((guards, end), ways)| Path {
                    guards,
                    end: match end {
                        Some((set, to)) => End::Move { atoms: atoms[set].clone(), to: index[&to] },
                        None => End::Done,
                    },
                    ways,
                })
                .collect(),
        );
    }
    Some(Automaton { alphabet, guards, paths, start: 0 })
}

impl Builder {
    fn state(&mut self, edges: Vec<Edge>) -> usize {
        if self.states.len() >= MAX_STATES {
            self.readable = false;
        }
        self.states.push(edges);
        self.states.len() - 1
    }

    fn guard(&mut self, guard: Guard, next: usize) -> usize {
        self.guards.push(guard);
        self.state(vec![Edge::Guard(self.guards.len() - 1, next)])
    }

    /// The start of `node`, which continues to `next`.
    fn compile(&mut self, node: &Node, next: usize) -> usize {
        if !self.readable {
            return next;
        }
        match node {
            Node::Char(set) => {
                self.sets.push(set.clone());
                self.state(vec![Edge::Char(self.sets.len() - 1, next)])
            }
            Node::Seq(items) => items.iter().rev().fold(next, |next, item| self.compile(item, next)),
            Node::Alt(branches) => {
                let starts: Vec<Edge> = branches.iter().map(|b| Edge::Eps(self.compile(b, next))).collect();
                self.state(starts)
            }
            Node::Repeat { node, min, max } => {
                if *min > MAX_UNROLLED || max.is_some_and(|m| m > MAX_UNROLLED) {
                    self.readable = false;
                    return next;
                }
                let mut start = match max {
                    None => {
                        let head = self.state(Vec::new());
                        let l = self.next_loop();
                        let leave = self.state(vec![Edge::Leave(l, head)]);
                        let body = self.compile(node, leave);
                        self.states[head] = vec![Edge::Enter(l, body), Edge::Eps(next)];
                        head
                    }
                    Some(max) => (*min..*max).fold(next, |rest, _| {
                        let l = self.next_loop();
                        let leave = self.state(vec![Edge::Leave(l, rest)]);
                        let body = self.compile(node, leave);
                        self.state(vec![Edge::Enter(l, body), Edge::Eps(next)])
                    }),
                };
                for _ in 0..*min {
                    start = self.compile(node, start);
                }
                start
            }
            Node::Assert(anchor) => {
                let guard = match (anchor, self.multiline) {
                    (Anchor::Start, false) => Guard::Start,
                    (Anchor::Start, true) => Guard::LineStart,
                    (Anchor::End, false) => Guard::End,
                    (Anchor::End, true) => Guard::LineEnd,
                    (Anchor::Word, _) => Guard::Word,
                    (Anchor::NotWord, _) => Guard::NotWord,
                };
                self.guard(guard, next)
            }
            Node::Look { node, ahead: true, negate } => {
                let done = self.state(vec![Edge::Done]);
                let start = self.compile(node, done);
                self.guard(Guard::Ahead { start, negate: *negate }, next)
            }
            Node::Look { ahead: false, .. } => self.guard(Guard::Behind, next),
            Node::BackRef => {
                self.readable = false;
                next
            }
        }
    }

    fn next_loop(&mut self) -> u32 {
        self.loops += 1;
        self.loops
    }

    /// Every way from `state` to a character or the end without consuming anything.
    fn walk(&self, state: usize, entered: &mut Vec<u32>, guards: &mut Vec<usize>, out: &mut Vec<RawPath>, budget: &mut usize) {
        for edge in &self.states[state] {
            if *budget == 0 {
                return;
            }
            *budget -= 1;
            match *edge {
                Edge::Eps(to) => self.walk(to, entered, guards, out, budget),
                Edge::Char(set, to) => out.push((guards.clone(), Some((set, to)))),
                Edge::Done => out.push((guards.clone(), None)),
                Edge::Guard(g, to) => {
                    guards.push(g);
                    self.walk(to, entered, guards, out, budget);
                    guards.pop();
                }
                Edge::Enter(l, to) => {
                    entered.push(l);
                    self.walk(to, entered, guards, out, budget);
                    entered.pop();
                }
                Edge::Leave(l, to) => {
                    if !entered.contains(&l) {
                        self.walk(to, entered, guards, out, budget);
                    }
                }
            }
        }
    }
}

type Memo = HashMap<(usize, usize, Policy), bool>;

impl Automaton {
    pub fn len(&self) -> usize {
        self.paths.len()
    }

    fn holds(&self, guard: usize, s: &[u32], i: usize, policy: Policy, memo: &mut Memo) -> bool {
        let terminator = |c: u32| LINE_TERMINATORS.contains(&c);
        let word = |j: Option<usize>| j.and_then(|j| s.get(j)).is_some_and(|c| charset::is_word(*c));
        match self.guards[guard] {
            Guard::Start => i == 0,
            Guard::End => i == s.len(),
            Guard::LineStart => i == 0 || terminator(s[i - 1]),
            Guard::LineEnd => i == s.len() || terminator(s[i]),
            Guard::Word => word(i.checked_sub(1)) != word(Some(i)),
            Guard::NotWord => word(i.checked_sub(1)) == word(Some(i)),
            Guard::Ahead { start, negate } => {
                if let Some(known) = memo.get(&(guard, i, policy)) {
                    return *known;
                }
                let holds = if negate { !self.matches(start, s, i, policy.flip()) } else { self.matches(start, s, i, policy) };
                memo.insert((guard, i, policy), holds);
                holds
            }
            Guard::Behind => policy == Policy::May,
        }
    }

    /// Whether the automaton from entry `from` matches some prefix of `s[at..]`.
    pub fn matches(&self, from: usize, s: &[u32], at: usize, policy: Policy) -> bool {
        let atoms: Vec<usize> = s.iter().map(|c| self.alphabet.atom(*c)).collect();
        let mut memo = Memo::new();
        let mut active = vec![false; self.len()];
        active[from] = true;
        for i in at..=s.len() {
            let mut next = vec![false; self.len()];
            let mut any = false;
            for x in (0..self.len()).filter(|x| active[*x]) {
                for path in &self.paths[x] {
                    if !path.guards.iter().all(|g| self.holds(*g, s, i, policy, &mut memo)) {
                        continue;
                    }
                    match &path.end {
                        End::Done => return true,
                        End::Move { atoms: set, to } => {
                            if atoms.get(i).is_some_and(|atom| set.has(*atom)) {
                                next[*to] = true;
                                any = true;
                            }
                        }
                    }
                }
            }
            if !any {
                return false;
            }
            active = next;
        }
        false
    }

    /// The partial paths a backtracking matcher walks from the start of `s`: on an input the
    /// pattern rejects it walks every one of them, so this is a lower bound of its steps.
    pub fn steps(&self, s: &[u32]) -> f64 {
        let atoms: Vec<usize> = s.iter().map(|c| self.alphabet.atom(*c)).collect();
        let mut memo = Memo::new();
        let mut counts = vec![0.0; self.len()];
        counts[self.start] = 1.0;
        let mut total = 0.0;
        for i in 0..=s.len() {
            let mut next = vec![0.0; self.len()];
            for x in (0..self.len()).filter(|x| counts[*x] > 0.0) {
                total += counts[x];
                for path in &self.paths[x] {
                    if let End::Move { atoms: set, to } = &path.end
                        && atoms.get(i).is_some_and(|atom| set.has(*atom))
                        && path.guards.iter().all(|g| self.holds(*g, s, i, Policy::Must, &mut memo))
                    {
                        next[*to] += counts[x] * path.ways;
                    }
                }
            }
            counts = next;
        }
        total
    }
}
