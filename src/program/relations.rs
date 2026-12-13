//! Finite-domain relations over an owner's cells. A missing level in the diagram means any value at that level.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::fmt;

pub type Cube = Vec<Option<usize>>;
type Id = usize;
const EMPTY: Id = 0;
const ALL: Id = 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum UseRole {
    Construct,
    Read,
    Mutate,
    PassThrough,
    Invoke,
    Publish,
    Escape,
}

/// A cut is the end of one observable step. A missing write keeps the old cell, a write of None forgets it.
#[derive(Clone, Debug)]
pub struct Transition {
    pub enabled: Vec<(usize, usize)>,
    pub writes: Vec<(usize, Option<usize>)>,
    pub cut: usize,
}

/// Little-endian base 10^9 digits, from the state relation through the composed plan.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Count(Vec<u32>);

impl Count {
    pub fn add(&mut self, other: &Self) {
        self.0.resize(self.0.len().max(other.0.len()), 0);
        let mut carry = 0;
        for (i, digit) in self.0.iter_mut().enumerate() {
            let sum = *digit + other.0.get(i).copied().unwrap_or_default() + carry;
            *digit = sum % 1_000_000_000;
            carry = sum / 1_000_000_000;
        }
        if carry != 0 {
            self.0.push(carry);
        }
    }

    fn multiply(&mut self, n: usize) {
        let mut carry = 0u128;
        for digit in &mut self.0 {
            let product = u128::from(*digit) * n as u128 + carry;
            *digit = (product % 1_000_000_000) as u32;
            carry = product / 1_000_000_000;
        }
        while carry != 0 {
            self.0.push((carry % 1_000_000_000) as u32);
            carry /= 1_000_000_000;
        }
    }

    pub fn as_u64(&self) -> Option<u64> {
        self.0.iter().rev().try_fold(0u64, |n, &d| n.checked_mul(1_000_000_000)?.checked_add(u64::from(d)))
    }

    pub fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    /// The difference of two proved counts (the second is a subset of the first).
    pub fn difference(&self, other: &Self) -> Self {
        assert!(self >= other);
        let mut result = self.clone();
        let mut borrow = 0i64;
        for (i, digit) in result.0.iter_mut().enumerate() {
            let value = i64::from(*digit) - i64::from(other.0.get(i).copied().unwrap_or_default()) - borrow;
            *digit = value.rem_euclid(1_000_000_000) as u32;
            borrow = i64::from(value < 0);
        }
        result.normalize();
        result
    }

    fn normalize(&mut self) {
        while self.0.last() == Some(&0) {
            self.0.pop();
        }
    }

    /// Split count + 1 into its leading 32–64 bits and a binary exponent.
    /// The impact calculation uses a 1.31 mantissa, even for large products.
    pub fn leading_successor(&self) -> (u64, u64) {
        if let Some(small) = self.as_u64().and_then(|n| n.checked_add(1)) {
            return (small, 0);
        }
        let mut number = self.clone();
        number.add(&Count(vec![1]));
        let mut shift = 0;
        loop {
            if let Some(n) = number.as_u64() {
                return (n, shift);
            }
            let mut remainder = 0u64;
            for digit in number.0.iter_mut().rev() {
                let value = remainder * 1_000_000_000 + u64::from(*digit);
                *digit = (value >> 32) as u32;
                remainder = value & u64::from(u32::MAX);
            }
            number.normalize();
            shift += 32;
        }
    }
}

impl Ord for Count {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0.len().cmp(&other.0.len()).then_with(|| self.0.iter().rev().cmp(other.0.iter().rev()))
    }
}

impl PartialOrd for Count {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl std::iter::Sum for Count {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        let mut total = Self::default();
        for n in iter {
            total.add(&n);
        }
        total
    }
}

impl serde::Serialize for Count {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        // JavaScript decodes a JSON number into a double. Wider products must
        // travel as decimal strings to reach the offline report losslessly.
        match self.as_u64() {
            Some(n) if n < (1 << 53) => serializer.serialize_u64(n),
            _ => serializer.collect_str(self),
        }
    }
}

impl fmt::Display for Count {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Some((head, tail)) = self.0.split_last() else { return f.write_str("0") };
        write!(f, "{head}")?;
        for digit in tail.iter().rev() {
            write!(f, "{digit:09}")?;
        }
        Ok(())
    }
}

#[derive(Clone, Debug)]
pub struct Invariant {
    pub cells: Vec<usize>,
    pub raw: Count,
    pub reachable: Count,
    pub excluded: Count,
    pub allowed: Vec<Cube>,
    pub forbidden: Vec<Cube>,
}

#[derive(Clone, Hash, PartialEq, Eq)]
struct Node {
    level: usize,
    children: Vec<Id>,
}

#[derive(Clone, Copy, Hash, PartialEq, Eq)]
enum Op {
    Union,
    Intersect,
    Minus,
}

struct Diagram {
    sizes: Vec<usize>,
    nodes: Vec<Node>,
    unique: HashMap<Node, Id>,
    apply: HashMap<(Op, Id, Id), Id>,
}

impl Diagram {
    fn new(sizes: Vec<usize>) -> Self {
        let terminal = Node { level: sizes.len(), children: Vec::new() };
        Self { sizes, nodes: vec![terminal; 2], unique: HashMap::new(), apply: HashMap::new() }
    }

    fn intern(&mut self, level: usize, children: Vec<Id>) -> Id {
        if children.iter().all(|&id| id == children[0]) {
            return children[0];
        }
        let node = Node { level, children };
        *self.unique.entry(node.clone()).or_insert_with(|| {
            self.nodes.push(node);
            self.nodes.len() - 1
        })
    }

    fn cube(&mut self, cube: &[Option<usize>]) -> Id {
        let mut root = ALL;
        for (level, value) in cube.iter().enumerate().rev() {
            if let Some(value) = *value {
                let mut children = vec![EMPTY; self.sizes[level]];
                children[value] = root;
                root = self.intern(level, children);
            }
        }
        root
    }

    fn edge(&self, root: Id, level: usize, v: usize) -> Id {
        let node = &self.nodes[root];
        if node.level == level { node.children[v] } else { root }
    }

    fn combine(&mut self, op: Op, a: Id, b: Id) -> Id {
        match op {
            Op::Union if a == ALL || b == EMPTY || a == b => return a,
            Op::Union if b == ALL || a == EMPTY => return b,
            Op::Intersect if a == EMPTY || b == ALL || a == b => return a,
            Op::Intersect if b == EMPTY || a == ALL => return b,
            Op::Minus if a == EMPTY || b == ALL || a == b => return EMPTY,
            Op::Minus if b == EMPTY => return a,
            _ => {}
        }
        if let Some(&answer) = self.apply.get(&(op, a, b)) {
            return answer;
        }
        let level = self.nodes[a].level.min(self.nodes[b].level);
        let children = (0..self.sizes[level]).map(|v| self.combine(op, self.edge(a, level, v), self.edge(b, level, v))).collect();
        let answer = self.intern(level, children);
        self.apply.insert((op, a, b), answer);
        answer
    }

    fn exists(&mut self, root: Id, remove: &[bool], memo: &mut HashMap<Id, Id>) -> Id {
        if root <= ALL {
            return root;
        }
        if let Some(&result) = memo.get(&root) {
            return result;
        }
        let level = self.nodes[root].level;
        let mut children = self.nodes[root].children.clone();
        for child in &mut children {
            *child = self.exists(*child, remove, memo);
        }
        let result = if remove[level] {
            children.into_iter().fold(EMPTY, |a, b| self.combine(Op::Union, a, b))
        } else {
            self.intern(level, children)
        };
        memo.insert(root, result);
        result
    }

    fn count(&self, root: Id, cells: &[usize]) -> Count {
        fn visit(dd: &Diagram, root: Id, cells: &[usize], memo: &mut HashMap<Id, Count>) -> Count {
            if root == EMPTY {
                return Count::default();
            }
            let node = &dd.nodes[root];
            let skip = cells.partition_point(|&i| i < node.level);
            let mut count = if root == ALL {
                Count(vec![1])
            } else if let Some(count) = memo.get(&root) {
                count.clone()
            } else {
                let mut sum = Count::default();
                for &child in &node.children {
                    sum.add(&visit(dd, child, &cells[skip + 1..], memo));
                }
                memo.insert(root, sum.clone());
                sum
            };
            for &i in &cells[..skip] {
                count.multiply(dd.sizes[i]);
            }
            count
        }
        visit(self, root, cells, &mut HashMap::new())
    }

    /// Take one path, then free every additional coordinate the region permits.
    fn cover(&mut self, region: Id, disjoint: bool) -> Vec<Cube> {
        let paths = self.widen(region, disjoint, None);
        if !disjoint || paths.len() <= 1 {
            return paths;
        }
        // A skipped level on one path may be the discriminant of a shorter cover.
        // Also widen from the first point, keeping unrelated dimensions free.
        let active: Vec<_> = (0..self.sizes.len()).filter(|&i| paths.iter().any(|p| p[i].is_some())).collect();
        let points = self.widen(region, true, Some(&active));
        let cost = |cover: &[Cube]| (cover.len(), cover.iter().flatten().filter(|v| v.is_some()).count());
        if (cost(&paths), &paths) < (cost(&points), &points) { paths } else { points }
    }

    fn widen(&mut self, region: Id, disjoint: bool, active: Option<&[usize]>) -> Vec<Cube> {
        let mut remaining = region;
        let mut result = Vec::new();
        let mut joined = EMPTY;
        while remaining != EMPTY {
            let mut path = vec![None; self.sizes.len()];
            for &i in active.unwrap_or_default() {
                path[i] = Some(0);
            }
            let mut next = remaining;
            while next != ALL {
                let node = &self.nodes[next];
                let v = node.children.iter().position(|&id| id != EMPTY).expect("nonempty path");
                path[node.level] = Some(v);
                next = node.children[v];
            }
            let inside = if disjoint { remaining } else { region };
            for i in 0..path.len() {
                if let Some(v) = path[i].take() {
                    let wider = self.cube(&path);
                    if self.combine(Op::Minus, wider, inside) != EMPTY {
                        path[i] = Some(v);
                    }
                }
            }
            let covered = self.cube(&path);
            remaining = self.combine(Op::Minus, remaining, covered);
            joined = self.combine(Op::Union, joined, covered);
            result.push(path);
        }
        assert_eq!(joined, region, "the variants must imply the invariant in both directions");
        result
    }
}

/// A guarded overwrite is a relational product with equality on every untouched cell.
/// Eliminate the overwritten old levels and reuse their indices for the corresponding primed levels.
struct Step {
    guard: Id,
    forget: Vec<bool>,
    assignment: Id,
    cut: usize,
}

impl Step {
    fn image(&self, dd: &mut Diagram, states: Id) -> Id {
        let enabled = dd.combine(Op::Intersect, states, self.guard);
        let kept = dd.exists(enabled, &self.forget, &mut HashMap::new());
        dd.combine(Op::Intersect, kept, self.assignment)
    }
}

pub struct Machine {
    dd: Diagram,
    initial: Id,
    steps: Vec<Step>,
    cuts: BTreeMap<usize, Id>,
    reachable: Id,
}

impl Machine {
    pub fn new(sizes: Vec<usize>) -> Self {
        Self { dd: Diagram::new(sizes), initial: EMPTY, steps: Vec::new(), cuts: BTreeMap::new(), reachable: EMPTY }
    }

    pub fn start(&mut self, cube: &[Option<usize>]) {
        let root = self.dd.cube(cube);
        self.initial = self.dd.combine(Op::Union, self.initial, root);
    }

    pub fn step(&mut self, transition: Transition) {
        let mut predicate = vec![None; self.dd.sizes.len()];
        for (i, v) in transition.enabled {
            if predicate[i].is_some_and(|prior| prior != v) {
                return;
            }
            predicate[i] = Some(v);
        }
        let guard = self.dd.cube(&predicate);
        predicate.fill(None);
        let mut forget = vec![false; predicate.len()];
        for (i, v) in transition.writes {
            forget[i] = true;
            predicate[i] = v;
        }
        let assignment = self.dd.cube(&predicate);
        self.steps.push(Step { guard, forget, assignment, cut: transition.cut });
    }

    pub fn solve(&mut self) {
        self.cuts = BTreeMap::from([(0, self.initial)]);
        let mut reach = self.initial;
        let mut work: VecDeque<_> = (0..self.steps.len()).collect();
        let mut queued = vec![true; self.steps.len()];
        let mut seen = vec![EMPTY; self.steps.len()];
        while let Some(i) = work.pop_front() {
            queued[i] = false;
            let step = &self.steps[i];
            let delta = self.dd.combine(Op::Minus, reach, seen[i]);
            seen[i] = reach;
            let next = step.image(&mut self.dd, delta);
            let cut = self.cuts.entry(step.cut).or_default();
            *cut = self.dd.combine(Op::Union, *cut, next);
            let added = self.dd.combine(Op::Minus, next, reach);
            if added == EMPTY {
                continue;
            }
            reach = self.dd.combine(Op::Union, reach, added);
            for (j, other) in self.steps.iter().enumerate() {
                if !queued[j] && self.dd.combine(Op::Intersect, added, other.guard) != EMPTY {
                    work.push_back(j);
                    queued[j] = true;
                }
            }
        }
        assert_eq!(self.dd.combine(Op::Minus, self.initial, reach), EMPTY);
        for step in &self.steps {
            let image = step.image(&mut self.dd, reach);
            assert_eq!(self.dd.combine(Op::Minus, image, reach), EMPTY);
            assert_eq!(self.dd.combine(Op::Minus, image, self.cuts[&step.cut]), EMPTY);
        }
        self.reachable = reach;
    }

    fn project(&mut self, cells: &[usize], cuts: &[usize]) -> Id {
        let mut remove = vec![true; self.dd.sizes.len()];
        for &cell in cells {
            remove[cell] = false;
        }
        let states = if cuts.is_empty() {
            self.reachable
        } else {
            cuts.iter().filter_map(|cut| self.cuts.get(cut)).fold(EMPTY, |a, &b| self.dd.combine(Op::Union, a, b))
        };
        self.dd.exists(states, &remove, &mut HashMap::new())
    }

    pub fn implies(&mut self, cut: usize, condition: &[(usize, usize)]) -> bool {
        let mut forbidden = vec![None; self.dd.sizes.len()];
        for &(i, value) in condition {
            forbidden[i] = Some(value);
        }
        let region = self.dd.cube(&forbidden);
        let at = self.cuts.get(&cut).copied().unwrap_or(EMPTY);
        self.dd.combine(Op::Intersect, at, region) == EMPTY
    }

    /// Each maximal forbidden cube is a hyperedge. Its support cannot cross a product separator.
    pub fn factors(&mut self, closed: &[usize]) -> Vec<Invariant> {
        if self.reachable == EMPTY {
            return Vec::new();
        }
        let live: Vec<_> = closed
            .iter()
            .copied()
            .filter(|&i| {
                let p = self.project(&[i], &[]);
                self.dd.count(p, &[i]).as_u64() != Some(1)
            })
            .collect();
        let relation = self.project(&live, &[]);
        let missing = self.dd.combine(Op::Minus, ALL, relation);
        let edges = self.dd.cover(missing, false);
        let mut component = live.iter().map(|&i| (i, i)).collect::<BTreeMap<_, _>>();
        for edge in &edges {
            let support: Vec<_> = live.iter().filter(|&&i| edge[i].is_some()).map(|i| component[i]).collect();
            if let Some(&first) = support.first() {
                for c in component.values_mut().filter(|c| support.contains(c)) {
                    *c = first;
                }
            }
        }
        let mut parts = BTreeMap::<usize, Vec<usize>>::new();
        for (cell, part) in component {
            parts.entry(part).or_default().push(cell);
        }
        let mut joined = ALL;
        let mut out = Vec::new();
        for cells in parts.into_values() {
            let local = self.project(&cells, &[]);
            joined = self.dd.combine(Op::Intersect, joined, local);
            let complement = self.dd.combine(Op::Minus, ALL, local);
            let select = |cube: &Cube| cells.iter().map(|&i| cube[i]).collect::<Cube>();
            let allowed = self.dd.cover(local, true).iter().map(select).collect();
            let mut forbidden: Vec<_> = edges.iter().map(select).filter(|e| e.iter().any(Option::is_some)).collect();
            forbidden.sort();
            out.push(Invariant {
                raw: self.dd.count(ALL, &cells),
                reachable: self.dd.count(local, &cells),
                excluded: self.dd.count(complement, &cells),
                cells,
                allowed,
                forbidden,
            });
        }
        assert_eq!(joined, relation, "the join of the projections must reproduce the relation");
        out.sort_unstable_by(|a, b| a.cells.cmp(&b.cells));
        out
    }
}

use crate::finding::Span;
use crate::model::{FileId, RepoPath, SlotValue};

pub type Owner = (FileId, usize);

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Participant {
    pub file: FileId,
    pub span: Span,
    pub role: UseRole,
    pub field: String,
}

#[derive(Clone, Default)]
pub struct Family {
    /// End of the declared name and start of the first member, including common payload fields.
    pub header: Option<(u32, u32)>,
    pub guards: BTreeMap<(usize, usize), (usize, usize)>,
    pub uses: BTreeSet<Participant>,
    pub states: Vec<(FileId, Vec<SlotValue>)>,
}

#[derive(Clone)]
pub struct Protocol {
    pub owner: String,
    pub at: Participant,
    pub observations: Vec<Participant>,
    pub conclusions: Vec<String>,
}

#[derive(Default)]
pub struct MachineIndex {
    pub families: BTreeMap<Owner, Family>,
    pub protocols: Vec<Protocol>,
    pub(crate) built: bool,
    pub(crate) relevant_paths: BTreeSet<RepoPath>,
    pub(crate) extra_paths: BTreeSet<RepoPath>,
    pub(crate) alias_map: BTreeMap<String, Option<RepoPath>>,
    pub(crate) groups_cache: std::sync::RwLock<BTreeMap<Owner, Vec<super::machines::Group>>>,
}

/// Replay A, replacement B and late completion A. For a different key the lookup still selects A.
pub fn guarded_completion(guard: bool, same_key: bool) -> bool {
    let mut machine = Machine::new(vec![3, 3, 3]);
    machine.start(&[Some(0), Some(1), Some(0)]);
    let replace = if same_key { 1 } else { 2 };
    machine.step(Transition { enabled: vec![(0, 0)], writes: vec![(0, Some(1)), (replace, Some(2))], cut: 1 });
    for current in [1, 2] {
        let mut writes = vec![(0, Some(2))];
        if !guard || current == 1 {
            writes.push((1, Some(0)));
        }
        machine.step(Transition { enabled: vec![(0, 1), (1, current)], writes, cut: 2 });
    }
    machine.solve();
    machine.implies(2, &[(replace, 0)])
}

/// A and B have been issued in that order. Each may finish at most once. Enumerate both
/// completion orders symbolically. A result becomes stale when a revision advances, even
/// when no later request has completed yet.
pub fn answers(generation_test: bool, revision_test: bool, same_key: bool) -> (bool, bool) {
    // done A, done B, accepted generation, revision at answer, current revision, fresh hit
    let mut machine = Machine::new(vec![2, 2, 3, 2, 2, 2]);
    machine.start(&[Some(0); 6]);
    machine.step(Transition { enabled: vec![(4, 0)], writes: vec![(4, Some(1))], cut: 1 });
    for request in 0..=1 {
        for accepted in 0..=2 {
            let generation = request + 1;
            let mut writes = vec![(request, Some(1))];
            if (request == 1 || same_key) && (!generation_test || generation > accepted) {
                // Both requests captured revision zero. The change can also occur in flight.
                writes.extend([(2, Some(generation)), (3, Some(0))]);
            }
            machine.step(Transition { enabled: vec![(request, 0), (2, accepted)], writes, cut: 2 + request });
        }
    }
    for accepted in [1, 2] {
        for current in [0, 1] {
            for saved in [0, 1] {
                machine.step(Transition {
                    enabled: vec![(2, accepted), (3, saved), (4, current)],
                    writes: vec![(5, Some(usize::from(!revision_test || current == saved)))],
                    cut: 4,
                });
            }
        }
    }
    machine.solve();
    (machine.implies(2, &[(1, 1), (2, 1)]), machine.implies(4, &[(3, 0), (4, 1), (5, 1)]))
}

#[cfg(test)]
mod tests {
    use super::{Machine, Transition};

    #[test]
    fn parity_is_one_hyperedge_even_when_every_pair_is_independent() {
        let mut m = Machine::new(vec![2; 3]);
        for bits in [[0, 0, 0], [0, 1, 1], [1, 0, 1], [1, 1, 0]] {
            m.start(&bits.map(Some));
        }
        m.solve();
        for pair in [[0, 1], [0, 2], [1, 2]] {
            let pairwise = m.project(&pair, &[]);
            assert_eq!(m.dd.count(pairwise, &pair).as_u64(), Some(4));
        }
        let groups = m.factors(&[0, 1, 2]);
        assert_eq!(groups.len(), 1);
        assert_eq!(groups[0].reachable.as_u64(), Some(4));
        assert_eq!(groups[0].raw.as_u64(), Some(8));
    }

    #[test]
    fn independent_updates_reach_the_full_product_without_listing_tuples() {
        let mut m = Machine::new(vec![2; 128]);
        m.start(&[Some(0); 128]);
        for i in 0..128 {
            m.step(Transition { enabled: vec![], writes: vec![(i, Some(1))], cut: i + 1 });
        }
        m.solve();
        let cells: Vec<_> = (0..128).collect();
        assert_eq!(m.dd.count(m.reachable, &cells).to_string(), "340282366920938463463374607431768211456");
        assert_eq!(m.factors(&cells).len(), 128);
        let first = m.project(&cells[..32], &[]);
        assert_eq!(m.dd.count(first, &cells[..32]).as_u64(), Some(1 << 32));
    }
    #[test]
    fn completion_order_keeps_identity_generation_and_revision_independent() {
        for same in [false, true] {
            for identity in [false, true] {
                for generation in [false, true] {
                    for revision in [false, true] {
                        assert_eq!(super::guarded_completion(identity, same), identity || !same);
                        assert_eq!(super::answers(generation, revision, same), (generation || !same, revision));
                    }
                }
            }
        }
    }

    #[test]
    fn every_cut_matches_concrete_exploration_of_small_guarded_machines() {
        for seed in 1u32..=32 {
            let mut rng = seed;
            let mut sample = |n: u32| {
                rng = rng.wrapping_mul(1664525).wrapping_add(1013904223);
                (rng >> 16) as usize % n as usize
            };
            let mut m = Machine::new(vec![2, 3, 2]);
            m.start(&[Some(0); 3]);
            let mut concrete = std::collections::BTreeSet::from([[0usize; 3]]);
            let mut cuts = vec![std::collections::BTreeSet::new(); 6];
            let mut transitions = Vec::new();
            for cut in 1..=5 {
                let read = sample(3);
                let write = sample(3);
                let enabled = sample([2, 3, 2][read]);
                let value = (sample(3) != 0).then(|| sample([2, 3, 2][write]));
                let step = Transition { enabled: vec![(read, enabled)], writes: vec![(write, value)], cut };
                m.step(step.clone());
                transitions.push(step);
            }
            loop {
                let previous = concrete.clone();
                for step in &transitions {
                    for &state in &previous {
                        if !step.enabled.iter().all(|&(i, v)| state[i] == v) {
                            continue;
                        }
                        let (i, value) = step.writes[0];
                        for v in 0..[2, 3, 2][i] {
                            if value.is_some_and(|x| x != v) {
                                continue;
                            }
                            let mut next = state;
                            next[i] = v;
                            cuts[step.cut].insert(next);
                            concrete.insert(next);
                        }
                    }
                }
                if previous == concrete {
                    break;
                }
            }
            m.solve();
            assert_eq!(m.dd.count(m.reachable, &[0, 1, 2]).as_u64(), Some(concrete.len() as u64));
            for (i, expected) in cuts.iter().enumerate().skip(1) {
                let actual = m.project(&[0, 1, 2], &[i]);
                assert_eq!(m.dd.count(actual, &[0, 1, 2]).as_u64(), Some(expected.len() as u64));
                for state in expected {
                    assert!(!m.implies(i, &[(0, state[0]), (1, state[1]), (2, state[2])]));
                }
            }
        }
    }
}
