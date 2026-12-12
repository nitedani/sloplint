//! Directed graphs over nodes `0..n`, given as adjacency lists: strongly connected components,
//! shortest cycles, reachability, and union-find.
#![allow(dead_code, reason = "the cycle, package and reachability passes move onto it")]

use std::collections::VecDeque;

/// Tarjan's strongly connected components, each sorted, in reverse topological order. An explicit
/// stack keeps deep chains from overflowing the call stack.
pub fn scc(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    const UNVISITED: usize = usize::MAX;
    let mut index = vec![UNVISITED; edges.len()];
    let mut low = vec![0; edges.len()];
    let mut on_stack = vec![false; edges.len()];
    let mut stack = Vec::new();
    let mut next = 0;
    let mut out = Vec::new();
    for start in 0..edges.len() {
        if index[start] != UNVISITED {
            continue;
        }
        let mut work: Vec<(usize, usize)> = vec![(start, 0)];
        while let Some(&(node, child)) = work.last() {
            if child == 0 && index[node] == UNVISITED {
                index[node] = next;
                low[node] = next;
                next += 1;
                stack.push(node);
                on_stack[node] = true;
            }
            if let Some(&to) = edges[node].get(child) {
                work.last_mut().expect("the loop holds a frame").1 += 1;
                if index[to] == UNVISITED {
                    work.push((to, 0));
                } else if on_stack[to] {
                    low[node] = low[node].min(index[to]);
                }
                continue;
            }
            work.pop();
            if let Some(&(parent, _)) = work.last() {
                low[parent] = low[parent].min(low[node]);
            }
            if low[node] == index[node] {
                let mut component = Vec::new();
                while let Some(member) = stack.pop() {
                    on_stack[member] = false;
                    component.push(member);
                    if member == node {
                        break;
                    }
                }
                component.sort_unstable();
                out.push(component);
            }
        }
    }
    out
}

/// The shortest cycle through `start` that stays inside `allowed`, as its nodes from `start` on;
/// the first one in node order among the shortest. `None` when no cycle passes through `start`.
pub fn shortest_cycle(edges: &[Vec<usize>], start: usize, allowed: impl Fn(usize) -> bool) -> Option<Vec<usize>> {
    let mut previous = vec![usize::MAX; edges.len()];
    let mut queue = VecDeque::from([start]);
    while let Some(node) = queue.pop_front() {
        let mut next: Vec<usize> = edges[node].iter().copied().filter(|to| allowed(*to)).collect();
        next.sort_unstable();
        for to in next {
            if to == start {
                let mut cycle = vec![node];
                while *cycle.last().expect("the cycle holds a node") != start {
                    cycle.push(previous[*cycle.last().expect("the cycle holds a node")]);
                }
                cycle.reverse();
                return Some(cycle);
            }
            if previous[to] == usize::MAX {
                previous[to] = node;
                queue.push_back(to);
            }
        }
    }
    None
}

/// Per node, whether a path of edges `follow` accepts leads to it from one of `starts`.
pub fn reach(edges: &[Vec<usize>], starts: impl IntoIterator<Item = usize>, follow: impl Fn(usize, usize) -> bool) -> Vec<bool> {
    let mut seen = vec![false; edges.len()];
    let mut stack: Vec<usize> = starts.into_iter().filter(|s| !std::mem::replace(&mut seen[*s], true)).collect();
    while let Some(node) = stack.pop() {
        for &to in &edges[node] {
            if !seen[to] && follow(node, to) {
                seen[to] = true;
                stack.push(to);
            }
        }
    }
    seen
}

/// Disjoint sets over `0..n`, with path halving and union by size.
pub struct UnionFind {
    parent: Vec<usize>,
    size: Vec<usize>,
}

impl UnionFind {
    pub fn new(n: usize) -> Self {
        UnionFind { parent: (0..n).collect(), size: vec![1; n] }
    }

    pub fn find(&mut self, mut node: usize) -> usize {
        while self.parent[node] != node {
            self.parent[node] = self.parent[self.parent[node]];
            node = self.parent[node];
        }
        node
    }

    /// Joins the sets of `a` and `b`; `false` when they were one set already.
    pub fn union(&mut self, a: usize, b: usize) -> bool {
        let (a, b) = (self.find(a), self.find(b));
        if a == b {
            return false;
        }
        let (big, small) = if self.size[a] >= self.size[b] { (a, b) } else { (b, a) };
        self.parent[small] = big;
        self.size[big] += self.size[small];
        true
    }

    /// The sets of more than one node, each sorted, in order of their smallest node.
    pub fn groups(&mut self) -> Vec<Vec<usize>> {
        let mut by_root: Vec<Vec<usize>> = vec![Vec::new(); self.parent.len()];
        for node in 0..self.parent.len() {
            let root = self.find(node);
            by_root[root].push(node);
        }
        let mut groups: Vec<Vec<usize>> = by_root.into_iter().filter(|g| g.len() > 1).collect();
        groups.sort();
        groups
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sorted(mut components: Vec<Vec<usize>>) -> Vec<Vec<usize>> {
        components.sort();
        components
    }

    #[test]
    fn scc_finds_each_cycle_and_leaves_the_rest_single() {
        // 0 → 1 → 2 → 0, 2 → 3, 3 → 4 → 3, 5 alone.
        let edges = vec![vec![1], vec![2], vec![0, 3], vec![4], vec![3], vec![]];
        assert_eq!(sorted(scc(&edges)), [vec![0, 1, 2], vec![3, 4], vec![5]]);
        // Reverse topological order: the cycle {3, 4} that {0, 1, 2} reaches comes first.
        let order = scc(&edges);
        let at = |member: usize| order.iter().position(|c| c.contains(&member)).unwrap();
        assert!(at(3) < at(0));
    }

    #[test]
    fn scc_survives_a_chain_deeper_than_the_call_stack() {
        let n = 200_000;
        let mut edges: Vec<Vec<usize>> = (0..n).map(|i| vec![i + 1]).collect();
        edges[n - 1] = vec![0];
        assert_eq!(scc(&edges).len(), 1);
    }

    #[test]
    fn shortest_cycle_takes_the_short_way_round() {
        // 0 → 1 → 2 → 3 → 0 and the shortcut 1 → 3.
        let edges = vec![vec![1], vec![2, 3], vec![3], vec![0]];
        assert_eq!(shortest_cycle(&edges, 0, |_| true), Some(vec![0, 1, 3]));
        assert_eq!(shortest_cycle(&edges, 0, |n| n != 3), None);
        assert_eq!(shortest_cycle(&[vec![0]], 0, |_| true), Some(vec![0]), "a self-loop");
        assert_eq!(shortest_cycle(&[vec![1], vec![]], 0, |_| true), None);
    }

    #[test]
    fn reach_follows_only_accepted_edges() {
        let edges = vec![vec![1, 2], vec![3], vec![3], vec![], vec![0]];
        assert_eq!(reach(&edges, [0], |_, _| true), [true, true, true, true, false]);
        assert_eq!(reach(&edges, [0], |from, to| !(from == 0 && to == 1)), [true, false, true, true, false]);
        assert_eq!(reach(&edges, [4, 4], |_, _| true), [true, true, true, true, true]);
    }

    #[test]
    fn union_find_groups_what_was_joined() {
        let mut sets = UnionFind::new(6);
        assert!(sets.union(0, 3));
        assert!(sets.union(3, 5));
        assert!(!sets.union(5, 0), "already one set");
        assert!(sets.union(1, 2));
        assert_eq!(sets.find(5), sets.find(0));
        assert_ne!(sets.find(1), sets.find(0));
        assert_eq!(sets.groups(), [vec![0, 3, 5], vec![1, 2]]);
    }
}
