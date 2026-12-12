//! Cycles between workspace packages, callable clusters and single-use helper slices.

use crate::finding::Span;
use crate::front::local::low_cohesion_module::module_references;
use crate::model::{Cluster, FileFacts, FileId, FileKind, FunctionId, Geometry, ImportKind, Program, Resolution, Slice};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

type Crossing = (FileId, usize, Span);
type PackageEdges = Vec<BTreeMap<usize, Crossing>>;

pub fn measure(program: &Program) -> Geometry {
    let edges = package_edges(program);
    let package_cycles = components(&edges).iter().map(|group| shortest_cycle(&edges, group)).collect();
    let mut geometry = Geometry { package_cycles, clusters: Vec::with_capacity(program.files.len()), slices: Vec::new() };
    let mut first = 0;
    for (file, facts) in program.files.iter().enumerate() {
        let count = facts.functions.len();
        if facts.kind == FileKind::Source && count > 0 {
            let text = program.snapshot.text(&facts.path).map_or("", AsRef::as_ref);
            let references = module_references(facts, text);
            geometry.clusters.push(clusters(facts, first, &program.calls.targets, &references.state_users));
            slices(program, file, first, &references.module_calls, &mut geometry.slices);
        } else {
            geometry.clusters.push(Vec::new());
        }
        first += count;
    }
    geometry
}

pub struct PackageCycle<'a> {
    pub first: Crossing,
    pub packages: Vec<&'a str>,
    pub cycle: &'a [Crossing],
}

impl Program {
    pub fn package_cycle_details(&self) -> Vec<PackageCycle<'_>> {
        if self.geometry.package_cycles.is_empty() {
            return Vec::new();
        }
        let edges = package_edges(self);
        let mut details = Vec::new();
        for (group, cycle) in components(&edges).into_iter().zip(&self.geometry.package_cycles) {
            let first = group
                .iter()
                .flat_map(|&from| edges[from].iter())
                .filter(|(to, _)| group.contains(to))
                .map(|(_, site)| *site)
                .min_by_key(|&(file, _, span)| (file, span))
                .expect("a component has crossing imports");
            let packages = group
                .iter()
                .map(|&id| {
                    let package = &self.workspace.packages[id];
                    package.name.as_deref().unwrap_or(if package.dir.is_empty() { "<root>" } else { &package.dir })
                })
                .collect();
            details.push(PackageCycle { first, packages, cycle });
        }
        details.sort_by_key(|item| (item.first.0, item.first.2));
        details
    }
}

fn package(program: &Program, file: &FileFacts) -> Option<usize> {
    let package = program.workspace.package_of(&file.path)?;
    program.workspace.packages.binary_search_by(|p| p.dir.cmp(&package.dir)).ok()
}

fn package_edges(program: &Program) -> PackageEdges {
    let packages: Vec<_> = program.files.iter().map(|f| package(program, f)).collect();
    let mut edges = vec![BTreeMap::new(); program.workspace.packages.len()];
    for (file, facts) in program.files.iter().enumerate().filter(|(_, f)| f.kind == FileKind::Source) {
        let Some(from) = packages[file] else { continue };
        let mut add = |to: FileId, index: usize| {
            let Some(to) = packages[to].filter(|&to| to != from) else { return };
            let crossing = (file, index, facts.imports[index].span);
            let edge = edges[from].entry(to).or_insert(crossing);
            if (file, crossing.2) < (edge.0, edge.2) {
                *edge = crossing;
            }
        };
        let indices: BTreeMap<_, _> = facts.imports.iter().enumerate().map(|(i, import)| (import.span, i)).collect();
        for edge in &program.runtime_edges[file] {
            add(edge.to, indices[&edge.span]);
        }
        for (index, _) in facts.imports.iter().enumerate().filter(|(_, import)| import.kind == ImportKind::Dynamic && !import.type_only) {
            if let Resolution::File(path) = &program.resolutions[file][index]
                && let Some(to) = program.file(path)
            {
                add(to, index);
            }
        }
    }
    edges
}

fn components(edges: &PackageEdges) -> Vec<BTreeSet<usize>> {
    struct Tarjan<'a> {
        edges: &'a PackageEdges,
        indices: Vec<Option<usize>>,
        low: Vec<usize>,
        stack: Vec<usize>,
        on_stack: Vec<bool>,
        next: usize,
        groups: Vec<BTreeSet<usize>>,
    }

    impl Tarjan<'_> {
        fn visit(&mut self, package: usize) {
            let index = self.next;
            self.next += 1;
            self.indices[package] = Some(index);
            self.low[package] = index;
            self.stack.push(package);
            self.on_stack[package] = true;
            for &target in self.edges[package].keys() {
                if let Some(target_index) = self.indices[target] {
                    if self.on_stack[target] {
                        self.low[package] = self.low[package].min(target_index);
                    }
                } else {
                    self.visit(target);
                    self.low[package] = self.low[package].min(self.low[target]);
                }
            }
            if self.low[package] == index {
                let mut group = BTreeSet::new();
                while let Some(member) = self.stack.pop() {
                    self.on_stack[member] = false;
                    group.insert(member);
                    if member == package {
                        break;
                    }
                }
                if group.len() > 1 {
                    self.groups.push(group);
                }
            }
        }
    }

    let count = edges.len();
    let mut walk = Tarjan {
        edges,
        indices: vec![None; count],
        low: vec![0; count],
        stack: Vec::new(),
        on_stack: vec![false; count],
        next: 0,
        groups: Vec::new(),
    };
    for start in 0..count {
        if walk.indices[start].is_none() {
            walk.visit(start);
        }
    }
    walk.groups
}

fn shortest_cycle(edges: &PackageEdges, group: &BTreeSet<usize>) -> Vec<Crossing> {
    let mut shortest: Option<Vec<Crossing>> = None;
    for &start in group {
        let mut queue = VecDeque::from([start]);
        let mut previous = BTreeMap::from([(start, start)]);
        'search: while let Some(from) = queue.pop_front() {
            for &to in edges[from].keys().filter(|to| group.contains(to)) {
                if to == start {
                    let mut cycle = vec![edges[from][&start]];
                    let mut at = from;
                    while at != start {
                        let before = previous[&at];
                        cycle.push(edges[before][&at]);
                        at = before;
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
    shortest.expect("a component with multiple packages contains a cycle")
}

fn clusters(facts: &FileFacts, first: FunctionId, targets: &[Vec<Option<FunctionId>>], state_users: &[Vec<usize>]) -> Vec<Cluster> {
    let top: Vec<_> = facts
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| f.top_level || f.exported_as.iter().any(|e| e == "default"))
        .map(|(i, _)| i)
        .collect();
    let count = facts.functions.len();
    let mut callers = vec![BTreeSet::new(); count];
    for nested in 0..count {
        let mut from = nested;
        while let Some(parent) = facts.functions[from].parent {
            from = parent;
        }
        if top.binary_search(&from).is_err() {
            continue;
        }
        for &to in targets[first + nested].iter().flatten() {
            if to != first + from && (first..first + count).contains(&to) {
                callers[to - first].insert(from);
            }
        }
    }
    let is_hub = |i: usize| callers[i].len() * 5 > top.len() * 2;
    let mut groups: Vec<_> = (0..count).collect();
    for &to in &top {
        if !is_hub(to) {
            for &from in callers[to].iter().filter(|&&from| !is_hub(from)) {
                join(&mut groups, from, to);
            }
        }
    }
    for users in state_users {
        let mut members = users.iter().copied().filter(|&i| !is_hub(i));
        if let Some(first) = members.next() {
            for member in members {
                join(&mut groups, first, member);
            }
        }
    }
    let mut clusters = BTreeMap::new();
    for i in top {
        let cluster = clusters.entry(root(&mut groups, i)).or_insert_with(|| Cluster { members: Vec::new(), size: 0 });
        cluster.size += 1;
        if cluster.members.len() < 5 {
            cluster.members.push(facts.functions[i].label().to_string());
        }
    }
    clusters.into_values().collect()
}

fn root(groups: &mut [usize], mut at: usize) -> usize {
    while groups[at] != at {
        groups[at] = groups[groups[at]];
        at = groups[at];
    }
    at
}

fn join(groups: &mut [usize], left: usize, right: usize) {
    let left = root(groups, left);
    let right = root(groups, right);
    groups[left.max(right)] = left.min(right);
}

fn slices(program: &Program, file: FileId, first: FunctionId, module_calls: &[usize], out: &mut Vec<Slice>) {
    let functions = &program.files[file].functions;
    let mut incoming = module_calls.to_vec();
    let local = |id| (first..first + functions.len()).contains(&id);
    let targets = &program.calls.targets[first..first + functions.len()];
    for &target in targets.iter().flatten().flatten().filter(|&&target| local(target)) {
        incoming[target - first] += 1;
    }
    let private = |id: FunctionId| {
        let function = &functions[id - first];
        incoming[id - first] == 1 && function.top_level && function.exported_as.is_empty() && !function.used_as_value
    };
    for root in first..first + functions.len() {
        let mut members = vec![root];
        let mut visited = BTreeSet::from([root]);
        let mut next = 0;
        let mut recursive = false;
        while let Some(&member) = members.get(next) {
            next += 1;
            for &target in program.calls.targets[member].iter().flatten().filter(|&&target| local(target)) {
                if target == root {
                    recursive = true;
                } else if private(target) && visited.insert(target) {
                    members.push(target);
                }
            }
        }
        if !recursive && members.len() > 1 {
            let cognitive = members.iter().map(|&id| program.function(id).cognitive).sum();
            out.push(Slice { root, members, cognitive });
        }
    }
}
