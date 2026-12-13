//! Cycles between workspace packages, callable clusters and single-use helper slices.

use crate::graph::{self, UnionFind};
use crate::model::{Cluster, Crossing, EdgeKind, FileFacts, FileId, FileKind, FunctionId, Geometry, PackageCycle, Program, Slice};
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet};

pub fn measure(program: &Program) -> Geometry {
    let mut first = Vec::with_capacity(program.files.len());
    let mut offset = 0;
    for facts in &program.files {
        first.push(offset);
        offset += facts.functions.len();
    }
    let (package_cycles, per_file) = rayon::join(
        || package_cycles(program),
        || {
            program
                .files
                .par_iter()
                .enumerate()
                .map(|(file, facts)| {
                    if facts.kind == FileKind::Source && !facts.functions.is_empty() {
                        let references = &facts.references;
                        let mut file_slices = Vec::new();
                        slices(program, file, first[file], &references.module_calls, &mut file_slices);
                        (clusters(facts, first[file], &program.calls.targets, &references.state_users), file_slices)
                    } else {
                        (Vec::new(), Vec::new())
                    }
                })
                .collect::<Vec<_>>()
        },
    );
    let mut all_clusters = Vec::with_capacity(per_file.len());
    let mut all_slices = Vec::new();
    for (c, s) in per_file {
        all_clusters.push(c);
        all_slices.extend(s);
    }
    Geometry { package_cycles, clusters: all_clusters, slices: all_slices }
}

/// Groups of packages whose source files import each other at load or on demand: a package that
/// loads another later still needs it.
fn package_cycles(program: &Program) -> Vec<PackageCycle> {
    let crossings = package_edges(program);
    let edges: Vec<Vec<usize>> = crossings.iter().map(|to| to.keys().copied().collect()).collect();
    let mut cycles: Vec<PackageCycle> = graph::scc(&edges)
        .into_iter()
        .filter(|packages| packages.len() > 1)
        .map(|packages| {
            let inside = |package: usize| packages.binary_search(&package).is_ok();
            let first = packages
                .iter()
                .flat_map(|&from| crossings[from].iter())
                .filter(|(to, _)| inside(**to))
                .map(|(_, site)| *site)
                .min_by_key(|&(file, _, span)| (file, span))
                .expect("a component has crossing imports");
            let cycle = packages
                .iter()
                .filter_map(|&start| graph::shortest_cycle(&edges, start, inside))
                .map(|nodes| (0..nodes.len()).map(|i| crossings[nodes[i]][&nodes[(i + 1) % nodes.len()]]).collect::<Vec<_>>())
                .min_by(|a, b| (a.len(), a).cmp(&(b.len(), b)))
                .expect("a component of several packages holds a cycle");
            PackageCycle { packages, first, cycle }
        })
        .collect();
    cycles.sort_by_key(|c| (c.first.0, c.first.2));
    cycles
}

fn package(program: &Program, file: &FileFacts) -> Option<usize> {
    let package = program.workspace.package_of(&file.path)?;
    program.workspace.packages.binary_search_by(|p| p.dir.cmp(&package.dir)).ok()
}

/// Per package, the packages its source files import at load or on demand, each through its
/// earliest import.
fn package_edges(program: &Program) -> Vec<BTreeMap<usize, Crossing>> {
    let packages: Vec<_> = program.files.iter().map(|f| package(program, f)).collect();
    let mut edges = vec![BTreeMap::new(); program.workspace.packages.len()];
    for (file, facts) in program.files.iter().enumerate().filter(|(_, f)| f.kind == FileKind::Source) {
        let Some(from) = packages[file] else { continue };
        for (index, to, _) in program.imports.of(file).filter(|(_, _, kind)| matches!(kind, EdgeKind::Load | EdgeKind::Dynamic)) {
            let Some(to) = packages[to].filter(|&to| to != from) else { continue };
            let crossing = (file, index, facts.imports[index].span);
            let edge = edges[from].entry(to).or_insert(crossing);
            if (file, crossing.2) < (edge.0, edge.2) {
                *edge = crossing;
            }
        }
    }
    edges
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
    let mut groups = UnionFind::new(count);
    for &to in &top {
        if !is_hub(to) {
            for &from in callers[to].iter().filter(|&&from| !is_hub(from)) {
                groups.union(from, to);
            }
        }
    }
    for users in state_users {
        let mut members = users.iter().copied().filter(|&i| !is_hub(i));
        if let Some(first) = members.next() {
            for member in members {
                groups.union(first, member);
            }
        }
    }
    // Clusters in the order of each group's smallest function.
    let mut smallest = BTreeMap::new();
    for i in 0..count {
        smallest.entry(groups.find(i)).or_insert(i);
    }
    let mut clusters = BTreeMap::new();
    for i in top {
        let cluster = clusters.entry(smallest[&groups.find(i)]).or_insert_with(|| Cluster { members: Vec::new(), size: 0 });
        cluster.size += 1;
        if cluster.members.len() < 5 {
            cluster.members.push(facts.functions[i].label().to_string());
        }
    }
    clusters.into_values().collect()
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
