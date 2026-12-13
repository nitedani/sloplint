//! Follow runtime edges from user observations. Only the summary graph sees installed bodies.
//! The two hosts share parsing, but never a resolution or module instance.

use super::{boundaries, calls, link, summaries};
use crate::config::Policy;
use crate::flow::platform;
use crate::front::library::{self, Disk, Edge, Module, Runtime};
use crate::model::{
    ArgShape, Callee, Demand, Effects, Evolution, ExportSource, FileId, FlowResults, Frontier, Geometry, LibrarySummaries, Liveness,
    MutationKind, Op, Origin, Program, RepoPath, Resolution, Slot, Summary, SymbolGraph, Trust, Uses,
};
use crate::workspace::Workspace;
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use xxhash_rust::xxh3::xxh3_64;

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Operation {
    Load,
    Read,
    Call,
    Construct,
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct DemandKey {
    pub importer: RepoPath,
    pub specifier: String,
    pub edge_kind: Edge,
    pub conditions: Runtime,
    pub export_path: Vec<String>,
    pub operation: Operation,
    pub argument_shape: Vec<String>,
    pub capture_class: Vec<(usize, usize)>,
}

#[derive(Default, Debug, serde::Serialize)]
pub struct Stats {
    pub requested: usize,
    pub resolved: usize,
    pub parsed: usize,
    pub reached: usize,
    pub partially_answered: usize,
    pub exact: usize,
    pub open: usize,
    pub builtin_model: usize,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Completeness {
    pub throws: bool,
    pub writes: bool,
    pub result: bool,
    pub callbacks: bool,
}

impl Completeness {
    fn of(summary: &Summary) -> Self {
        let closed = summary.trust == Trust::Exact && !summary.effects.has(Effects::UNKNOWN);
        Self {
            throws: closed || summary.throws.may(),
            writes: closed || summary.params.iter().any(|p| p.mutates.kind != MutationKind::None),
            result: summary.trust == Trust::Exact && !matches!(summary.ret.origin, Origin::Mixed | Origin::Unknown),
            callbacks: closed || summary.params.iter().any(|p| p.invoked.now || p.invoked.later),
        }
    }
}

#[derive(Default)]
pub struct Report {
    blobs: Blobs,
    pub stats: Stats,
    pub answers: BTreeMap<DemandKey, Completeness>,
    /// Index into library.summaries for each host-specific proof, even when the hosts disagree.
    pub targets: BTreeMap<DemandKey, usize>,
    pub library: LibrarySummaries,
    pub boundaries: BTreeMap<Runtime, Arc<boundaries::Index>>,
}

type Entry = (FileId, usize, String);

/// Include unresolved requests even on a snapshot without an install. Every build
/// re-resolves the demand graph, reusing extraction only after a byte-for-byte match.
pub fn load(program: &Program, policy: &Policy, previous: Option<&Report>) -> Report {
    let mut report = Report::default();
    let demands = demand(program);
    let mut disk = Disk::new(&program.snapshot);
    let mut cache = Cache { previous: previous.map(|report| &report.blobs), ..Cache::default() };
    let mut local = None;
    let mut entries = BTreeMap::<Entry, BTreeSet<usize>>::new();
    let mut observed = BTreeMap::<Entry, BTreeSet<Runtime>>::new();
    let mut graphs = Vec::new();
    let mut paths = BTreeSet::new();
    let mut requested = BTreeSet::new();
    let mut packages = BTreeSet::new();
    let mut answered = BTreeSet::new();
    let mut installed = BTreeSet::new();
    for host in [Runtime::Node, Runtime::Browser] {
        let mut queue = BTreeSet::new();
        let mut roots = BTreeMap::new();
        let mut graph = Graph::default();
        for (key, indices) in demands.iter().filter(|(k, _)| k.conditions == host) {
            let name = key.export_path.join(".");
            let (file, import) = indices[0];
            let resolution = &program.resolutions[file][import];
            if matches!(resolution, Resolution::Builtin) || platform::import(resolution, &key.specifier, &name).is_some() {
                if platform::import(resolution, &key.specifier, &name).is_some() {
                    report.stats.builtin_model += 1;
                    if let Resolution::External(_) = resolution
                        && let Some(path) = program
                            .snapshot
                            .root
                            .as_ref()
                            .and_then(|root| disk.resolve(&root.join(key.importer.as_str()), &key.specifier, host, key.edge_kind))
                    {
                        for &(file, import) in indices {
                            graph.links.insert((program.files[file].path.clone(), import), path.clone());
                        }
                    }
                } else {
                    report.stats.open += 1;
                }
                continue;
            }
            let path = program
                .snapshot
                .root
                .as_ref()
                .and_then(|root| disk.resolve(&root.join(key.importer.as_str()), &key.specifier, host, key.edge_kind));
            if key.edge_kind == Edge::Type {
                report.stats.resolved += usize::from(path.is_some());
                report.stats.exact += usize::from(path.is_some());
                report.stats.open += usize::from(path.is_none());
                continue;
            }
            let package = match resolution {
                Resolution::External(p) => p.as_str(),
                _ => key.specifier.as_str(),
            };
            let identity = path.clone().unwrap_or_else(|| PathBuf::from(package));
            if !name.is_empty() {
                requested.insert((identity.clone(), key.specifier.clone(), name.clone()));
                packages.insert((package, disk.manifests.get(&identity).unwrap_or(&identity).clone()));
            }
            let Some(path) = path else {
                report.stats.open += 1;
                continue;
            };
            report.stats.resolved += 1;
            queue.insert((path.clone(), name.clone()));
            for &(file, import) in indices {
                graph.links.insert((program.files[file].path.clone(), import), path.clone());
            }
            roots.insert(key, (path, package));
        }
        if roots.is_empty() {
            let versions = graph.versions(&disk);
            let index = if versions.is_empty() {
                Arc::clone(local.get_or_insert_with(|| Arc::new(boundaries::Index::infer(program))))
            } else {
                Arc::new(boundaries::Index::installed(program, &versions))
            };
            report.boundaries.insert(host, index);
            continue;
        }
        let root = program.snapshot.root.as_deref().unwrap();
        graph.follow(root, host, &mut disk, &mut cache, policy, queue);
        paths.extend(graph.files.keys().cloned());
        graphs.push((host, graph, roots));
    }
    if graphs.len() == 2 && graphs[0].1.links == graphs[1].1.links && graphs[0].1.reached == graphs[1].1.reached {
        let (_, _, other) = graphs.pop().unwrap();
        graphs[0].2.extend(other);
    }
    for (host, graph, roots) in graphs {
        let root = program.snapshot.root.as_deref().unwrap();
        let mut joined = graph.program(program, &disk);
        let contracts = boundaries::Index::installed(&joined, &graph.versions(&disk));
        contracts.connect(&mut joined);
        let mut solved = summaries::compute(&joined);
        contracts.transfer(&joined, &mut solved);
        let mut ids = BTreeMap::new();
        let mut files = BTreeMap::new();
        for (f, facts) in joined.files.iter().enumerate() {
            if program.file(&facts.path).is_some() {
                continue;
            }
            let lib = report.library.files.len() + files.len();
            files.insert(f, lib);
            for (i, id) in joined.functions_of(f).enumerate() {
                ids.insert(id, report.library.functions.len());
                report.library.functions.push((lib, i));
            }
        }
        let projected = Arc::new(contracts.project(program, &joined, &ids));
        report.boundaries.insert(host, projected.clone());
        for (key, (path, package)) in roots {
            report.boundaries.entry(key.conditions).or_insert_with(|| projected.clone());
            let name = key.export_path.join(".");
            let Some(file) = joined.file(&repo_path(root, &path)) else {
                report.stats.open += 1;
                continue;
            };
            if name.is_empty() {
                report.stats.exact += 1;
                continue;
            }
            let Some(target) = trace(&joined, file, &name) else {
                report.stats.open += 1;
                continue;
            };
            let Some(&id) = ids.get(&target) else {
                report.stats.open += 1;
                continue;
            };
            let summary = &solved[target];
            let completeness = Completeness::of(summary);
            report.answers.insert(key.clone(), completeness);
            report.targets.insert(key.clone(), id);
            if summary.trust == Trust::Exact {
                answered.insert((path.clone(), key.specifier.clone(), name.clone()));
                installed.insert((package, disk.manifests.get(&path).unwrap_or(&path).clone()));
            }
            if summary.trust == Trust::Exact && !summary.effects.has(Effects::UNKNOWN) {
                report.stats.exact += 1;
            } else if completeness != Completeness::default() {
                report.stats.partially_answered += 1;
            } else {
                report.stats.open += 1;
            }
            for &(file, import) in &demands[key] {
                observed.entry((file, import, name.clone())).or_default().insert(key.conditions);
                entries.entry((file, import, name.clone())).or_default().insert(id);
            }
        }
        for &id in ids.keys() {
            let mut summary = std::mem::take(&mut solved[id]);
            summary.forwards_to = summary.forwards_to.map(|to| {
                let (file, index) = joined.calls.functions[to];
                if let Some(lib) = ids.get(&to) {
                    program.calls.functions.len() + lib
                } else {
                    program.functions_of(program.file(&joined.files[file].path).unwrap()).start + index
                }
            });
            for fact in &mut summary.outer {
                fact.file =
                    files.get(&fact.file).map_or_else(|| program.file(&joined.files[fact.file].path).unwrap(), |f| program.files.len() + f);
            }
            report.library.summaries.push(summary);
        }
        for (file, facts) in joined.files.into_iter().enumerate() {
            if files.contains_key(&file) {
                report.library.files.push(facts);
            }
        }
    }
    let lib = &mut report.library;
    for ((file, import, name), targets) in entries {
        let mut targets = targets.into_iter();
        let Some(first) = targets.next() else { continue };
        let same = targets.all(|i| same_summary(program, lib, first, i));
        // The unqualified projection is safe only when every applicable host proved it.
        if same && observed[&(file, import, name.clone())].len() == Runtime::of(program.files[file].path.as_str()).len() {
            lib.entries.entry((file, import)).or_default().insert(name, first);
        }
    }
    lib.demanded = requested.len() as u32;
    lib.summarized = answered.len() as u32;
    lib.packages_demanded = packages.len() as u32;
    lib.packages_summarized = installed.len() as u32;
    lib.files_loaded = paths.len() as u32;
    report.stats.requested = demands.len();
    report.stats.parsed = cache.blobs.values().flatten().filter(|(_, m)| m.is_some()).count();
    report.stats.reached = lib.files.iter().flat_map(|f| f.flows.iter().flatten()).count();
    report.blobs = cache.blobs;
    report
}
/// Each host has its own file and function indices. Compare references by declaration
/// identity without merging either host's state or allocating a common module instance.
fn same_summary(user: &Program, lib: &LibrarySummaries, left: usize, right: usize) -> bool {
    let declaration = |i: usize| {
        let (file, index) = lib.functions[i];
        (&lib.files[file].path, index)
    };
    if declaration(left) != declaration(right) {
        return false;
    }
    let mut other = lib.summaries[right].clone();
    let first = &lib.summaries[left];
    let functions = user.calls.functions.len();
    if let (Some(a), Some(b)) = (first.forwards_to, other.forwards_to)
        && a >= functions
        && b >= functions
        && declaration(a - functions) == declaration(b - functions)
    {
        other.forwards_to = Some(a);
    }
    let files = user.files.len();
    for (a, b) in first.outer.iter().zip(&mut other.outer) {
        if a.file >= files && b.file >= files && lib.files[a.file - files].path == lib.files[b.file - files].path {
            b.file = a.file;
        }
    }
    first == &other
}

fn demand(program: &Program) -> BTreeMap<DemandKey, Vec<(FileId, usize)>> {
    let mut demands = BTreeMap::<DemandKey, Vec<_>>::new();
    for (file, facts) in program.files.iter().enumerate() {
        let mut add = |i: usize, name: &str, operation: Operation, shape: Vec<String>, captures: Vec<(usize, usize)>| {
            let import = &facts.imports[i];
            let Some(edge_kind) = Edge::of(import) else { return };
            if !matches!(program.resolutions[file][i], Resolution::External(_) | Resolution::Builtin) && !import.specifier.starts_with('#')
            {
                return;
            }
            for &conditions in Runtime::of(facts.path.as_str()) {
                let key = DemandKey {
                    importer: facts.path.clone(),
                    specifier: import.specifier.clone(),
                    edge_kind,
                    conditions,
                    export_path: if name.is_empty() { vec![] } else { vec![name.into()] },
                    operation: operation.clone(),
                    argument_shape: shape.clone(),
                    capture_class: captures.clone(),
                };
                let indices = demands.entry(key).or_default();
                if !indices.contains(&(file, i)) {
                    indices.push((file, i));
                }
            }
        };
        let mut called = BTreeSet::new();
        for (index, f) in facts.functions.iter().enumerate() {
            for c in &f.calls {
                if let Callee::Import { import, name } = &c.callee {
                    let shape = c
                        .shapes
                        .iter()
                        .map(|arg| match arg {
                            ArgShape::Undefined => "undefined".into(),
                            ArgShape::Literal(l) => l.clone(),
                            ArgShape::Object { keys, open } => format!("{keys:?}{open}"),
                            ArgShape::Other => "_".into(),
                        })
                        .collect();
                    let captures = facts
                        .functions
                        .iter()
                        .enumerate()
                        .filter(|(_, g)| g.parent == Some(index) && c.span.contains(g.span))
                        .map(|(i, _)| (file, i))
                        .collect();
                    add(*import, name, Operation::Call, shape, captures);
                    called.insert((*import, name.clone()));
                }
            }
            if let Some(body) = facts.flows.get(index).and_then(Option::as_ref) {
                for op in &body.ops {
                    if let Op::Call { new: true, callee: crate::model::CalleeRef::Value(to), .. } = op
                        && let Some(Op::LoadOuter { slot: Slot::Import { import, name }, .. }) =
                            body.ops.iter().find(|op| op.defines() == Some(*to))
                    {
                        add(*import, &facts.atoms[*name as usize], Operation::Construct, vec![], vec![]);
                    }
                }
            }
        }
        for (i, import) in facts.imports.iter().enumerate() {
            if import.type_only {
                add(i, "", Operation::Read, vec![], vec![]);
                continue;
            }
            let mut read = false;
            if let Uses::Names(names) = &import.uses {
                for n in names.iter().filter(|n| n.value) {
                    if !called.contains(&(i, n.name.clone())) {
                        add(i, &n.name, Operation::Read, vec![], vec![]);
                    }
                    read = true;
                }
                if !read && !names.is_empty() {
                    continue;
                }
            }
            if !read {
                let name = if matches!(import.uses, Uses::All { type_only: false }) { "*" } else { "" };
                add(i, name, Operation::Load, vec![], vec![]);
            }
        }
        for e in &facts.exports {
            if let ExportSource::Reexport { import, name } = &e.source
                && !e.type_only
            {
                add(*import, name, Operation::Read, vec![], vec![]);
            }
        }
    }
    demands
}

/// Content equality is checked on a hash hit. Path, resolution and singleton state stay per installation.
type Blob = (Arc<str>, Option<Arc<Module>>);

#[derive(Default)]
struct Cache<'a> {
    previous: Option<&'a Blobs>,
    files: BTreeMap<PathBuf, Option<Arc<Module>>>,
    blobs: Blobs,
}

type Blobs = BTreeMap<(u64, String), Vec<Blob>>;

impl Cache<'_> {
    fn read(&mut self, root: &Path, policy: &Policy, paths: BTreeSet<PathBuf>) {
        let texts: Vec<_> = paths
            .into_par_iter()
            .filter(|path| !self.files.contains_key(path))
            .map(|path| {
                let text = std::fs::read_to_string(&path).ok().map(Arc::<str>::from);
                (path, text)
            })
            .collect();
        let mut work = Vec::new();
        let mut copies = Vec::new();
        for (path, text) in texts {
            let Some(text) = text else {
                self.files.insert(path, None);
                continue;
            };
            let key = (xxh3_64(text.as_bytes()), path.extension().unwrap_or_default().to_string_lossy().into_owned());
            let bucket = self.blobs.entry(key.clone()).or_default();
            let at = bucket.iter().position(|(bytes, _)| *bytes == text).unwrap_or_else(|| {
                let at = bucket.len();
                if let Some(hit) = self.previous.and_then(|blobs| blobs.get(&key)).and_then(|b| b.iter().find(|(bytes, _)| *bytes == text))
                {
                    bucket.push(hit.clone());
                } else {
                    bucket.push((text.clone(), None));
                    work.push((key.clone(), at, repo_path(root, &path), text));
                }
                at
            });
            copies.push((path, key, at));
        }
        let done: Vec<_> =
            work.into_par_iter().map(|(key, at, path, text)| (key, at, library::facts(&path, &text, policy).map(Arc::new))).collect();
        for (key, at, parsed) in done {
            self.blobs.get_mut(&key).unwrap()[at].1 = parsed;
        }
        for (path, key, at) in copies {
            self.files.insert(path, self.blobs[&key][at].1.clone());
        }
    }
}

#[derive(Default)]
struct Graph {
    files: BTreeMap<PathBuf, Arc<Module>>,
    links: BTreeMap<(RepoPath, usize), PathBuf>,
    reached: BTreeMap<PathBuf, BTreeSet<usize>>,
}

impl Graph {
    fn versions(&self, disk: &Disk) -> BTreeMap<(RepoPath, usize), String> {
        self.links.iter().filter_map(|(edge, path)| Some((edge.clone(), disk.versions.get(path)?.clone()))).collect()
    }

    fn follow(
        &mut self,
        root: &Path,
        host: Runtime,
        disk: &mut Disk,
        cache: &mut Cache<'_>,
        policy: &Policy,
        mut queue: BTreeSet<(PathBuf, String)>,
    ) {
        let mut seen = BTreeSet::new();
        while !queue.is_empty() {
            cache.read(root, policy, queue.iter().map(|(p, _)| p.clone()).collect());
            for (path, name) in std::mem::take(&mut queue) {
                if !seen.insert((path.clone(), name.clone())) {
                    continue;
                }
                let Some(module) = &cache.files[&path] else { continue };
                let facts = &module.facts;
                let here = repo_path(root, &path);
                let mut stack = Vec::new();
                let mut request = |import: usize, name: &str| {
                    let source = &facts.imports[import];
                    let Some(edge) = Edge::of(source) else { return };
                    if edge == Edge::Type {
                        return;
                    }
                    if let Some(target) = disk.resolve(&path, &source.specifier, host, edge) {
                        self.links.insert((here.clone(), import), target.clone());
                        queue.insert((target, name.to_owned()));
                    }
                };
                if self.files.insert(path.clone(), module.clone()).is_none() {
                    for &i in module.loads.get(&None).into_iter().flatten() {
                        request(i, "");
                    }
                    for (i, name) in &module.eager {
                        request(*i, name);
                    }
                    stack.extend(module.initializers.iter().copied());
                }
                let mut explicit = false;
                for export in facts.exports.iter().filter(|e| !e.type_only && (name == "*" || e.name == name)) {
                    explicit = true;
                    match &export.source {
                        ExportSource::Local { .. } => stack.extend(module.exported.get(&export.name).into_iter().flatten().copied()),
                        ExportSource::Reexport { import, name } => request(*import, name),
                        ExportSource::Namespace { import } => request(*import, "*"),
                    }
                }
                if (!explicit || name == "*") && !matches!(name.as_str(), "" | "default") {
                    for &i in &facts.stars {
                        request(i, &name);
                    }
                }
                let reached = self.reached.entry(path.clone()).or_default();
                while let Some(index) = stack.pop() {
                    if !reached.insert(index) {
                        continue;
                    }
                    for &i in module.loads.get(&Some(index)).into_iter().flatten() {
                        match &facts.imports[i].uses {
                            Uses::Names(names) => {
                                for n in names.iter().filter(|n| n.value) {
                                    request(i, &n.name);
                                }
                            }
                            _ => request(i, "*"),
                        }
                    }
                    let f = &facts.functions[index];
                    for call in &f.calls {
                        match &call.callee {
                            Callee::Local(j) => stack.push(*j),
                            Callee::Import { import, name } => request(*import, name),
                            Callee::This(name) => stack.extend(
                                facts
                                    .functions
                                    .iter()
                                    .enumerate()
                                    .filter(|(_, g)| g.class == f.class && g.name.as_ref() == Some(name))
                                    .map(|(i, _)| i),
                            ),
                            _ => {}
                        }
                    }
                    if let Some(body) = facts.flows[index].as_ref() {
                        for op in &body.ops {
                            match op {
                                Op::Closure { function, .. } if !module.factories.contains(function) => stack.push(*function),
                                Op::LoadOuter { slot: Slot::Import { import, name }, .. } => request(*import, &facts.atoms[*name as usize]),
                                Op::LoadOuter { slot: Slot::Module(name), .. } => {
                                    let name = &facts.atoms[*name as usize];
                                    stack.extend(module.top_level.get(name).into_iter().flatten().copied());
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
        }
    }
    fn program(&self, program: &Program, disk: &Disk) -> Program {
        let root = program.snapshot.root.as_deref().unwrap();
        let mut lib_files = Vec::new();
        for (path, module) in &self.files {
            let path_in_repo = repo_path(root, path);
            if program.file(&path_in_repo).is_some() {
                continue;
            }
            let mut facts = module.facts.clone();
            facts.path = path_in_repo;
            for (index, flow) in facts.flows.iter_mut().enumerate() {
                if !self.reached[path].contains(&index) {
                    *flow = None;
                }
            }
            lib_files.push(facts);
        }
        // Callback bodies live in their original file. Only this temporary graph joins the two namespaces.
        lib_files.extend(program.files.iter().cloned());
        lib_files.sort_by(|a, b| a.path.cmp(&b.path));
        let resolutions: Vec<Vec<_>> = lib_files
            .iter()
            .map(|facts| {
                let user = program.file(&facts.path);
                facts
                    .imports
                    .iter()
                    .enumerate()
                    .map(|(i, import)| {
                        if let Some(target) = self.links.get(&(facts.path.clone(), i))
                            && self.files.contains_key(target)
                        {
                            return Resolution::File(repo_path(root, target));
                        }
                        if let Some(file) = user {
                            return program.resolutions[file][i].clone();
                        }
                        if import.specifier.starts_with("node:") || disk.builtins.contains(&import.specifier) {
                            return Resolution::Builtin;
                        }
                        Resolution::External(import.specifier.clone())
                    })
                    .collect()
            })
            .collect();
        let count = lib_files.len();
        let imports = link::imports(&lib_files, &resolutions, vec![Vec::new(); count], |_| false);
        let calls = calls::graph(&lib_files, &link::Linker::new(&lib_files, &imports));
        Program {
            workspace: Workspace::discover(&program.snapshot),
            files: lib_files,
            local: Vec::new(),
            checker: Default::default(),
            machines: Default::default(),
            resolutions,
            imports,
            roots: BTreeSet::new(),
            referrers: BTreeMap::new(),
            liveness: vec![Liveness::Unknown; count],
            templated: vec![false; count],
            runtime_edges: vec![Vec::new(); count],
            calls,
            implementers: BTreeMap::new(),
            clones: Vec::new(),
            receiver_types: vec![Vec::new(); count],
            layers: Vec::new(),
            snapshot: program.snapshot.clone(),
            docs: Vec::new(),
            evolution: Evolution::default(),
            geometry: Geometry::default(),
            frontier: Frontier::default(),
            demand: Demand::default(),
            symbols: SymbolGraph::default(),
            summaries: Vec::new(),
            installed: Report::default(),
            flow: FlowResults::default(),
        }
    }
}

/// Resolve star diamonds by declaration identity. Two paths to the same binding are unambiguous.
fn trace(program: &Program, file: FileId, name: &str) -> Option<usize> {
    let mut visiting = vec![(file, name)];
    let mut seen = BTreeSet::new();
    let mut found = BTreeSet::new();
    while let Some((file, name)) = visiting.pop() {
        if !seen.insert((file, name)) {
            continue;
        }
        let facts = &program.files[file];
        let target = |i: usize| program.imports.edges[file][i].map(|(f, _)| f);
        let mut explicit = false;
        for export in facts.exports.iter().filter(|e| !e.type_only && e.name == name) {
            explicit = true;
            match &export.source {
                ExportSource::Local { .. } => {
                    found.extend(program.functions_of(file).filter(|id| program.function(*id).exported_as.iter().any(|e| e == name)));
                }
                ExportSource::Reexport { import, name } => visiting.push((target(*import)?, name.as_str())),
                ExportSource::Namespace { .. } => return None,
            }
        }
        if !explicit && name != "default" {
            for i in &facts.stars {
                if let Some(next) = target(*i) {
                    visiting.push((next, name));
                }
            }
        }
    }
    (found.len() == 1).then(|| found.pop_first().unwrap())
}

fn repo_path(root: &Path, path: &Path) -> RepoPath {
    RepoPath::new(path.strip_prefix(root).unwrap_or(path).to_string_lossy().replace('\\', "/"))
}

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::model::MutationKind;
    use crate::snapshot::Snapshot;
    use std::fs;

    /// What `setIt` does to its parameter, which it only hands to a library function that writes it.
    fn set_it(installed: bool) -> MutationKind {
        let root = tempfile::tempdir().unwrap();
        let lib = root.path().join("node_modules/lib");
        fs::create_dir_all(&lib).unwrap();
        fs::write(lib.join("package.json"), r#"{ "name": "lib", "main": "index.js" }"#).unwrap();
        fs::write(lib.join("index.js"), "exports.assign = function (target, value) {\n  target.value = value\n}\n").unwrap();
        let app = "import { assign } from 'lib'\nexport function setIt(o: { value?: number }) {\n  assign(o, 1)\n}\n";
        let mut snapshot = Snapshot::from_texts(&[("src/app.ts", app)]);
        snapshot.root = installed.then(|| root.path().to_path_buf());
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let program = crate::program::analyze(&snapshot, &policy).unwrap().program;
        let id = (0..program.calls.functions.len()).find(|id| program.function(*id).name.as_deref() == Some("setIt")).unwrap();
        program.summaries[id].params[0].mutates.kind
    }

    #[test]
    fn a_library_summary_reaches_its_callers() {
        assert_eq!(set_it(false), MutationKind::None);
        assert_eq!(set_it(true), MutationKind::Writes);
    }
    #[test]
    fn only_a_current_install_in_this_checkout_can_supply_a_call() {
        let home = tempfile::tempdir().unwrap();
        let root = home.path().join("repo");
        let dependency = |dir: &std::path::Path, value: &str| {
            let path = dir.join("node_modules/example");
            fs::create_dir_all(&path).unwrap();
            fs::write(path.join("index.js"), value).unwrap();
        };
        let write = "export function set(o) {o.x=1}";
        dependency(home.path(), write);
        fs::create_dir_all(&root).unwrap();
        let mut snapshot = Snapshot::from_texts(&[("src/app.ts", "const {set: put}=require('example'); export function run(o){put(o)}")]);
        snapshot.root = Some(root.clone());
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let cold = |snap: &Snapshot| crate::program::build(snap, &policy).unwrap().0;
        let rebuild = |base| crate::program::rebuild(base, &snapshot, &policy, &Default::default()).unwrap().0;
        let missing = cold(&snapshot);
        assert!(missing.installed.library.entries.is_empty());
        dependency(&root, write);
        let installed = rebuild(&missing);
        assert_eq!(installed.installed.library.entries.len(), 1);
        assert_eq!(installed.summaries[0].params[0].mutates.kind, MutationKind::Writes);
        let warm = rebuild(&installed);
        let module = |p: &crate::model::Program| p.installed.blobs.values().next().unwrap()[0].1.clone().unwrap();
        assert!(std::sync::Arc::ptr_eq(&module(&installed), &module(&warm)));
        assert_eq!(cold(&snapshot).summaries, warm.summaries);
        dependency(&root, "export function set(o) {o.x+1}");
        let changed = rebuild(&warm);
        assert_eq!(changed.summaries[0].params[0].mutates.kind, MutationKind::None);
        assert_eq!(changed.summaries, cold(&snapshot).summaries);
        snapshot.rev = Some("old".into());
        let historical = cold(&snapshot);
        assert!(historical.installed.library.entries.is_empty());
        assert_eq!(historical.installed.stats.resolved, 0);
    }

    #[test]
    fn installed_wrappers_preserve_host_evidence_and_independent_effects() {
        use crate::front::library::Runtime;
        use crate::program::boundaries::Operation;
        let root = tempfile::tempdir().unwrap();
        let package = root.path().join("node_modules/bridge");
        fs::create_dir_all(&package).unwrap();
        let react = root.path().join("node_modules/react");
        fs::create_dir_all(&react).unwrap();
        fs::write(react.join("package.json"), r#"{"version":"19.2.1","main":"index.js"}"#).unwrap();
        fs::write(react.join("index.js"), "export function useState(x){return internals.H.useState(x)}").unwrap();
        fs::write(package.join("index.js"),"import { useState as cell } from 'react'; export function slot(){return cell(0)} export function useConfig(){return 1} export function check(x){if(!x)throw Error();return unknown(x)}").unwrap();
        let app = "import {slot,useConfig,check} from 'bridge'; export function render(){slot();useConfig();check(1)}";
        let mut snapshot = Snapshot::from_texts(&[("app.server.ts", app)]);
        snapshot.root = Some(root.path().to_path_buf());
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let program = crate::program::analyze(&snapshot, &policy).unwrap().program;
        let report = &program.installed;
        let index = &report.boundaries[&Runtime::Node];
        let body = program.files[0].flows[0].as_ref().unwrap();
        let slots: Vec<_> =
            (0..body.ops.len()).flat_map(|at| index.at((0, at))).filter(|b| b.operation == Operation::OccupyOrderedSlot).collect();
        assert_eq!(slots.len(), 1);
        assert_eq!(slots[0].origin.0.as_str(), "node_modules/bridge/index.js");
        let answer = report.answers.iter().find(|(k, _)| k.export_path == ["check"]).unwrap().1;
        assert!(answer.throws && !answer.result);
        assert_eq!(report.stats.partially_answered, 1);
        assert_eq!(slots[0].version.as_deref(), Some("19.2.1"));
        assert_eq!(report.stats.parsed, 2);
    }
}
