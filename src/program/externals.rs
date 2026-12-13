//! The `node_modules` code the program calls, read on demand and summarized by the same lowering and
//! fixed point as the program's own functions, into `Program::library`. Library files never join
//! `Program::files`, so no rule reads them and no finding points into them; a call into a library
//! only reads its summary, which can make the caller's facts more precise and nothing else (I6).
//! Every bound is a count, applied in the order of (package, path), so what is read and what is cut
//! are the same on every run and every thread count (I5).

use super::calls;
use super::link::Linker;
use super::summaries;
use crate::config::Policy;
use crate::front::library::{self, Disk};
use crate::model::{
    Callee, Demand, Evolution, ExportSource, FileFacts, FileId, FlowResults, Frontier, Geometry, LibrarySummaries, Liveness, Program,
    RepoPath, Resolution, SymbolGraph, Trust,
};
use crate::workspace::Workspace;
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// Re-export hops from a demanded specifier to the declaration.
const MAX_HOPS: u8 = 6;
/// Calls below a demanded export whose callees are read; deeper ones are unknown.
const MAX_DEPTH: u8 = 3;
/// A larger file is not read.
const MAX_FILE_BYTES: u64 = 512 * 1024;
const MAX_FILES_PER_PACKAGE: usize = 40;
const MAX_FILES: usize = 600;
const MAX_BYTES: u64 = 24 * 1024 * 1024;

/// An export the program calls: import `import` of `file`, name `name`.
type Wanted = (FileId, usize, String);

/// Reads, lowers and summarizes the library code the program calls. Without a `node_modules` at the
/// scan root, only counts what the program asks for.
pub fn load(program: &Program, policy: &Policy) -> LibrarySummaries {
    let wanted = demand(program);
    let package = |(file, import, _): &Wanted| match &program.resolutions[*file][*import] {
        Resolution::External(package) => package.as_str(),
        _ => unreachable!("only external imports are demanded"),
    };
    let specifier = |(file, import, _): &Wanted| program.files[*file].imports[*import].specifier.as_str();
    let mut library = LibrarySummaries {
        packages_demanded: wanted.iter().map(package).collect::<BTreeSet<_>>().len() as u32,
        demanded: wanted.iter().map(|w| (specifier(w), w.2.as_str())).collect::<BTreeSet<_>>().len() as u32,
        ..LibrarySummaries::default()
    };
    let Some(root) = program.snapshot.root.as_deref().filter(|root| root.join("node_modules").is_dir()) else { return library };
    let disk = Disk::new();
    let mut loader = Loader::new(root, &disk, policy);
    let mut entry_of: BTreeMap<&Wanted, PathBuf> = BTreeMap::new();
    for w in &wanted {
        let importer = root.join(program.files[w.0].path.as_str());
        if let Some(entry) = loader.resolve(importer.parent().unwrap_or(root), specifier(w)) {
            loader.want(&entry, &w.2, 0, 0);
            entry_of.insert(w, entry);
        }
    }
    loader.run();
    let Loader { files, reached, read, truncated, .. } = loader;
    let lib = summarize(program, &disk, files, &reached);
    let first_function = program.calls.functions.len();
    let mut summaries = summaries::compute(&lib);
    // Library files and functions are numbered after the program's, so a library fact never names a
    // file or function of the program.
    for summary in &mut summaries {
        summary.forwards_to = summary.forwards_to.map(|f| f + first_function);
        for fact in &mut summary.outer {
            fact.file += program.files.len();
        }
    }
    let first: Vec<usize> = lib.files.iter().scan(0, |next, f| Some(std::mem::replace(next, *next + f.functions.len()))).collect();
    let mut exact = BTreeSet::new();
    for (w, entry) in &entry_of {
        let Some(file) = lib.files.binary_search_by(|f| f.path.cmp(&repo_path(root, entry))).ok() else { continue };
        let Some((declaring, index)) = trace(&lib, file, &w.2, 0) else { continue };
        let id = first[declaring] + index;
        library.entries.entry((w.0, w.1)).or_default().insert(w.2.clone(), id);
        if summaries[id].trust == Trust::Exact {
            exact.insert((package(w), specifier(w), w.2.as_str()));
        }
    }
    library.summarized = exact.iter().map(|(_, s, n)| (s, n)).collect::<BTreeSet<_>>().len() as u32;
    library.packages_summarized = exact.iter().map(|(p, ..)| p).collect::<BTreeSet<_>>().len() as u32;
    library.files_loaded = read;
    library.truncated = truncated;
    library.functions = lib.calls.functions;
    library.summaries = summaries;
    library.files = lib.files;
    library
}

/// Every export of a package some function of the program calls: a named or default import, or a
/// member of a namespace import. Type-only imports are never called.
fn demand(program: &Program) -> BTreeSet<Wanted> {
    let mut wanted = BTreeSet::new();
    for (file, facts) in program.files.iter().enumerate() {
        for call in facts.functions.iter().flat_map(|f| &f.calls) {
            if let Callee::Import { import, name } = &call.callee
                && matches!(program.resolutions[file][*import], Resolution::External(_))
                && !facts.imports[*import].type_only
            {
                wanted.insert((file, *import, name.clone()));
            }
        }
    }
    wanted
}

/// The declaration export `name` of library file `file` leads to, as (file, index into its
/// functions), through at most `MAX_HOPS` re-exports; `None` when it leads to no function, to several,
/// or out of what was read.
fn trace(lib: &Program, file: FileId, name: &str, hops: u8) -> Option<(FileId, usize)> {
    if hops > MAX_HOPS {
        return None;
    }
    let facts = &lib.files[file];
    let target = |import: usize| match &lib.resolutions[file][import] {
        Resolution::File(path) => lib.files.binary_search_by(|f| f.path.cmp(path)).ok(),
        _ => None,
    };
    let exports: Vec<_> = facts.exports.iter().filter(|e| e.name == name).collect();
    let found: Vec<Option<(FileId, usize)>> = match exports.as_slice() {
        [] if name == "default" => return None,
        [] => facts.stars.iter().map(|star| target(*star).and_then(|t| trace(lib, t, name, hops + 1))).filter(Option::is_some).collect(),
        [export] => vec![match &export.source {
            ExportSource::Local { .. } => facts.functions.iter().position(|f| f.exported_as.iter().any(|e| e == name)).map(|i| (file, i)),
            ExportSource::Reexport { import, name } => target(*import).and_then(|t| trace(lib, t, name, hops + 1)),
            ExportSource::Namespace { .. } => None,
        }],
        _ => return None,
    };
    match found.as_slice() {
        [one] => *one,
        _ => None,
    }
}

/// The library files read, as a program of their own, summarized: what each demanded export does.
fn summarize(
    program: &Program,
    disk: &Disk,
    files: BTreeMap<PathBuf, Option<FileFacts>>,
    reached: &BTreeMap<PathBuf, BTreeMap<usize, u8>>,
) -> Program {
    let mut read: Vec<(PathBuf, FileFacts)> = files.into_iter().filter_map(|(path, facts)| Some((path, facts?))).collect();
    read.sort_by(|a, b| a.1.path.cmp(&b.1.path));
    let paths: BTreeMap<PathBuf, RepoPath> = read.iter().map(|(path, facts)| (path.clone(), facts.path.clone())).collect();
    let mut resolutions = Vec::with_capacity(read.len());
    let mut lib_files = Vec::with_capacity(read.len());
    for (path, mut facts) in read {
        let dir = path.parent().unwrap_or(&path);
        resolutions.push(
            facts
                .imports
                .iter()
                .map(|import| match disk.resolve(dir, &import.specifier).and_then(|t| paths.get(&t)) {
                    Some(target) => Resolution::File(target.clone()),
                    None => Resolution::External(import.specifier.clone()),
                })
                .collect::<Vec<_>>(),
        );
        // A function no demanded export reaches within the call depth is not interpreted: unknown.
        let reached = reached.get(&path);
        for (index, flow) in facts.flows.iter_mut().enumerate() {
            if !reached.is_some_and(|r| r.contains_key(&index)) {
                *flow = None;
            }
        }
        lib_files.push(facts);
    }
    let count = lib_files.len();
    let imports = super::link::imports(&lib_files, &resolutions, vec![Vec::new(); count], |_| false);
    let linker = Linker::new(&lib_files, &imports);
    let calls = calls::graph(&lib_files, &linker);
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
        library: LibrarySummaries::default(),
        flow: FlowResults::default(),
    }
}

/// A library file's path as the program names files: relative to the scan root when inside it.
fn repo_path(root: &Path, path: &Path) -> RepoPath {
    let path = path.strip_prefix(root).unwrap_or(path);
    RepoPath::new(path.to_string_lossy().replace('\\', "/"))
}

/// The package a file of `node_modules` belongs to: the name after the last `node_modules/`.
fn package_of(path: &Path) -> Option<String> {
    let text = path.to_string_lossy().replace('\\', "/");
    let (_, rest) = text.rsplit_once("/node_modules/")?;
    let mut parts = rest.split('/');
    let first = parts.next()?;
    match first.starts_with('@') {
        true => Some(format!("{first}/{}", parts.next()?)),
        false => Some(first.to_string()),
    }
}

/// Reads library files round by round: each round reads, in (package, path) order and within the
/// bounds, the files the previous rounds' exports and calls lead to.
struct Loader<'d> {
    root: &'d Path,
    disk: &'d Disk,
    policy: &'d Policy,
    /// Every file asked for, by canonical path: its facts, or `None` when it was not read or did not parse.
    files: BTreeMap<PathBuf, Option<FileFacts>>,
    /// Per file, the export names asked of it, each with the least call depth and re-export hops.
    wanted: BTreeMap<PathBuf, BTreeMap<String, (u8, u8)>>,
    /// Per file, the functions a demanded export reaches, each with the least call depth.
    reached: BTreeMap<PathBuf, BTreeMap<usize, u8>>,
    /// Files whose wanted names changed since they were last followed.
    dirty: BTreeSet<PathBuf>,
    per_package: BTreeMap<String, usize>,
    bytes: u64,
    read: u32,
    truncated: bool,
    resolved: BTreeMap<(PathBuf, String), Option<PathBuf>>,
}

impl<'d> Loader<'d> {
    fn new(root: &'d Path, disk: &'d Disk, policy: &'d Policy) -> Self {
        Loader {
            root,
            disk,
            policy,
            files: BTreeMap::new(),
            wanted: BTreeMap::new(),
            reached: BTreeMap::new(),
            dirty: BTreeSet::new(),
            per_package: BTreeMap::new(),
            bytes: 0,
            read: 0,
            truncated: false,
            resolved: BTreeMap::new(),
        }
    }

    /// The `node_modules` file `specifier` names from `dir`.
    fn resolve(&mut self, dir: &Path, specifier: &str) -> Option<PathBuf> {
        let disk = self.disk;
        let key = (dir.to_path_buf(), specifier.to_string());
        self.resolved.entry(key).or_insert_with(|| disk.resolve(dir, specifier).filter(|p| package_of(p).is_some())).clone()
    }

    fn want(&mut self, path: &Path, name: &str, depth: u8, hops: u8) {
        let names = self.wanted.entry(path.to_path_buf()).or_default();
        let (d, h) = names.get(name).copied().unwrap_or((u8::MAX, u8::MAX));
        if depth < d || hops < h {
            names.insert(name.to_string(), (depth.min(d), hops.min(h)));
            self.dirty.insert(path.to_path_buf());
        }
    }

    fn run(&mut self) {
        loop {
            let mut unread: Vec<PathBuf> = self.wanted.keys().filter(|p| !self.files.contains_key(*p)).cloned().collect();
            if unread.is_empty() && self.dirty.is_empty() {
                return;
            }
            unread.sort_by_cached_key(|p| (package_of(p), p.clone()));
            let admitted: Vec<PathBuf> = unread.into_iter().filter(|p| self.admit(p)).collect();
            let parsed: Vec<Option<FileFacts>> = admitted.par_iter().map(|path| read(self.root, path, self.policy)).collect();
            self.dirty.extend(admitted.iter().cloned());
            self.files.extend(admitted.into_iter().zip(parsed));
            while let Some(path) = self.dirty.pop_first() {
                self.follow(&path);
            }
        }
    }

    /// Whether `path` fits the bounds; one that does not is recorded as not read.
    fn admit(&mut self, path: &Path) -> bool {
        let package = package_of(path).unwrap_or_default();
        let size = std::fs::metadata(path).map_or(u64::MAX, |m| m.len());
        let fits = (self.read as usize) < MAX_FILES
            && self.per_package.get(&package).copied().unwrap_or(0) < MAX_FILES_PER_PACKAGE
            && self.bytes.saturating_add(size) <= MAX_BYTES;
        let admitted = fits && size <= MAX_FILE_BYTES;
        self.truncated |= !fits;
        if admitted {
            *self.per_package.entry(package).or_default() += 1;
            self.bytes += size;
            self.read += 1;
        } else {
            self.files.insert(path.to_path_buf(), None);
        }
        admitted
    }

    /// Asks for what the wanted names of `path` lead to: the targets of its re-exports, and the
    /// functions its exports call, within the bounds.
    fn follow(&mut self, path: &Path) {
        if !matches!(self.files.get(path), Some(Some(_))) {
            return;
        }
        let Some(Some(facts)) = self.files.remove(path) else { unreachable!("checked above") };
        let dir = path.parent().unwrap_or(self.root).to_path_buf();
        let names = self.wanted.get(path).cloned().unwrap_or_default();
        for (name, (depth, hops)) in names {
            let exports: Vec<_> = facts.exports.iter().filter(|e| e.name == name).collect();
            if exports.is_empty() && name != "default" && hops < MAX_HOPS {
                for star in &facts.stars {
                    if let Some(target) = self.resolve(&dir, &facts.imports[*star].specifier) {
                        self.want(&target, &name, depth, hops + 1);
                    }
                }
            }
            for export in exports {
                match &export.source {
                    ExportSource::Local { .. } => {
                        let declared = facts.functions.iter().enumerate().filter(|(_, f)| f.exported_as.contains(&name));
                        for (index, _) in declared.collect::<Vec<_>>() {
                            self.reach(path, &dir, &facts, index, depth);
                        }
                    }
                    ExportSource::Reexport { import, name } if hops < MAX_HOPS => {
                        if let Some(target) = self.resolve(&dir, &facts.imports[*import].specifier) {
                            self.want(&target, name, depth, hops + 1);
                        }
                    }
                    ExportSource::Reexport { .. } | ExportSource::Namespace { .. } => {}
                }
            }
        }
        self.files.insert(path.to_path_buf(), Some(facts));
    }

    /// Marks function `index` of `path` reached at `depth`, with the functions written inside it, and
    /// what they call one level deeper.
    fn reach(&mut self, path: &Path, dir: &Path, facts: &FileFacts, index: usize, depth: u8) {
        let mut stack = vec![(index, depth)];
        while let Some((index, depth)) = stack.pop() {
            let reached = self.reached.entry(path.to_path_buf()).or_default();
            if reached.get(&index).is_some_and(|d| *d <= depth) {
                continue;
            }
            reached.insert(index, depth);
            let inner = facts.functions.iter().enumerate().filter(|(_, f)| f.parent == Some(index));
            stack.extend(inner.map(|(i, _)| (i, depth)));
            if depth >= MAX_DEPTH {
                continue;
            }
            let function = &facts.functions[index];
            for call in &function.calls {
                match &call.callee {
                    Callee::Local(callee) => stack.push((*callee, depth + 1)),
                    Callee::This(method) => {
                        let class = &function.class;
                        let methods = facts.functions.iter().enumerate();
                        let same = methods.filter(|(_, f)| class.is_some() && f.class == *class && f.name.as_ref() == Some(method));
                        stack.extend(same.map(|(i, _)| (i, depth + 1)));
                    }
                    Callee::Import { import, name } => {
                        if let Some(target) = self.resolve(dir, &facts.imports[*import].specifier) {
                            self.want(&target, name, depth + 1, 0);
                        }
                    }
                    Callee::Method { .. } | Callee::Unknown => {}
                }
            }
        }
    }
}

/// One admitted file's facts: `None` when it cannot be read or does not parse.
fn read(root: &Path, path: &Path, policy: &Policy) -> Option<FileFacts> {
    let text = std::fs::read_to_string(path).ok()?;
    library::facts(&repo_path(root, path), &text, policy)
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
}
