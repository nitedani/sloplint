//! Links one snapshot's files at symbol level: where each imported name is declared, who reads
//! each export, which imports run their target, and which files any root reaches.

use crate::finding::Span;
use crate::model::{
    Edge, Export, ExportSource, FileFacts, FileId, FileKind, ImportKind, Liveness, Referrer, Resolution, TypeKind, TypeRef, Uses,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub struct Links {
    pub referrers: BTreeMap<(FileId, usize), Vec<Referrer>>,
    pub runtime_edges: Vec<Vec<Edge>>,
    pub liveness: Vec<Liveness>,
}

/// Where an imported name leads.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Origin {
    /// An export declared in that file, by index.
    Declared(FileId, usize),
    /// `export * as ns`: the namespace object of that file.
    Namespace(FileId),
    /// Outside the program: a package, an excluded or unresolved file.
    Outside,
}

pub struct Linker<'p> {
    files: &'p [FileFacts],
    /// Per file, per import: the target file in the program.
    targets: Vec<Vec<Option<FileId>>>,
}

/// The files each file's `import.meta.glob` patterns match, with the pattern's position.
pub type GlobTargets = Vec<Vec<(FileId, Span)>>;

/// `open` says whether an unreachable file may still be imported by something slopzero cannot read.
pub fn link(
    linker: &Linker,
    globs: &GlobTargets,
    roots: &BTreeSet<FileId>,
    verbatim: impl Fn(FileId) -> bool,
    open: impl Fn(FileId) -> bool,
) -> Links {
    let referrers = linker.referrers(globs, roots);
    let runtime_edges = (0..linker.files.len()).map(|f| linker.runtime_edges(f, verbatim(f))).collect();
    let liveness = linker.liveness(globs, roots, open);
    Links { referrers, runtime_edges, liveness }
}

impl<'p> Linker<'p> {
    pub fn new(files: &'p [FileFacts], resolutions: &[Vec<Resolution>]) -> Self {
        let id_of = |path| files.binary_search_by(|f: &FileFacts| f.path.cmp(path)).ok();
        let targets =
            resolutions.iter().map(|rs| rs.iter().map(|r| if let Resolution::File(p) = r { id_of(p) } else { None }).collect()).collect();
        Linker { files, targets }
    }

    /// The file that declares what import `import` of `file` names as `name`, and the name it
    /// exports it under there; `None` when that is outside the program or ambiguous.
    pub fn declared(&self, file: FileId, import: usize, name: &str) -> Option<(FileId, &'p str)> {
        self.origin(file, import, name).map(|(file, index)| (file, self.files[file].exports[index].name.as_str()))
    }

    /// The export that declares what import `import` of `file` names as `name`, by file and index
    /// into its `exports`; `None` when that is outside the program or ambiguous.
    pub fn origin(&self, file: FileId, import: usize, name: &str) -> Option<(FileId, usize)> {
        let target = self.target(file, import)?;
        match self.trace(target, name, &mut Vec::new(), &mut Vec::new()).as_slice() {
            [Origin::Declared(file, index)] => Some((*file, *index)),
            _ => None,
        }
    }

    /// The type a reference in `file` names: declared in the same file, or imported.
    pub fn type_decl(&self, file: FileId, reference: &TypeRef) -> Option<(FileId, usize)> {
        let (file, name) = match &reference.import {
            Some((import, name)) => self.declared(file, *import, name)?,
            None => (file, reference.name.as_str()),
        };
        let types = self.files[file].types.iter();
        let mut found = types.enumerate().filter(|(_, t)| match &reference.import {
            Some(_) => t.exported_as.iter().any(|e| e == name),
            None => t.name == name,
        });
        found.next().map(|(index, _)| (file, index))
    }

    /// Per interface or class, the classes that implement or extend it.
    pub fn implementers(&self) -> BTreeMap<(FileId, usize), Vec<(FileId, usize)>> {
        let mut out: BTreeMap<(FileId, usize), Vec<(FileId, usize)>> = BTreeMap::new();
        for (file, facts) in self.files.iter().enumerate() {
            for (index, decl) in facts.types.iter().enumerate().filter(|(_, t)| matches!(t.kind, TypeKind::Class { .. })) {
                for reference in decl.implements.iter().chain(&decl.extends) {
                    if let Some(implemented) = self.type_decl(file, reference) {
                        out.entry(implemented).or_default().push((file, index));
                    }
                }
            }
        }
        out
    }

    /// The file in the program that import `import` of `file` names.
    pub fn target(&self, file: FileId, import: usize) -> Option<FileId> {
        self.targets[file][import]
    }

    /// Follows `name` from `file` to the declarations it names, recording each export it passes.
    /// A local export shadows a star export; names that several stars provide lead to all of them.
    fn trace(&self, file: FileId, name: &str, visiting: &mut Vec<(FileId, String)>, hops: &mut Vec<(FileId, usize)>) -> Vec<Origin> {
        if visiting.iter().any(|(f, n)| *f == file && n == name) {
            return Vec::new();
        }
        visiting.push((file, name.to_string()));
        let facts = &self.files[file];
        let mut origins = Vec::new();
        for (index, export) in facts.exports.iter().enumerate().filter(|(_, e)| e.name == name) {
            hops.push((file, index));
            match &export.source {
                ExportSource::Local { .. } => origins.push(Origin::Declared(file, index)),
                ExportSource::Reexport { import, name } => match self.target(file, *import) {
                    Some(target) => origins.extend(self.trace(target, name, visiting, hops)),
                    None => origins.push(Origin::Outside),
                },
                ExportSource::Namespace { import } => origins.push(self.target(file, *import).map_or(Origin::Outside, Origin::Namespace)),
            }
        }
        if origins.is_empty() && name != "default" {
            for star in &facts.stars {
                match self.target(file, *star) {
                    Some(target) => origins.extend(self.trace(target, name, visiting, hops)),
                    None => origins.push(Origin::Outside),
                }
            }
        }
        visiting.pop();
        origins
    }

    /// Every name a module exports, through `export *` too (which never passes on `default`).
    fn names(&self, file: FileId, visiting: &mut BTreeSet<FileId>) -> BTreeSet<String> {
        if !visiting.insert(file) {
            return BTreeSet::new();
        }
        let facts = &self.files[file];
        let mut names: BTreeSet<String> = facts.exports.iter().map(|e| e.name.clone()).collect();
        for star in &facts.stars {
            if let Some(target) = self.target(file, *star) {
                names.extend(self.names(target, visiting).into_iter().filter(|n| n != "default"));
            }
        }
        names
    }

    /// Adds a referrer to every export a read of `name` from `target` passes through.
    fn refer(&self, target: FileId, name: &str, referrer: &Referrer, out: &mut BTreeMap<(FileId, usize), Vec<Referrer>>) {
        let mut hops = Vec::new();
        let origins = self.trace(target, name, &mut Vec::new(), &mut hops);
        for hop in hops {
            out.entry(hop).or_default().push(referrer.clone());
        }
        for origin in origins {
            if let Origin::Namespace(namespace) = origin {
                for name in self.names(namespace, &mut BTreeSet::new()) {
                    self.refer(namespace, &name, referrer, out);
                }
            }
        }
    }

    /// Every import of a name, and every name a root exports to the world outside the program.
    fn referrers(&self, globs: &GlobTargets, roots: &BTreeSet<FileId>) -> BTreeMap<(FileId, usize), Vec<Referrer>> {
        let mut out = BTreeMap::new();
        for root in roots.iter().copied() {
            let facts = &self.files[root];
            for name in self.names(root, &mut BTreeSet::new()) {
                let own = facts.exports.iter().find(|e| e.name == name).map(|e| e.span);
                let span = own.or_else(|| facts.stars.first().map(|i| facts.imports[*i].span)).unwrap_or_default();
                self.refer(root, &name, &Referrer { file: root, span, interface: true }, &mut out);
            }
        }
        for (file, facts) in self.files.iter().enumerate() {
            for (index, import) in facts.imports.iter().enumerate() {
                let Some(target) = self.target(file, index) else { continue };
                let names: Vec<(String, _)> = match &import.uses {
                    Uses::Nothing => Vec::new(),
                    Uses::Names(uses) => uses.iter().map(|u| (u.name.clone(), u.span)).collect(),
                    Uses::All { .. } => self.names(target, &mut BTreeSet::new()).into_iter().map(|n| (n, import.span)).collect(),
                };
                for (name, span) in names {
                    self.refer(target, &name, &Referrer { file, span, interface: false }, &mut out);
                }
            }
            for (target, span) in &globs[file] {
                for name in self.names(*target, &mut BTreeSet::new()) {
                    self.refer(*target, &name, &Referrer { file, span: *span, interface: false }, &mut out);
                }
            }
        }
        for referrers in out.values_mut() {
            referrers.sort_by_key(|r| (r.file, r.span, r.interface));
            referrers.dedup_by_key(|r| (r.file, r.span, r.interface));
        }
        out
    }

    /// Imports that load their target when this file loads. Type-only imports, `import()` and
    /// mocks do not; under `verbatimModuleSyntax` every import without `type` does.
    fn runtime_edges(&self, file: FileId, verbatim: bool) -> Vec<Edge> {
        let facts = &self.files[file];
        let mut edges: Vec<Edge> = Vec::new();
        for (index, import) in facts.imports.iter().enumerate() {
            let Some(to) = self.target(file, index) else { continue };
            let runtime = !import.type_only
                && match import.kind {
                    ImportKind::Static => {
                        verbatim
                            || match &import.uses {
                                Uses::Nothing => true,
                                Uses::Names(uses) => uses.iter().any(|u| u.value),
                                Uses::All { type_only } => !type_only,
                            }
                    }
                    ImportKind::Require => true,
                    ImportKind::ReExport => verbatim || self.reexports_a_value(file, index),
                    ImportKind::Dynamic | ImportKind::Mock => false,
                };
            if runtime {
                edges.push(Edge { to, import: index, span: import.span, reexport: import.kind == ImportKind::ReExport });
            }
        }
        edges.sort_by_key(|e| (e.to, e.span));
        edges.dedup_by_key(|e| e.to);
        edges
    }

    /// Whether `export … from` import `index` passes on something that exists at runtime.
    fn reexports_a_value(&self, file: FileId, index: usize) -> bool {
        let facts = &self.files[file];
        if facts.stars.contains(&index) {
            return true;
        }
        facts.exports.iter().any(|export| match &export.source {
            ExportSource::Namespace { import } | ExportSource::Reexport { import, .. } => {
                *import == index && self.forwards_a_value(file, export)
            }
            ExportSource::Local { .. } => false,
        })
    }

    /// Whether an export of `file` that passes on an import's name or namespace passes on something
    /// that exists at runtime.
    pub fn forwards_a_value(&self, file: FileId, export: &Export) -> bool {
        match &export.source {
            ExportSource::Namespace { .. } => true,
            ExportSource::Reexport { import, name } if !export.type_only => {
                let target = self.target(file, *import).expect("a linked import has a target");
                self.trace(target, name, &mut Vec::new(), &mut Vec::new()).iter().any(|origin| match origin {
                    Origin::Declared(f, i) => !self.files[*f].exports[*i].type_only,
                    Origin::Namespace(_) | Origin::Outside => true,
                })
            }
            _ => false,
        }
    }

    /// Reachability over every import, type-only ones included: first from production roots,
    /// then from tests and stories.
    fn liveness(&self, globs: &GlobTargets, roots: &BTreeSet<FileId>, open: impl Fn(FileId) -> bool) -> Vec<Liveness> {
        let adjacent: Vec<BTreeSet<FileId>> = (0..self.files.len())
            .map(|file| {
                let imports = self.files[file].imports.iter().enumerate();
                let imported = imports.filter(|(_, i)| i.kind != ImportKind::Mock).filter_map(|(index, _)| self.target(file, index));
                imported.chain(globs[file].iter().map(|(target, _)| *target)).collect()
            })
            .collect();
        let is_test = |f: FileId| matches!(self.files[f].kind, FileKind::Test | FileKind::Story);
        let production = reach(&adjacent, roots.iter().copied().filter(|f| !is_test(*f)));
        let tested = reach(&adjacent, (0..self.files.len()).filter(|f| is_test(*f) || production[*f]));
        (0..self.files.len())
            .map(|f| match (production[f], tested[f]) {
                (true, _) => Liveness::Production,
                (false, true) => Liveness::TestOnly,
                (false, false) if open(f) => Liveness::Unknown,
                (false, false) => Liveness::Dead,
            })
            .collect()
    }
}

fn reach(adjacent: &[BTreeSet<FileId>], starts: impl Iterator<Item = FileId>) -> Vec<bool> {
    let mut seen = vec![false; adjacent.len()];
    let mut queue: VecDeque<FileId> = starts.collect();
    for f in &queue {
        seen[*f] = true;
    }
    while let Some(file) = queue.pop_front() {
        for next in &adjacent[file] {
            if !seen[*next] {
                seen[*next] = true;
                queue.push_back(*next);
            }
        }
    }
    seen
}
