//! Links one snapshot's files: which program file each import names and how, where each imported
//! name is declared, who reads each export, which imports run their target, and which files any root reaches.

use crate::finding::Span;
use crate::graph;
use crate::model::{
    Edge, EdgeKind, Export, ExportSource, FileFacts, FileId, FileKind, ImportGraph, ImportKind, Liveness, Program, Referrer, Resolution,
    TypeKind, TypeRef, Uses,
};
use std::collections::{BTreeMap, BTreeSet};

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

/// Follows imported names through the import graph to their declarations.
pub struct Linker<'p> {
    files: &'p [FileFacts],
    imports: &'p ImportGraph,
}

/// The program's import graph. `globs` holds, per file, the files its `import.meta.glob` patterns
/// match; `verbatim` says whether a file's package keeps every import without `type` as written.
pub fn imports(
    files: &[FileFacts],
    resolutions: &[Vec<Resolution>],
    globs: Vec<Vec<(FileId, Span)>>,
    verbatim: impl Fn(FileId) -> bool,
) -> ImportGraph {
    #[cfg(test)]
    super::passes::ran("imports");
    let id_of = |path| files.binary_search_by(|f: &FileFacts| f.path.cmp(path)).ok();
    let edges = resolutions
        .iter()
        .map(|rs| rs.iter().map(|r| if let Resolution::File(p) = r { id_of(p).map(|to| (to, EdgeKind::Type)) } else { None }).collect())
        .collect();
    let mut graph = ImportGraph { edges, globs };
    // Whether a re-export passes on a value depends on where its names lead, so kinds follow the targets.
    let linker = Linker::new(files, &graph);
    let edges = (0..files.len())
        .map(|file| {
            let verbatim = verbatim(file);
            let edges = graph.edges[file].iter().enumerate();
            edges.map(|(import, edge)| edge.map(|(to, _)| (to, linker.kind(file, import, verbatim)))).collect()
        })
        .collect();
    graph.edges = edges;
    graph
}

/// `open` says whether an unreachable file may still be imported by something slopzero cannot read.
pub fn link(linker: &Linker, roots: &BTreeSet<FileId>, open: impl Fn(FileId) -> bool) -> Links {
    let referrers = linker.referrers(roots);
    let runtime_edges = (0..linker.files.len()).map(|f| linker.runtime_edges(f)).collect();
    let liveness = linker.liveness(roots, open);
    Links { referrers, runtime_edges, liveness }
}

impl Program {
    /// Follows this program's imported names to their declarations.
    pub fn linker(&self) -> Linker<'_> {
        Linker::new(&self.files, &self.imports)
    }
}

impl<'p> Linker<'p> {
    pub fn new(files: &'p [FileFacts], imports: &'p ImportGraph) -> Self {
        Linker { files, imports }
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
        match self.trace(target, name, None).as_slice() {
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
        self.imports.target(file, import)
    }

    /// How import `index` of `file` reaches its target, when it names a program file.
    fn kind(&self, file: FileId, index: usize, verbatim: bool) -> EdgeKind {
        let import = &self.files[file].imports[index];
        let takes_a_value = || match &import.uses {
            Uses::Nothing => true,
            Uses::Names(uses) => uses.iter().any(|u| u.value),
            Uses::All { type_only } => !type_only,
        };
        match import.kind {
            ImportKind::Mock => EdgeKind::Mock,
            _ if import.type_only => EdgeKind::Type,
            ImportKind::Dynamic => EdgeKind::Dynamic,
            ImportKind::Require => EdgeKind::Load,
            ImportKind::Static if verbatim || takes_a_value() => EdgeKind::Load,
            ImportKind::ReExport if verbatim || self.reexports_a_value(file, index) => EdgeKind::Load,
            ImportKind::Static | ImportKind::ReExport => EdgeKind::Type,
        }
    }

    /// Resolve a read over the finite set of (module, exported name) pairs.
    /// Two star paths to one declaration are unambiguous. An explicit export
    /// shadows stars even when the explicit alias itself is a cycle.
    fn trace(&self, file: FileId, name: &str, mut hops: Option<&mut Vec<(FileId, usize)>>) -> Vec<Origin> {
        let mut pending = vec![(file, name)];
        let mut visited = BTreeSet::new();
        let mut expanded = BTreeSet::new();
        let mut origins = BTreeSet::new();
        while let Some((file, name)) = pending.pop() {
            if !visited.insert((file, name)) {
                continue;
            }
            let facts = &self.files[file];
            let mut explicit = false;
            for (index, export) in facts.exports.iter().enumerate().filter(|(_, e)| e.name == name) {
                explicit = true;
                if let Some(hops) = &mut hops {
                    hops.push((file, index));
                }
                let origin = match &export.source {
                    ExportSource::Local { .. } => Origin::Declared(file, index),
                    ExportSource::Reexport { import, name } => {
                        if let Some(target) = self.target(file, *import) {
                            pending.push((target, name.as_str()));
                            continue;
                        }
                        Origin::Outside
                    }
                    ExportSource::Namespace { import } => self.target(file, *import).map_or(Origin::Outside, Origin::Namespace),
                };
                if let Origin::Namespace(target) = origin
                    && hops.is_some()
                    && expanded.insert(target)
                {
                    pending.extend(self.names(target).into_iter().map(|name| (target, name)));
                }
                origins.insert(origin);
            }
            if !explicit && name != "default" {
                for &import in &facts.stars {
                    if let Some(target) = self.target(file, import) {
                        pending.push((target, name));
                    } else {
                        origins.insert(Origin::Outside);
                    }
                }
            }
        }
        origins.into_iter().collect()
    }

    /// A star export never passes on the target's default binding.
    fn names(&self, file: FileId) -> BTreeSet<&'p str> {
        let mut names = BTreeSet::new();
        let mut pending = vec![file];
        let mut visited = BTreeSet::new();
        while let Some(current) = pending.pop() {
            if !visited.insert(current) {
                continue;
            }
            let facts = &self.files[current];
            names.extend(facts.exports.iter().map(|e| e.name.as_str()).filter(|&n| current == file || n != "default"));
            pending.extend(facts.stars.iter().filter_map(|&i| self.target(current, i)));
        }
        names
    }

    /// Namespace consumption follows all of its members, once per read.
    fn refer(&self, target: FileId, name: &str, referrer: &Referrer, out: &mut BTreeMap<(FileId, usize), Vec<Referrer>>) {
        let mut hops = Vec::new();
        self.trace(target, name, Some(&mut hops));
        for hop in hops {
            out.entry(hop).or_default().push(referrer.clone());
        }
    }

    /// Every import of a name, and every name a root exports to the world outside the program.
    fn referrers(&self, roots: &BTreeSet<FileId>) -> BTreeMap<(FileId, usize), Vec<Referrer>> {
        let mut out = BTreeMap::new();
        for root in roots.iter().copied() {
            let facts = &self.files[root];
            for name in self.names(root) {
                let own = facts.exports.iter().find(|e| e.name == name).map(|e| e.span);
                let span = own.or_else(|| facts.stars.first().map(|i| facts.imports[*i].span)).unwrap_or_default();
                self.refer(root, name, &Referrer { file: root, span, interface: true }, &mut out);
            }
        }
        for (file, facts) in self.files.iter().enumerate() {
            for (index, import) in facts.imports.iter().enumerate() {
                let Some(target) = self.target(file, index) else { continue };
                let names: Vec<(&str, _)> = match &import.uses {
                    Uses::Nothing => Vec::new(),
                    Uses::Names(uses) => uses.iter().map(|u| (u.name.as_str(), u.span)).collect(),
                    Uses::All { .. } => self.names(target).into_iter().map(|n| (n, import.span)).collect(),
                };
                for (name, span) in names {
                    self.refer(target, name, &Referrer { file, span, interface: false }, &mut out);
                }
            }
            for (target, span) in &self.imports.globs[file] {
                for name in self.names(*target) {
                    self.refer(*target, name, &Referrer { file, span: *span, interface: false }, &mut out);
                }
            }
        }
        for referrers in out.values_mut() {
            referrers.sort_by_key(|r| (r.file, r.span, r.interface));
            referrers.dedup_by_key(|r| (r.file, r.span, r.interface));
        }
        out
    }

    /// The imports that load their target when this file loads, one per target.
    fn runtime_edges(&self, file: FileId) -> Vec<Edge> {
        let imports = &self.files[file].imports;
        let mut edges: Vec<Edge> = (self.imports.of(file).filter(|(_, _, kind)| *kind == EdgeKind::Load))
            .map(|(index, to, _)| Edge { to, span: imports[index].span, reexport: imports[index].kind == ImportKind::ReExport })
            .collect();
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
                self.trace(target, name, None).iter().any(|origin| match origin {
                    Origin::Declared(f, i) => !self.files[*f].exports[*i].type_only,
                    Origin::Namespace(_) | Origin::Outside => true,
                })
            }
            _ => false,
        }
    }

    /// Reachability over every import but mocks, type-only ones included: first from production
    /// roots, then from tests and stories.
    fn liveness(&self, roots: &BTreeSet<FileId>, open: impl Fn(FileId) -> bool) -> Vec<Liveness> {
        let adjacent: Vec<Vec<FileId>> = (0..self.files.len())
            .map(|file| {
                let imported = self.imports.of(file).filter(|(_, _, kind)| *kind != EdgeKind::Mock).map(|(_, to, _)| to);
                imported.chain(self.imports.globs[file].iter().map(|(target, _)| *target)).collect()
            })
            .collect();
        let is_test = |f: FileId| matches!(self.files[f].kind, FileKind::Test | FileKind::Story);
        let production = graph::reach(&adjacent, roots.iter().copied().filter(|f| !is_test(*f)), |_, _| true);
        let tested = graph::reach(&adjacent, (0..self.files.len()).filter(|f| is_test(*f) || production[*f]), |_, _| true);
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

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::model::{EdgeKind, RepoPath};
    use crate::snapshot::Snapshot;

    #[test]
    fn each_import_has_the_kind_of_what_it_takes() {
        let main = "import { value } from './value'
import { Shape } from './shape'
import type { Other } from './other'
import './side'
const loaded = require('./required')
export { value as again } from './value'
export { Shape as Again } from './shape'
export const later = () => import('./lazy')
vi.mock('./mocked')
export const use = (s: Shape, o: Other) => [value, loaded, s, o]
";
        let snapshot = Snapshot::from_texts(&[
            ("package.json", r#"{ "name": "app", "private": true }"#),
            ("src/index.ts", main),
            ("src/value.ts", "export const value = 1\n"),
            ("src/shape.ts", "export interface Shape { id: string }\n"),
            ("src/other.ts", "export interface Other { id: string }\n"),
            ("src/side.ts", "globalThis.x = 1\n"),
            ("src/required.ts", "module.exports = 1\n"),
            ("src/lazy.ts", "export const lazy = 1\n"),
            ("src/mocked.ts", "export const mocked = 1\n"),
        ]);
        let filters = Filters { strict: false, only: &[], ignore: &[], allow: None };
        let program = crate::program::analyze(&snapshot, &Policy::load(&snapshot, &filters).unwrap()).unwrap().program;
        let index = program.file(&RepoPath::new("src/index.ts")).unwrap();
        let kinds: Vec<(&str, EdgeKind)> =
            program.imports.of(index).map(|(_, to, kind)| (program.files[to].path.file_name(), kind)).collect();
        use EdgeKind::*;
        assert_eq!(
            kinds,
            [
                ("value.ts", Load),
                ("shape.ts", Type),
                ("other.ts", Type),
                ("side.ts", Load),
                ("required.ts", Load),
                ("value.ts", Load),
                ("shape.ts", Type),
                ("lazy.ts", Dynamic),
                ("mocked.ts", Mock),
            ]
        );
    }
}

#[cfg(test)]
mod namespace_tests {
    use crate::config::{Filters, Policy};
    use crate::model::{Program, RepoPath};
    use crate::snapshot::Snapshot;

    fn build(files: &[(&str, &str)]) -> Program {
        let snapshot = Snapshot::from_texts(files);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        crate::program::build(&snapshot, &policy).unwrap().0
    }

    #[test]
    fn namespace_cycles_keep_each_external_reader_once() {
        let p = build(&[
            ("a.js", "export * as self from './a.js'; export * as other from './b.js'; export const a=1"),
            ("b.js", "export * as back from './a.js'; export const b=2"),
            ("read.js", "import {self} from './a.js'; console.log(self)"),
        ]);
        let reader = p.file(&RepoPath::new("read.js")).unwrap();
        for path in ["a.js", "b.js"] {
            let f = p.file(&RepoPath::new(path)).unwrap();
            assert!(p.files[f].exports.len() >= 2);
            for (i, export) in p.files[f].exports.iter().enumerate() {
                let refs = &p.referrers[&(f, i)];
                assert_eq!(refs.iter().filter(|r| r.file == reader && !r.interface).count(), 1, "{path} {}", export.name);
            }
        }
    }

    #[test]
    fn diamonds_preserve_a_unique_declaration_and_distinct_origins_remain_ambiguous() {
        let p = build(&[
            ("leaf.ts", "export const x=1; export default 1"),
            ("left.ts", "export * from './leaf'; export const conflict=2"),
            ("right.ts", "export { x } from './leaf'; export const conflict=3"),
            ("all.ts", "export * from './left'; export * from './right'"),
            ("use.ts", "import { x,conflict } from './all'; console.log(x,conflict)"),
        ]);
        let user = p.file(&RepoPath::new("use.ts")).unwrap();
        let leaf = p.file(&RepoPath::new("leaf.ts")).unwrap();
        let linker = p.linker();
        assert_eq!(linker.declared(user, 0, "x"), Some((leaf, "x")));
        assert_eq!(linker.declared(user, 0, "conflict"), None);
        assert_eq!(linker.declared(user, 0, "default"), None);
    }
}
