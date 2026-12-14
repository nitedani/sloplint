//! The Board: the program's modules, the home of each declaration and the runtime imports between
//! modules, with the edits of the moves applied so far.

use crate::finding::Span;
use crate::model::{DeclId, FileId, FileKind, ImportKind, Program, RepoPath, Resolution, Use};
use crate::rules::module_cycle;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::sync::Arc;

/// A file, or `files.len() + n` for the n-th module a move creates.
pub type ModuleId = usize;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Edit {
    /// Re-home declarations; importers follow.
    Move {
        decls: Vec<DeclId>,
        from: ModuleId,
        to: ModuleId,
    },
    /// Make `importer` take `decls` from the module that declares them instead of `via`.
    Retarget {
        importer: ModuleId,
        via: ModuleId,
        decls: Vec<DeclId>,
    },
    /// Stop `user` importing `target`: the caller passes it in.
    Invert {
        user: DeclId,
        target: DeclId,
    },
    /// Remove an import statement of a package edge.
    CutImport {
        file: FileId,
        import: usize,
    },
    Delete {
        decls: Vec<DeclId>,
    },
    /// Replace slots of one machine by one union-typed slot.
    Unite {
        file: FileId,
        machine: usize,
        slots: Vec<usize>,
        variants: usize,
    },
    /// Replace a span's text.
    Rewrite {
        file: FileId,
        span: Span,
        text: String,
    },
    /// Create a new file with exact contents.
    Create {
        path: RepoPath,
        text: String,
    },
}

/// A position: the program with some edits applied. It holds the edits and what the unedited
/// program loads, so cloning one and applying an edit gives the next cheaply.
#[derive(Clone)]
pub struct Board<'p> {
    program: &'p Program,
    start: Arc<Start>,
    /// Modules an edit can have changed the imports of: their heads are read again.
    touched: BTreeSet<ModuleId>,
    /// Declarations a move re-homed, and their module now.
    moved: BTreeMap<DeclId, ModuleId>,
    /// Files, then the modules the moves created.
    modules: usize,
    /// `(importer, via, declaration)`: the importer takes the declaration from its home, not `via`.
    retargets: BTreeSet<(ModuleId, ModuleId, DeclId)>,
    /// `(user, target)`: the user no longer imports the target.
    inverted: BTreeSet<(DeclId, DeclId)>,
    /// `(file, import)`: import statements removed.
    cut: BTreeSet<(FileId, usize)>,
    deleted: BTreeSet<DeclId>,
    edits: Vec<Edit>,
}

/// What every position of one program shares.
#[derive(Default)]
struct Start {
    /// Per file, the modules it loads on the unedited program.
    heads: Vec<Vec<ModuleId>>,
    /// Per declaration, the files whose own imports (re-exports, whole-module imports) reach it.
    file_users: Vec<Vec<FileId>>,
}

/// An import statement: its file and index.
pub type Site = (FileId, usize);

impl<'p> Board<'p> {
    /// The program as it is.
    pub fn new(program: &'p Program) -> Self {
        let mut board = Board {
            program,
            start: Arc::default(),
            touched: BTreeSet::new(),
            moved: BTreeMap::new(),
            modules: program.files.len(),
            retargets: BTreeSet::new(),
            inverted: BTreeSet::new(),
            cut: BTreeSet::new(),
            deleted: BTreeSet::new(),
            edits: Vec::new(),
        };
        let mut file_users = vec![Vec::new(); program.symbols.decls.len()];
        for (file, uses) in program.symbols.file_uses.iter().enumerate() {
            for target in uses.iter().filter_map(|u| u.target) {
                if file_users[target].last() != Some(&file) {
                    file_users[target].push(file);
                }
            }
        }
        let heads = (0..program.files.len()).map(|m| board.read_heads(m)).collect();
        board.start = Arc::new(Start { heads, file_users });
        board
    }

    pub fn program(&self) -> &'p Program {
        self.program
    }

    /// Files, then the modules the moves created.
    pub fn modules(&self) -> usize {
        self.modules
    }

    pub fn home(&self, decl: DeclId) -> ModuleId {
        self.moved.get(&decl).copied().unwrap_or(self.program.symbols.decls[decl].0)
    }

    /// The declarations `file` declares, wherever they live now.
    pub fn declared_in(&self, file: FileId) -> Range<DeclId> {
        let decls = &self.program.symbols.decls;
        decls.partition_point(|(f, _)| *f < file)..decls.partition_point(|(f, _)| *f <= file)
    }

    /// The files whose own imports (re-exports, whole-module imports) reach `decl`.
    pub fn file_users(&self, decl: DeclId) -> &[FileId] {
        &self.start.file_users[decl]
    }

    /// The lines a declaration spans.
    pub fn lines(&self, decl: DeclId) -> u32 {
        let (file, index) = self.program.symbols.decls[decl];
        let facts = &self.program.files[file];
        let span = facts.decls[index].span;
        let text = self.program.snapshot.text(&facts.path).map_or("", |t| t.as_ref());
        text.get(span.start as usize..span.end as usize).map_or(1, |body| body.bytes().filter(|b| *b == b'\n').count() as u32 + 1)
    }

    fn present(&self, module: ModuleId) -> impl Iterator<Item = DeclId> + '_ {
        let own = if module < self.program.files.len() { self.declared_in(module) } else { 0..0 };
        let stayed = own.filter(|d| !self.moved.contains_key(d));
        let arrived = self.moved.iter().filter(move |(_, to)| **to == module).map(|(d, _)| *d);
        stayed.chain(arrived).filter(|d| !self.deleted.contains(d))
    }

    /// The declarations that live in `module` and are not deleted, in order.
    pub fn members(&self, module: ModuleId) -> Vec<DeclId> {
        let mut members: Vec<_> = self.present(module).collect();
        members.sort_unstable();
        members
    }

    /// The edits applied so far, in order.
    pub fn edits(&self) -> &[Edit] {
        &self.edits
    }

    pub fn apply(&mut self, edit: Edit) {
        let touched = self.touches(&edit);
        self.touched.extend(touched);
        match &edit {
            Edit::Move { decls, from, to } => {
                for decl in decls {
                    assert_eq!(self.home(*decl), *from, "a move takes declarations from where they live");
                    self.moved.insert(*decl, *to);
                }
                self.modules = self.modules.max(to + 1);
            }
            Edit::Retarget { importer, via, decls } => self.retargets.extend(decls.iter().map(|d| (*importer, *via, *d))),
            Edit::Invert { user, target } => {
                self.inverted.insert((*user, *target));
            }
            Edit::CutImport { file, import } => {
                self.cut.insert((*file, *import));
            }
            Edit::Delete { decls } => self.deleted.extend(decls),
            Edit::Unite { .. } | Edit::Rewrite { .. } | Edit::Create { .. } => {}
        }
        self.edits.push(edit);
    }

    /// The modules whose heads `edit` can change, read before it is applied.
    fn touches(&self, edit: &Edit) -> Vec<ModuleId> {
        let symbols = &self.program.symbols;
        let around = |decls: &[DeclId]| {
            let users = decls.iter().flat_map(|d| symbols.users[*d].iter().map(|u| self.home(*u)));
            let file_users = decls.iter().flat_map(|d| self.file_users(*d).iter().copied());
            decls.iter().map(|d| self.home(*d)).chain(users).chain(file_users).collect::<Vec<_>>()
        };
        match edit {
            Edit::Move { decls, to, .. } => [around(decls), vec![*to]].concat(),
            Edit::Delete { decls } => around(decls),
            Edit::Retarget { importer, .. } => vec![*importer],
            Edit::Invert { user, .. } => vec![self.home(*user)],
            // A declaration that left the file took its uses to a module its move touched.
            Edit::CutImport { file, .. } => vec![*file],
            Edit::Unite { .. } | Edit::Rewrite { .. } | Edit::Create { .. } => Vec::new(),
        }
    }

    /// The modules `module` loads when it loads, sorted.
    pub fn heads(&self, module: ModuleId) -> Vec<ModuleId> {
        match self.start.heads.get(module).filter(|_| !self.touched.contains(&module)) {
            Some(heads) => heads.clone(),
            None => self.read_heads(module),
        }
    }

    /// The heads of `module`, read from its uses.
    fn read_heads(&self, module: ModuleId) -> Vec<ModuleId> {
        let symbols = &self.program.symbols;
        let mut heads = Vec::new();
        for d in self.present(module) {
            heads.extend(symbols.uses[d].iter().filter_map(|u| self.loads(Some(d), symbols.decls[d].0, module, u)));
        }
        if let Some(uses) = symbols.file_uses.get(module) {
            heads.extend(uses.iter().filter_map(|u| self.loads(None, module, module, u)));
        }
        heads.sort_unstable();
        heads.dedup();
        heads
    }

    /// The uses a module makes: each with the declaration that makes it and that declaration's
    /// file, then, for a file, its own uses.
    pub fn uses(&self, module: ModuleId) -> Vec<(Option<DeclId>, FileId, &'p Use)> {
        let symbols = &self.program.symbols;
        let mut out = Vec::new();
        for decl in self.members(module) {
            out.extend(symbols.uses[decl].iter().map(|u| (Some(decl), symbols.decls[decl].0, u)));
        }
        if let Some(uses) = symbols.file_uses.get(module) {
            out.extend(uses.iter().map(|u| (None, module, u)));
        }
        out
    }

    /// Per module, the modules it loads when it loads.
    pub fn runtime_edges(&self) -> Vec<Vec<ModuleId>> {
        (0..self.modules).map(|m| self.heads(m)).collect()
    }

    /// The runtime cycles: components of two or more modules, or a module that loads itself. Each
    /// sorted, and sorted by first member.
    pub fn components(&self) -> Vec<Vec<ModuleId>> {
        cycles(&self.runtime_edges(), |m| *m)
    }

    /// The runtime cycles among `modules` alone, by the edges between them: a cycle through one of
    /// them stays inside the component it was in, plus the modules the moves created.
    pub fn components_among(&self, modules: &[ModuleId]) -> Vec<Vec<ModuleId>> {
        let local: BTreeMap<ModuleId, usize> = modules.iter().enumerate().map(|(i, m)| (*m, i)).collect();
        let edges: Vec<Vec<usize>> =
            modules.iter().map(|m| self.heads(*m).iter().filter_map(|h| local.get(h).copied()).collect()).collect();
        let mut out: Vec<Vec<ModuleId>> = cycles(&edges, |i| *i).into_iter().map(|c| c.into_iter().map(|i| modules[i]).collect()).collect();
        for component in &mut out {
            component.sort_unstable();
        }
        out.sort_unstable();
        out
    }

    /// Whether `module` reaches itself by one or more runtime imports.
    pub fn in_cycle(&self, module: ModuleId) -> bool {
        let mut seen = vec![false; self.modules];
        let mut stack = self.heads(module);
        while let Some(next) = stack.pop() {
            if next == module {
                return true;
            }
            if std::mem::replace(&mut seen[next], true) {
                continue;
            }
            if let Some(heads) = self.start.heads.get(next).filter(|_| !self.touched.contains(&next)) {
                stack.extend_from_slice(heads);
            } else {
                stack.extend(self.read_heads(next));
            }
        }
        false
    }

    /// The module a use reaches when `from` loads: its target's home, or the module the import
    /// names; `from` itself for a local use. `None` when it loads nothing at runtime.
    pub fn resolve(&self, user: Option<DeclId>, file: FileId, from: ModuleId, u: &Use) -> Option<ModuleId> {
        if !u.value {
            return None;
        }
        if let (Some(user), Some(target)) = (user, u.target)
            && self.inverted.contains(&(user, target))
        {
            return None;
        }
        if u.target.is_some_and(|t| self.deleted.contains(&t)) || u.import.is_some_and(|i| self.cut.contains(&(file, i))) {
            return None;
        }
        Some(match (u.import, u.target) {
            (None, Some(target)) => self.home(target),
            (Some(_), Some(target)) if u.via == self.program.symbols.decls[target].0 || self.retargets.contains(&(from, u.via, target)) => {
                self.home(target)
            }
            _ => u.via,
        })
    }

    /// The module a use loads when `from` loads, or `None` when it loads nothing.
    pub fn loads(&self, user: Option<DeclId>, file: FileId, from: ModuleId, u: &Use) -> Option<ModuleId> {
        // Only an import that originally named its own file loads it; a local use or a move into the imported module does not.
        self.resolve(user, file, from, u).filter(|to| *to != from || (u.import.is_some() && u.via == file))
    }

    /// The workspace package a module belongs to: a file's, or for a module a move created, the
    /// package of the first declaration it holds.
    pub fn package(&self, module: ModuleId) -> Option<usize> {
        let program = self.program;
        let file = match module < program.files.len() {
            true => module,
            false => program.symbols.decls[*self.members(module).first()?].0,
        };
        let package = program.workspace.package_of(&program.files[file].path)?;
        program.workspace.packages.binary_search_by(|p| p.dir.cmp(&package.dir)).ok()
    }

    /// Per package edge, the import statements left that make it, read as `package-cycle` reads
    /// them: source files only, imports read as a value at runtime and `import()`.
    pub fn package_sites(&self) -> BTreeMap<(usize, usize), BTreeSet<Site>> {
        let program = self.program;
        let symbols = &program.symbols;
        let mut out: BTreeMap<(usize, usize), BTreeSet<Site>> = BTreeMap::new();
        for (file, facts) in program.files.iter().enumerate().filter(|(_, f)| f.kind == FileKind::Source) {
            let Some(from) = self.package(file) else { continue };
            let uses = self.declared_in(file).flat_map(|d| &symbols.uses[d]).chain(&symbols.file_uses[file]);
            let mut runtime: BTreeSet<usize> = uses.filter(|u| u.value).filter_map(|u| u.import).collect();
            let spans: BTreeSet<Span> = program.runtime_edges[file].iter().map(|e| e.span).collect();
            let imports = facts.imports.iter().enumerate();
            runtime.extend(
                imports.filter(|(_, i)| spans.contains(&i.span) || (i.kind == ImportKind::Dynamic && !i.type_only)).map(|(index, _)| index),
            );
            for index in runtime.into_iter().filter(|i| !self.cut.contains(&(file, *i))) {
                let Resolution::File(path) = &program.resolutions[file][index] else { continue };
                let Some(to) = program.file(path).and_then(|to| self.package(to)).filter(|to| *to != from) else { continue };
                out.entry((from, to)).or_default().insert((file, index));
            }
        }
        out
    }
}

fn cycles<E>(edges: &[Vec<E>], to: impl Fn(&E) -> usize + Copy) -> Vec<Vec<usize>> {
    let mut out: Vec<Vec<usize>> =
        module_cycle::components(edges, to).into_iter().filter(|c| c.len() > 1 || edges[c[0]].iter().any(|e| to(e) == c[0])).collect();
    for component in &mut out {
        component.sort_unstable();
    }
    out.sort_unstable();
    out
}
#[cfg(test)]
mod tests {
    use super::{Board, Edit, cycles};
    use crate::config::{Filters, Policy};
    use crate::model::{DeclId, Program};
    use crate::snapshot::Snapshot;

    fn program(files: &[(&str, &str)]) -> Program {
        let snapshot = Snapshot::from_texts(files);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        crate::program::analyze(&snapshot, &policy).unwrap().program
    }

    fn decl(program: &Program, path: &str, name: &str) -> DeclId {
        let symbols = &program.symbols;
        let found = (0..symbols.decls.len()).find(|d| {
            let (file, index) = symbols.decls[*d];
            program.files[file].path.as_str() == path && program.files[file].decls[index].names.iter().any(|n| n == name)
        });
        found.unwrap()
    }

    /// `a.ts` (0) and `b.ts` (1) import each other; `index.ts` (2) re-exports `b.ts`.
    const CYCLE: [(&str, &str); 3] = [
        ("src/a.ts", "import { y } from './index'\nexport const z = 1\nexport const x = () => y\n"),
        ("src/b.ts", "import { z } from './a'\nexport const y = () => z\n"),
        ("src/index.ts", "export { y } from './b'\n"),
    ];

    #[test]
    fn moving_what_both_sides_need_into_a_new_module_breaks_the_cycle() {
        let program = program(&CYCLE);
        let mut board = Board::new(&program);
        assert_eq!((board.components(), board.components_among(&[1, 2])), (vec![vec![0, 1, 2]], vec![]));
        let z = decl(&program, "src/a.ts", "z");
        board.apply(Edit::Move { decls: vec![z], from: 0, to: 3 });
        assert_eq!((board.members(3), board.home(z)), (vec![z], 3));
        assert_eq!(board.runtime_edges(), [vec![2], vec![3], vec![1], vec![]]);
        assert!(board.components().is_empty() && board.components_among(&[0, 1, 2, 3]).is_empty());
    }

    #[test]
    fn retargets_deletions_and_inversions_drop_the_edges_they_name() {
        let program = program(&CYCLE);
        let (x, y, z) = (decl(&program, "src/a.ts", "x"), decl(&program, "src/b.ts", "y"), decl(&program, "src/a.ts", "z"));
        let mut retargeted = Board::new(&program);
        retargeted.apply(Edit::Retarget { importer: 0, via: 2, decls: vec![y] });
        assert_eq!(retargeted.runtime_edges(), [vec![1], vec![0], vec![1]]);
        let mut inverted = retargeted.clone();
        inverted.apply(Edit::Invert { user: y, target: z });
        assert!(inverted.components().is_empty());
        let mut deleted = Board::new(&program);
        deleted.apply(Edit::Delete { decls: vec![x] });
        assert_eq!(deleted.runtime_edges(), [vec![], vec![0], vec![1]]);
        assert_eq!(deleted.edits().len(), 1);
    }

    #[test]
    fn an_unedited_board_loads_what_the_program_loads() {
        let shapes: [&[(&str, &str)]; 2] = [
            &CYCLE,
            &[
                ("src/lazy.ts", "export const l = 1\n"),
                ("src/ns.ts", "export const g = (s: string) => s\n"),
                ("src/req.ts", "const r = require('./ns')\nexport const h = () => r\n"),
                ("src/self.ts", "import { y } from './self'\nexport const y = 1\nexport const x = () => y\n"),
                ("src/side.ts", "console.log('side')\n"),
                ("src/types.ts", "export type T = { a: string }\n"),
                (
                    "src/user.ts",
                    "import type { T } from './types'\nimport './side'\nimport * as ns from './ns'\n\
                     export const f = (t: T) => ns.g(t.a)\nexport const lazy = () => import('./lazy')\n",
                ),
            ],
        ];
        for files in shapes {
            let program = program(files);
            let board = Board::new(&program);
            let expected: Vec<Vec<usize>> = program.runtime_edges.iter().map(|e| e.iter().map(|e| e.to).collect()).collect();
            assert_eq!(board.runtime_edges(), expected, "{files:?}");
            assert_eq!(board.components(), cycles(&program.runtime_edges, |e| e.to), "{files:?}");
        }
    }

    #[test]
    fn moving_a_declaration_into_the_module_it_imports_from_is_no_self_import() {
        let program = program(&[
            ("src/a.ts", "import { y } from './b'\nexport const x = () => y\n"),
            ("src/b.ts", "export const y = 2\n"),
            ("src/self.ts", "import { y } from './self'\nexport const y = 1\nexport const x = () => y\n"),
        ]);
        let mut board = Board::new(&program);
        assert_eq!(board.runtime_edges(), [vec![1], vec![], vec![2]], "a file that imports itself loads itself");
        board.apply(Edit::Move { decls: vec![decl(&program, "src/a.ts", "x")], from: 0, to: 1 });
        board.apply(Edit::Move { decls: vec![decl(&program, "src/self.ts", "x")], from: 2, to: 3 });
        assert_eq!(board.runtime_edges(), [vec![], vec![], vec![], vec![2]]);
    }

    /// `x` moves out of `a.ts` and its import of `./c` is cut there afterwards.
    const EDITED: [(&str, &str); 4] = [
        ("src/a.ts", "import { y } from './index'\nimport { k } from './c'\nexport const z = 1\nexport const x = () => y() + k\n"),
        ("src/b.ts", "import { z } from './a'\nexport const y = () => z\n"),
        ("src/c.ts", "export const k = 3\nexport const q = () => k\n"),
        ("src/index.ts", "export { y } from './b'\n"),
    ];

    #[test]
    fn heads_kept_from_the_start_equal_heads_read_again_after_every_edit_kind() {
        let program = program(&EDITED);
        let decl = |path: &str, name: &str| decl(&program, path, name);
        let (x, y, z) = (decl("src/a.ts", "x"), decl("src/b.ts", "y"), decl("src/a.ts", "z"));
        let import_c = program.files[0].imports.iter().position(|i| i.specifier == "./c").unwrap();
        let span = program.files[2].decls[1].span;
        let edits = [
            (Edit::Move { decls: vec![x], from: 0, to: 4 }, vec![vec![], vec![0], vec![], vec![1], vec![2, 3]]),
            (Edit::Move { decls: vec![z], from: 0, to: 2 }, vec![vec![], vec![2], vec![], vec![1], vec![2, 3]]),
            (Edit::CutImport { file: 0, import: import_c }, vec![vec![], vec![2], vec![], vec![1], vec![3]]),
            (Edit::Retarget { importer: 4, via: 3, decls: vec![y] }, vec![vec![], vec![2], vec![], vec![1], vec![1]]),
            (Edit::Invert { user: y, target: z }, vec![vec![], vec![], vec![], vec![1], vec![1]]),
            (Edit::CutImport { file: 3, import: 0 }, vec![vec![], vec![], vec![], vec![], vec![1]]),
            (Edit::Rewrite { file: 2, span, text: "export const q = () => 3".to_string() }, vec![vec![], vec![], vec![], vec![], vec![1]]),
            (Edit::Unite { file: 2, machine: 0, slots: vec![0], variants: 2 }, vec![vec![], vec![], vec![], vec![], vec![1]]),
            (Edit::Delete { decls: vec![y] }, vec![vec![], vec![], vec![], vec![], vec![]]),
        ];
        let mut board = Board::new(&program);
        assert_eq!(board.runtime_edges(), [vec![2, 3], vec![0], vec![], vec![1]]);
        for (edit, expected) in edits {
            let name = format!("{edit:?}");
            board.apply(edit);
            assert_eq!(board.runtime_edges(), expected, "after {name}");
            let read: Vec<Vec<usize>> = (0..board.modules()).map(|m| board.read_heads(m)).collect();
            assert_eq!(board.runtime_edges(), read, "after {name}");
        }
    }
}
