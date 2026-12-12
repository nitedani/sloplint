//! The Board: the program's modules, the home of each declaration and the runtime imports between
//! modules, with the edits of the moves applied so far.

use crate::finding::Span;
use crate::model::{DeclId, FileId, Program, Use};
use crate::rules::module_cycle;
use std::collections::{BTreeMap, BTreeSet};

/// A file, or `files.len() + n` for the n-th module a move creates.
pub type ModuleId = usize;

#[allow(dead_code, reason = "the v4 streams read it")]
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
        slots: Vec<u16>,
        variants: u16,
    },
    /// Replace a span's text.
    Rewrite {
        file: FileId,
        span: Span,
        text: String,
    },
}

/// A position: the program with some edits applied. It holds only the edits, so cloning one and
/// applying an edit gives the next cheaply.
#[derive(Clone)]
pub struct Board<'p> {
    program: &'p Program,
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

#[allow(dead_code, reason = "the v4 streams read it")]
impl<'p> Board<'p> {
    /// The program as it is. Its runtime edges are the program's, which the debug build checks.
    pub fn new(program: &'p Program) -> Self {
        let board = Board {
            program,
            moved: BTreeMap::new(),
            modules: program.files.len(),
            retargets: BTreeSet::new(),
            inverted: BTreeSet::new(),
            cut: BTreeSet::new(),
            deleted: BTreeSet::new(),
            edits: Vec::new(),
        };
        debug_assert_eq!(board.differences(), Vec::<String>::new(), "the unedited Board differs from the program's runtime imports");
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

    /// The declarations that live in `module` and are not deleted, in order.
    pub fn members(&self, module: ModuleId) -> Vec<DeclId> {
        let decls = &self.program.symbols.decls;
        let own = match module < self.program.files.len() {
            true => decls.partition_point(|(f, _)| *f < module)..decls.partition_point(|(f, _)| *f <= module),
            false => 0..0,
        };
        let stayed = own.filter(|d| !self.moved.contains_key(d));
        let arrived = self.moved.iter().filter(|(_, to)| **to == module).map(|(d, _)| *d);
        let mut members: Vec<DeclId> = stayed.chain(arrived).filter(|d| !self.deleted.contains(d)).collect();
        members.sort_unstable();
        members
    }

    /// The edits applied so far, in order.
    pub fn edits(&self) -> &[Edit] {
        &self.edits
    }

    pub fn apply(&mut self, edit: Edit) {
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
            Edit::Unite { .. } | Edit::Rewrite { .. } => {}
        }
        self.edits.push(edit);
    }

    /// The modules `module` loads when it loads, sorted.
    pub fn heads(&self, module: ModuleId) -> Vec<ModuleId> {
        let symbols = &self.program.symbols;
        let mut heads = Vec::new();
        for decl in self.members(module) {
            let file = symbols.decls[decl].0;
            heads.extend(symbols.uses[decl].iter().filter_map(|u| self.head(Some(decl), file, module, u)));
        }
        if let Some(uses) = symbols.file_uses.get(module) {
            heads.extend(uses.iter().filter_map(|u| self.head(None, module, module, u)));
        }
        heads.sort_unstable();
        heads.dedup();
        heads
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

    /// The module a use loads when `from` loads, or `None` when it loads nothing.
    fn head(&self, user: Option<DeclId>, file: FileId, from: ModuleId, u: &Use) -> Option<ModuleId> {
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
        let to = match (u.import, u.target) {
            (None, Some(target)) => self.home(target),
            (Some(_), Some(target)) if u.via == self.program.symbols.decls[target].0 || self.retargets.contains(&(from, u.via, target)) => {
                self.home(target)
            }
            _ => u.via,
        };
        // Only an import that originally named its own file loads it; a local use or a move into the imported module does not.
        (to != from || (u.import.is_some() && u.via == file)).then_some(to)
    }

    /// How the unedited Board differs from the program: runtime edges, then `module-cycle`'s components.
    fn differences(&self) -> Vec<String> {
        let edges = self.runtime_edges();
        let path = |m: ModuleId| self.program.files[m].path.as_str();
        let mut out = Vec::new();
        for (file, program_edges) in self.program.runtime_edges.iter().enumerate() {
            let expected: Vec<ModuleId> = program_edges.iter().map(|e| e.to).collect();
            if edges[file] != expected {
                let names = |heads: &[ModuleId]| heads.iter().map(|m| path(*m)).collect::<Vec<_>>().join(", ");
                out.push(format!("{} loads [{}] on the Board, [{}] in the program", path(file), names(&edges[file]), names(&expected)));
            }
        }
        if out.is_empty() && self.components() != cycles(&self.program.runtime_edges, |e| e.to) {
            out.push("the components differ from module-cycle's".to_string());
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
    use super::{Board, Edit};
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
}
