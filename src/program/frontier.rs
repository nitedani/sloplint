//! The closed part of the program: the functions and types every use of which slopzero sees. Methods
//! and callbacks are never closed: a receiver or a caller slopzero does not see picks them.

use super::demand;
use super::link::Linker;
use crate::model::{
    Callee, Coverage, Demand, ExportSource, FileFacts, FileId, FileKind, Frontier, FunctionId, ImportKind, Liveness, Program, Resolution,
    TypeDecl, TypeKind, Uses,
};
use std::collections::{BTreeSet, VecDeque};

pub fn find(program: &Program) -> Frontier {
    let reach = Reach::new(program);
    let demand = demand::index(program);
    let closed: Vec<bool> = (0..program.calls.functions.len()).map(|id| reach.closed_function(program, &demand, id)).collect();
    let closed_types = reach.closed_types(program);
    let coverage = coverage(program, &closed, &closed_types);
    Frontier { closed, closed_types, coverage }
}

/// What code outside the program can reach.
struct Reach<'p> {
    linker: Linker<'p>,
    /// Per file: something slopzero does not see may take any of its exports.
    public: Vec<bool>,
    /// Exports a root passes to the outside world, by file and index.
    exposed: BTreeSet<(FileId, usize)>,
    /// Names a computed import or `require()` reads, by declaring file.
    dynamic: BTreeSet<(FileId, String)>,
}

impl<'p> Reach<'p> {
    fn new(program: &'p Program) -> Self {
        let files = &program.files;
        let mut public: Vec<bool> = (0..files.len())
            .map(|f| {
                program.templated[f]
                    || program.liveness[f] == Liveness::Unknown
                    || !matches!(files[f].kind, FileKind::Source | FileKind::Test | FileKind::Story)
            })
            .collect();
        let mut escaped = VecDeque::new();
        let mut dynamic = BTreeSet::new();
        let linker = Linker::new(files, &program.resolutions);
        for (file, facts) in files.iter().enumerate() {
            for (index, import) in facts.imports.iter().enumerate().filter(|(_, i)| i.kind != ImportKind::Mock) {
                match &import.uses {
                    Uses::All { type_only: false } => escaped.extend(target(program, file, index)),
                    Uses::Names(names) if matches!(import.kind, ImportKind::Dynamic | ImportKind::Require) => {
                        let declared = names.iter().filter_map(|n| linker.declared(file, index, &n.name));
                        dynamic.extend(declared.map(|(declaring, name)| (declaring, name.to_string())));
                    }
                    _ => {}
                }
            }
        }
        for targets in super::glob_targets(files, &program.workspace) {
            escaped.extend(targets.into_iter().map(|(file, _)| file));
        }
        // A module object that escapes takes along every module it re-exports.
        let mut seen = vec![false; files.len()];
        while let Some(file) = escaped.pop_front() {
            if !std::mem::replace(&mut seen[file], true) {
                public[file] = true;
                escaped.extend(reexported(&files[file]).filter_map(|import| target(program, file, import)));
            }
        }
        let exposed = program.referrers.iter().filter(|(_, rs)| rs.iter().any(|r| r.interface)).map(|(key, _)| *key).collect();
        Reach { linker, public, exposed, dynamic }
    }

    /// The export of `file` named `name` reaches outside the program.
    fn reaches_out(&self, program: &Program, file: FileId, name: &str) -> bool {
        let exports = program.files[file].exports.iter().enumerate();
        let mut named = exports.filter(|(_, e)| e.name == name);
        self.public[file]
            || self.dynamic.contains(&(file, name.to_string()))
            || named.any(|(index, _)| self.exposed.contains(&(file, index)))
    }

    /// A module-level function whose every use is a call or a JSX element slopzero reads in full,
    /// and which, if exported, no root, escaping module object or dynamic import passes on.
    fn closed_function(&self, program: &Program, demand: &Demand, id: FunctionId) -> bool {
        let function = program.function(id);
        let (file, _) = program.calls.functions[id];
        let renders_known = demand.renders[id].iter().all(|(f, r)| !program.files[*f].renders[*r].open);
        let calls_known = demand.callers[id].iter().all(|(caller, call)| !program.function(*caller).calls[*call].spreads);
        function.top_level && renders_known && calls_known && !function.exported_as.iter().any(|name| self.reaches_out(program, file, name))
    }

    /// Interfaces and object aliases of files whose exports stay inside, that augment nothing, and
    /// from which no outside file takes a type: what an outside signature names is outside too.
    fn closed_types(&self, program: &Program) -> BTreeSet<(FileId, usize)> {
        let files = &program.files;
        let augments = |file: FileId| {
            let text = program.snapshot.text(&files[file].path).map_or("", |t| t);
            ["declare global", "declare module", "namespace "].iter().any(|word| text.contains(word))
        };
        let reaches_out = |file: FileId| files[file].exports.iter().any(|e| self.reaches_out(program, file, &e.name));
        let mut open: Vec<bool> = (0..files.len()).map(|f| self.public[f] || reaches_out(f) || augments(f)).collect();
        let mut queue: Vec<FileId> = (0..files.len()).filter(|f| open[*f]).collect();
        while let Some(file) = queue.pop() {
            for (index, import) in files[file].imports.iter().enumerate() {
                let declaring: Vec<FileId> = match &import.uses {
                    Uses::All { .. } => target(program, file, index).into_iter().collect(),
                    Uses::Names(names) => names
                        .iter()
                        .filter_map(|n| self.linker.declared(file, index, &n.name))
                        .filter(|(declaring, name)| files[*declaring].types.iter().any(|t| t.exported_as.iter().any(|e| e == name)))
                        .map(|(declaring, _)| declaring)
                        .collect(),
                    Uses::Nothing => Vec::new(),
                };
                for declaring in declaring {
                    if !std::mem::replace(&mut open[declaring], true) {
                        queue.push(declaring);
                    }
                }
            }
        }
        let mut closed = BTreeSet::new();
        for (file, facts) in files.iter().enumerate().filter(|(f, _)| !open[*f]) {
            closed.extend(facts.types.iter().enumerate().filter(|(_, decl)| is_object(decl)).map(|(index, _)| (file, index)));
        }
        closed
    }
}

/// The file of the program an import leads to.
fn target(program: &Program, file: FileId, import: usize) -> Option<FileId> {
    match &program.resolutions[file][import] {
        Resolution::File(path) => program.file(path),
        _ => None,
    }
}

/// An interface or an object type alias.
fn is_object(decl: &TypeDecl) -> bool {
    match decl.kind {
        TypeKind::Interface => true,
        TypeKind::Alias => !decl.members.is_empty(),
        TypeKind::Class { .. } => false,
    }
}

/// The imports of `facts` whose modules it passes on: `export … from` and `export *`.
fn reexported(facts: &FileFacts) -> impl Iterator<Item = usize> + '_ {
    let named = facts.exports.iter().filter_map(|e| match e.source {
        ExportSource::Reexport { import, .. } | ExportSource::Namespace { import } => Some(import),
        ExportSource::Local { .. } => None,
    });
    named.chain(facts.stars.iter().copied())
}

fn coverage(program: &Program, closed: &[bool], closed_types: &BTreeSet<(FileId, usize)>) -> Coverage {
    let mut coverage = Coverage::default();
    for (id, (file, index)) in program.calls.functions.iter().enumerate() {
        if program.files[*file].kind != FileKind::Source {
            continue;
        }
        let function = &program.files[*file].functions[*index];
        if function.top_level {
            coverage.functions += 1;
            coverage.closed_functions += u32::from(closed[id]);
        }
        for (call, target) in function.calls.iter().zip(&program.calls.targets[id]) {
            if call.callee != Callee::Unknown {
                coverage.calls += 1;
                coverage.resolved_calls += u32::from(target.is_some());
            }
        }
    }
    for (file, facts) in program.files.iter().enumerate().filter(|(_, f)| f.kind == FileKind::Source) {
        for (index, decl) in facts.types.iter().enumerate() {
            if is_object(decl) {
                coverage.types += 1;
                coverage.closed_types += u32::from(closed_types.contains(&(file, index)));
            }
        }
    }
    coverage
}

#[cfg(test)]
mod tests {
    use crate::config::{Filters, Policy};
    use crate::snapshot::Snapshot;

    #[test]
    fn coverage_counts_module_level_functions_resolvable_calls_and_object_types() {
        let run = "interface Row { id: string }
class Box { open() { return 1 } }
export function run() { return helper({ id: 'a' }) + new Box().open() }
function helper(row: Row) { return row.id }
function handler() {}
export const wire = () => [1].forEach(handler)
";
        let snapshot = Snapshot::from_texts(&[
            ("package.json", r#"{ "name": "app", "private": true }"#),
            ("src/index.ts", "import { run } from './run'\nrun()\n"),
            ("src/run.ts", run),
        ]);
        let filters = Filters { strict: false, only: &[], ignore: &[], allow: None };
        let program = crate::program::analyze(&snapshot, &Policy::load(&snapshot, &filters).unwrap()).unwrap().program;
        let closed: Vec<&str> =
            (0..program.calls.functions.len()).filter(|id| program.frontier.closed[*id]).map(|id| program.function(id).label()).collect();
        // `run` is called outside any function, `handler` is passed on, `open` is a method.
        assert_eq!(closed, ["helper", "wire"]);
        let c = program.frontier.coverage;
        assert_eq!((c.functions, c.closed_functions), (4, 2));
        assert_eq!((c.calls, c.resolved_calls), (2, 2));
        assert_eq!((c.types, c.closed_types), (1, 1));
    }
}
