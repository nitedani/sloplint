//! Which changes can affect a solved body, including lookups that found nothing.

use super::places::{Place, Root, Selector};
use crate::model::{FileId, Program};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Input {
    File(FileId),
    Entry(FileId),
    Exports(FileId),
    Lookup(Place),
}

#[derive(Default)]
pub struct Dependencies {
    inputs: BTreeMap<FileId, BTreeSet<Input>>,
    users: BTreeMap<Input, BTreeSet<FileId>>,
}

impl Dependencies {
    fn record(&mut self, file: FileId, input: Input) {
        self.inputs.entry(file).or_default().insert(input.clone());
        self.users.entry(input).or_default().insert(file);
    }

    pub fn new(program: &Program) -> Self {
        let mut deps = Self::default();
        for (file, facts) in program.files.iter().enumerate() {
            deps.record(file, Input::Entry(file));
            deps.record(file, Input::Exports(file));
            for (import, target, _) in program.imports.of(file) {
                deps.record(file, Input::File(target));
                if facts.stars.contains(&import) {
                    deps.record(file, Input::Exports(target));
                }
            }
            for &(target, _) in &program.imports.globs[file] {
                deps.record(file, Input::File(target));
            }
        }
        deps
    }

    pub fn observe(&mut self, file: FileId, place: &Place) {
        self.record(file, Input::Lookup(place.clone()));
        self.record(file, Input::Lookup(Place(place.0.clone(), Selector::Unknown)));
        if let Root::Module(owner) = place.0 {
            self.record(file, Input::File(owner));
        }
    }

    /// Changing a caller withdraws inputs, changing a callee withdraws results. Walk both
    /// graphs, since the edit can also remove the only edge between two components.
    pub fn invalidate(&self, program: &Program, previous: Option<&Program>) -> BTreeSet<FileId> {
        let all = || (0..program.files.len()).collect();
        let Some(old) = previous else { return all() };
        if program.calls.functions != old.calls.functions
            || program.snapshot.paths() != old.snapshot.paths()
            || program.snapshot.links() != old.snapshot.links()
            || program.files.iter().map(|f| &f.path).ne(old.files.iter().map(|f| &f.path))
            || program.snapshot.texts().any(|(path, text)| program.file(path).is_none() && old.snapshot.text(path) != Some(text))
            || program.installed.library.entries != old.installed.library.entries
            || program.installed.library.functions != old.installed.library.functions
            || program.installed.library.summaries != old.installed.library.summaries
        {
            return all();
        }
        let mut dirty = BTreeSet::new();
        let mut work: Vec<_> = program
            .files
            .iter()
            .enumerate()
            .filter_map(|(id, f)| {
                (program.snapshot.text(&f.path) != old.snapshot.text(&f.path)
                    || program.resolutions[id] != old.resolutions[id]
                    || program.imports.globs[id] != old.imports.globs[id]
                    || program.calls.targets[program.functions_of(id)] != old.calls.targets[old.functions_of(id)]
                    || program.roots.contains(&id) != old.roots.contains(&id)
                    || program.frontier.closed[program.functions_of(id)] != old.frontier.closed[old.functions_of(id)]
                    || program.files[id].oracle_types != old.files[id].oracle_types)
                    .then_some(id)
            })
            .collect();
        while let Some(file) = work.pop() {
            if !dirty.insert(file) {
                continue;
            }
            for deps in [self, &old.calls.semantics.dependencies] {
                for input in deps.inputs.get(&file).into_iter().flatten().chain([&Input::File(file)]) {
                    if let Input::File(target) = input {
                        work.push(*target);
                    }
                    work.extend(deps.users.get(input).into_iter().flatten().filter(|id| !dirty.contains(*id)).copied());
                }
            }
        }
        dirty
    }
}
