//! Reverse dependencies of linked code. A changed caller supplies a new context to a
//! callee. It does not change the answer for another caller's unchanged context.

use super::demand::Needs;
use super::places::{Body, Place, Root, Site, Value};
use super::semantics::{Case, Context};
use crate::model::{FileId, Program};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub struct Dependencies {
    readers: Vec<BTreeSet<FileId>>,
}

impl Dependencies {
    fn read(&mut self, file: FileId, source: FileId) {
        if source != file {
            self.readers[source].insert(file);
        }
    }

    pub fn new(program: &Program) -> Self {
        let mut deps = Self { readers: vec![BTreeSet::new(); program.files.len()] };
        for file in 0..program.files.len() {
            // Subscribe even when the requested export is missing, including star barrels.
            for (_, target, _) in program.imports.of(file) {
                deps.read(file, target);
            }
            for &(target, _) in &program.imports.globs[file] {
                deps.read(file, target);
            }
            for target in program.calls.targets[program.functions_of(file)].iter().flatten().flatten() {
                deps.read(file, program.calls.functions[*target].0);
            }
        }
        deps
    }

    pub fn observe(&mut self, program: &Program, context: &Context, case: &Case) {
        let file = context.body.file(program);
        for (_, child) in &case.calls {
            self.read(file, child.body.file(program));
        }
        for access in case.accesses.values() {
            if let Some(Place(Root::Module(owner), _)) = &access.place {
                self.read(file, *owner);
            }
        }
        // A callback can be passed as a property and inspected for an accessor or
        // escaping writes without being called. Its numeric function ID alone is insufficient.
        for value in context.args.values().chain(context.heap.0.values().map(|v| &v.value)) {
            if let Value::Function(id, _) = value {
                self.read(file, program.calls.functions[*id].0);
            }
        }
        for &source in &case.inspected {
            self.read(file, source.file(program));
        }
    }

    /// Missing identities require a cold solve. The same paths with different resolution,
    /// types, roots or entry conditions are individual changes, even with no source edit.
    pub fn changes(program: &Program, old: &Program) -> Option<BTreeSet<FileId>> {
        if program.calls.functions != old.calls.functions
            || program.snapshot.paths() != old.snapshot.paths()
            || program.snapshot.links() != old.snapshot.links()
            || program.files.iter().map(|f| &f.path).ne(old.files.iter().map(|f| &f.path))
            || program
                .snapshot
                .texts()
                .filter(|(p, _)| program.file(p).is_none())
                .ne(old.snapshot.texts().filter(|(p, _)| old.file(p).is_none()))
            || program.installed.library.entries != old.installed.library.entries
            || program.installed.library.functions != old.installed.library.functions
            || program.installed.library.summaries != old.installed.library.summaries
        {
            return None;
        }
        let mut dirty = BTreeSet::new();
        for (file, f) in program.files.iter().enumerate() {
            let ids = program.functions_of(file);
            if program.snapshot.text(&f.path) != old.snapshot.text(&f.path)
                || program.resolutions[file] != old.resolutions[file]
                || program.imports.globs[file] != old.imports.globs[file]
                || program.calls.targets[ids.clone()] != old.calls.targets[ids.clone()]
                || program.roots.contains(&file) != old.roots.contains(&file)
                || program.frontier.closed[ids.clone()] != old.frontier.closed[ids.clone()]
                || ids.into_iter().any(|id| program.demand.callers[id].is_empty() != old.demand.callers[id].is_empty())
                || f.oracle_types != old.files[file].oracle_types
            {
                dirty.insert(file);
            }
        }
        Some(dirty)
    }

    pub fn invalidate(&self, program: &Program, old: &Program, needs: &Needs, dirty: &mut BTreeSet<FileId>) {
        let previous = &old.calls.semantics;
        let mut changed = |body: Body| {
            dirty.insert(body.file(program));
        };
        // Backward demand can change the projection even though the body being
        // projected did not change. Check additions and withdrawals alike.
        let was = &previous.needs;
        differences(&needs.arguments, &was.arguments, |&body| changed(body));
        differences(&needs.fields, &was.fields, |&(body, _)| changed(body));
        differences(&needs.targets, &was.targets, |site: &Site| changed(site.body));
        differences(&needs.captured, &was.captured, |&body| changed(body));
        differences(&needs.environments, &was.environments, |&id| changed(Body::Function(id)));
        differences(&needs.bindings, &was.bindings, |&body| changed(body));
        for place in needs.reassigned.symmetric_difference(&was.reassigned) {
            if let Root::Module(source) = place.0 {
                changed(Body::Module(source));
            }
        }
        let mut queue: Vec<_> = dirty.iter().copied().collect();
        while let Some(file) = queue.pop() {
            for deps in [self, &previous.dependencies] {
                for &reader in &deps.readers[file] {
                    if dirty.insert(reader) {
                        queue.push(reader);
                    }
                }
            }
        }
    }
}

fn differences<K: Ord, V: Eq>(new: &BTreeMap<K, V>, old: &BTreeMap<K, V>, mut changed: impl FnMut(&K)) {
    for (key, value) in new {
        if old.get(key) != Some(value) {
            changed(key);
        }
    }
    for key in old.keys() {
        if !new.contains_key(key) {
            changed(key);
        }
    }
}
