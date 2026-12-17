//! Reverse dependencies of linked code. A changed caller supplies a new context to a
//! callee. It does not change the answer for another caller's unchanged context.

use super::demand::Needs;
use super::places::{Body, Heap, Place, Root, Site, Value, Version};
use super::semantics::{Access, Case, Context};
use crate::model::{FileId, FunctionId, Program, TypeEvidence};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// Maps file and function ordinals between `old` and `program` for unchanged files so
/// adding or removing a file or function reuses all unaffected summaries and solver cases.
pub(super) struct IdMap {
    pub identity: bool,
    pub old_to_new_file: Vec<Option<FileId>>,
    pub old_to_new_fn: Vec<Option<FunctionId>>,
    pub new_to_old_fn: Vec<Option<FunctionId>>,
}

impl IdMap {
    pub fn body(&self, body: Body) -> Option<Body> {
        match body {
            Body::Module(f) => self.old_to_new_file.get(f).copied().flatten().map(Body::Module),
            Body::Function(id) => self.old_to_new_fn.get(id).copied().flatten().map(Body::Function),
        }
    }

    pub fn site(&self, site: Site) -> Option<Site> {
        Some(Site { body: self.body(site.body)?, ..site })
    }

    pub fn opt_site(&self, site: Option<Site>) -> Option<Option<Site>> {
        match site {
            None => Some(None),
            Some(s) => self.site(s).map(Some),
        }
    }

    pub fn root(&self, root: &Root) -> Option<Root> {
        Some(match root {
            Root::Module(f) => Root::Module(self.old_to_new_file.get(*f).copied().flatten()?),
            Root::Allocation(s, e) => Root::Allocation(self.site(*s)?, self.opt_site(*e)?),
            Root::Closure(id, e) => Root::Closure(self.old_to_new_fn.get(*id).copied().flatten()?, self.opt_site(*e)?),
            Root::Global => Root::Global,
        })
    }

    pub fn place(&self, place: &Place) -> Option<Place> {
        Some(Place(self.root(&place.0)?, place.1.clone()))
    }

    pub fn value(&self, value: &Value) -> Option<Value> {
        Some(match value {
            Value::Object(r) => Value::Object(self.root(r)?),
            Value::Function(id, e) => Value::Function(self.old_to_new_fn.get(*id).copied().flatten()?, self.opt_site(*e)?),
            other => other.clone(),
        })
    }

    pub fn version(&self, version: &Version) -> Option<Version> {
        Some(Version { value: self.value(&version.value)?, definition: self.site(version.definition)?, phase: version.phase })
    }

    pub fn heap(&self, heap: &Heap) -> Option<Heap> {
        let mut out = BTreeMap::new();
        for (root, fields) in &heap.0 {
            let new_root = self.root(root)?;
            let mut mapped_fields = BTreeMap::new();
            for (sel, v) in fields.iter() {
                mapped_fields.insert(sel.clone(), self.version(v)?);
            }
            out.insert(new_root, Arc::new(mapped_fields));
        }
        Some(Heap(out))
    }

    pub fn context(&self, ctx: &Context) -> Option<Context> {
        let mut args = BTreeMap::new();
        for (&local, val) in &ctx.args {
            args.insert(local, self.value(val)?);
        }
        Some(Context::new(
            self.body(ctx.body)?,
            self.opt_site(ctx.entry)?,
            self.opt_site(ctx.enclosing)?,
            ctx.phase,
            args,
            self.heap(&ctx.heap)?,
        ))
    }

    pub fn case(&self, case: &Case, ctx_cache: &mut BTreeMap<usize, Arc<Context>>) -> Option<Case> {
        let mut inspected = BTreeSet::new();
        for &b in &case.inspected {
            inspected.insert(self.body(b)?);
        }
        let result = match &case.result {
            None => None,
            Some(v) => Some(self.value(v)?),
        };
        let heap = self.heap(&case.heap)?;
        let thrown = match &case.thrown {
            None => None,
            Some(h) => Some(self.heap(h)?),
        };
        let mut events = BTreeSet::new();
        for &s in &case.events {
            events.insert(self.site(s)?);
        }
        let mut accesses = BTreeMap::new();
        for (&s, acc) in &case.accesses {
            let place = match &acc.place {
                None => None,
                Some(p) => Some(self.place(p)?),
            };
            accesses.insert(
                self.site(s)?,
                Arc::new(Access { place, receiver: self.value(&acc.receiver)?, version: self.version(&acc.version)?, write: acc.write }),
            );
        }
        let mut calls = BTreeSet::new();
        for (s, child) in &case.calls {
            let ns = self.site(*s)?;
            let ptr = Arc::as_ptr(child) as usize;
            let nc = if let Some(cached) = ctx_cache.get(&ptr) {
                cached.clone()
            } else {
                let mapped = Arc::new(self.context(child)?);
                ctx_cache.insert(ptr, mapped.clone());
                mapped
            };
            calls.insert((ns, nc));
        }
        let mut reasons = BTreeMap::new();
        for (&s, list) in &case.reasons {
            let mut nl = Vec::with_capacity(list.len());
            for &r in list {
                nl.push(self.site(r)?);
            }
            reasons.insert(self.site(s)?, nl);
        }
        let mut returned_by = Vec::with_capacity(case.returned_by.len());
        for &s in &case.returned_by {
            returned_by.push(self.site(s)?);
        }
        Some(Case { inspected, result, heap, thrown, events, accesses, calls, reasons, returned_by })
    }
}

pub(super) struct Changes {
    pub dirty: BTreeSet<FileId>,
    pub dirty_old: BTreeSet<FileId>,
    pub map: IdMap,
}

/// A file whose only purpose is re-exporting symbols from other modules (no local declarations,
/// no functions, no top-level initializer ops, no `import.meta.glob`).
pub(crate) fn is_pure_barrel(facts: &crate::model::FileFacts) -> bool {
    facts.decls.is_empty()
        && facts.functions.is_empty()
        && facts.initializer.as_ref().is_none_or(|b| b.ops.is_empty())
        && facts.globs.is_empty()
}

/// All non-barrel source files reachable through a pure barrel `start`.
pub(crate) fn barrel_all_leaves(program: &Program, start: FileId) -> Vec<FileId> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::from([start]);
    let mut stack = vec![start];
    while let Some(cur) = stack.pop() {
        for (_, to, _) in program.imports.of(cur) {
            if !seen.insert(to) {
                continue;
            }
            if is_pure_barrel(&program.files[to]) {
                stack.push(to);
            } else {
                out.push(to);
            }
        }
    }
    out
}

/// Resolve a named import `name` from a pure barrel `barrel` straight to the declaring non-barrel
/// file(s), bypassing unrelated sibling re-exports. Returns `None` if unresolved or namespace-bound
/// so callers can conservatively fall back to all leaves.
pub(crate) fn barrel_targets_for(program: &Program, barrel: FileId, name: &str) -> Option<Vec<FileId>> {
    let mut out = Vec::new();
    let mut seen: BTreeSet<(FileId, String)> = BTreeSet::new();
    let mut stack: Vec<(FileId, String)> = vec![(barrel, name.to_owned())];
    while let Some((cur, sym)) = stack.pop() {
        if !seen.insert((cur, sym.clone())) {
            continue;
        }
        let facts = &program.files[cur];
        let mut matched_explicit = false;
        for exp in &facts.exports {
            if exp.name != sym {
                continue;
            }
            matched_explicit = true;
            match &exp.source {
                crate::model::ExportSource::Local { .. } => out.push(cur),
                crate::model::ExportSource::Reexport { import, name: orig } => {
                    let next = program.imports.edges[cur].get(*import).and_then(|e| *e).map(|(to, _)| to)?;
                    if is_pure_barrel(&program.files[next]) {
                        stack.push((next, orig.clone()));
                    } else {
                        out.push(next);
                    }
                }
                crate::model::ExportSource::Namespace { .. } => return None,
            }
        }
        if !matched_explicit {
            for &star_idx in &facts.stars {
                let Some((next, _)) = program.imports.edges[cur].get(star_idx).and_then(|e| *e) else { continue };
                if is_pure_barrel(&program.files[next]) {
                    stack.push((next, sym.clone()));
                } else if program.files[next].exports.iter().any(|e| e.name == sym) || !program.files[next].stars.is_empty() {
                    out.push(next);
                }
            }
        }
    }
    if out.is_empty() {
        None
    } else {
        out.sort_unstable();
        out.dedup();
        Some(out)
    }
}

/// Exact runtime (value-level) non-barrel dependency files that `file` reads through its imports,
/// symbols, globs, and calls. Pure `import type` / `export type` and type-only symbol references
/// are erased before `FlowBody` lowering and never affect runtime semantics; any type change that
/// alters an expression's inferred type is caught directly via `same_oracle`.
pub(crate) fn precise_file_deps_runtime(program: &Program, file: FileId) -> BTreeSet<FileId> {
    let mut out = BTreeSet::new();
    for d in program.decls_of(file) {
        for u in &program.symbols.uses[d] {
            if u.value
                && let Some(td) = u.target
            {
                out.insert(program.symbols.decls[td].0);
            }
        }
    }
    for u in &program.symbols.file_uses[file] {
        if u.value
            && let Some(td) = u.target
        {
            out.insert(program.symbols.decls[td].0);
        }
    }
    for &(target, _) in &program.imports.globs[file] {
        out.insert(target);
    }
    for target in program.calls.targets[program.functions_of(file)].iter().flatten().flatten() {
        out.insert(program.calls.functions[*target].0);
    }
    for (imp_idx, target, kind) in program.imports.of(file) {
        let imp = &program.files[file].imports[imp_idx];
        if matches!(kind, crate::model::EdgeKind::Type | crate::model::EdgeKind::Mock) || imp.type_only {
            continue;
        }
        if !is_pure_barrel(&program.files[target]) {
            out.insert(target);
        } else {
            match &imp.uses {
                crate::model::Uses::Names(names) if !names.is_empty() && !program.files[file].stars.contains(&imp_idx) => {
                    let mut all_resolved = true;
                    for n in names {
                        if !n.value {
                            continue;
                        }
                        if let Some(targets) = barrel_targets_for(program, target, &n.name) {
                            out.extend(targets);
                        } else {
                            all_resolved = false;
                        }
                    }
                    if !all_resolved {
                        out.insert(target);
                        out.extend(barrel_all_leaves(program, target));
                    }
                }
                _ => {
                    out.insert(target);
                    out.extend(barrel_all_leaves(program, target));
                }
            }
        }
    }
    out.remove(&file);
    out
}

/// Exact non-barrel dependency files (including type imports) that `file` reads through its imports,
/// symbols, globs, and calls.
pub(crate) fn precise_file_deps(program: &Program, file: FileId) -> BTreeSet<FileId> {
    let mut out = BTreeSet::new();
    for d in program.decls_of(file) {
        for u in &program.symbols.uses[d] {
            if let Some(td) = u.target {
                out.insert(program.symbols.decls[td].0);
            }
        }
    }
    for u in &program.symbols.file_uses[file] {
        if let Some(td) = u.target {
            out.insert(program.symbols.decls[td].0);
        }
    }
    for &(target, _) in &program.imports.globs[file] {
        out.insert(target);
    }
    for target in program.calls.targets[program.functions_of(file)].iter().flatten().flatten() {
        out.insert(program.calls.functions[*target].0);
    }
    for (imp_idx, target, _) in program.imports.of(file) {
        if !is_pure_barrel(&program.files[target]) {
            out.insert(target);
        } else {
            let imp = &program.files[file].imports[imp_idx];
            match &imp.uses {
                crate::model::Uses::Names(names) if !names.is_empty() && !program.files[file].stars.contains(&imp_idx) => {
                    let mut all_resolved = true;
                    for n in names {
                        if let Some(targets) = barrel_targets_for(program, target, &n.name) {
                            out.extend(targets);
                        } else {
                            all_resolved = false;
                        }
                    }
                    if !all_resolved {
                        out.insert(target);
                        out.extend(barrel_all_leaves(program, target));
                    }
                }
                _ => {
                    out.insert(target);
                    out.extend(barrel_all_leaves(program, target));
                }
            }
        }
    }
    out.remove(&file);
    out
}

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
            if is_pure_barrel(&program.files[file]) {
                continue;
            }
            for target in precise_file_deps_runtime(program, file) {
                deps.read(file, target);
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
        for value in context.args.values().chain(context.heap.values().map(|v| &v.value)) {
            if let Value::Function(id, _) = value {
                self.read(file, program.calls.functions[*id].0);
            }
        }
        for &source in &case.inspected {
            self.read(file, source.file(program));
        }
    }

    /// Build a file/function mapping between `old` and `program` and collect every file
    /// whose source, resolution, types, roots, or entry conditions changed.
    pub(super) fn changes(program: &Program, old: &Program) -> Option<Changes> {
        let is_non_code = |p: &crate::model::RepoPath| p.as_str().ends_with(".md");
        if program.snapshot.links() != old.snapshot.links()
            || program
                .snapshot
                .texts()
                .filter(|(p, _)| program.file(p).is_none() && !is_non_code(p))
                .ne(old.snapshot.texts().filter(|(p, _)| old.file(p).is_none() && !is_non_code(p)))
            || (!program.installed.reused_from_prev && !same_library_summaries(program, old))
        {
            return None;
        }
        let identity = program.calls.functions == old.calls.functions
            && program.snapshot.paths() == old.snapshot.paths()
            && program.files.iter().map(|f| &f.path).eq(old.files.iter().map(|f| &f.path));

        let mut old_to_new_file = vec![None; old.files.len()];
        let mut new_to_old_file = vec![None; program.files.len()];
        let mut old_to_new_fn = vec![None; old.calls.functions.len()];
        let mut new_to_old_fn = vec![None; program.calls.functions.len()];
        let mut dirty = BTreeSet::new();
        let mut dirty_old = BTreeSet::new();

        if identity {
            for file in 0..old.files.len() {
                old_to_new_file[file] = Some(file);
                new_to_old_file[file] = Some(file);
            }
            for id in 0..old.calls.functions.len() {
                old_to_new_fn[id] = Some(id);
                new_to_old_fn[id] = Some(id);
            }
        } else {
            for (old_file, of) in old.files.iter().enumerate() {
                let Some(new_file) = program.file(&of.path) else {
                    dirty_old.insert(old_file);
                    continue;
                };
                old_to_new_file[old_file] = Some(new_file);
                new_to_old_file[new_file] = Some(old_file);
                let old_ids = old.functions_of(old_file);
                let new_ids = program.functions_of(new_file);
                let same_text = match (program.snapshot.text(&of.path), old.snapshot.text(&of.path)) {
                    (Some(a), Some(b)) => Arc::ptr_eq(a, b) || a == b,
                    (None, None) => true,
                    _ => false,
                };
                if same_text && old_ids.len() == new_ids.len() {
                    for (o, n) in old_ids.zip(new_ids) {
                        old_to_new_fn[o] = Some(n);
                        new_to_old_fn[n] = Some(o);
                    }
                } else {
                    dirty.insert(new_file);
                    dirty_old.insert(old_file);
                }
            }
        }

        let map = IdMap { identity, old_to_new_file, old_to_new_fn, new_to_old_fn };

        let mut n_text = 0usize;
        let mut n_oracle = 0usize;
        let mut n_res = 0usize;
        let mut n_entry = 0usize;
        for (file, f) in program.files.iter().enumerate() {
            let Some(old_file) = new_to_old_file[file] else {
                dirty.insert(file);
                continue;
            };
            if dirty.contains(&file) {
                continue;
            }
            let same_text = match (program.snapshot.text(&f.path), old.snapshot.text(&f.path)) {
                (Some(a), Some(b)) => Arc::ptr_eq(a, b) || a == b,
                (None, None) => true,
                _ => false,
            };
            let same_oracle = Arc::ptr_eq(&f.oracle_types, &old.files[old_file].oracle_types)
                || (f.oracle_types.len() == old.files[old_file].oracle_types.len()
                    && f.oracle_types
                        .iter()
                        .zip(old.files[old_file].oracle_types.iter())
                        .all(|((ns, nt), (os, ot))| ns == os && same_evidence(program, old, nt, ot, &map)));
            let ids = program.functions_of(file);
            let old_ids = old.functions_of(old_file);
            let same_res = if identity {
                program.resolutions[file] == old.resolutions[old_file]
                    && program.imports.globs[file] == old.imports.globs[old_file]
                    && program.calls.targets[ids.clone()] == old.calls.targets[old_ids.clone()]
            } else {
                program.resolutions[file] == old.resolutions[old_file]
                    && program.imports.globs[file].len() == old.imports.globs[old_file].len()
                    && program.imports.globs[file]
                        .iter()
                        .zip(&old.imports.globs[old_file])
                        .all(|((nf, ns), (of, os))| ns == os && map.old_to_new_file.get(*of).copied().flatten() == Some(*nf))
                    && ids.clone().zip(old_ids.clone()).all(|(nid, oid)| {
                        let nt = &program.calls.targets[nid];
                        let ot = &old.calls.targets[oid];
                        nt.len() == ot.len()
                            && nt.iter().zip(ot).all(|(na, oa)| match (na, oa) {
                                (Some(nf), Some(of)) => map.old_to_new_fn.get(*of).copied().flatten() == Some(*nf),
                                (None, None) => true,
                                _ => false,
                            })
                    })
            };
            let same_entry = program.roots.contains(&file) == old.roots.contains(&old_file)
                && program.frontier.closed[ids.clone()] == old.frontier.closed[old_ids.clone()]
                && ids.zip(old_ids).all(|(n, o)| program.demand.callers[n].is_empty() == old.demand.callers[o].is_empty());
            if !same_text || !same_oracle || !same_res || !same_entry {
                if !same_text {
                    n_text += 1;
                }
                if !same_oracle {
                    n_oracle += 1;
                }
                if !same_res {
                    n_res += 1;
                }
                if !same_entry {
                    n_entry += 1;
                }
                dirty.insert(file);
                dirty_old.insert(old_file);
            }
        }
        #[cfg(feature = "profiling")]
        eprintln!(
            "{{\"stage\":\"dep-changes\",\"text\":{n_text},\"oracle\":{n_oracle},\"res\":{n_res},\"entry\":{n_entry},\"dirty_pre_barrel\":{}}}",
            dirty.len()
        );
        #[cfg(not(feature = "profiling"))]
        let _ = (n_text, n_oracle, n_res, n_entry);
        // If a pure barrel itself changed or a dirty file changed its export surface, wake only
        // importers of affected pure barrels that reference a changed export name (or use `*` /
        // side-effect / unresolved imports), avoiding broadcasting unrelated barrel siblings.
        let mut barrel_all: Vec<FileId> = Vec::new();
        let mut barrel_named: Vec<(FileId, BTreeSet<String>)> = Vec::new();
        for &f in &dirty {
            if is_pure_barrel(&program.files[f]) {
                barrel_all.push(f);
                continue;
            }
            match new_to_old_file[f] {
                None => barrel_all.push(f),
                Some(of) => {
                    if program.files[f].stars != old.files[of].stars {
                        barrel_all.push(f);
                    } else {
                        let ne: BTreeSet<(&str, bool)> = program.files[f].exports.iter().map(|e| (e.name.as_str(), e.type_only)).collect();
                        let oe: BTreeSet<(&str, bool)> = old.files[of].exports.iter().map(|e| (e.name.as_str(), e.type_only)).collect();
                        if ne != oe {
                            let changed_names: BTreeSet<String> =
                                ne.symmetric_difference(&oe).map(|(name, _)| (*name).to_owned()).collect();
                            barrel_named.push((f, changed_names));
                        }
                    }
                }
            }
        }
        if !barrel_all.is_empty() || !barrel_named.is_empty() {
            let mut rev_imports: Vec<Vec<(FileId, usize)>> = vec![Vec::new(); program.files.len()];
            for (from, edges) in program.imports.edges.iter().enumerate() {
                for (imp_idx, edge) in edges.iter().enumerate() {
                    if let Some((to, _)) = edge {
                        rev_imports[*to].push((from, imp_idx));
                    }
                }
            }
            // Full broadcast seeds (edited barrels, star-changed or newly created files).
            let mut seen_all: BTreeSet<FileId> = barrel_all.iter().copied().collect();
            let mut stack = barrel_all;
            while let Some(cur) = stack.pop() {
                for &(imp, _) in &rev_imports[cur] {
                    if is_pure_barrel(&program.files[imp]) {
                        dirty.insert(imp);
                        if seen_all.insert(imp) {
                            stack.push(imp);
                        }
                    } else if is_pure_barrel(&program.files[cur]) {
                        dirty.insert(imp);
                    }
                }
            }
            // Name-scoped seeds: propagate only through barrels and consumers touching `names`.
            let mut named_stack: Vec<(FileId, BTreeSet<String>)> = barrel_named;
            let mut seen_named: BTreeSet<FileId> = BTreeSet::new();
            while let Some((cur, names)) = named_stack.pop() {
                for &(imp, imp_idx) in &rev_imports[cur] {
                    let imp_facts = &program.files[imp];
                    if is_pure_barrel(imp_facts) {
                        let mut reexported = BTreeSet::new();
                        for exp in &imp_facts.exports {
                            if let crate::model::ExportSource::Reexport { import, name } = &exp.source
                                && *import == imp_idx
                                && names.contains(name)
                            {
                                reexported.insert(exp.name.clone());
                            }
                        }
                        if imp_facts.stars.contains(&imp_idx) {
                            reexported.extend(names.iter().cloned());
                        }
                        if !reexported.is_empty() && seen_named.insert(imp) {
                            dirty.insert(imp);
                            named_stack.push((imp, reexported));
                        }
                    } else if is_pure_barrel(&program.files[cur]) {
                        let uses = &imp_facts.imports[imp_idx].uses;
                        let touches = match uses {
                            crate::model::Uses::Names(list) => list.iter().any(|u| names.contains(&u.name)),
                            _ => true,
                        };
                        if touches {
                            dirty.insert(imp);
                        }
                    }
                }
            }
        }
        Some(Changes { dirty, dirty_old, map })
    }

    pub(super) fn invalidate(&self, program: &Program, old: &Program, needs: &Needs, changes: &mut Changes) {
        let previous = &old.calls.semantics;
        let map = &changes.map;
        let dirty = &mut changes.dirty;
        let was = &previous.needs;
        if map.identity {
            let mut mark_new = |body: Body| {
                dirty.insert(body.file(program));
            };
            differences(&needs.arguments, &was.arguments, |&body| mark_new(body));
            differences(&needs.fields, &was.fields, |&(body, _)| mark_new(body));
            differences(&needs.targets, &was.targets, |site: &Site| mark_new(site.body));
            differences(&needs.captured, &was.captured, |&body| mark_new(body));
            differences(&needs.environments, &was.environments, |&id| mark_new(Body::Function(id)));
            differences(&needs.bindings, &was.bindings, |&body| mark_new(body));
            for place in needs.reassigned.symmetric_difference(&was.reassigned) {
                if let Root::Module(source) = place.0 {
                    mark_new(Body::Module(source));
                }
            }
        } else {
            // Remap `was` keys into new coordinates to detect any demand change across shifted IDs.
            let remap_map = |old_map: &BTreeMap<Body, BTreeSet<crate::model::Local>>,
                             new_map: &BTreeMap<Body, BTreeSet<crate::model::Local>>,
                             dirty: &mut BTreeSet<FileId>| {
                let mut remapped = BTreeMap::new();
                for (&ob, val) in old_map {
                    if let Some(nb) = map.body(ob) {
                        remapped.insert(nb, val);
                    }
                }
                for (nb, nv) in new_map {
                    if remapped.get(nb).copied() != Some(nv) {
                        dirty.insert(nb.file(program));
                    }
                }
                for nb in remapped.keys() {
                    if !new_map.contains_key(nb) {
                        dirty.insert(nb.file(program));
                    }
                }
            };
            remap_map(&was.arguments, &needs.arguments, dirty);
            {
                let mut remapped = BTreeMap::new();
                for (&(ob, local), val) in &was.fields {
                    if let Some(nb) = map.body(ob) {
                        remapped.insert((nb, local), val);
                    }
                }
                for (k, nv) in &needs.fields {
                    if remapped.get(k).copied() != Some(nv) {
                        dirty.insert(k.0.file(program));
                    }
                }
                for k in remapped.keys() {
                    if !needs.fields.contains_key(k) {
                        dirty.insert(k.0.file(program));
                    }
                }
            }
            {
                let mut remapped = BTreeMap::new();
                for (&os, &old_target) in &was.targets {
                    if let Some(ns) = map.site(os) {
                        if let Some(nt) = map.old_to_new_fn.get(old_target).copied().flatten() {
                            remapped.insert(ns, nt);
                        } else {
                            dirty.insert(ns.body.file(program));
                        }
                    }
                }
                for (k, nv) in &needs.targets {
                    if remapped.get(k) != Some(nv) {
                        dirty.insert(k.body.file(program));
                    }
                }
                for k in remapped.keys() {
                    if !needs.targets.contains_key(k) {
                        dirty.insert(k.body.file(program));
                    }
                }
            }
            {
                let mut remapped = BTreeMap::new();
                for (&ob, val) in &was.captured {
                    if let Some(nb) = map.body(ob) {
                        remapped.insert(nb, val);
                    }
                }
                for (nb, nv) in &needs.captured {
                    if remapped.get(nb).copied() != Some(nv) {
                        dirty.insert(nb.file(program));
                    }
                }
                for nb in remapped.keys() {
                    if !needs.captured.contains_key(nb) {
                        dirty.insert(nb.file(program));
                    }
                }
            }
            {
                let mut remapped = BTreeMap::new();
                for (&oid, val) in &was.environments {
                    if let Some(nid) = map.old_to_new_fn.get(oid).copied().flatten() {
                        let mapped_set: Option<BTreeSet<_>> =
                            val.iter().map(|&(of, loc)| map.old_to_new_fn.get(of).copied().flatten().map(|nf| (nf, loc))).collect();
                        if let Some(ms) = mapped_set {
                            remapped.insert(nid, ms);
                        } else {
                            dirty.insert(Body::Function(nid).file(program));
                        }
                    }
                }
                for (&nid, nv) in &needs.environments {
                    if remapped.get(&nid) != Some(nv) {
                        dirty.insert(Body::Function(nid).file(program));
                    }
                }
                for &nid in remapped.keys() {
                    if !needs.environments.contains_key(&nid) {
                        dirty.insert(Body::Function(nid).file(program));
                    }
                }
            }
            {
                let mut remapped = BTreeMap::new();
                for (&ob, val) in &was.bindings {
                    if let Some(nb) = map.body(ob) {
                        let mapped_set: Option<BTreeSet<_>> = val.iter().map(|p| map.place(p)).collect();
                        if let Some(ms) = mapped_set {
                            remapped.insert(nb, ms);
                        } else {
                            dirty.insert(nb.file(program));
                        }
                    }
                }
                for (nb, nv) in &needs.bindings {
                    if remapped.get(nb) != Some(nv) {
                        dirty.insert(nb.file(program));
                    }
                }
                for nb in remapped.keys() {
                    if !needs.bindings.contains_key(nb) {
                        dirty.insert(nb.file(program));
                    }
                }
            }
            let mut old_reassigned = BTreeSet::new();
            for p in &was.reassigned {
                if let Some(np) = map.place(p) {
                    old_reassigned.insert(np);
                } else if let Root::Module(source) = p.0
                    && let Some(nb) = map.body(Body::Module(source))
                {
                    dirty.insert(nb.file(program));
                }
            }
            for place in needs.reassigned.symmetric_difference(&old_reassigned) {
                if let Root::Module(source) = place.0 {
                    dirty.insert(source);
                }
            }
        }
        #[cfg(feature = "profiling")]
        let after_needs = dirty.len();
        // Any reader in `old` of a deleted or changed old file becomes dirty in `program`.
        let mut old_queue: Vec<FileId> = changes.dirty_old.iter().copied().collect();
        let mut old_seen: BTreeSet<FileId> = changes.dirty_old.clone();
        while let Some(of) = old_queue.pop() {
            if let Some(readers) = previous.dependencies.readers.get(of) {
                for &reader in readers {
                    if old_seen.insert(reader) {
                        old_queue.push(reader);
                    }
                    if let Some(nf) = map.old_to_new_file.get(reader).copied().flatten() {
                        dirty.insert(nf);
                    }
                }
            }
        }
        #[cfg(feature = "profiling")]
        let after_old_readers = dirty.len();
        let mut queue: Vec<_> = dirty.iter().copied().collect();
        while let Some(file) = queue.pop() {
            for &reader in &self.readers[file] {
                if dirty.insert(reader) {
                    queue.push(reader);
                }
            }
        }
        #[cfg(feature = "profiling")]
        {
            let mut top: Vec<(usize, &str)> = dirty.iter().map(|&f| (self.readers[f].len(), program.files[f].path.as_str())).collect();
            top.sort_unstable_by(|a, b| b.0.cmp(&a.0));
            top.truncate(4);
            eprintln!(
                "{{\"stage\":\"dep-inv\",\"after_needs\":{after_needs},\"after_old\":{after_old_readers},\"after_new\":{},\"top_readers\":{:?}}}",
                dirty.len(),
                top
            );
        }
    }
}

fn same_library_summaries(program: &Program, old: &Program) -> bool {
    let a = &program.installed.library;
    let b = &old.installed.library;
    if a.functions != b.functions || a.summaries.len() != b.summaries.len() || a.entries.len() != b.entries.len() {
        return false;
    }
    let a_files = program.files.len();
    let b_files = old.files.len();
    let a_fns = program.calls.functions.len();
    let b_fns = old.calls.functions.len();
    let same_entries = a.entries.iter().all(|(&(nf, imp), names)| {
        let Some(of) = old.file(&program.files[nf].path) else { return false };
        b.entries.get(&(of, imp)) == Some(names)
    });
    if !same_entries {
        return false;
    }
    a.summaries.iter().zip(&b.summaries).all(|(sa, sb)| {
        if sa.effects != sb.effects
            || sa.params != sb.params
            || sa.this != sb.this
            || sa.ret != sb.ret
            || sa.throws != sb.throws
            || sa.trust != sb.trust
            || sa.outer.len() != sb.outer.len()
        {
            return false;
        }
        let same_fwd = match (sa.forwards_to, sb.forwards_to) {
            (None, None) => true,
            (Some(fa), Some(fb)) if fa >= a_fns && fb >= b_fns => fa - a_fns == fb - b_fns,
            (Some(fa), Some(fb)) if fa < a_fns && fb < b_fns => a_fns == b_fns && fa == fb,
            _ => false,
        };
        if !same_fwd {
            return false;
        }
        sa.outer.iter().zip(&sb.outer).all(|(oa, ob)| {
            let same_file = if oa.file >= a_files && ob.file >= b_files {
                oa.file - a_files == ob.file - b_files
            } else if oa.file < a_files && ob.file < b_files {
                program.files[oa.file].path == old.files[ob.file].path
            } else {
                false
            };
            same_file
                && oa.slot == ob.slot
                && oa.access == ob.access
                && oa.from_param == ob.from_param
                && oa.tick == ob.tick
                && oa.restored == ob.restored
        })
    })
}

fn same_file_pair<T: PartialEq>(new: Option<(FileId, T)>, old: Option<(FileId, T)>, map: &IdMap) -> bool {
    match (new, old) {
        (None, None) => true,
        (Some((nf, nv)), Some((of, ov))) => nv == ov && map.old_to_new_file.get(of).copied().flatten() == Some(nf),
        _ => false,
    }
}

fn same_callee_ref(program: &Program, old: &Program, new: (FileId, u32), prev: (FileId, u32), map: &IdMap) -> bool {
    if new.1 == prev.1 && map.old_to_new_file.get(prev.0).copied().flatten() == Some(new.0) {
        return true;
    }
    match (crate::front::oracle::implementation(program, new), crate::front::oracle::implementation(old, prev)) {
        (Some(nf), Some(of)) => map.old_to_new_fn.get(of).copied().flatten() == Some(nf),
        _ => false,
    }
}

fn same_evidence(program: &Program, old: &Program, new: &TypeEvidence, prev: &TypeEvidence, map: &IdMap) -> bool {
    new.declared == prev.declared
        && new.bundled == prev.bundled
        && new.optional_call == prev.optional_call
        && new.tuple_bounds == prev.tuple_bounds
        && new.config == prev.config
        && new.completeness == prev.completeness
        && new.reason == prev.reason
        && new.tag == prev.tag
        && new.nullability == prev.nullability
        && new.is_any == prev.is_any
        && new.is_unknown == prev.is_unknown
        && new.is_never == prev.is_never
        && new.tuple == prev.tuple
        && new.literals == prev.literals
        && new.index_element_nullable == prev.index_element_nullable
        && new.is_contract_mutable == prev.is_contract_mutable
        && (new.callee == new.declaration) == (prev.callee == prev.declaration)
        && match (new.callee, prev.callee) {
            (None, None) => true,
            (Some(a), Some(b)) => same_callee_ref(program, old, a, b, map),
            _ => false,
        }
        && same_file_pair(new.initial_state, prev.initial_state, map)
        && new.callee_candidates.len() == prev.callee_candidates.len()
        && new.callee_candidates.iter().zip(&prev.callee_candidates).all(|(&a, &b)| same_callee_ref(program, old, a, b, map))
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
