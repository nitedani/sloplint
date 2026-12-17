//! TypeScript evidence for a snapshot. Only owned answers leave the checker pool.

pub(crate) mod consumer;
pub(crate) mod dom;
pub(crate) mod job;
use super::typecheck;
use crate::model::{FileId, Literal, Nullability, Program, RepoPath, Resolution, TyTag};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::{Arc, Mutex};
use tsrs_ast::{Node, SourceFile};
use tsrs_checker::{CheckMode, Checker, ElementFlags, LiteralValue, ObjectFlags, SignatureKind, Type, TypeFlags};
use tsrs_compiler::{Context, ProgramOptions};
use tsrs_core::collections::OrderedMap;
use tsrs_core::{CompilerOptions, JsxEmit, ModuleKind, ModuleResolutionKind, P, ScriptTarget, Tristate, tspath};
use tsrs_lint::engine::{ConfigHost, find_tsconfig};
use tsrs_vfs::{FS, bundled, osvfs};

/// Per file, the spans `[start, end)` to ask about.
pub type Queries = BTreeMap<FileId, Vec<(u32, u32)>>;

#[doc(hidden)]
/// Per file, by span, the type of each queried span the checker has a node for.
pub type Types = BTreeMap<FileId, crate::model::SpanTypes>;

pub use crate::model::{Completeness, OracleConfig as Config, TupleBounds, TypeEvidence};
#[doc(hidden)]
pub type Evidence = Types;

/// The implementation reached by a declaration, when its body belongs to this snapshot.
pub fn implementation(program: &Program, declaration: (FileId, u32)) -> Option<usize> {
    let (file, start) = declaration;
    let functions = &program.files[file].functions;
    let index = functions.partition_point(|f| f.span.start < start);
    let function = functions.get(index)?;
    if function.span.start != start {
        let path = &program.files[file].path;
        let prefix = program.snapshot.text(path)?.get(start as usize..function.span.start as usize)?;
        // The TS method starts at its name. The lowered function starts at the
        // parameter list (or type parameters) that immediately follows it.
        let prefix = prefix.trim_end();
        let modifiers = function.name.as_deref().and_then(|name| prefix.strip_suffix(name)).unwrap_or(prefix);
        if !modifiers
            .split_whitespace()
            .all(|word| matches!(word, "export" | "default" | "get" | "static" | "public" | "private" | "protected" | "async" | "override"))
        {
            return None;
        }
    }
    Some(program.functions_of(file).start + index)
}

/// The extensions the checker reads as code.
const SCRIPTS: [&str; 8] = [".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs"];

mod disk_cache;
pub(super) mod projects;
mod reads;
pub(crate) use projects::Projects;
use projects::{Answers, Batch, Request, with_projects_ignoring};

type SharedTypes = BTreeMap<FileId, Arc<crate::model::SpanTypes>>;

pub struct Enriched {
    pub checks: typecheck::Checks,
    pub projects: Projects,
    pub types: BTreeMap<FileId, Arc<crate::model::SpanTypes>>,
}

/// Configured `tsconfig.json` projects are always shared between lint and oracle.
/// Only unconfigured `.ts` files run a separate lint pass with `noUncheckedIndexedAccess`.
pub fn enrich_readonly(program: &Program, policy: &crate::config::Policy, previous: Option<&Program>) -> Result<Enriched, String> {
    let queries = crate::flow::report::oracle_queries(program);
    let mut checks = typecheck::Checks::schedule(program, policy);
    let root = typecheck::root(program);
    let old = previous.filter(|old| typecheck::root(old) == root).map(|old| &old.checker);
    let ignored = previous
        .filter(|old| typecheck::root(old) == root)
        .map(|prev| internal_only_changes(program, prev, &root, true))
        .filter(|s| !s.is_empty());
    let unconfigured: BTreeSet<&RepoPath> = typecheck::unconfigured_ts(program).into_iter().collect();
    let (separate_lint, shared_lint): (Vec<FileId>, Vec<FileId>) = if checks.files.is_empty() || unconfigured.is_empty() {
        (Vec::new(), checks.files.clone())
    } else {
        checks.files.iter().copied().partition(|&f| unconfigured.contains(&program.files[f].path))
    };
    let snapshot_files = typecheck::sources(program);
    let mut projects = Projects::default();
    if !separate_lint.is_empty() {
        projects.lint =
            checks.separate_files(program, separate_lint, Arc::clone(&snapshot_files), old.map(|old| &old.lint), true, ignored.as_ref())?;
    }
    let shared = (!shared_lint.is_empty()).then_some((&mut checks, shared_lint));
    let (answers, batch) = collect(program, &queries, shared, snapshot_files, old.map(|old| &old.oracle), true, ignored.as_ref())?;
    projects.oracle = batch;
    Ok(Enriched { checks, projects, types: answers })
}

/// Files modified between `previous` and `program` whose exported surface (imports, exports,
/// ambient/namespace declarations, exported non-function declarations, and exported function
/// explicit signatures) is strictly identical. Downstream `tsconfig` projects that do not own
/// these files cannot observe any type change from them.
fn internal_only_changes(program: &Program, previous: &Program, root: &str, require_explicit_return: bool) -> BTreeSet<String> {
    use crate::model::{DeclKind, Uses};
    let same_uses = |a: &Uses, b: &Uses| match (a, b) {
        (Uses::Nothing, Uses::Nothing) => true,
        (Uses::All { type_only: x }, Uses::All { type_only: y }) => x == y,
        (Uses::Names(xs), Uses::Names(ys)) => {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| x.name == y.name && x.value == y.value)
        }
        _ => false,
    };
    let mut ignored = BTreeSet::new();
    for after in &program.files {
        let Some(after_text) = program.snapshot.text(&after.path) else { continue };
        let Some(old_text) = previous.snapshot.text(&after.path) else { continue };
        if Arc::ptr_eq(after_text, old_text) || after_text == old_text {
            continue;
        }
        let Some(old_id) = previous.file(&after.path) else { continue };
        let before = &previous.files[old_id];
        if !before.parsed || !after.parsed {
            continue;
        }
        if before.imports.len() != after.imports.len()
            || !before
                .imports
                .iter()
                .zip(&after.imports)
                .all(|(a, b)| a.specifier == b.specifier && a.kind == b.kind && a.type_only == b.type_only && same_uses(&a.uses, &b.uses))
        {
            continue;
        }
        if before.exports.len() != after.exports.len()
            || !before
                .exports
                .iter()
                .zip(&after.exports)
                .all(|(a, b)| a.name == b.name && a.type_only == b.type_only && a.decorators == b.decorators)
        {
            continue;
        }
        fn surface_decls(facts: &crate::model::FileFacts) -> Vec<&crate::model::TopDecl> {
            facts.decls.iter().filter(|d| !d.exports.is_empty() || d.kind == crate::model::DeclKind::Namespace).collect()
        }
        let b_decls = surface_decls(before);
        let a_decls = surface_decls(after);
        if b_decls.len() != a_decls.len() {
            continue;
        }
        let all_match = b_decls.iter().zip(&a_decls).all(|(bd, ad)| {
            if bd.kind != ad.kind || bd.names != ad.names {
                return false;
            }
            let b_slice = old_text.get(bd.span.start as usize..bd.span.end as usize);
            let a_slice = after_text.get(ad.span.start as usize..ad.span.end as usize);
            if b_slice.is_some() && b_slice == a_slice {
                return true;
            }
            if matches!(bd.kind, DeclKind::Function | DeclKind::Const)
                && let (Some(bf_idx), Some(af_idx)) = (bd.function, ad.function)
                && let (Some(bf), Some(af)) = (before.functions.get(bf_idx), after.functions.get(af_idx))
            {
                let same_const_head = bd.kind == DeclKind::Function
                    || old_text.get(bd.span.start as usize..bf.span.start as usize)
                        == after_text.get(ad.span.start as usize..af.span.start as usize);
                return same_const_head
                    && (!require_explicit_return || bf.returns.is_some())
                    && bf.returns == af.returns
                    && bf.name == af.name
                    && bf.is_async == af.is_async
                    && bf.is_generator == af.is_generator
                    && bf.params.len() == af.params.len()
                    && bf.params.iter().zip(&af.params).all(|(x, y)| x.type_text == y.type_text);
            }
            false
        });
        if all_match {
            ignored.insert(format!("{root}/{}", after.path));
        }
    }
    ignored
}

/// Fast incremental `oracle` pass for `program::rebuild_light`: skips `oracle_queries`, the
/// 31,660-entry `SourcePositions` map, and disk-cache writes, reuses all unchanged `tsconfig`
/// projects from `previous.checker`, and carries forward `Arc`-shared `oracle_types` for
/// unchanged files so `checks.finish(&program)` keeps exact callee evidence.
pub fn enrich_light_readonly(program: &Program, policy: &crate::config::Policy, previous: &Program) -> Result<Enriched, String> {
    let mut checks = typecheck::Checks::schedule(program, policy);
    let root = typecheck::root(program);
    let old = (typecheck::root(previous) == root).then_some(&previous.checker);
    let ignored = old.map(|_| internal_only_changes(program, previous, &root, false)).filter(|s| !s.is_empty());
    let unconfigured: BTreeSet<&RepoPath> = typecheck::unconfigured_ts(program).into_iter().collect();
    let (separate_lint, shared_lint): (Vec<FileId>, Vec<FileId>) = if checks.files.is_empty() || unconfigured.is_empty() {
        (Vec::new(), checks.files.clone())
    } else {
        checks.files.iter().copied().partition(|&f| unconfigured.contains(&program.files[f].path))
    };
    let snapshot_files = typecheck::sources(program);
    let mut projects = Projects::default();
    if !separate_lint.is_empty() {
        projects.lint = checks.separate_files(
            program,
            separate_lint,
            Arc::clone(&snapshot_files),
            old.map(|old| &old.lint),
            false,
            ignored.as_ref(),
        )?;
    }
    let shared = (!shared_lint.is_empty()).then_some((&mut checks, shared_lint));
    let empty = Queries::new();
    let (_, batch) = collect(program, &empty, shared, snapshot_files, old.map(|old| &old.oracle), false, ignored.as_ref())?;
    projects.oracle = batch;
    let mut types = BTreeMap::new();
    for (file, facts) in program.files.iter().enumerate() {
        if let Some(old_id) = previous.file(&facts.path)
            && !previous.files[old_id].oracle_types.is_empty()
            && match (program.snapshot.text(&facts.path), previous.snapshot.text(&facts.path)) {
                (Some(a), Some(b)) => Arc::ptr_eq(a, b) || a == b,
                _ => false,
            }
        {
            types.insert(file, Arc::clone(&previous.files[old_id].oracle_types));
        }
    }
    Ok(Enriched { checks, projects, types })
}

pub fn apply_enriched(program: &mut Program, enriched: Enriched) -> typecheck::Checks {
    program.checker = enriched.projects;
    for (file, types) in enriched.types {
        program.files[file].oracle_types = types;
    }
    enriched.checks
}

/// Fast single-project TypeScript semantic + lint check for signature-stable local patches.
/// Compiles ONLY the tsconfig project(s) owning `changed` and checks/lints ONLY `changed`,
/// skipping oracle queries, untouched files, and whole-program rebuild stages.
pub fn check_files_fast(
    base: &Program,
    snapshot: &crate::snapshot::Snapshot,
    policy: &crate::config::Policy,
    changed: &[FileId],
    after_facts: &BTreeMap<FileId, &crate::model::FileFacts>,
) -> Result<(Projects, Vec<crate::finding::Finding>), String> {
    let mut checks = typecheck::Checks::schedule_for(base, policy, changed);
    if checks.files.is_empty() {
        return Ok((Projects::default(), Vec::new()));
    }
    let unconfigured: BTreeSet<&RepoPath> = typecheck::unconfigured_ts(base).into_iter().collect();
    let (separate_lint, shared_lint): (Vec<FileId>, Vec<FileId>) = if unconfigured.is_empty() {
        (Vec::new(), checks.files.clone())
    } else {
        checks.files.iter().copied().partition(|&f| unconfigured.contains(&base.files[f].path))
    };
    let snapshot_files = typecheck::sources_from(snapshot);
    let mut projects = Projects::default();
    if !separate_lint.is_empty() {
        projects.lint = checks.separate_files(base, separate_lint, Arc::clone(&snapshot_files), None, false, None)?;
    }
    if !shared_lint.is_empty() {
        let empty = Queries::new();
        let (_, batch) = collect(base, &empty, Some((&mut checks, shared_lint)), snapshot_files, None, false, None)?;
        projects.oracle = batch;
    }
    let findings = checks.finish_fast(base, snapshot, after_facts)?;
    Ok((projects, findings))
}

/// Fast single-tsconfig TypeScript semantic diagnostic count for ONE target file (including
/// test/spec files skipped by lint scheduling), running zero lint rules and zero oracle queries.
pub fn type_errors_for_file(base: &Program, snapshot: &crate::snapshot::Snapshot, target: FileId) -> Result<BTreeMap<u32, usize>, String> {
    let snapshot_files = typecheck::sources_from(snapshot);
    let empty = Queries::new();
    let request = Request {
        program: base,
        files: vec![target],
        lint_only: false,
        disk_cache: false,
        checks: None,
        lint_files: None,
        queries: &empty,
        snapshot_files,
    };
    let batch = with_projects_ignoring(request, None, None, |tsrs, sources, _| {
        let mut out = Answers::default();
        if sources.is_empty() {
            return Ok(out);
        }
        tsrs.bind_source_files();
        let list: Vec<_> = sources.iter().map(|&(_, s)| s).collect();
        let errs: Vec<Mutex<BTreeMap<u32, usize>>> = sources.iter().map(|_| Mutex::new(BTreeMap::new())).collect();
        let pooled = tsrs.for_each_checker_group(&Context::default(), &list, |checker, index, file| {
            let diagnostics = tsrs.get_semantic_diagnostics_with_checker(&Context::default(), checker, file);
            let mut map = errs[index].lock().unwrap_or_else(|e| e.into_inner());
            for diagnostic in diagnostics {
                if diagnostic.file() != Some(file) {
                    continue;
                }
                if let Ok(code) = u32::try_from(diagnostic.code()) {
                    *map.entry(code).or_default() += 1;
                }
            }
        });
        assert!(pooled, "a program tsrs_compiler creates has a checker pool");
        for ((fid, _), slot) in sources.iter().zip(errs) {
            let map = slot.into_inner().unwrap_or_else(|e| e.into_inner());
            if !map.is_empty() {
                out.type_errors.insert(base.files[*fid].path.clone(), map);
            }
        }
        Ok(out)
    })?;
    let path = &base.files[target].path;
    let mut counts = BTreeMap::new();
    for saved in batch.projects.values() {
        if let Some(map) = saved.answers.type_errors.get(path) {
            for (&code, &n) in map {
                counts.entry(code).and_modify(|cur: &mut usize| *cur = (*cur).max(n)).or_insert(n);
            }
        }
    }
    Ok(counts)
}

#[doc(hidden)]
pub fn types(program: &Program, queries: &Queries) -> Result<Types, String> {
    evidence(program, queries)
}

#[doc(hidden)]
pub fn evidence(program: &Program, queries: &Queries) -> Result<Evidence, String> {
    let snapshot_files = typecheck::sources(program);
    let (answers, _) = collect(program, queries, None, snapshot_files, None, false, None)?;
    Ok(answers.into_iter().map(|(f, types)| (f, Arc::unwrap_or_clone(types))).collect())
}

fn collect(
    program: &Program,
    queries: &Queries,
    mut shared: Option<(&mut typecheck::Checks, Vec<FileId>)>,
    snapshot_files: Arc<BTreeMap<String, Arc<str>>>,
    previous: Option<&Batch>,
    disk_cache: bool,
    ignored_sources: Option<&BTreeSet<String>>,
) -> Result<(SharedTypes, Batch), String> {
    let root = typecheck::root(program);
    let mut asked = queries.clone();
    asked.retain(|&file, spans| !spans.is_empty() && SCRIPTS.iter().any(|ext| program.files[file].path.as_str().ends_with(ext)));
    if asked.is_empty() && shared.is_none() {
        return Ok(Default::default());
    }
    for spans in asked.values_mut() {
        spans.sort_unstable();
        spans.dedup();
    }
    let absolute = |file: FileId| format!("{root}/{}", program.files[file].path);
    let files = if asked.is_empty() {
        SourcePositions::default()
    } else {
        SourcePositions {
            ids: (0..program.files.len()).map(|file| (absolute(file), file)).collect(),
            functions: program
                .files
                .iter()
                .enumerate()
                .flat_map(|(file, facts)| facts.functions.iter().map(move |f| ((file, f.span.end), f.span.start)))
                .collect(),
        }
    };
    let lint_set: Option<BTreeSet<FileId>> = shared.as_ref().map(|(_, lint_files)| lint_files.iter().copied().collect());
    let files_to_check = if let Some((_, lint_files)) = shared.as_ref() {
        let mut group = lint_files.clone();
        group.extend(asked.keys().copied());
        group.sort_unstable();
        group.dedup();
        group
    } else {
        asked.keys().copied().collect()
    };
    let checks_ref = shared.as_ref().map(|(checks, _)| &**checks);
    let request = Request {
        program,
        files: files_to_check,
        lint_only: false,
        disk_cache,
        checks: checks_ref,
        lint_files: lint_set.as_ref(),
        queries: &asked,
        snapshot_files,
    };
    let batch = with_projects_ignoring(request, previous, ignored_sources, |tsrs, sources, settings| {
        let mut out = Answers::default();
        let work: Vec<_> = sources
            .iter()
            .copied()
            .filter(|(id, _)| asked.contains_key(id) || lint_set.as_ref().is_some_and(|set| set.contains(id)))
            .collect();
        if work.is_empty() {
            return Ok(out);
        }
        let lint_indices: Vec<usize> =
            work.iter().enumerate().filter_map(|(i, (id, _))| lint_set.as_ref().is_some_and(|set| set.contains(id)).then_some(i)).collect();
        let (lint_results, lint_type_errors) = if let Some(checks) = checks_ref
            && !lint_indices.is_empty()
        {
            let lint_sources: Vec<_> = lint_indices.iter().map(|&i| work[i]).collect();
            let (res, errs) = checks.check_semantics(tsrs, &lint_sources);
            (Some(res), Some((lint_sources, errs)))
        } else {
            (None, None)
        };
        let mut work_to_lint = vec![None; work.len()];
        for (lint_pos, &work_idx) in lint_indices.iter().enumerate() {
            work_to_lint[work_idx] = Some(lint_pos);
        }
        let selectors = Mutex::new(InitialFields::new());
        let methods = Mutex::new(Implementations::new());
        let list: Vec<_> = work.iter().map(|&(_, source)| source).collect();
        let found: Vec<Mutex<Option<crate::model::SpanTypes>>> = work.iter().map(|_| Mutex::default()).collect();
        let pooled = tsrs.for_each_checker_group(&Context::default(), &list, |checker, index, source| {
            let file_id = work[index].0;
            if let Some(lint_pos) = work_to_lint[index]
                && let (Some(checks), Some(results)) = (checks_ref, lint_results.as_ref())
            {
                let mut output = results[lint_pos].lock().unwrap_or_else(|e| e.into_inner());
                checks.lint_source(tsrs, checker, file_id, source, &mut output);
            }
            let Some(spans) = asked.get(&file_id) else { return };
            if program.files[file_id].imports.iter().any(|import| import.specifier == "redux") {
                let found = selector_inputs(checker, source, &files);
                let mut inputs = selectors.lock().unwrap_or_else(|e| e.into_inner());
                for (id, value) in found {
                    inputs
                        .entry(id)
                        .and_modify(|before| {
                            if (value.0, value.1.start) < (before.0, before.1.start) {
                                *before = value;
                            }
                        })
                        .or_insert(value);
                }
            }
            let implementations = implementations(checker, source, &files);
            if !implementations.is_empty() {
                let mut methods = methods.lock().unwrap_or_else(|e| e.into_inner());
                for (signature, bodies) in implementations {
                    methods.entry(signature).or_default().extend(bodies);
                }
            }
            let descriptors = descriptors(checker, source, &files);
            let mut answers = BTreeMap::new();
            for &(start, end) in spans {
                let answer = match node_at(source, start, end) {
                    Some(node) => {
                        // Use-site types include correlated guards (e.g. discriminants and assertion functions).
                        let call = tsrs_ast::is_call_or_new_expression(node);
                        let access = if call { node.expression() } else { Some(node) };
                        if let Some(access) = access {
                            let member = tsrs_ast::is_property_access_expression(access) || tsrs_ast::is_element_access_expression(access);
                            let receiver = if member { access.expression() } else { Some(access) };
                            if let Some(receiver) = receiver.filter(|n| tsrs_ast::is_identifier(*n))
                                && let Some(end) = receiver.end().source_offset()
                            {
                                let start = tsrs_scanner::get_token_pos_of_node(receiver, source, false);
                                answers.entry((start, end)).or_insert_with(|| fact(checker, receiver, &files, settings));
                            }
                            if call
                                && tsrs_ast::is_element_access_expression(access)
                                && let Some(end) = access.end().source_offset()
                            {
                                answers.entry((start, end)).or_insert_with(|| fact(checker, access, &files, settings));
                            }
                        }
                        let mut answer = fact(checker, node, &files, settings);
                        if let Some(getter) = descriptors.getter(checker, node) {
                            if !answer.callee_candidates.contains(&getter) {
                                answer.callee_candidates.push(getter);
                            }
                            answer.callee = (answer.callee_candidates.len() == 1).then_some(getter);
                        }
                        answer
                    }
                    None => missing(settings),
                };
                answers.insert((start, end), answer);
            }
            *found[index].lock().unwrap_or_else(|e| e.into_inner()) = Some(answers);
        });
        assert!(pooled, "a program tsrs_compiler creates has a checker pool");
        if let Some(results) = lint_results {
            for output in results {
                out.frames.extend(output.into_inner().unwrap_or_else(|e| e.into_inner())?);
            }
        }
        if let Some((lint_sources, raw_errs)) = lint_type_errors {
            for (&(file_id, _), errs) in lint_sources.iter().zip(raw_errs) {
                let map = errs.into_inner().unwrap_or_else(|e| e.into_inner());
                if !map.is_empty() {
                    out.type_errors.insert(program.files[file_id].path.clone(), map);
                }
            }
        }
        for (&(file, _), found) in work.iter().zip(found) {
            if let Some(answers) = found.into_inner().unwrap_or_else(|e| e.into_inner()) {
                out.types.insert(file, Arc::new(answers));
            }
        }
        out.selectors = selectors.into_inner().unwrap_or_else(|e| e.into_inner());
        out.methods = methods.into_inner().unwrap_or_else(|e| e.into_inner());
        Ok(out)
    })?;
    if let Some((checks, _)) = &mut shared {
        checks.append(&batch);
    }
    Ok((batch.link(program), batch))
}

/// The pool must finish and release the program before its worker arenas are dropped.
struct Owner {
    program: &'static tsrs_compiler::Program,
    _loaders: Arc<tsrs_compiler::ProgramRegions>,
}

impl Drop for Owner {
    fn drop(&mut self) {
        // SAFETY: this program is unshared, and no checker handles escape the visit.
        unsafe { tsrs_compiler::free_unshared_program(self.program) };
    }
}

/// Each bare specifier that every file importing it resolves to the same file of the snapshot, to that
/// file: workspace packages and aliases, which the checker would otherwise look for in `node_modules`.
fn aliases(program: &Program, root: &str, group: &[FileId]) -> OrderedMap<String, Option<Vec<String>>> {
    let mut found: BTreeMap<&str, Option<&str>> = BTreeMap::new();
    for &file in group {
        let (facts, resolutions) = (&program.files[file], &program.resolutions[file]);
        for (import, resolution) in facts.imports.iter().zip(resolutions) {
            if import.specifier.starts_with('.') || import.specifier.starts_with('/') {
                continue;
            }
            let target = match resolution {
                Resolution::File(path) => Some(path.as_str()),
                _ => None,
            };
            found.entry(&import.specifier).and_modify(|seen| *seen = seen.filter(|seen| Some(*seen) == target)).or_insert(target);
        }
    }
    found.into_iter().filter_map(|(specifier, target)| Some((specifier.to_string(), Some(vec![format!("{root}/{}", target?)])))).collect()
}

/// Compact fingerprint for a recorded file read, avoiding full-text retention in cached inputs.
#[derive(Clone, Eq)]
pub(super) enum SourceStamp {
    Missing,
    Snapshot(u128),
    Disk { len: u64, mtime: Option<std::time::SystemTime>, hash: u128 },
}

impl PartialEq for SourceStamp {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Missing, Self::Missing) => true,
            (Self::Snapshot(a), Self::Snapshot(b)) => a == b,
            (Self::Disk { len: l1, hash: h1, .. }, Self::Disk { len: l2, hash: h2, .. }) => l1 == l2 && h1 == h2,
            _ => false,
        }
    }
}

/// Only installed package trees can extend a worktree snapshot. A workspace link
/// resolves back into the snapshot, including when a patch has deleted its target.
pub(super) struct SnapshotFs {
    root: String,
    files: Arc<BTreeMap<String, Arc<str>>>,
    synthetic_tsconfig: Option<Arc<str>>,
    installed: Option<String>,
}

impl SnapshotFs {
    pub(super) fn new(
        root: String,
        files: Arc<BTreeMap<String, Arc<str>>>,
        synthetic_tsconfig: Option<Arc<str>>,
        installed: Option<String>,
    ) -> Self {
        Self { root, files, synthetic_tsconfig, installed }
    }

    pub(super) fn resolve<'a>(&self, path: &'a str) -> (std::borrow::Cow<'a, str>, bool) {
        let dependency = |path: &str| {
            self.installed
                .as_ref()
                .and_then(|root| path.strip_prefix(root)?.strip_prefix('/'))
                .is_some_and(|p| p.split('/').any(|s| s == "node_modules") && !p.split('/').any(|s| s == ".."))
        };
        if !dependency(path) {
            return (path.into(), false);
        }
        let real = osvfs::fs().realpath(path);
        let installed = dependency(&real);
        (real.into(), installed)
    }

    fn relative<'a>(&self, path: &'a str) -> Option<&'a str> {
        if self.root.is_empty() { path.strip_prefix('/') } else { path.strip_prefix(&self.root)?.strip_prefix('/') }
    }

    fn snapshot_text(&self, path: &str) -> Option<&Arc<str>> {
        let rel = self.relative(path)?;
        if rel == "tsconfig.json"
            && let Some(tsconfig) = &self.synthetic_tsconfig
        {
            return Some(tsconfig);
        }
        self.files.get(rel)
    }

    fn has_snapshot_files(&self) -> bool {
        !self.files.is_empty() || self.synthetic_tsconfig.is_some()
    }

    fn has_snapshot_children(&self, path: &str) -> bool {
        let norm = tspath::normalize_path(path);
        let norm = norm.trim_end_matches('/');
        if norm == self.root {
            return self.has_snapshot_files();
        }
        if let Some(sub) = self.relative(norm) {
            let prefix = format!("{sub}/");
            return self.files.range(prefix.clone()..).next().is_some_and(|(file, _)| file.starts_with(&prefix));
        }
        self.has_snapshot_files() && self.root.strip_prefix(norm).and_then(|r| r.strip_prefix('/')).is_some()
    }

    fn push_snapshot_entries(&self, path: &str, entries: &mut tsrs_vfs::Entries) {
        let norm = tspath::normalize_path(path);
        let norm = norm.trim_end_matches('/');
        let mut push = |child: &str| match child.split_once('/') {
            Some((dir, _)) => entries.directories.push(dir.into()),
            None => entries.files.push(child.into()),
        };
        if norm == self.root {
            for file in self.files.keys() {
                push(file);
            }
            if self.synthetic_tsconfig.is_some() {
                entries.files.push("tsconfig.json".into());
            }
            return;
        }
        if let Some(sub) = self.relative(norm) {
            let prefix = format!("{sub}/");
            let len = prefix.len();
            for file in self.files.range(prefix.clone()..).map(|(file, _)| file.as_str()).take_while(|file| file.starts_with(&prefix)) {
                push(&file[len..]);
            }
            return;
        }
        if self.has_snapshot_files()
            && let Some(rest) = self.root.strip_prefix(norm).and_then(|r| r.strip_prefix('/'))
            && let Some(dir) = rest.split('/').next()
        {
            entries.directories.push(dir.into());
        }
    }

    /// Read a file for `tsrs` while also returning its compact content stamp.
    pub(super) fn read_file_stamped(&self, path: &str) -> (Option<String>, SourceStamp) {
        let (path, disk) = self.resolve(path);
        if let Some(text) = self.snapshot_text(path.as_ref()) {
            let hash = xxhash_rust::xxh3::xxh3_128(text.as_bytes());
            return (Some(text.to_string()), SourceStamp::Snapshot(hash));
        }
        if !disk {
            return (None, SourceStamp::Missing);
        }
        match osvfs::fs().read_file(&path) {
            Some(text) => {
                let meta = std::fs::metadata(path.as_ref()).ok();
                let len = meta.as_ref().map_or(text.len() as u64, |m| m.len());
                let mtime = meta.and_then(|m| m.modified().ok());
                let hash = xxhash_rust::xxh3::xxh3_128(text.as_bytes());
                (Some(text), SourceStamp::Disk { len, mtime, hash })
            }
            None => (None, SourceStamp::Missing),
        }
    }

    /// Validate a recorded source read without copying snapshot bytes or re-reading settled disk files.
    pub(super) fn source_stamp(&self, path: &str, expected: &SourceStamp) -> SourceStamp {
        let (path, disk) = self.resolve(path);
        if let Some(text) = self.snapshot_text(path.as_ref()) {
            return SourceStamp::Snapshot(xxhash_rust::xxh3::xxh3_128(text.as_bytes()));
        }
        if !disk {
            return SourceStamp::Missing;
        }
        if let SourceStamp::Disk { len, mtime: Some(old_mtime), hash } = expected
            && old_mtime.elapsed().is_ok_and(|age| age >= std::time::Duration::from_secs(2))
            && let Ok(meta) = std::fs::metadata(path.as_ref())
            && meta.is_file()
            && meta.len() == *len
            && meta.modified().ok() == Some(*old_mtime)
        {
            return SourceStamp::Disk { len: *len, mtime: Some(*old_mtime), hash: *hash };
        }
        match osvfs::fs().read_file(&path) {
            Some(text) => {
                let meta = std::fs::metadata(path.as_ref()).ok();
                let len = meta.as_ref().map_or(text.len() as u64, |m| m.len());
                let mtime = meta.and_then(|m| m.modified().ok());
                let hash = xxhash_rust::xxh3::xxh3_128(text.as_bytes());
                SourceStamp::Disk { len, mtime, hash }
            }
            None => SourceStamp::Missing,
        }
    }
}

impl FS for SnapshotFs {
    fn use_case_sensitive_file_names(&self) -> bool {
        osvfs::fs().use_case_sensitive_file_names()
    }
    fn file_exists(&self, path: &str) -> bool {
        let (path, disk) = self.resolve(path);
        self.snapshot_text(path.as_ref()).is_some() || disk && osvfs::fs().file_exists(&path)
    }
    fn read_file(&self, path: &str) -> Option<String> {
        let (path, disk) = self.resolve(path);
        self.snapshot_text(path.as_ref()).map(|text| text.to_string()).or_else(|| if disk { osvfs::fs().read_file(&path) } else { None })
    }
    fn directory_exists(&self, path: &str) -> bool {
        let (path, disk) = self.resolve(path);
        self.has_snapshot_children(&path) || disk && osvfs::fs().directory_exists(&path)
    }
    fn get_accessible_entries(&self, path: &str) -> tsrs_vfs::Entries {
        let (path, disk) = self.resolve(path);
        let mut entries = if disk { osvfs::fs().get_accessible_entries(&path) } else { tsrs_vfs::Entries::default() };
        self.push_snapshot_entries(&path, &mut entries);
        entries.files.sort_unstable();
        entries.files.dedup();
        entries.directories.sort_unstable();
        entries.directories.dedup();
        entries
    }
    fn stat(&self, path: &str) -> Option<tsrs_vfs::FileInfo> {
        let (path, disk) = self.resolve(path);
        if disk {
            return osvfs::fs().stat(&path);
        }
        let text = self.snapshot_text(path.as_ref())?;
        Some(tsrs_vfs::FileInfo {
            name: path.into_owned(),
            size: i64::try_from(text.len()).unwrap_or(i64::MAX),
            mode: tsrs_vfs::FileMode::None,
            mod_time: None,
        })
    }
    fn realpath(&self, path: &str) -> String {
        self.resolve(path).0.into_owned()
    }
    fn write_file(&self, _: &str, _: &str) -> Result<(), String> {
        Err("read-only snapshot".into())
    }
    fn append_file(&self, _: &str, _: &str) -> Result<(), String> {
        Err("read-only snapshot".into())
    }
    fn remove(&self, _: &str) -> Result<(), String> {
        Err("read-only snapshot".into())
    }
    fn chtimes(&self, _: &str, _: std::time::SystemTime, _: std::time::SystemTime) -> Result<(), String> {
        Err("read-only snapshot".into())
    }
}

fn inferred(root: &str, fs: &dyn FS, roots: Vec<String>) -> tsrs_tsoptions::ParsedCommandLine {
    let options = CompilerOptions {
        allow_js: Tristate::True,
        strict: Tristate::True,
        module: ModuleKind::ES_NEXT,
        module_resolution: ModuleResolutionKind::BUNDLER,
        target: ScriptTarget::ES_NEXT,
        jsx: JsxEmit::REACT_JSX,
        allow_importing_ts_extensions: Tristate::True,
        es_module_interop: Tristate::True,
        resolve_json_module: Tristate::True,
        no_emit: Tristate::True,
        ..Default::default()
    };
    tsrs_tsoptions::new_parsed_command_line(
        P::new(options),
        roots,
        Vec::new(),
        tspath::ComparePathsOptions { current_directory: root.into(), use_case_sensitive_file_names: fs.use_case_sensitive_file_names() },
    )
}

/// The outermost node that starts at `start` (after trivia) and ends at `end`.
fn node_at(file: P<SourceFile>, start: u32, end: u32) -> Option<P<Node>> {
    let mut node = tsrs_astnav::get_touching_token(file, start);
    let mut found = None;
    loop {
        let node_end = node.end().source_offset()?;
        if tsrs_scanner::get_token_pos_of_node(node, file, false) != start || node_end > end {
            return found;
        }
        if node_end == end && !tsrs_ast::is_expression_statement(node) {
            found = Some(node);
        }
        node = node.parent()?;
    }
}

/// A method may implement a member inherited through aliases, intersections and generics.
/// Use the checker to identify that declaration, never the spelling of the method alone.
type Implementations = BTreeMap<Position, std::collections::BTreeSet<Position>>;

fn implementations(checker: &mut Checker, source: P<SourceFile>, files: &SourcePositions) -> Implementations {
    let mut out = Implementations::new();
    for &class in source.statements().nodes() {
        if !tsrs_ast::is_class_declaration(class) {
            continue;
        }
        let Some(clauses) = class.as_class_declaration().heritage_clauses() else { continue };
        for &clause in clauses.nodes() {
            for &base in clause.as_heritage_clause().types().nodes() {
                let t = checker.get_type_at_location(base);
                for &member in class.members() {
                    if !tsrs_ast::is_method_declaration(member) || member.body().is_none() {
                        continue;
                    }
                    let Some(name) = member.name().filter(|n| tsrs_ast::is_identifier(*n)) else { continue };
                    let Some(property) = checker.get_property_of_type(t, name.text()) else { continue };
                    let Some(body) = position(member, files) else { continue };
                    for &decl in property.declarations() {
                        if let Some(at) = position(decl, files) {
                            out.entry(at).or_default().insert(body);
                        }
                    }
                }
            }
        }
    }
    out
}

/// A selector called on a store's state is also callable before its first dispatch.
/// Follow the store binding, the registered reducer and the exact projected fields.
type Position = (FileId, u32);
type InitialFields = BTreeMap<Position, (FileId, crate::finding::Span)>;

fn selector_inputs(checker: &mut Checker, source: P<SourceFile>, files: &SourcePositions) -> InitialFields {
    let mut calls = Vec::new();
    let mut pending = source.statements().nodes().to_vec();
    while let Some(node) = pending.pop() {
        if tsrs_ast::is_call_expression(node) {
            calls.push(node);
        }
        pending.extend(node.iter_children());
    }
    let mut stores = HashMap::new();
    for &call in &calls {
        if let Some((id, registrations)) = registered_reducers(checker, call) {
            stores.insert(id, registrations);
        }
    }
    calls
        .into_iter()
        .filter_map(|call| {
            let [arg] = call.arguments() else { return None };
            let state = initializer(checker, *arg)?;
            if !tsrs_ast::is_call_expression(state) {
                return None;
            }
            let method = state.expression().filter(|n| tsrs_ast::is_property_access_expression(*n))?;
            if method.name()?.text() != "getState" {
                return None;
            }
            let store = binding(checker, method.expression()?)?;
            let registrations = stores.get(&store)?;
            let selector = checker.get_resolved_signature(call, None, CheckMode::Normal).declaration()?;
            let field = selector.body().filter(|n| tsrs_ast::is_property_access_expression(*n))?;
            let slice = field.expression().filter(|n| tsrs_ast::is_property_access_expression(*n))?;
            if binding(checker, slice.expression()?)? != binding(checker, selector.parameters().first()?.name()?)? {
                return None;
            }
            let reducer = property(*registrations, slice.name()?.text())?;
            let t = checker.get_type_at_location(reducer);
            let [signature] = checker.get_signatures_of_type(t, SignatureKind::Call) else { return None };
            let value = initial_field(checker, signature.declaration()?, field.name()?.text())?;
            let (file, start) = position(value, files)?;
            let text = tsrs_ast::get_source_file_of_node(value)?.text();
            let span = super::local::LineIndex::new(text).span(start, value.end().source_offset()?);
            Some((position(selector, files)?, (file, span)))
        })
        .collect()
}

fn initializer(checker: &mut Checker, node: P<Node>) -> Option<P<Node>> {
    if !tsrs_ast::is_identifier(node) {
        return Some(node);
    }
    checker.get_symbol_at_location_exported(node)?.value_declaration()?.initializer()
}

fn property(object: P<Node>, name: &str) -> Option<P<Node>> {
    if !tsrs_ast::is_object_literal_expression(object) {
        return None;
    }
    for field in object.iter_children().into_iter().rev() {
        let key = field.name()?;
        if !tsrs_ast::is_identifier(key) && !tsrs_ast::is_string_literal_like(key) {
            return None;
        }
        if key.text() == name {
            return field.initializer();
        }
    }
    None
}

fn redux(checker: &mut Checker, call: P<Node>, name: &str) -> Option<()> {
    if !tsrs_ast::is_call_expression(call) {
        return None;
    }
    let symbol = checker.get_symbol_at_location_exported(call.expression()?)?;
    let [decl] = symbol.declarations() else { return None };
    if !tsrs_ast::is_import_specifier(*decl) {
        return None;
    }
    let specifier = decl.as_import_specifier();
    let source = decl.parent()?.parent()?.parent()?.module_specifier()?;
    (source.text() == "redux" && specifier.property_name().unwrap_or(specifier.name()).text() == name).then_some(())
}

fn registered_reducers(checker: &mut Checker, call: P<Node>) -> Option<(u32, P<Node>)> {
    redux(checker, call, "createStore")?;
    let [combine] = call.arguments() else { return None };
    redux(checker, *combine, "combineReducers")?;
    let parent = call.parent()?;
    let store = if tsrs_ast::is_variable_declaration(parent) {
        parent.name()?
    } else if tsrs_ast::is_binary_expression(parent) && parent.as_binary_expression().operator_token().kind() == tsrs_ast::Kind::EqualsToken
    {
        parent.as_binary_expression().left()
    } else {
        return None;
    };
    Some((binding(checker, store)?, *combine.arguments().first()?))
}

/// On initialization the reducer returns its first parameter's default. An action
/// replaces this field later, so treating the initialized value as permanent is unsound.
fn initial_field(checker: &mut Checker, reducer: P<Node>, key: &str) -> Option<P<Node>> {
    let state = *reducer.parameters().first()?;
    let value = property(initializer(checker, state.initializer()?)?, key)?;
    if value.kind() != tsrs_ast::Kind::NullKeyword {
        return None;
    }
    let [branch, fallback] = reducer.body()?.statements() else { return None };
    if !tsrs_ast::is_if_statement(*branch)
        || !tsrs_ast::is_return_statement(*fallback)
        || binding(checker, fallback.expression()?)? != binding(checker, state.name()?)?
    {
        return None;
    }
    let condition = branch.as_if_statement().expression();
    if !tsrs_ast::is_binary_expression(condition)
        || condition.as_binary_expression().operator_token().kind() != tsrs_ast::Kind::EqualsEqualsEqualsToken
    {
        return None;
    }
    let update = branch.as_if_statement().then_statement();
    let update = if tsrs_ast::is_block(update) { *update.statements().first()? } else { update };
    if !tsrs_ast::is_return_statement(update) {
        return None;
    }
    property(update.expression()?, key)?;
    Some(value)
}

/// A descriptor's function runs with the receiver as `this`, even when the function is anonymous.
#[derive(Default)]
struct Descriptors {
    receivers: HashMap<u32, u32>,
    getters: HashMap<(u32, String), (FileId, u32)>,
}

fn binding(checker: &mut Checker, node: P<Node>) -> Option<u32> {
    checker.get_symbol_at_location_exported(node)?.value_declaration()?.end().source_offset()
}

fn descriptors(checker: &mut Checker, file: P<SourceFile>, files: &SourcePositions) -> Descriptors {
    let mut out = Descriptors::default();
    for &statement in file.statements().nodes() {
        if !tsrs_ast::is_expression_statement(statement) {
            continue;
        }
        let Some(call) = statement.expression().filter(|n| tsrs_ast::is_call_expression(*n)) else { continue };
        let Some(callee) = call.expression().filter(|n| tsrs_ast::is_property_access_expression(*n)) else { continue };
        let Some(method) = callee.name() else { continue };
        let Some(owner) = callee.expression() else { continue };
        let (receiver, key, getter) = match (method.text(), call.arguments()) {
            ("__defineGetter__", [key, getter]) => (owner, *key, *getter),
            ("defineProperty", [receiver, key, descriptor])
                if tsrs_ast::is_identifier(owner) && owner.text() == "Object" && tsrs_ast::is_object_literal_expression(*descriptor) =>
            {
                let Some(getter) =
                    descriptor.iter_children().into_iter().find(|child| child.name().is_some_and(|name| name.text() == "get"))
                else {
                    continue;
                };
                (*receiver, *key, getter.initializer().unwrap_or(getter))
            }
            _ => continue,
        };
        if !tsrs_ast::is_string_literal_like(key) || !tsrs_ast::is_function_like(getter) {
            continue;
        }
        if let Some(id) = binding(checker, receiver)
            && let Some(at) = position(getter, files)
        {
            if let Some(end) = getter.end().source_offset() {
                out.receivers.insert(end, id);
            }
            out.getters.insert((id, key.text().to_string()), at);
        }
    }
    out
}

impl Descriptors {
    fn getter(&self, checker: &mut Checker, node: P<Node>) -> Option<(FileId, u32)> {
        if self.getters.is_empty() || !tsrs_ast::is_property_access_expression(node) {
            return None;
        }
        let object = node.expression()?;
        let id = if object.kind() == tsrs_ast::Kind::ThisKeyword {
            let mut parent = node.parent()?;
            while !tsrs_ast::is_function_like(parent) {
                parent = parent.parent()?;
            }
            *self.receivers.get(&parent.end().source_offset()?)?
        } else {
            binding(checker, object)?
        };
        self.getters.get(&(id, node.name()?.text().to_string())).copied()
    }
}

fn missing(config: &Arc<Config>) -> TypeEvidence {
    TypeEvidence {
        is_unknown: true,
        config: Arc::clone(config),
        completeness: Completeness::MissingNode,
        reason: Some("no matching expression in the checker program"),
        ..TypeEvidence::default()
    }
}

fn describe(checker: &mut Checker, t: P<Type>) -> (P<Type>, Nullability) {
    let parts: &[P<Type>] = if t.flags().intersects(TypeFlags::Union) { t.types() } else { std::slice::from_ref(&t) };
    let null = parts.iter().any(|p| p.flags().intersects(TypeFlags::Null));
    let undefined = parts.iter().any(|p| p.flags().intersects(TypeFlags::Undefined | TypeFlags::Void));
    let only_nullish = parts.iter().all(|p| p.flags().intersects(TypeFlags::Null | TypeFlags::Undefined | TypeFlags::Void));
    let solid =
        if only_nullish || t.flags().intersects(TypeFlags::Any | TypeFlags::Unknown) { t } else { checker.get_non_nullable_type(t) };
    (
        solid,
        match (null, undefined) {
            (false, false) => Nullability::NonNull,
            (true, false) => Nullability::NullOnly,
            (false, true) => Nullability::MaybeUndefined,
            (true, true) => Nullability::Nullable,
        },
    )
}

fn fact(checker: &mut Checker, node: P<Node>, files: &SourcePositions, config: &Arc<Config>) -> TypeEvidence {
    let t = checker.get_type_at_location(node);
    // The short-circuit edge has its own block. The live edge keeps genuine optional fields.
    let t = if tsrs_ast::is_optional_chain(node) && !tsrs_ast::is_outermost_optional_chain(node) {
        checker.get_non_optional_type(t)
    } else {
        t
    };
    let flags = t.flags();
    let (solid, nullability) = describe(checker, t);
    let narrowed = tag(checker, solid);
    let symbol = if tsrs_ast::is_property_access_expression(node) {
        node.name().and_then(|name| checker.get_symbol_at_location_exported(name))
    } else if tsrs_ast::is_identifier(node) || tsrs_ast::is_parameter_declaration(node) {
        checker.get_symbol_at_location_exported(node).or_else(|| node.symbol())
    } else {
        None
    };
    let declared = symbol.map(|symbol| {
        let declared = checker.get_type_of_symbol_exported(symbol);
        if declared == t {
            (narrowed, nullability)
        } else {
            let (ty, nullability) = describe(checker, declared);
            (tag(checker, ty), nullability)
        }
    });
    let tuple_bounds = solid.is_tuple_type().then(|| {
        let tuple = solid.target().expect("tuple target").as_tuple_type();
        let open = tuple.combined_flags().intersects(ElementFlags::Variable);
        TupleBounds { required: tuple.min_length() as u32, maximum: (!open).then_some(tuple.fixed_length() as u32) }
    });
    let stored_undefined = narrowed == TyTag::Map
        && solid.object_flags().intersects(ObjectFlags::Reference)
        && checker
            .get_type_arguments_exported(solid)
            .get(1)
            .is_some_and(|&item| matches!(describe(checker, item).1, Nullability::MaybeUndefined | Nullability::Nullable));
    let indexed = stored_undefined
        || tuple_bounds.map_or_else(
            || checker.is_array_type(solid) || !checker.get_index_infos_of_type(solid).is_empty(),
            |b| b.maximum != Some(b.required),
        );
    let (completeness, reason) = if flags.intersects(TypeFlags::Any) {
        (Completeness::Any, Some("any supplies no constraint"))
    } else if flags.intersects(TypeFlags::Unknown) {
        (Completeness::Unknown, Some("unknown requires a runtime check"))
    } else if flags.intersects(TypeFlags::Never) {
        (Completeness::Unreachable, Some("the checker inferred never"))
    } else if matches!(
        node.kind(),
        tsrs_ast::Kind::AsExpression | tsrs_ast::Kind::TypeAssertionExpression | tsrs_ast::Kind::NonNullExpression
    ) {
        (Completeness::Assertion, Some("type asserted by the caller"))
    } else {
        (Completeness::Known, None)
    };
    let mut callee_candidates = vec![];
    let mut bodies = Vec::new();
    let mut add = |declaration| {
        if let Some(at) = position(declaration, files)
            && !callee_candidates.contains(&at)
        {
            callee_candidates.push(at);
            if tsrs_ast::is_function_like(declaration) && declaration.body().is_some() {
                bodies.push(at);
            }
        }
    };
    let mut open = false;
    let mut declaration = symbol.and_then(|s| s.value_declaration());
    if tsrs_ast::is_call_or_new_expression(node) {
        let signature = checker.get_resolved_signature(node, None, CheckMode::Normal);
        if signature.composite().is_some()
            && let Some(expr) = node.expression()
        {
            open = true;
            let callee = checker.get_type_at_location(expr);
            let kind = if tsrs_ast::is_new_expression(node) { SignatureKind::Construct } else { SignatureKind::Call };
            if callee.flags().intersects(TypeFlags::Union) {
                for &arm in callee.types() {
                    for sig in checker.get_signatures_of_type(arm, kind) {
                        if let Some(declaration) = sig.declaration() {
                            add(declaration);
                        }
                    }
                }
            }
        }
        declaration = signature.declaration();
        if let Some(declaration) = declaration {
            add(declaration);
            if let Some(symbol) = declaration.symbol() {
                for &candidate in symbol.declarations() {
                    if candidate.kind() == declaration.kind() && candidate.body().is_some() {
                        add(candidate);
                    }
                }
            }
        }
    } else if let Some(symbol) = symbol {
        for &declaration in symbol.declarations() {
            if tsrs_ast::is_get_accessor_declaration(declaration) {
                add(declaration);
            }
        }
    }
    // A type's contract belongs to its declaration. Formatting structural types here
    // also includes unrelated nested members and allocates their entire display text.
    let name = solid.alias().and_then(|alias| alias.symbol()).or_else(|| solid.symbol()).map_or("", |symbol| symbol.name());
    TypeEvidence {
        declared,
        tag: narrowed,
        declaration: declaration.and_then(|n| position(n, files)),
        bundled: declaration.and_then(tsrs_ast::get_source_file_of_node).is_some_and(|s| bundled::is_bundled(s.file_name())),
        optional_call: tsrs_ast::is_call_expression(node) && node.question_dot_token().is_some(),
        initial_state: None,
        nullability,
        is_any: completeness == Completeness::Any,
        is_unknown: completeness == Completeness::Unknown,
        is_never: completeness == Completeness::Unreachable,
        tuple: tuple_bounds.map(|b| b.required),
        callee: match (open, bodies.as_slice(), callee_candidates.as_slice()) {
            (false, [body], _) => Some(*body),
            (false, [], [decl]) => Some(*decl),
            _ => None,
        },
        index_element_nullable: completeness == Completeness::Known && indexed,
        tuple_bounds,
        literals: literals(checker, solid),
        callee_candidates,
        config: Arc::clone(config),
        completeness,
        reason,
        is_contract_mutable: ["Builder", "Context", "State", "Mutable", "Request", "Response"].iter().any(|w| name.contains(w)),
    }
}

/// The members of a literal type or a union of literals; none when a member is not a literal.
fn literals(checker: &Checker, t: P<Type>) -> Vec<Literal> {
    let parts: &[P<Type>] = if t.flags().intersects(TypeFlags::Union) { t.types() } else { std::slice::from_ref(&t) };
    let literal = |part: P<Type>| {
        if part.flags().intersects(TypeFlags::BooleanLiteral) {
            return Some(Literal::Bool(part == checker.get_true_type()));
        }
        if !part.flags().intersects(TypeFlags::StringLiteral | TypeFlags::NumberLiteral | TypeFlags::BigIntLiteral) {
            return None;
        }
        Some(match part.as_literal_type().value()? {
            LiteralValue::String(text) => Literal::String(text.into()),
            LiteralValue::Number(number) => Literal::Number(number.0),
            LiteralValue::BigInt(big) => Literal::BigInt(big.to_string()),
            LiteralValue::Boolean(on) => Literal::Bool(on),
        })
    };
    parts.iter().map(|&part| literal(part)).collect::<Option<_>>().unwrap_or_default()
}

#[derive(Default)]
struct SourcePositions {
    ids: HashMap<String, FileId>,
    functions: HashMap<Position, u32>,
}

fn position(declaration: P<Node>, files: &SourcePositions) -> Option<(FileId, u32)> {
    let source = tsrs_ast::get_source_file_of_node(declaration)?;
    let file = *files.ids.get(source.file_name())?;
    // Class and object methods have a name in TypeScript's span. Oxc starts the
    // function at its parameters. Both spans end at the same closing brace.
    if (tsrs_ast::is_method_declaration(declaration) || tsrs_ast::is_get_accessor_declaration(declaration))
        && declaration.body().is_some()
        && let Some(&start) = files.functions.get(&(file, declaration.end().source_offset()?))
    {
        return Some((file, start));
    }
    Some((file, tsrs_scanner::get_token_pos_of_node(declaration, source, false)))
}

/// The tag of a type without `null` and `undefined`; `Unknown` for a union of several tags, an
/// interface, or an object type the platform does not name.
fn tag(checker: &mut Checker, t: P<Type>) -> TyTag {
    let flags = t.flags();
    if flags.intersects(TypeFlags::Union) {
        let mut tags = t.types().iter().map(|p| tag(checker, *p));
        let first = tags.next().unwrap_or_default();
        return if tags.all(|t| t == first) { first } else { TyTag::Unknown };
    }
    let primitive = [
        (TypeFlags::StringLike, TyTag::String),
        (TypeFlags::NumberLike, TyTag::Number),
        (TypeFlags::BigIntLike, TyTag::BigInt),
        (TypeFlags::BooleanLike, TyTag::Bool),
        (TypeFlags::ESSymbolLike, TyTag::Symbol),
        (TypeFlags::VoidLike, TyTag::Undefined),
        (TypeFlags::Null, TyTag::Null),
    ];
    if let Some((_, tag)) = primitive.iter().find(|(f, _)| flags.intersects(*f)) {
        return *tag;
    }
    if checker.is_array_type(t) || t.is_tuple_type() {
        return TyTag::Array;
    }
    if !flags.intersects(TypeFlags::Object) {
        return TyTag::Unknown;
    }
    let symbol = t.symbol().map_or("", |symbol| symbol.name());
    let object = t.object_flags() | t.target().map_or(ObjectFlags::empty(), |target| target.object_flags());
    match () {
        () if matches!(symbol, "Map" | "ReadonlyMap" | "WeakMap") => TyTag::Map,
        () if matches!(symbol, "Set" | "ReadonlySet" | "WeakSet") => TyTag::Set,
        () if symbol == "WeakRef" => TyTag::WeakRef,
        () if symbol == "RegExp" => TyTag::Regex,
        () if symbol == "Date" => TyTag::Date,
        () if symbol.ends_with("Error") => TyTag::Error,
        () if checker.get_promised_type_of_promise(t).is_some() => TyTag::Promise,
        () if [SignatureKind::Call, SignatureKind::Construct]
            .into_iter()
            .any(|kind| !checker.get_signatures_of_type(t, kind).is_empty()) =>
        {
            TyTag::Function
        }
        () if object.intersects(ObjectFlags::Class) => TyTag::OtherObject,
        () if object.intersects(ObjectFlags::Anonymous | ObjectFlags::Mapped | ObjectFlags::ObjectLiteral) => TyTag::PlainObject,
        () => TyTag::Unknown,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn constraints_keep_their_declaration_and_reason() {
        let source = "export function read(x:string|null,row:[1,2?],opaque:any){if(!x)return;return [x,row,opaque]}";
        let program = crate::flow::interp::tests::program(source);
        let span = |word: &str| {
            let at = source.rfind(word).unwrap() as u32;
            (at, at + word.len() as u32)
        };
        let answers = evidence(&program, &Queries::from([(0, ["x", "row", "opaque"].map(span).to_vec())])).unwrap();
        let answer = |word: &str| &answers[&0][&span(word)];
        assert_eq!(answer("x").declared, Some((TyTag::String, Nullability::NullOnly)));
        assert_eq!(answer("x").nullability, Nullability::NonNull);
        assert!(answer("x").config.strict_null_checks);
        assert_eq!(answer("row").tuple_bounds, Some(TupleBounds { required: 1, maximum: Some(2) }));
        assert!(answer("row").index_element_nullable);
        assert_eq!(answer("opaque").completeness, Completeness::Any);
        assert!(answer("opaque").reason.is_some());
    }

    #[test]
    fn both_checkers_read_only_the_snapshot_and_its_installed_packages() {
        use crate::config::{Filters, Policy};
        use crate::snapshot::Snapshot;
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir_all(root.join("src")).unwrap();
        std::fs::create_dir_all(root.join("node_modules/library")).unwrap();
        let loose = r#"{"compilerOptions":{"strict":false}}"#;
        let strict = r#"{"compilerOptions":{"strict":true}}"#;
        let declaration = "export declare function read(): Promise<string>;";
        std::fs::write(root.join("src/new.d.ts"), declaration).unwrap();
        std::fs::write(root.join("node_modules/library/index.d.ts"), declaration).unwrap();
        std::fs::write(root.join("src/tsconfig.json"), loose).unwrap();
        let source = "import {read} from './new'; export function f(x:string|null){read();return x.trim()}";
        let analyze = |files: &[(&str, &str)], historical: bool| {
            let mut snapshot = Snapshot::from_texts(files);
            snapshot.root = Some(root.to_path_buf());
            snapshot.rev = historical.then(|| "before".into());
            let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
            let (program, findings) = crate::program::build(&snapshot, &policy).unwrap();
            let facts = program.files.iter().find(|f| f.path.as_str() == "src/app.ts").unwrap();
            let contents = snapshot.text(&facts.path).unwrap();
            let at = contents.find("read()").unwrap() as u32;
            let evidence = &facts.oracle_types[&(at, at + 6)];
            let floated = findings.iter().any(|f| f.rule.name() == "floating-promise");
            (evidence.tag, evidence.config.strict_null_checks, floated)
        };
        for historical in [true, false] {
            for inputs in [vec![("src/app.ts", source)], vec![("src/app.ts", source), ("src/tsconfig.json", strict)]] {
                assert_eq!(analyze(&inputs, historical), (TyTag::Unknown, true, false));
            }
        }
        let present = [("src/app.ts", source), ("src/new.d.ts", declaration), ("src/tsconfig.json", strict)];
        assert_eq!(analyze(&present, true), (TyTag::Promise, true, true));
        let installed = source.replace("./new", "library");
        assert_eq!(analyze(&[("src/app.ts", &installed)], false), (TyTag::Promise, true, true));
        assert_eq!(analyze(&[("src/app.ts", &installed)], true), (TyTag::Unknown, true, false));
    }

    #[test]
    fn dispatch_preserves_alternatives_without_choosing_an_arbitrary_body() {
        let source = "function one(x:string){return 1} function two(y:string){return 2} export function run(f: typeof one | typeof two){return f('a')}";
        let program = crate::flow::interp::tests::program(source);
        let at = source.find("f('a')").unwrap() as u32;
        let answer = &program.files[0].oracle_types[&(at, at + 6)];
        assert_eq!(answer.callee_candidates.len(), 2, "{answer:?}");
        assert_eq!(answer.callee, None);
    }
}

#[cfg(test)]
mod shared_project_tests {
    use super::*;
    use crate::config::{Filters, Policy};
    use crate::model::RepoPath;
    use crate::snapshot::Snapshot;

    #[test]
    fn lint_and_oracle_sharing_matches_independent_checkers() {
        let snapshot = Snapshot::from_texts(&[
            ("tsconfig.json", r#"{"compilerOptions":{"strict":true,"target":"esnext","moduleResolution":"bundler","module":"esnext"}}"#),
            ("lib.ts", "export async function fetchId(){return 1}\n"),
            ("index.ts", "import { fetchId } from './lib'\nfetchId()\nexport async function read(){ fetchId(); return await fetchId() }\n"),
            ("types.d.ts", "export declare const name: string\n"),
        ]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let (program, raw) = crate::program::build(&snapshot, &policy).unwrap();
        let file = program.file(&RepoPath::new("index.ts")).unwrap();
        let calls = &program.files[file].oracle_types;
        let source = snapshot.text(&RepoPath::new("index.ts")).unwrap();
        let call = source.find("fetchId()").unwrap() as u32;
        assert!(calls.contains_key(&(call, call + 9)), "module-level calls need the same evidence as function calls");
        for (f, facts) in types(&program, &crate::flow::report::oracle_queries(&program)).unwrap() {
            assert_eq!(*program.files[f].oracle_types, facts);
        }
        let mut separate = typecheck::Checks::schedule(&program, &policy);
        separate.separate(&program, None).unwrap();
        let messages = |items: &[crate::finding::Finding]| {
            items
                .iter()
                .filter(|f| matches!(f.rule.rule().run, crate::rules::Run::TypeAware(_)))
                .map(|f| (f.key(), f.span, f.message.clone()))
                .collect::<Vec<_>>()
        };
        let expected = messages(&separate.finish(&program).unwrap());
        assert!(!expected.is_empty());
        assert_eq!(messages(&raw), expected);
    }

    fn type_aware(items: &[crate::finding::Finding]) -> Vec<(String, String, crate::finding::Span, String, u64, String)> {
        items
            .iter()
            .filter(|f| matches!(f.rule.rule().run, crate::rules::Run::TypeAware(_)))
            .map(|f| (f.rule.name().to_string(), f.path.to_string(), f.span, f.anchor.clone(), f.content, f.message.clone()))
            .collect()
    }

    fn assert_matches_cold(
        rebuilt: &Program,
        rebuilt_raw: &[crate::finding::Finding],
        cold: &Program,
        cold_raw: &[crate::finding::Finding],
    ) {
        assert_eq!(rebuilt.files.len(), cold.files.len());
        for (got, want) in rebuilt.files.iter().zip(&cold.files) {
            assert_eq!(got.path, want.path);
            assert_eq!(*got.oracle_types, *want.oracle_types, "oracle mismatch for {}", got.path);
        }
        assert_eq!(type_aware(rebuilt_raw), type_aware(cold_raw));
    }

    #[test]
    fn adding_or_deleting_files_in_package_a_reuses_package_b_with_remapped_ordinals() {
        let tsconfig = r#"{"compilerOptions":{"strict":true,"target":"esnext","moduleResolution":"bundler","module":"esnext"}}"#;
        let base_snapshot = Snapshot::from_texts(&[
            ("pkg-a/tsconfig.json", tsconfig),
            ("pkg-a/a.ts", "export function alpha(x: string | null) { return x ?? 'a' }\n"),
            ("pkg-b/tsconfig.json", tsconfig),
            (
                "pkg-b/helper.ts",
                "export async function fetchItem(id: string): Promise<string> { return id }\nexport function greet(name: string) { return name ?? 'guest' }\n",
            ),
            (
                "pkg-b/use.ts",
                "import { fetchItem, greet } from './helper'\nexport function run(id: string, bad: any) { const s: string = bad; fetchItem(id); return greet(s) }\n",
            ),
        ]);
        let filters = Filters { strict: false, only: &[], ignore: &[], allow: None };
        let policy = Policy::load(&base_snapshot, &filters).unwrap();
        let (base, _) = crate::program::build(&base_snapshot, &policy).unwrap();
        let pkg_a_key = Some("/repo/pkg-a/tsconfig.json".to_string());
        let pkg_b_key = Some("/repo/pkg-b/tsconfig.json".to_string());
        let pkg_a_base = Arc::clone(&base.checker.oracle.projects[&pkg_a_key]);
        let pkg_b_base = Arc::clone(&base.checker.oracle.projects[&pkg_b_key]);
        let helper_base_id = base.file(&RepoPath::new("pkg-b/helper.ts")).unwrap();

        let added_path = RepoPath::new("pkg-a/added.ts");
        let add_changes =
            BTreeMap::from([(added_path.clone(), Some(Arc::<str>::from("export async function extra() { return 1 }\nextra()\n")))]);
        let add_snapshot = base_snapshot.with_changes(&add_changes).unwrap();
        let add_changed = BTreeSet::from([added_path.clone()]);
        let (rebuilt_add, raw_add) = crate::program::rebuild(&base, &add_snapshot, &policy, &add_changed).unwrap();
        let (cold_add, cold_raw_add) = crate::program::build(&add_snapshot, &policy).unwrap();

        let helper_add_id = rebuilt_add.file(&RepoPath::new("pkg-b/helper.ts")).unwrap();
        assert_ne!(helper_add_id, helper_base_id, "adding pkg-a/added.ts must shift pkg-b ordinals");
        assert!(
            Arc::ptr_eq(&pkg_b_base, &rebuilt_add.checker.oracle.projects[&pkg_b_key]),
            "Package B must hit the saved cache without recompiling"
        );
        assert!(
            !Arc::ptr_eq(&pkg_a_base, &rebuilt_add.checker.oracle.projects[&pkg_a_key]),
            "Package A must recompile when a file is added to it"
        );
        assert_matches_cold(&rebuilt_add, &raw_add, &cold_add, &cold_raw_add);

        let use_file = rebuilt_add.file(&RepoPath::new("pkg-b/use.ts")).unwrap();
        let use_text = add_snapshot.text(&RepoPath::new("pkg-b/use.ts")).unwrap();
        let call_at = use_text.find("fetchItem(id)").unwrap() as u32;
        let call_ev = &rebuilt_add.files[use_file].oracle_types[&(call_at, call_at + 13)];
        assert_eq!(call_ev.callee.map(|(f, _)| f), Some(helper_add_id));

        let del_changes = BTreeMap::from([(added_path.clone(), None)]);
        let del_snapshot = add_snapshot.with_changes(&del_changes).unwrap();
        let (rebuilt_del, raw_del) = crate::program::rebuild(&rebuilt_add, &del_snapshot, &policy, &add_changed).unwrap();
        let (cold_del, cold_raw_del) = crate::program::build(&del_snapshot, &policy).unwrap();

        assert_eq!(rebuilt_del.file(&RepoPath::new("pkg-b/helper.ts")).unwrap(), helper_base_id);
        assert!(
            Arc::ptr_eq(&pkg_b_base, &rebuilt_del.checker.oracle.projects[&pkg_b_key]),
            "Package B must still hit the saved cache after deleting a file in Package A"
        );
        assert_matches_cold(&rebuilt_del, &raw_del, &cold_del, &cold_raw_del);
    }

    #[test]
    fn mixed_configured_and_unconfigured_files_share_configured_projects_once() {
        let tsconfig = r#"{"compilerOptions":{"strict":true,"target":"esnext","moduleResolution":"bundler","module":"esnext"}}"#;
        let snapshot = Snapshot::from_texts(&[
            ("pkg-a/tsconfig.json", tsconfig),
            (
                "pkg-a/a.ts",
                "export async function save() { return 1 }\nexport function run(name: string) { save(); return name ?? 'fallback' }\n",
            ),
            ("pkg-b/tsconfig.json", tsconfig),
            ("pkg-b/b.ts", "export function leak(x: any): string { return x }\n"),
            (
                "standalone.ts",
                "export async function ping() { return 1 }\nexport function check(xs: string[]) { ping(); if (xs[0] === undefined) return ''; return xs[0] }\n",
            ),
        ]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let (program, raw) = crate::program::build(&snapshot, &policy).unwrap();

        let lint_keys: Vec<_> = program.checker.lint.projects.keys().cloned().collect();
        assert_eq!(
            lint_keys,
            vec![Some("/repo/tsconfig.json".to_string())],
            "configured tsconfig projects must not compile a second time in the lint batch"
        );
        assert!(program.checker.oracle.projects.contains_key(&Some("/repo/pkg-a/tsconfig.json".to_string())));
        assert!(program.checker.oracle.projects.contains_key(&Some("/repo/pkg-b/tsconfig.json".to_string())));
        assert!(program.checker.oracle.projects.contains_key(&None));

        for (file, facts) in types(&program, &crate::flow::report::oracle_queries(&program)).unwrap() {
            assert_eq!(*program.files[file].oracle_types, facts, "oracle mismatch for {}", program.files[file].path);
        }

        let mut separate = typecheck::Checks::schedule(&program, &policy);
        separate.separate(&program, None).unwrap();
        let expected = type_aware(&separate.finish(&program).unwrap());
        let actual = type_aware(&raw);
        assert_eq!(actual, expected);

        assert!(actual.iter().any(|(r, p, ..)| r == "unnecessary-condition" && p == "pkg-a/a.ts"));
        assert!(actual.iter().any(|(r, p, ..)| r == "floating-promise" && p == "pkg-a/a.ts"));
        assert!(actual.iter().any(|(r, p, ..)| r == "unsafe-any-leak" && p == "pkg-b/b.ts"));
        assert!(actual.iter().any(|(r, p, ..)| r == "floating-promise" && p == "standalone.ts"));
        assert!(!actual.iter().any(|(r, p, ..)| r == "unnecessary-condition" && p == "standalone.ts"));
    }

    #[test]
    fn editing_package_b_tsconfig_invalidates_only_package_b() {
        let strict = r#"{"compilerOptions":{"strict":true,"target":"esnext","moduleResolution":"bundler","module":"esnext"}}"#;
        let loose = r#"{"compilerOptions":{"strict":false,"target":"esnext","moduleResolution":"bundler","module":"esnext"}}"#;
        let base_snapshot = Snapshot::from_texts(&[
            ("pkg-a/tsconfig.json", strict),
            ("pkg-a/a.ts", "export function alpha(x: string | null) { return x ?? 'a' }\n"),
            ("pkg-b/tsconfig.json", strict),
            ("pkg-b/b.ts", "export function greet({ name = 'you' }: { name: string }) { return name }\n"),
        ]);
        let policy = Policy::load(&base_snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let (base, _) = crate::program::build(&base_snapshot, &policy).unwrap();
        let pkg_a_key = Some("/repo/pkg-a/tsconfig.json".to_string());
        let pkg_b_key = Some("/repo/pkg-b/tsconfig.json".to_string());
        let pkg_a_base = Arc::clone(&base.checker.oracle.projects[&pkg_a_key]);
        let pkg_b_base = Arc::clone(&base.checker.oracle.projects[&pkg_b_key]);

        let cfg_b = RepoPath::new("pkg-b/tsconfig.json");
        let next_snapshot = base_snapshot.with_changes(&BTreeMap::from([(cfg_b.clone(), Some(Arc::<str>::from(loose)))])).unwrap();
        let (rebuilt, raw) = crate::program::rebuild(&base, &next_snapshot, &policy, &BTreeSet::from([cfg_b])).unwrap();
        let (cold, cold_raw) = crate::program::build(&next_snapshot, &policy).unwrap();

        assert!(Arc::ptr_eq(&pkg_a_base, &rebuilt.checker.oracle.projects[&pkg_a_key]));
        assert!(!Arc::ptr_eq(&pkg_b_base, &rebuilt.checker.oracle.projects[&pkg_b_key]));
        assert_matches_cold(&rebuilt, &raw, &cold, &cold_raw);
        assert!(!type_aware(&raw).iter().any(|(r, p, ..)| r == "useless-default-assignment" && p == "pkg-b/b.ts"));
    }
}
