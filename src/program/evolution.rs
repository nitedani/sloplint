//! The lineage of each head declaration through the history window: what each commit added to it
//! and removed from it.

#[path = "evolution_cache.rs"]
mod evolution_cache;

use crate::config::Policy;
use crate::correspondence::{self, Identity};
use crate::finding::Span;
use crate::front::{self, FilePolicy};
use crate::history::History;
use crate::model::{DecisionKind, Delta, Evolution, FileFacts, FileKind, JsxRuntime, Lineage, Program, RepoPath, Step, Subject, TypeKind};
use crate::snapshot;
use crate::workspace::Workspace;
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// A file joins the pass once this many commits of the window changed it.
const MIN_TOUCHES: usize = 3;
/// Commits changing more files than this are sweeps: their revisions are read, but they are no step.
const BULK: usize = 30;

pub fn trace(program: &Program, policy: &Policy, previous: Option<&Program>) -> Evolution {
    let cache_dir = program.snapshot.root.as_deref().and_then(evolution_cache::cache_dir);
    trace_with_cache(program, policy, previous, cache_dir.as_deref())
}

fn trace_with_cache(program: &Program, policy: &Policy, previous: Option<&Program>, cache_dir: Option<&Path>) -> Evolution {
    let history = &program.snapshot.history;
    let Some(root) = program.snapshot.root.as_deref() else { return Evolution::default() };
    let by_path = index_history(history);
    let mut revisions: Vec<(usize, Vec<Revision>)> = program
        .files
        .iter()
        .enumerate()
        .filter(|(_, f)| f.kind == FileKind::Source && f.parsed)
        .map(|(file, f)| (file, revisions(&by_path, history, &f.path)))
        .filter(|(_, revs)| revs.iter().filter(|r| !is_bulk(history, r.commit)).count() >= MIN_TOUCHES)
        .collect();
    if revisions.is_empty() {
        return Evolution { lineages: vec![Vec::new(); program.files.len()], ..Evolution::default() };
    }
    if let Some(prev) = previous
        && program.snapshot.root == prev.snapshot.root
        && same_history(history, &prev.snapshot.history)
        && same_tracked_paths(program, prev, &revisions, &by_path, history)
    {
        let mut lineages = vec![Vec::new(); program.files.len()];
        let mut dirty = Vec::new();
        for (file, revs) in revisions {
            let path = &program.files[file].path;
            let reusable = prev.file(path).is_some_and(|old_file| {
                std::ptr::eq(&*prev.files[old_file], &*program.files[file])
                    && revs.iter().all(|r| pkg_flags(&program.workspace, &r.path) == pkg_flags(&prev.workspace, &r.path))
            });
            if reusable {
                let old_file = prev.file(path).unwrap();
                lineages[file] = prev.evolution.lineages[old_file].clone();
            } else {
                dirty.push((file, revs));
            }
        }
        if !dirty.is_empty() {
            let (parsed, _) = read_and_parse(root, program, policy, &dirty, cache_dir);
            let computed: Vec<(usize, Vec<Lineage>)> = dirty
                .par_iter()
                .map(|(file, revs)| {
                    let chain: Vec<(usize, Option<&Reduced>)> = revs.iter().map(|r| (r.commit, parsed.get(r.blob.as_str()))).collect();
                    (*file, lineages_of(history, &program.files[*file], &chain))
                })
                .collect();
            for (file, items) in computed {
                lineages[file] = items;
            }
        }
        return Evolution { lineages, blobs_read: prev.evolution.blobs_read, blobs_skipped: prev.evolution.blobs_skipped };
    }
    revisions.sort_by_key(|(file, revs)| (std::cmp::Reverse(revs.len()), *file));
    let result_fp = cache_dir.and_then(|_| evolution_cache::result_fingerprint(program, &revisions));
    if let (Some(dir), Some(fp)) = (cache_dir, result_fp)
        && let Some(cached) = evolution_cache::load_result_from_dir(dir, root, program.snapshot.rev.as_deref(), fp, program.files.len())
    {
        return cached;
    }
    let (parsed, (blobs_read, blobs_skipped)) = read_and_parse(root, program, policy, &revisions, cache_dir);
    let mut lineages = vec![Vec::new(); program.files.len()];
    let computed: Vec<(usize, Vec<Lineage>)> = revisions
        .par_iter()
        .map(|(file, revs)| {
            let chain: Vec<(usize, Option<&Reduced>)> = revs.iter().map(|r| (r.commit, parsed.get(r.blob.as_str()))).collect();
            (*file, lineages_of(history, &program.files[*file], &chain))
        })
        .collect();
    for (file, items) in computed {
        lineages[file] = items;
    }
    let evolution = Evolution { lineages, blobs_read, blobs_skipped };
    if let (Some(dir), Some(fp)) = (cache_dir, result_fp) {
        evolution_cache::store_result_to_dir(dir, root, program.snapshot.rev.as_deref(), fp, &evolution);
    }
    evolution
}

fn read_and_parse<'a>(
    root: &Path,
    program: &Program,
    policy: &Policy,
    revisions: &'a [(usize, Vec<Revision>)],
    cache_dir: Option<&Path>,
) -> (BTreeMap<&'a str, Reduced>, (usize, usize)) {
    let mut wanted: Vec<(&'a str, &'a RepoPath)> = Vec::new();
    let mut seen = BTreeSet::new();
    for rev in revisions.iter().flat_map(|(_, revs)| revs) {
        if seen.insert(rev.blob.as_str()) {
            wanted.push((rev.blob.as_str(), &rev.path));
        }
    }
    if wanted.is_empty() {
        return (BTreeMap::new(), (0, 0));
    }
    let mut blob_store = cache_dir.map(|dir| evolution_cache::load_blobs_from_dir(dir, root)).unwrap_or_default();
    let mut active_keys = BTreeSet::new();
    let mut hit_summaries: Vec<(&'a str, &evolution_cache::BlobSummary)> = Vec::new();
    let mut misses: Vec<(&'a str, &'a RepoPath, JsxRuntime, bool, evolution_cache::BlobKey)> = Vec::new();
    let mut blobs_read = 0usize;
    let mut blobs_skipped = 0usize;

    for &(blob, path) in &wanted {
        let (jsx, released) = pkg_flags(&program.workspace, path);
        let key = evolution_cache::BlobKey::new(blob, path, jsx, released);
        if cache_dir.is_some() {
            active_keys.insert(key.clone());
        }
        if let Some(entry) = blob_store.get(&key) {
            blobs_read += 1;
            if let Some(summary) = entry {
                hit_summaries.push((blob, summary));
            }
        } else {
            misses.push((blob, path, jsx, released, key));
        }
    }

    let mut parsed: BTreeMap<&'a str, Reduced> = hit_summaries.par_iter().map(|&(blob, summary)| (blob, summary.to_reduced())).collect();

    if !misses.is_empty() {
        let objects: Vec<String> = misses.iter().map(|(blob, ..)| (*blob).to_string()).collect();
        let texts = snapshot::read_blobs(root, &objects);
        // Each revision is reduced to its declarations at once, so the pass never holds every revision's facts.
        let newly_parsed: Vec<(&'a str, evolution_cache::BlobKey, Option<Option<evolution_cache::BlobSummary>>)> = misses
            .par_iter()
            .map(|(blob, path, jsx, released, key)| {
                let Some(text) = texts.get(*blob) else {
                    return (*blob, key.clone(), None);
                };
                let facts =
                    front::facts(path, text, &FilePolicy { kind: FileKind::Source, jsx: *jsx, released: *released, bin: false, policy });
                (*blob, key.clone(), Some(facts.as_ref().map(evolution_cache::BlobSummary::of)))
            })
            .collect();
        let mut store_dirty = false;
        for (blob, key, entry) in newly_parsed {
            match entry {
                None => blobs_skipped += 1,
                Some(summary_opt) => {
                    blobs_read += 1;
                    if let Some(ref summary) = summary_opt {
                        parsed.insert(blob, summary.to_reduced());
                    }
                    if cache_dir.is_some() {
                        blob_store.insert(key, summary_opt);
                        store_dirty = true;
                    }
                }
            }
        }
        if store_dirty && let Some(dir) = cache_dir {
            evolution_cache::store_blobs_to_dir(dir, root, &blob_store, &active_keys);
        }
    }
    (parsed, (blobs_read, blobs_skipped))
}

fn pkg_flags(workspace: &Workspace, path: &RepoPath) -> (JsxRuntime, bool) {
    let package = workspace.package_of(path);
    (package.map_or(JsxRuntime::Unknown, |p| p.jsx), package.is_some_and(|p| p.released()))
}

fn same_history(a: &History, b: &History) -> bool {
    a.state == b.state
        && a.commits.len() == b.commits.len()
        && a.commits.iter().zip(&b.commits).all(|(ca, cb)| {
            ca.sha == cb.sha
                && ca.changes.len() == cb.changes.len()
                && ca
                    .changes
                    .iter()
                    .zip(&cb.changes)
                    .all(|(xa, xb)| xa.path == xb.path && xa.blob == xb.blob && xa.renamed_from == xb.renamed_from)
        })
}

fn same_tracked_paths(
    program: &Program,
    prev: &Program,
    current: &[(usize, Vec<Revision>)],
    by_path: &BTreeMap<&RepoPath, Vec<(usize, usize)>>,
    history: &History,
) -> bool {
    let mut current_paths = BTreeSet::new();
    for &(file, _) in current {
        let path = &program.files[file].path;
        let Some(old) = prev.file(path) else { return false };
        if prev.files[old].kind != FileKind::Source || !prev.files[old].parsed {
            return false;
        }
        current_paths.insert(path);
    }
    for old_f in prev.files.iter().filter(|f| f.kind == FileKind::Source && f.parsed) {
        if current_paths.contains(&old_f.path) {
            continue;
        }
        if revisions(by_path, history, &old_f.path).iter().filter(|r| !is_bulk(history, r.commit)).count() >= MIN_TOUCHES {
            return false;
        }
    }
    true
}

/// Index each path's history commits newest-first in O(Commits * Changes).
fn index_history(history: &History) -> BTreeMap<&RepoPath, Vec<(usize, usize)>> {
    let mut by_path: BTreeMap<&RepoPath, Vec<(usize, usize)>> = BTreeMap::new();
    for (commit, c) in history.commits.iter().enumerate() {
        for (idx, ch) in c.changes.iter().enumerate() {
            let entry = by_path.entry(&ch.path).or_default();
            if entry.last().is_none_or(|&(last_commit, _)| last_commit != commit) {
                entry.push((commit, idx));
            }
        }
    }
    by_path
}

/// One revision of a file: the commit that wrote it, newest first, under the path it had then.
struct Revision {
    commit: usize,
    blob: String,
    path: RepoPath,
}

fn is_bulk(history: &History, commit: usize) -> bool {
    history.commits[commit].changes.len() > BULK
}

/// The revisions of `path` in the window, newest first, following renames back to where the file
/// started or was last deleted.
fn revisions(by_path: &BTreeMap<&RepoPath, Vec<(usize, usize)>>, history: &History, path: &RepoPath) -> Vec<Revision> {
    let mut current = path;
    let mut next_commit = 0usize;
    let mut out = Vec::new();
    while let Some(entries) = by_path.get(current) {
        let pos = entries.partition_point(|&(c, _)| c < next_commit);
        let Some(&(commit, idx)) = entries.get(pos) else { break };
        let change = &history.commits[commit].changes[idx];
        let Some(blob) = &change.blob else { break };
        out.push(Revision { commit, blob: blob.clone(), path: current.clone() });
        next_commit = commit + 1;
        if let Some(from) = &change.renamed_from {
            current = from;
        }
    }
    out
}

/// A declaration's identity within a file: its kind and anchor.
type Key = (u8, String);

/// What one revision of a declaration holds, each list sorted; where it stands is no part of it.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
struct State {
    decisions: Vec<(DecisionKind, u64)>,
    cells: Vec<String>,
    members: Vec<(String, bool)>,
    params: Vec<String>,
    elements: Vec<u64>,
    statements: u32,
    cognitive: u32,
}

/// Per declaration: what it holds, where it stands, and the function it is, by index.
type Subjects = BTreeMap<Key, (State, Span, Option<usize>)>;

/// One revision of a file: its declarations, and its functions as `correspondence` pairs them.
struct Reduced {
    subjects: Subjects,
    functions: Vec<Identity>,
}

impl Reduced {
    fn of(facts: &FileFacts) -> Self {
        Reduced { subjects: subjects(facts), functions: correspondence::identities(&facts.functions) }
    }

    /// The key in `older`, an earlier revision, of declaration `key` of this one; `to_older` holds
    /// the function of `older` each function of this one continues.
    fn follow(&self, key: &Key, to_older: &[Option<usize>], older: &Reduced) -> Option<Key> {
        let (_, _, function) = self.subjects.get(key)?;
        let Some(function) = function else { return older.subjects.contains_key(key).then(|| key.clone()) };
        let was = to_older[*function]?;
        let next = (key.0, older.functions[was].anchor().to_string());
        (older.subjects.get(&next)?.2 == Some(was)).then_some(next)
    }

    /// Per function of this revision, the function of `older` it continues.
    fn to_older(&self, older: &Reduced) -> Vec<Option<usize>> {
        let mut out = vec![None; self.functions.len()];
        for (was, is) in correspondence::functions(&older.functions, &self.functions) {
            out[is] = Some(was);
        }
        out
    }
}

const FUNCTION: u8 = 0;
const COMPONENT: u8 = 1;
const CLASS: u8 = 2;
const MODULE: u8 = 3;
const TYPE: u8 = 4;

fn subject(key: &Key) -> Subject {
    let name = key.1.clone();
    match key.0 {
        FUNCTION => Subject::Function(name),
        COMPONENT => Subject::Component(name),
        CLASS => Subject::Class(name),
        MODULE => Subject::Module,
        _ => Subject::Type(name),
    }
}

/// Every declaration of one revision whose anchor names it alone.
fn subjects(facts: &FileFacts) -> Subjects {
    let mut out: BTreeMap<Key, Option<(State, Span, Option<usize>)>> = BTreeMap::new();
    let mut put = |key: Key, state: State, span: Span, function: Option<usize>| {
        out.entry(key).and_modify(|s| *s = None).or_insert(Some((state, span, function)));
    };
    let functions = &facts.functions;
    for (i, function) in functions.iter().enumerate() {
        // A function owns its anchor; anonymous callbacks inside it share the anchor and run as part of it.
        if function.parent.is_some_and(|p| functions[p].anchor == function.anchor) {
            continue;
        }
        let mut decisions: Vec<(DecisionKind, u64)> =
            facts.decisions.iter().filter(|d| d.anchor == function.anchor).map(|d| (d.kind, d.hash)).collect();
        decisions.sort();
        let mut elements: Vec<u64> = function.elements.iter().map(|e| e.hash).collect();
        elements.sort();
        let mut params: Vec<String> = function.params.iter().filter_map(|p| p.name.clone()).collect();
        params.sort();
        let (statements, cognitive) = (function.statements, function.cognitive);
        if let Some(component) = facts.components.iter().find(|c| c.function == i) {
            let cells = sorted(component.cells.iter().map(|c| c.name.clone()));
            put((COMPONENT, function.anchor.clone()), State { cells, statements, cognitive, ..State::default() }, function.span, Some(i));
        }
        let state = State { decisions, params, elements, statements, cognitive, ..State::default() };
        put((FUNCTION, function.anchor.clone()), state, function.span, Some(i));
    }
    for class in &facts.class_states {
        put((CLASS, class.anchor.clone()), State { cells: sorted(class.fields.iter().cloned()), ..State::default() }, class.span, None);
    }
    if let Some(first) = facts.module_state_slots.first() {
        let cells = sorted(facts.module_state_slots.iter().map(|s| s.name.clone()));
        put((MODULE, String::new()), State { cells, ..State::default() }, first.span, None);
    }
    for decl in facts.types.iter().filter(|t| !matches!(t.kind, TypeKind::Class { .. })) {
        let mut members: Vec<(String, bool)> = decl.fields.iter().map(|f| (f.name.clone(), f.optional)).collect();
        members.extend(decl.members.iter().filter(|m| !decl.fields.iter().any(|f| &f.name == *m)).map(|m| (m.clone(), false)));
        members.sort();
        put((TYPE, decl.anchor.clone()), State { members, ..State::default() }, decl.span, None);
    }
    out.into_iter().filter_map(|(key, state)| Some((key, state?))).collect()
}

fn sorted(items: impl Iterator<Item = String>) -> Vec<String> {
    let mut items: Vec<String> = items.collect();
    items.sort();
    items.dedup();
    items
}

/// The lineages of `head`'s declarations through `chain`, the file's revisions newest first, each
/// function followed through its renames. A lineage ends, going back, at the commit that created the
/// declaration, at a revision that cannot be read, or at the window's start: the creating commit is
/// never a step.
fn lineages_of(history: &History, head: &FileFacts, chain: &[(usize, Option<&Reduced>)]) -> Vec<Lineage> {
    let Some((_, Some(newest))) = chain.first() else { return Vec::new() };
    let at_head = Reduced::of(head);
    let to_newest = at_head.to_older(newest);
    let mut back: Vec<Vec<Option<usize>>> = Vec::new();
    for pair in chain.windows(2) {
        let ((_, Some(after)), (_, Some(before))) = (&pair[0], &pair[1]) else { break };
        back.push(after.to_older(before));
    }
    let mut out = Vec::new();
    for (head_key, (_, span, _)) in &at_head.subjects {
        let Some(mut key) = at_head.follow(head_key, &to_newest, newest) else { continue };
        let mut steps = Vec::new();
        for (pair, to_older) in chain.windows(2).zip(&back) {
            let ((commit, Some(after)), (_, Some(before))) = (&pair[0], &pair[1]) else { break };
            let Some(was) = after.follow(&key, to_older, before) else { break };
            let (now, then) = (&after.subjects[&key].0, &before.subjects[&was].0);
            if now != then && !is_bulk(history, *commit) {
                steps.push(step(*commit, then, now));
            }
            key = was;
        }
        if !steps.is_empty() {
            out.push(Lineage { subject: subject(head_key), span: *span, steps });
        }
    }
    out
}

fn step(commit: usize, before: &State, after: &State) -> Step {
    let replaced = minus(&before.elements, &after.elements).len();
    let turnover = (replaced * 100).checked_div(before.elements.len()).unwrap_or(0).min(100) as u8;
    Step {
        commit,
        added: Delta {
            cells: minus(&after.cells, &before.cells),
            decisions: minus(&after.decisions, &before.decisions),
            members: minus(&after.members, &before.members),
        },
        removed: Delta {
            cells: minus(&before.cells, &after.cells),
            decisions: minus(&before.decisions, &after.decisions),
            members: minus(&before.members, &after.members),
        },
        statements: after.statements,
        turnover,
    }
}

/// The items of sorted `a` that sorted `b` lacks, counting repeats.
fn minus<T: Ord + Clone>(a: &[T], b: &[T]) -> Vec<T> {
    let mut out = Vec::new();
    let mut j = 0;
    for item in a {
        while j < b.len() && b[j] < *item {
            j += 1;
        }
        if j < b.len() && b[j] == *item {
            j += 1;
        } else {
            out.push(item.clone());
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use crate::history::{Change, Commit, History, HistoryState};
    use crate::model::RepoPath;

    #[test]
    fn minus_counts_repeats() {
        assert_eq!(super::minus(&[1, 1, 2, 3], &[1, 3, 4]), [1, 2]);
        assert_eq!(super::minus::<u8>(&[], &[1]), Vec::<u8>::new());
    }

    #[test]
    fn indexed_revisions_follow_renames_and_stop_at_deletion() {
        let change = |path: &str, blob: Option<&str>, renamed_from: Option<&str>| Change {
            path: RepoPath::new(path),
            blob: blob.map(str::to_owned),
            renamed_from: renamed_from.map(RepoPath::new),
        };
        let history = History {
            state: HistoryState::Complete,
            commits: vec![
                Commit { sha: "c0".into(), subject: "edit".into(), time: 4, changes: vec![change("b.ts", Some("b0"), None)] },
                Commit { sha: "c1".into(), subject: "rename".into(), time: 3, changes: vec![change("b.ts", Some("b1"), Some("a.ts"))] },
                Commit { sha: "c2".into(), subject: "old".into(), time: 2, changes: vec![change("a.ts", Some("a2"), None)] },
                Commit { sha: "c3".into(), subject: "delete".into(), time: 1, changes: vec![change("a.ts", None, None)] },
                Commit { sha: "c4".into(), subject: "before delete".into(), time: 0, changes: vec![change("a.ts", Some("a4"), None)] },
            ],
        };
        let index = super::index_history(&history);
        let revs = super::revisions(&index, &history, &RepoPath::new("b.ts"));
        let got: Vec<_> = revs.iter().map(|r| (r.commit, r.blob.as_str(), r.path.as_str())).collect();
        assert_eq!(got, [(0, "b0", "b.ts"), (1, "b1", "b.ts"), (2, "a2", "a.ts")]);
    }
}
