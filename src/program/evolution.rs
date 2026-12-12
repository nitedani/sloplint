//! The lineage of each head declaration through the history window: what each commit added to it
//! and removed from it.

use crate::config::Policy;
use crate::finding::Span;
use crate::front::{self, FilePolicy};
use crate::history::History;
use crate::model::{DecisionKind, Delta, Evolution, FileFacts, FileKind, JsxRuntime, Lineage, Program, RepoPath, Step, Subject, TypeKind};
use crate::snapshot;
use rayon::prelude::*;
use std::collections::{BTreeMap, BTreeSet};

/// A file joins the pass once this many commits of the window changed it.
const MIN_TOUCHES: usize = 3;
/// Commits changing more files than this are sweeps: their revisions are read, but they are no step.
const BULK: usize = 30;

pub fn trace(program: &Program, policy: &Policy) -> Evolution {
    let history = &program.snapshot.history;
    let Some(root) = program.snapshot.root.as_deref() else { return Evolution::default() };
    let mut revisions: Vec<(usize, Vec<Revision>)> = program
        .files
        .iter()
        .enumerate()
        .filter(|(_, f)| f.kind == FileKind::Source && f.parsed)
        .map(|(file, f)| (file, revisions(history, &f.path)))
        .filter(|(_, revs)| revs.iter().filter(|r| !is_bulk(history, r.commit)).count() >= MIN_TOUCHES)
        .collect();
    if revisions.is_empty() {
        return Evolution { lineages: vec![Vec::new(); program.files.len()], ..Evolution::default() };
    }
    // The most changed files first, each newest first: a budget cut keeps the most recent history.
    revisions.sort_by_key(|(file, revs)| (std::cmp::Reverse(revs.len()), *file));
    let mut wanted: Vec<(&str, &RepoPath)> = Vec::new();
    let mut seen = BTreeSet::new();
    for rev in revisions.iter().flat_map(|(_, revs)| revs) {
        if seen.insert(rev.blob.as_str()) {
            wanted.push((rev.blob.as_str(), &rev.path));
        }
    }
    let objects: Vec<String> = wanted.iter().map(|(blob, _)| blob.to_string()).collect();
    let texts = snapshot::read_blobs(root, &objects);
    // Each revision is reduced to its declarations at once, so the pass never holds every revision's facts.
    let parsed: BTreeMap<&str, Subjects> = wanted
        .par_iter()
        .filter_map(|(blob, path)| {
            let text = texts.get(*blob)?;
            let package = program.workspace.package_of(path);
            let jsx = package.map_or(JsxRuntime::Unknown, |p| p.jsx);
            let released = package.is_some_and(|p| p.released());
            let facts = front::facts(path, text, &FilePolicy { kind: FileKind::Source, jsx, released, policy })?;
            Some((*blob, subjects(&facts)))
        })
        .collect();
    let mut lineages = vec![Vec::new(); program.files.len()];
    for (file, revs) in &revisions {
        let chain: Vec<(usize, Option<&Subjects>)> = revs.iter().map(|r| (r.commit, parsed.get(r.blob.as_str()))).collect();
        lineages[*file] = lineages_of(history, &program.files[*file], &chain);
    }
    Evolution { lineages, blobs_read: texts.len(), blobs_skipped: wanted.len() - texts.len() }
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
fn revisions(history: &History, path: &RepoPath) -> Vec<Revision> {
    let mut current = path.clone();
    let mut out = Vec::new();
    for (commit, c) in history.commits.iter().enumerate() {
        let Some(change) = c.changes.iter().find(|ch| ch.path == current) else { continue };
        let Some(blob) = &change.blob else { break };
        out.push(Revision { commit, blob: blob.clone(), path: current.clone() });
        if let Some(from) = &change.renamed_from {
            current = from.clone();
        }
    }
    out
}

/// A declaration's identity within a file: its kind and anchor.
type Key = (u8, String);

/// What one revision of a declaration holds, each list sorted; where it stands is no part of it.
#[derive(PartialEq, Default)]
struct State {
    decisions: Vec<(DecisionKind, u64)>,
    cells: Vec<String>,
    members: Vec<(String, bool)>,
    params: Vec<String>,
    elements: Vec<u64>,
    statements: u32,
    cognitive: u32,
}

type Subjects = BTreeMap<Key, (State, Span)>;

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
    let mut out: BTreeMap<Key, Option<(State, Span)>> = BTreeMap::new();
    let mut put = |key: Key, state: State, span: Span| {
        out.entry(key).and_modify(|s| *s = None).or_insert(Some((state, span)));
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
            put((COMPONENT, function.anchor.clone()), State { cells, statements, cognitive, ..State::default() }, function.span);
        }
        let state = State { decisions, params, elements, statements, cognitive, ..State::default() };
        put((FUNCTION, function.anchor.clone()), state, function.span);
    }
    for class in &facts.class_states {
        put((CLASS, class.anchor.clone()), State { cells: sorted(class.fields.iter().cloned()), ..State::default() }, class.span);
    }
    if let Some(first) = facts.module_state_slots.first() {
        let cells = sorted(facts.module_state_slots.iter().map(|s| s.name.clone()));
        put((MODULE, String::new()), State { cells, ..State::default() }, first.span);
    }
    for decl in facts.types.iter().filter(|t| !matches!(t.kind, TypeKind::Class { .. })) {
        let mut members: Vec<(String, bool)> = decl.fields.iter().map(|f| (f.name.clone(), f.optional)).collect();
        members.extend(decl.members.iter().filter(|m| !decl.fields.iter().any(|f| &f.name == *m)).map(|m| (m.clone(), false)));
        members.sort();
        put((TYPE, decl.anchor.clone()), State { members, ..State::default() }, decl.span);
    }
    out.into_iter().filter_map(|(key, state)| Some((key, state?))).collect()
}

fn sorted(items: impl Iterator<Item = String>) -> Vec<String> {
    let mut items: Vec<String> = items.collect();
    items.sort();
    items.dedup();
    items
}

/// The lineages of `head`'s declarations through `chain`, the file's revisions newest first. A
/// lineage ends, going back, at the commit that created the declaration, at a revision that cannot
/// be read, or at the window's start: the creating commit is never a step.
fn lineages_of(history: &History, head: &FileFacts, chain: &[(usize, Option<&Subjects>)]) -> Vec<Lineage> {
    let Some((_, Some(newest))) = chain.first() else { return Vec::new() };
    let at_head = subjects(head);
    let mut out = Vec::new();
    for (key, (_, span)) in &at_head {
        if !newest.contains_key(key) {
            continue;
        }
        let mut steps = Vec::new();
        for pair in chain.windows(2) {
            let ((commit, Some(after)), (_, Some(before))) = (&pair[0], &pair[1]) else { break };
            let (Some((after, _)), Some((before, _))) = (after.get(key), before.get(key)) else { break };
            if after != before && !is_bulk(history, *commit) {
                steps.push(step(*commit, before, after));
            }
        }
        if !steps.is_empty() {
            out.push(Lineage { subject: subject(key), span: *span, steps });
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
            params: minus(&after.params, &before.params),
        },
        removed: Delta {
            cells: minus(&before.cells, &after.cells),
            decisions: minus(&before.decisions, &after.decisions),
            members: minus(&before.members, &after.members),
            params: minus(&before.params, &after.params),
        },
        statements: after.statements,
        cognitive: after.cognitive,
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
    #[test]
    fn minus_counts_repeats() {
        assert_eq!(super::minus(&[1, 1, 2, 3], &[1, 3, 4]), [1, 2]);
        assert_eq!(super::minus::<u8>(&[], &[1]), Vec::<u8>::new());
    }
}
