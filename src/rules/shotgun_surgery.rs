use super::patch_pileup::short;
use super::temporal_coupling::kept_in_step;
use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Span, Witness};
use crate::history::Commit;
use crate::model::{ExportSource, FileFacts, FileKind, Program, RepoPath};
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "shotgun-surgery",
    summary: "Four or more files in two or more directories that change together in four or more commits",
    help: "move the knowledge they share into one module, so the next change of this kind touches one place",
    profile: None,
    priority: Priority::P3,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

const COMMITS: usize = 4;
const FILES: usize = 4;
const DIRECTORIES: usize = 2;
/// Of the group's files, the share in percent each counted commit must change.
const COVER: usize = 75;
const SHOWN_COMMITS: usize = 5;

fn run(program: &Program, out: &mut Vec<Finding>) {
    let production: BTreeSet<&RepoPath> =
        program.files.iter().filter(|f| f.kind == FileKind::Source && !is_barrel(f)).map(|f| &f.path).collect();
    let commits: Vec<(&Commit, BTreeSet<&RepoPath>)> = program
        .snapshot
        .history
        .commits
        .iter()
        .filter(|c| !c.is_sweep())
        .map(|c| (c, c.paths().filter_map(|p| production.get(p).copied()).collect()))
        .collect();
    let mut pairs: BTreeMap<(&RepoPath, &RepoPath), usize> = BTreeMap::new();
    for (_, files) in &commits {
        let files: Vec<&RepoPath> = files.iter().copied().collect();
        for (i, a) in files.iter().enumerate() {
            for b in &files[i + 1..] {
                *pairs.entry((a, b)).or_default() += 1;
            }
        }
    }
    let mut seeds: Vec<((&RepoPath, &RepoPath), usize)> =
        pairs.into_iter().filter(|((a, b), n)| *n >= COMMITS && !kept_in_step(program, a, b)).collect();
    seeds.sort_by_key(|(pair, n)| (std::cmp::Reverse(*n), *pair));
    let mut grouped: BTreeSet<&RepoPath> = BTreeSet::new();
    for ((a, b), _) in seeds {
        if grouped.contains(a) && grouped.contains(b) {
            continue;
        }
        let group = grow(program, &commits, vec![a, b]);
        let counted = counted(&commits, &group);
        let directories: BTreeSet<&str> = group.iter().map(|p| p.as_str().rsplit_once('/').map_or("", |(d, _)| d)).collect();
        if group.len() < FILES || directories.len() < DIRECTORIES || counted.len() < COMMITS {
            continue;
        }
        grouped.extend(group.iter().copied());
        out.push(finding(&group, &counted));
    }
}

/// `group` grown by each file that keeps four or more commits changing three quarters of it, the
/// files most often changed with it first.
fn grow<'p>(program: &Program, commits: &[(&Commit, BTreeSet<&'p RepoPath>)], mut group: Vec<&'p RepoPath>) -> Vec<&'p RepoPath> {
    let mut near: BTreeMap<&RepoPath, usize> = BTreeMap::new();
    for (_, files) in commits.iter().filter(|(_, files)| group.iter().all(|g| files.contains(g))) {
        for file in files.iter().filter(|f| !group.contains(f)) {
            *near.entry(file).or_default() += 1;
        }
    }
    let mut candidates: Vec<(&RepoPath, usize)> = near.into_iter().collect();
    candidates.sort_by_key(|(path, n)| (std::cmp::Reverse(*n), *path));
    for (candidate, _) in candidates {
        if group.iter().any(|g| kept_in_step(program, g, candidate)) {
            continue;
        }
        group.push(candidate);
        if counted(commits, &group).len() < COMMITS {
            group.pop();
        }
    }
    group.sort();
    group
}

/// The commits that change three quarters or more of `group`.
fn counted<'c>(commits: &[(&'c Commit, BTreeSet<&RepoPath>)], group: &[&RepoPath]) -> Vec<&'c Commit> {
    let needed = (group.len() * COVER).div_ceil(100);
    commits.iter().filter(|(_, files)| group.iter().filter(|g| files.contains(*g)).count() >= needed).map(|(c, _)| *c).collect()
}

fn finding(group: &[&RepoPath], commits: &[&Commit]) -> Finding {
    let touches = |p: &RepoPath| commits.iter().filter(|c| c.paths().any(|q| q == p)).count();
    let at = *group.iter().max_by_key(|p| (touches(p), std::cmp::Reverse(**p))).expect("a group holds files");
    let message = format!(
        "this file and {} others in {} commits change together: one kind of change keeps touching all of them",
        group.len() - 1,
        commits.len()
    );
    let mut finding = Finding::at_file(&RULE, at, message);
    let names: Vec<&str> = group.iter().map(|p| p.as_str()).collect();
    finding.content = xxhash_rust::xxh3::xxh3_64(names.join("\n").as_bytes());
    finding.measure = group.len() as u32;
    let start = Span { start: 0, end: 0, line: 1, column: 1 };
    for path in group.iter().filter(|p| **p != at) {
        finding.witness.push(Witness { path: (*path).clone(), span: start, note: "changes with it".to_string() });
    }
    for commit in commits.iter().take(SHOWN_COMMITS) {
        let note = format!("{} {}", short(commit), commit.subject);
        finding.witness.push(Witness { path: at.clone(), span: start, note });
    }
    finding
}

/// An `index.*` that only re-exports: it changes with whatever it re-exports.
fn is_barrel(facts: &FileFacts) -> bool {
    facts.path.file_name().starts_with("index.")
        && facts.functions.is_empty()
        && (!facts.stars.is_empty() || !facts.exports.is_empty())
        && facts.exports.iter().all(|e| !matches!(e.source, ExportSource::Local { .. }))
}
