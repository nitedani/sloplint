use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Span, Witness};
use crate::history::Commit;
use crate::model::{FileKind, Program, RepoPath};
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "temporal-coupling",
    summary: "Two files with no import between them that change in the same commits most of the time",
    help: "find the contract they share and give it one home both import, or merge them",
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

const SHARED: usize = 5;
const SHOWN_COMMITS: usize = 3;
/// Name parts that mark one file of a set kept in step on purpose, one per platform.
const PLATFORMS: &[&str] = &["client", "server", "browser", "node", "web", "native", "ios", "android", "edge", "worker", "rsc", "ssr"];

fn run(program: &Program, out: &mut Vec<Finding>) {
    let production: BTreeSet<&RepoPath> = program.files.iter().filter(|f| f.kind == FileKind::Source).map(|f| &f.path).collect();
    let mut touches: BTreeMap<&RepoPath, usize> = BTreeMap::new();
    let mut together: BTreeMap<(&RepoPath, &RepoPath), Vec<&Commit>> = BTreeMap::new();
    for commit in program.snapshot.history.commits.iter().filter(|c| !c.is_sweep()) {
        let files: Vec<&RepoPath> = commit.paths().filter(|p| production.contains(p)).collect::<BTreeSet<_>>().into_iter().collect();
        for (i, a) in files.iter().enumerate() {
            *touches.entry(a).or_default() += 1;
            for b in &files[i + 1..] {
                together.entry((a, b)).or_default().push(commit);
            }
        }
    }
    for ((a, b), commits) in together {
        let most = touches[a].max(touches[b]);
        if commits.len() < SHARED || commits.len() * 10 < most * 7 || linked(program, a, b) || kept_in_step(program, a, b) {
            continue;
        }
        let same_package = program.workspace.package_of(a).map(|p| &p.dir) == program.workspace.package_of(b).map(|p| &p.dir);
        if !same_package {
            continue;
        }
        let message = format!(
            "this file and `{b}` changed together in {} of the {most} commits to either, with no import between them",
            commits.len()
        );
        let mut finding = Finding::at_file(&RULE, a, message);
        finding.content = xxhash_rust::xxh3::xxh3_64(format!("{a}\n{b}").as_bytes());
        let start = Span { start: 0, end: 0, line: 1, column: 1 };
        finding.witness.push(Witness { path: b.clone(), span: start, note: "the other file".to_string() });
        for commit in commits.iter().take(SHOWN_COMMITS) {
            let note = format!("{} {}", &commit.sha[..commit.sha.len().min(7)], commit.subject);
            finding.witness.push(Witness { path: a.clone(), span: start, note });
        }
        out.push(finding);
    }
}

/// Whether either file imports the other, at runtime or for types.
fn linked(program: &Program, a: &RepoPath, b: &RepoPath) -> bool {
    let id = |path| program.file(path).expect("a production file is in the program");
    program.imports.imports(id(a), id(b)) || program.imports.imports(id(b), id(a))
}

/// Files kept in step by design: `x.client.ts` and `x.server.ts`, `a/x.ts` and `b/x.ts`, or
/// siblings exporting the same names, like one locale table per language.
pub fn kept_in_step(program: &Program, a: &RepoPath, b: &RepoPath) -> bool {
    let stem = |p: &RepoPath| -> String { p.file_name().split('.').filter(|part| !PLATFORMS.contains(part)).take(1).collect() };
    let dir = |p: &RepoPath| p.as_str().rsplit_once('/').map_or("", |(dir, _)| dir).to_string();
    let names = |p: &RepoPath| -> BTreeSet<&str> {
        program
            .file(p)
            .map_or_else(BTreeSet::new, |f| program.files[f].exports.iter().filter(|e| !e.type_only).map(|e| e.name.as_str()).collect())
    };
    stem(a) == stem(b) || dir(a) == dir(b) && !names(a).is_empty() && names(a) == names(b)
}
