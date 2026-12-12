//! Files that commit after commit patches, where the patches left marks in the code.

use super::{Category, Lane, Priority, Rule, Run, lexicon};
use crate::finding::{Finding, Span, Witness};
use crate::history::Commit;
use crate::model::{FileKind, Program, RepoPath};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "patch-pileup",
    summary: "A file that commit after commit patches (fixes, reverts, workarounds) and that carries the marks: high cognitive complexity, or two or more guards, workarounds, swallowed errors and casts",
    help: "map the module's invariants, identify piled-up patches and fallbacks, and consolidate them into one cohesive mechanism instead of adding another patch",
    profile: None,
    priority: Priority::P2,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Findings(run),
    rewitness: None,
};

/// Rules whose findings mark code that was patched instead of designed.
const SCARS: &[&str] = &[
    "alibi-comment",
    "cognitive-complexity",
    "compat-shim",
    "double-cast",
    "overlapping-cleanup",
    "rollback-array",
    "silent-guard",
    "stacked-retry",
    "swallowed-error",
    "ts-ignore",
    "workaround-without-link",
    "wrapper-registry",
];
const COMPLEX: u32 = 15;
const SHOWN_COMMITS: usize = 5;

fn run(program: &Program, findings: &[Finding], out: &mut Vec<Finding>) {
    let mut touched: BTreeMap<&RepoPath, Vec<&Commit>> = BTreeMap::new();
    for commit in &program.snapshot.history.commits {
        for path in commit.paths() {
            touched.entry(path).or_default().push(commit);
        }
    }
    let mut scars: BTreeMap<&RepoPath, usize> = BTreeMap::new();
    for finding in findings.iter().filter(|f| SCARS.contains(&f.rule.name())) {
        *scars.entry(&finding.path).or_default() += 1;
    }
    for facts in program.files.iter().filter(|f| f.kind == FileKind::Source) {
        let Some(commits) = touched.get(&facts.path) else { continue };
        let patches: Vec<&Commit> = commits.iter().copied().filter(|c| lexicon::patches(&c.subject)).collect();
        let on_branch = commits.iter().filter(|c| c.branch).count();
        let piled_up = patches.len() >= 5 || commits.len() >= 7 && patches.len() * 2 >= commits.len() || on_branch >= 4;
        let complexity = facts.functions.iter().map(|f| f.cognitive).max().unwrap_or(0);
        let scars = scars.get(&facts.path).copied().unwrap_or(0);
        if !piled_up || complexity < COMPLEX && scars < 2 {
            continue;
        }
        let message = format!(
            "{} of the {} recent commits to this file patch it, and it carries {scars} marks of patching (cognitive complexity up to {complexity})",
            patches.len(),
            commits.len()
        );
        let mut finding = Finding::at_file(&RULE, &facts.path, message);
        finding.measure = patches.len().max(1) as u32;
        let start = Span { start: 0, end: 0, line: 1, column: 1 };
        for commit in patches.iter().take(SHOWN_COMMITS) {
            let note = format!("{} {}", &commit.sha[..commit.sha.len().min(7)], commit.subject);
            finding.witness.push(Witness { path: facts.path.clone(), span: start, note });
        }
        out.push(finding);
    }
}
