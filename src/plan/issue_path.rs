//! Share only the two closed, already-correct walks in a package.
use super::{Edit, Generator, Move, MoveKind, PlanCx, Proof, Step, syntax};
use crate::front::rewrite::issue_path::synthesize;
use crate::model::{FileId, PathSource};
use std::collections::BTreeMap;

pub struct ConsolidateIssuePath;

impl Generator for ConsolidateIssuePath {
    fn seeds(&self, cx: &PlanCx) -> Vec<Move> {
        let mut packages: BTreeMap<_, Vec<FileId>> = BTreeMap::new();
        for (file, facts) in cx.program.files.iter().enumerate() {
            if !facts.issue_paths.is_empty() {
                let package = cx.program.workspace.package_of(&facts.path).map(|p| &p.dir);
                packages.entry(package).or_default().push(file);
            }
        }
        packages.values().take_while(|_| !cx.budget.expired()).filter_map(|files| candidate(cx, files)).collect()
    }
}

fn candidate(cx: &PlanCx, files: &[FileId]) -> Option<Move> {
    let &[a, b] = files else { return None };
    let program = cx.program;
    let [first] = program.files[a].issue_paths.as_slice() else { return None };
    let [second] = program.files[b].issue_paths.as_slice() else { return None };
    if !first.shareable() || !second.shareable() || first.errors != second.errors || first.source == second.source {
        return None;
    }
    let members = [(a, first), (b, second)];
    let aims: Vec<_> = cx
        .reported
        .iter()
        .enumerate()
        .filter_map(|(id, r)| {
            let f = &r.finding;
            let overlaps = members
                .iter()
                .any(|&(file, w)| program.files[file].path == f.path && f.span.start < w.span.end && f.span.end > w.span.start);
            (overlaps && matches!(f.rule.name(), "cognitive-complexity" | "deep-nesting" | "duplicate-code" | "near-duplicate"))
                .then_some(id)
        })
        .collect();
    if aims.is_empty() {
        return None;
    }
    let (replacements, path, text) = synthesize(program, members)?;
    let mut edits = Vec::new();
    for r in replacements {
        let src = program.snapshot.text(&program.files[r.file].path)?;
        let span = syntax::span(src, r.start as usize..r.end as usize);
        edits.push(Edit::Rewrite { file: r.file, span, text: r.text });
    }
    let step = format!("Share the two own-property error walks in {path}, preserving path reads and mapper order");
    edits.push(Edit::Create { path, text });
    let (file, walk) = members.into_iter().find(|(_, w)| w.source == PathSource::Issue)?;
    Some(Move {
        kind: MoveKind::CleanArchitecture,
        edits,
        aims,
        proof: Proof::Semantic { strategy: "consolidate-issue-path", cascading: false },
        steps: vec![Step { text: step, at: Some((file, walk.span)) }],
        text: None,
    })
}

/// Check a proposed extraction against both the repository baseline and the issue histories.
pub fn judge_and_verify(
    analysis: &crate::program::Analysis,
    policy: &crate::config::Policy,
    patch: &super::patch::Patch,
) -> Result<IssueVerdict, super::patch::Blocker> {
    let checked = super::recheck::Judge::at(&analysis.program, policy, analysis.findings.clone()).judge(patch)?;
    Ok(IssueVerdict {
        regressions: checked.regressions,
        closed: checked.closed.values().sum(),
        comparison: crate::front::rewrite::issue_path::compare_patch(&analysis.program, patch),
    })
}

pub struct IssueVerdict {
    pub regressions: Vec<(crate::model::RepoPath, String)>,
    pub closed: usize,
    pub comparison: Option<crate::front::rewrite::issue_path::IssueComparison>,
}
