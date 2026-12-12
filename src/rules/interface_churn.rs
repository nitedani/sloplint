use super::patch_pileup::short;
use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{FileFacts, FileKind, Lineage, Program, Subject, TypeKind};

pub static RULE: Rule = Rule {
    id: "interface-churn",
    summary: "An exported interface whose members changed in four or more commits and that now has five or more optional members, or half of them optional",
    help: "split it into the variants its callers use, or a discriminated union, instead of adding another optional member",
    profile: None,
    priority: Priority::P3,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

/// Commits after the creating one that changed its members.
const COMMITS: usize = 4;
const OPTIONAL: usize = 5;
/// Half optional counts from this many optional members on.
const HALF_FROM: usize = 2;
const SHOWN_COMMITS: usize = 6;

fn run(program: &Program, out: &mut Vec<Finding>) {
    for (file, lineages) in program.evolution.lineages.iter().enumerate() {
        let facts = &program.files[file];
        if facts.kind != FileKind::Source {
            continue;
        }
        for lineage in lineages {
            out.extend(churned(program, facts, lineage));
        }
    }
}

fn churned(program: &Program, facts: &FileFacts, lineage: &Lineage) -> Option<Finding> {
    let Subject::Type(anchor) = &lineage.subject else { return None };
    let decl = facts.types.iter().find(|t| &t.anchor == anchor)?;
    if decl.exported_as.is_empty() || matches!(decl.kind, TypeKind::Class { .. }) {
        return None;
    }
    let changes: Vec<_> = lineage.steps.iter().filter(|s| !s.added.members.is_empty() || !s.removed.members.is_empty()).collect();
    let optional = decl.fields.iter().filter(|f| f.optional).count();
    let members = decl.members.len().max(decl.fields.len());
    let mostly_optional = optional >= OPTIONAL || optional >= HALF_FROM && optional * 2 >= members;
    if changes.len() < COMMITS || !mostly_optional {
        return None;
    }
    let message =
        format!("`{}` changed its members in {} commits and now has {optional} optional members of {members}", decl.name, changes.len());
    let mut finding = Finding::new(&RULE, &facts.path, decl.span, anchor, anchor, message);
    finding.measure = changes.len() as u32;
    let commits = &program.snapshot.history.commits;
    for step in changes.iter().take(SHOWN_COMMITS) {
        let mark = |(name, optional): &(String, bool)| format!("{name}{}", if *optional { "?" } else { "" });
        let mut parts: Vec<String> = step.added.members.iter().map(|m| format!("+{}", mark(m))).collect();
        parts.extend(step.removed.members.iter().map(|m| format!("-{}", mark(m))));
        let note = format!("{} {}", short(&commits[step.commit]), parts.join(" "));
        finding.witness.push(Witness { path: facts.path.clone(), span: decl.span, note });
    }
    Some(finding)
}
