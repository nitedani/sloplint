use super::patch_pileup::{line_text, owner, short, surviving};
use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{DecisionKind, FileFacts, FileKind, Function, Lineage, Program, Subject};

pub static RULE: Rule = Rule {
    id: "branch-accretion",
    summary: "A function to which four or more commits each added a branch that is still there, now of cognitive complexity 15 or more",
    help: "replace the growing chain of cases with a table, or with one handler per case",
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

/// Commits after the creating one that each added a branch still there.
const COMMITS: usize = 4;
const COMPLEX: u32 = 15;
const SHOWN_COMMITS: usize = 6;

fn run(program: &Program, out: &mut Vec<Finding>) {
    for (file, lineages) in program.evolution.lineages.iter().enumerate() {
        let facts = &program.files[file];
        if facts.kind != FileKind::Source {
            continue;
        }
        for lineage in lineages {
            out.extend(accreted(program, facts, lineage));
        }
    }
}

fn accreted(program: &Program, facts: &FileFacts, lineage: &Lineage) -> Option<Finding> {
    let Subject::Function(anchor) = &lineage.subject else { return None };
    let function = owner(facts, anchor)?;
    if function.cognitive < COMPLEX || is_one_switch(program, facts, function) {
        return None;
    }
    let credited = surviving(lineage, &facts.decisions, anchor, &[DecisionKind::Branch]);
    if credited.len() < COMMITS {
        return None;
    }
    let message = format!(
        "{} commits each added a branch to `{}` that is still there; its cognitive complexity is now {}",
        credited.len(),
        function.label(),
        function.cognitive
    );
    let mut finding = Finding::new(&RULE, &facts.path, function.span, &function.anchor, anchor, message);
    finding.measure = credited.len() as u32;
    let commits = &program.snapshot.history.commits;
    for (step, branches) in credited.iter().take(SHOWN_COMMITS) {
        let branch = branches[0];
        let commit = &commits[step.commit];
        let note = format!("{} +`{}` at :{}", short(commit), line_text(program, &facts.path, branch.span), branch.span.line);
        finding.witness.push(Witness { path: facts.path.clone(), span: branch.span, note });
    }
    Some(finding)
}

/// A body that is one `switch`: an exhaustive dispatch, which grows a case per kind by design.
fn is_one_switch(program: &Program, facts: &FileFacts, function: &Function) -> bool {
    function.statements == 1 && function.elements.first().is_some_and(|e| line_text(program, &facts.path, e.span).starts_with("switch"))
}
