use super::patch_pileup::short;
use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, MODULE_ANCHOR, Witness};
use crate::model::{FileFacts, FileKind, Lineage, Program, Subject};

pub static RULE: Rule = Rule {
    id: "state-accretion",
    summary: "A component, class or module whose state grew in three or more commits and now holds six or more cells or fields",
    help: "model the state as one reducer, or as a discriminated union of the modes it can be in",
    profile: None,
    priority: Priority::P2,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

/// Commits after the creating one that each added state.
const GROWTHS: usize = 3;
/// State the window may have taken away while it grew.
const LOST: usize = 1;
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
    let (what, unit, held, least, anchor) = match &lineage.subject {
        Subject::Class(anchor) => {
            let class = facts.class_states.iter().find(|c| &c.anchor == anchor)?;
            ("class", "fields", class.fields.len(), 6, anchor.as_str())
        }
        Subject::Module => ("module", "state slots", facts.module_state_slots.len(), 4, MODULE_ANCHOR),
        Subject::Component(anchor) => {
            let component = facts.components.iter().find(|c| &facts.functions[c.function].anchor == anchor)?;
            (if component.hook { "hook" } else { "component" }, "state cells", component.cells.len(), 6, anchor.as_str())
        }
        _ => return None,
    };
    let growths: Vec<_> = lineage.steps.iter().filter(|s| !s.added.cells.is_empty()).collect();
    let added: usize = growths.iter().map(|s| s.added.cells.len()).sum();
    let lost: usize = lineage.steps.iter().map(|s| s.removed.cells.len()).sum();
    if growths.len() < GROWTHS || lost > LOST || held < least {
        return None;
    }
    let name = match lineage.subject {
        Subject::Module => String::new(),
        _ => format!(" `{}`", anchor.rsplit('.').next().unwrap_or(anchor)),
    };
    let message = format!("the {what}{name} grew its state in {} commits, by {added} {unit}, and now holds {held}", growths.len());
    let mut finding = Finding::new(&RULE, &facts.path, lineage.span, anchor, &format!("{what} {anchor}"), message);
    finding.measure = added.saturating_sub(lost) as u32;
    let commits = &program.snapshot.history.commits;
    for step in growths.iter().take(SHOWN_COMMITS) {
        let names: Vec<String> = step.added.cells.iter().map(|c| format!("+{c}")).collect();
        let note = format!("{} {}", short(&commits[step.commit]), names.join(" "));
        finding.witness.push(Witness { path: facts.path.clone(), span: lineage.span, note });
    }
    Some(finding)
}
