//! A function where several rules point at once: the place a refactor pays most.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};

pub static RULE: Rule = Rule {
    id: "hotspot-function",
    summary: "A function with five or more P1 to P3 findings of three or more rules: the place a refactor pays most",
    help: "rework the function as a whole rather than one finding at a time",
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
use crate::model::{FileKind, Program};
use std::collections::{BTreeMap, BTreeSet};

const MIN_FINDINGS: usize = 5;
const MIN_RULES: usize = 3;

fn run(program: &Program, findings: &[Finding], out: &mut Vec<Finding>) {
    let mut by_function: BTreeMap<(usize, usize), Vec<&Finding>> = BTreeMap::new();
    // Polish (P4) clusters around any long function; rot is what makes a hotspot.
    for finding in findings.iter().filter(|f| f.rule.rule().priority <= Priority::P3) {
        let Some(file) = program.file(&finding.path).filter(|f| program.files[*f].kind == FileKind::Source) else { continue };
        let innermost = program.files[file]
            .functions
            .iter()
            .enumerate()
            .filter(|(_, f)| f.name.is_some() && !f.inline && f.span.contains(finding.span) && f.span != finding.span)
            .min_by_key(|(_, f)| f.span.end - f.span.start);
        if let Some((index, _)) = innermost {
            by_function.entry((file, index)).or_default().push(finding);
        }
    }
    for ((file, index), found) in by_function {
        let rules: BTreeSet<&str> = found.iter().map(|f| f.rule.name()).collect();
        if found.len() < MIN_FINDINGS || rules.len() < MIN_RULES {
            continue;
        }
        let function = &program.files[file].functions[index];
        let names: Vec<&str> = rules.into_iter().collect();
        let message = format!("`{}` has {} findings of {} rules: {}", function.label(), found.len(), names.len(), names.join(", "));
        let path = &program.files[file].path;
        let mut finding = Finding::new(&RULE, path, function.span, &function.anchor, "", message);
        finding.content = function.content;
        finding.measure = found.len() as u32;
        finding.witness = found.iter().map(|f| Witness { path: path.clone(), span: f.span, note: f.rule.name().to_string() }).collect();
        out.push(finding);
    }
}
