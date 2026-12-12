use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{DepsBagFact, FileKind, Program};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "deps-bag",
    summary: "A function that takes `max` (6) or more injectables through one optional parameter, each defaulted with `deps.x ?? …`",
    help: "pass the dependencies as one required object built where the program starts, or split the function",
    profile: None,
    priority: Priority::P2,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: Some(6),
    run: Run::Program(run),
    rewitness: None,
};

/// Default sites a finding lists.
const WITNESSES: usize = 8;

fn run(program: &Program, out: &mut Vec<Finding>) {
    for facts in program.files.iter().filter(|f| f.kind == FileKind::Source) {
        let mut bags: BTreeMap<(usize, &str), Vec<&DepsBagFact>> = BTreeMap::new();
        for fact in &facts.seams.deps_bags {
            bags.entry((fact.function, fact.param.as_str())).or_default().push(fact);
        }
        for ((function, param), sites) in bags {
            let mut members: Vec<&str> = sites.iter().map(|s| s.member.as_str()).collect();
            members.sort_unstable();
            members.dedup();
            let function = &facts.functions[function];
            let owner = if param.starts_with('{') { "its destructured parameter".to_string() } else { format!("`{param}`") };
            let message = format!(
                "`{}` defaults {} injected dependencies of {owner} one by one: {}",
                function.label(),
                members.len(),
                members.iter().map(|m| format!("`{m}`")).collect::<Vec<_>>().join(", ")
            );
            let mut finding = Finding::new(&RULE, &facts.path, function.span, &function.anchor, param, message);
            finding.content = function.content;
            finding.measure = members.len() as u32;
            for site in sites.iter().take(WITNESSES) {
                let note = if param.starts_with('{') {
                    format!("`{}` defaulted", site.member)
                } else {
                    format!("`{param}.{}` defaulted", site.member)
                };
                finding.witness.push(Witness { path: facts.path.clone(), span: site.span, note });
            }
            out.push(finding);
        }
    }
}
