use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "inlined-slice-complexity",
    summary: "A function whose one-use private helpers together reach twice the cognitive complexity limit, split into helpers that take many parameters or mutate one",
    help: "split by responsibility, so each helper takes few parameters and returns its result instead of changing its caller's state",
    profile: None,
    priority: Priority::P2,
    category: Category::Readability,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    use crate::front::local::cognitive_complexity;
    use crate::model::Owner;

    let limit = cognitive_complexity::RULE.max.expect("cognitive complexity has a default limit");
    for slice in &program.geometry.slices {
        if slice.cognitive < 2 * limit || slice.members.iter().any(|&id| program.function(id).cognitive >= limit) {
            continue;
        }
        let large_helpers = slice
            .members
            .iter()
            .skip(1)
            .map(|&id| program.function(id))
            .filter(|f| {
                f.params.len() >= 3
                    || f.writes.iter().any(|w| w.target == Owner::Param)
                    || f.calls.iter().any(|c| c.receiver == Owner::Param && super::lexicon::mutates(&c.name))
            })
            .count();
        if large_helpers < 2 {
            continue;
        }
        let root = program.function(slice.root);
        let path = program.function_path(slice.root);
        let message = format!(
            "`{}` and its {} private helpers have a combined cognitive complexity of {}",
            root.label(),
            slice.members.len() - 1,
            slice.cognitive
        );
        let mut finding = Finding::new(&RULE, path, root.span, &root.anchor, &root.anchor, message);
        finding.measure = slice.cognitive;
        for &id in &slice.members {
            let member = program.function(id);
            let note = format!("`{}`: complexity {}, {} parameters", member.label(), member.cognitive, member.params.len());
            finding.witness.push(Witness { path: path.clone(), span: member.span, note });
        }
        out.push(finding);
    }
}
