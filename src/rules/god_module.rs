use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "god-module",
    summary: "A source file of 600 or more code lines and 25 or more top-level functions that holds several groups of them that never call each other, or exports 15 or more",
    help: "move each group of functions that call each other into a module of its own",
    profile: None,
    priority: Priority::P2,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &["low-cohesion-module"],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    use crate::front::local::low_cohesion_module::module_lines;
    use crate::model::FileKind;

    for (facts, clusters) in program.files.iter().zip(&program.geometry.clusters) {
        let callables: usize = clusters.iter().map(|cluster| cluster.size).sum();
        if facts.kind != FileKind::Source || callables < 25 {
            continue;
        }
        let exports = facts.exports.len();
        let large_groups = clusters.iter().filter(|c| c.size >= 3).count();
        if large_groups < 2 && exports < 15 {
            continue;
        }
        let text = program.snapshot.text(&facts.path).map_or("", AsRef::as_ref);
        if text.lines().count() < 600 {
            continue;
        }
        let (lines, literals) = module_lines(facts, text);
        if lines < 600 || literals > lines / 2 {
            continue;
        }
        let message = format!(
            "this file has {lines} code lines, {callables} top-level callables, {large_groups} callable groups of three or more, and {exports} exports"
        );
        let mut finding = Finding::at_file(&RULE, &facts.path, message);
        finding.span.end = text.len() as u32;
        finding.measure = lines as u32;
        let span_of = |name: &str| facts.functions.iter().find(|f| f.label() == name).map_or(finding.span, |f| f.span);
        let (large, small): (Vec<_>, Vec<_>) = clusters.iter().partition(|cluster| cluster.size >= 3);
        for cluster in large {
            let note = format!("{} callables: `{}`", cluster.size, cluster.members.join("`, `"));
            finding.witness.push(Witness { path: facts.path.clone(), span: span_of(&cluster.members[0]), note });
        }
        if let Some(first) = small.first() {
            let count: usize = small.iter().map(|cluster| cluster.size).sum();
            let names: Vec<_> = small.iter().flat_map(|cluster| &cluster.members).take(5).map(String::as_str).collect();
            let note = format!("{count} callables in groups of one or two: `{}`", names.join("`, `"));
            finding.witness.push(Witness { path: facts.path.clone(), span: span_of(&first.members[0]), note });
        }
        out.push(finding);
    }
}
