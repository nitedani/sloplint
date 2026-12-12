//! `function SetupLine({ label, note })` where none of the eleven `<SetupLine …>` elements passes
//! `note`: the prop, and the branch that reads it, serve no caller.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{FileKind, FunctionId, PatternMember, Program, Render, RepoPath};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "unpassed-prop",
    summary: "A prop of a component that none of its two or more JSX sites passes",
    help: "remove the prop and keep the behavior every site gets",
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

const MIN_SITES: usize = 2;
const WITNESSES: usize = 6;
/// Props a component takes to fit wherever it is placed; one finding per package says it.
const PLACEMENT: &[&str] = &["className", "style", "key", "ref"];

struct Unpassed<'p> {
    component: FunctionId,
    prop: &'p PatternMember,
    sites: Vec<(&'p RepoPath, &'p Render)>,
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    let mut placement: BTreeMap<Option<&str>, Vec<Unpassed>> = BTreeMap::new();
    for id in 0..program.calls.functions.len() {
        let file = program.calls.functions[id].0;
        let renders = &program.demand.renders[id];
        let reportable = program.frontier.closed[id] && program.files[file].kind == FileKind::Source;
        if !reportable || renders.len() < MIN_SITES || !program.demand.callers[id].is_empty() {
            continue;
        }
        let Some(props) = program.function(id).params.first().map(|p| &p.members) else { continue };
        let sites: Vec<_> = renders.iter().map(|(f, r)| (&program.files[*f].path, &program.files[*f].renders[*r])).collect();
        for prop in props {
            let passed = |(_, render): &(_, &Render)| render.attrs.contains(&prop.name) || prop.name == "children" && render.children;
            if sites.iter().any(passed) {
                continue;
            }
            let unpassed = Unpassed { component: id, prop, sites: sites.clone() };
            if PLACEMENT.contains(&prop.name.as_str()) {
                let package = program.workspace.package_of(&program.files[file].path).map(|p| p.dir.as_str());
                placement.entry(package).or_default().push(unpassed);
            } else {
                out.push(finding(program, &unpassed));
            }
        }
    }
    for mut group in placement.into_values() {
        // The component with the most sites stands for the package; the others are its witnesses.
        let worst = (0..group.len()).max_by_key(|i| (group[*i].sites.len(), std::cmp::Reverse(*i))).expect("a group holds a finding");
        let head = group.remove(worst);
        let mut finding = finding(program, &head);
        if !group.is_empty() {
            finding.message.push_str(&format!("; {} more placement props in this package go unpassed", group.len()));
            finding.witness = group
                .iter()
                .map(|other| Witness {
                    path: program.function_path(other.component).clone(),
                    span: other.prop.span,
                    note: format!(
                        "`{}` of `<{}>`, 0 of {} sites",
                        other.prop.name,
                        program.function(other.component).label(),
                        other.sites.len()
                    ),
                })
                .collect();
        }
        out.push(finding);
    }
}

fn finding(program: &Program, unpassed: &Unpassed) -> Finding {
    let function = program.function(unpassed.component);
    let (name, count) = (&unpassed.prop.name, unpassed.sites.len());
    let message = format!("0 of {count} `<{}>` sites pass `{name}`", function.label());
    let mut finding = super::at_function(&RULE, program, unpassed.component, message);
    finding.span = unpassed.prop.span;
    finding.content = xxhash_rust::xxh3::xxh3_64(format!("{}\n{name}", function.content).as_bytes());
    finding.measure = count as u32;
    finding.witness = unpassed
        .sites
        .iter()
        .take(WITNESSES)
        .map(|(path, render)| Witness { path: (*path).clone(), span: render.span, note: format!("renders it without `{name}`") })
        .collect();
    finding
}
