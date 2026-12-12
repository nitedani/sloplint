use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, MODULE_ANCHOR, Witness};
use crate::model::{FileKind, Program};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "optional-spread-ritual",
    summary: "`...(x !== undefined ? { x } : {})` written `max` (20) or more times in one package",
    help: "write one helper that leaves out `undefined` fields, or let the target type accept `undefined`",
    profile: None,
    priority: Priority::P3,
    category: Category::Types,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: Some(20),
    run: Run::Program(run),
    rewitness: None,
};

/// Files a finding lists.
const WITNESSES: usize = 5;

fn run(program: &Program, out: &mut Vec<Finding>) {
    let mut packages: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind == FileKind::Source && !facts.seams.optional_spreads.is_empty() {
            let package = program.workspace.package_of(&facts.path).map_or("", |p| p.dir.as_str());
            packages.entry(package).or_default().push(file);
        }
    }
    for (package, mut files) in packages {
        let count = |file: &usize| program.files[*file].seams.optional_spreads.len();
        files.sort_by_key(|f| std::cmp::Reverse(count(f)));
        let total: usize = files.iter().map(count).sum();
        let top = &program.files[files[0]];
        let first = &top.seams.optional_spreads[0];
        let name = if package.is_empty() { "the root package".to_string() } else { format!("`{package}`") };
        let spread = match files.len() {
            1 => "one file".to_string(),
            n => format!("{n} files"),
        };
        let message = format!("{name} spreads an optional property in only when it is defined {total} times, in {spread}");
        let mut finding = Finding::new(&RULE, &top.path, first.span, MODULE_ANCHOR, package, message);
        finding.measure = total as u32;
        for file in files.iter().take(WITNESSES) {
            let facts = &program.files[*file];
            let note = format!("{} here", facts.seams.optional_spreads.len());
            finding.witness.push(Witness { path: facts.path.clone(), span: facts.seams.optional_spreads[0].span, note });
        }
        out.push(finding);
    }
}
