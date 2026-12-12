use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "package-cycle",
    summary: "Workspace packages that import each other at runtime, directly or through other packages; type-only imports and tests aside",
    help: "move what both need into a package of its own, or invert the dependency through an interface",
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

fn run(program: &Program, out: &mut Vec<Finding>) {
    for details in program.package_cycle_details() {
        let (file, index, span) = details.first;
        let packages = &details.packages;
        let facts = &program.files[file];
        let import = &facts.imports[index];
        let names = packages.join(", ");
        let message = format!("{} workspace packages import each other at runtime: {names}", packages.len());
        let mut finding = Finding::new(&RULE, &facts.path, span, &import.anchor, &names, message);
        finding.measure = packages.len() as u32;
        finding.witness = details
            .cycle
            .iter()
            .map(|&(file, index, span)| {
                let facts = &program.files[file];
                Witness { path: facts.path.clone(), span, note: format!("imports `{}`", facts.imports[index].specifier) }
            })
            .collect();
        out.push(finding);
    }
}
