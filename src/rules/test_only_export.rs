use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{FileKind, Liveness, Program};

pub static RULE: Rule = Rule {
    id: "test-only-export",
    summary: "An export of production code that only tests and stories import",
    help: "test it through the code that uses it, or delete it if nothing does",
    profile: None,
    priority: Priority::P3,
    category: Category::Tests,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    let is_test = |file: usize| matches!(program.files[file].kind, FileKind::Test | FileKind::Story);
    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source || program.liveness[file] != Liveness::Production || program.roots.contains(&file) {
            continue;
        }
        for (index, export) in facts.exports.iter().enumerate().filter(|(_, export)| !export.type_only) {
            let Some(referrers) = program.referrers.get(&(file, index)) else { continue };
            if !referrers.iter().all(|r| is_test(r.file)) {
                continue;
            }
            let message = format!("only tests import `{}`", export.name);
            let mut finding = Finding::new(&RULE, &facts.path, export.span, &export.anchor, "", message);
            finding.content = export.content;
            finding.witness = referrers
                .iter()
                .map(|r| Witness { path: program.files[r.file].path.clone(), span: r.span, note: "imported by this test".to_string() })
                .collect();
            out.push(finding);
        }
    }
}
