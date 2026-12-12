use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::{FileKind, Liveness, Program};

pub static RULE: Rule = Rule {
    id: "unused-file",
    summary: "A source file that no entry point, framework convention, script or test reaches",
    help: "delete it, or import it from the code that should run it",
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
    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source || !facts.parsed || program.liveness[file] != Liveness::Dead {
            continue;
        }
        let exports: Vec<&str> = facts.exports.iter().map(|e| e.name.as_str()).collect();
        let imports: Vec<&str> = facts.imports.iter().map(|i| i.specifier.as_str()).collect();
        let subject = format!("{}\n{}", exports.join(","), imports.join(","));
        let message = "no entry point, framework convention, script or test reaches this file".to_string();
        let mut finding = Finding::at_file(&RULE, &facts.path, message);
        finding.content = xxhash_rust::xxh3::xxh3_64(subject.as_bytes());
        out.push(finding);
    }
}
