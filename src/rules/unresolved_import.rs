use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::Finding;
use crate::model::{FileKind, Program, Resolution};

pub static RULE: Rule = Rule {
    id: "unresolved-import",
    summary: "A relative, absolute or alias import that reaches no file in the repository",
    help: "fix the specifier, or add the file it names",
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
    for (file, resolutions) in program.files.iter().zip(&program.resolutions) {
        if file.kind == FileKind::Generated {
            continue;
        }
        for (import, resolution) in file.imports.iter().zip(resolutions) {
            if *resolution == Resolution::Unresolved {
                let message = format!("`{}` resolves to no file", import.specifier);
                out.push(Finding::new(&RULE, &file.path, import.span, &import.anchor, &import.specifier, message));
            }
        }
    }
}
