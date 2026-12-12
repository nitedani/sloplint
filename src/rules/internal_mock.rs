use super::{Category, Priority, Rule, Run};
use crate::finding::{Finding, Level};
use crate::model::{ImportKind, Program, Resolution};

pub static RULE: Rule = Rule {
    id: "internal-mock",
    summary: "A test that mocks a module of this repository, so the code it claims to test never runs",
    help: "test the real module, or pass the dependency in and give the test a fake",
    default: [Level::Error; 2],
    priority: Priority::P2,
    category: Category::Tests,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    for (facts, resolutions) in program.files.iter().zip(&program.resolutions) {
        for (import, resolution) in facts.imports.iter().zip(resolutions) {
            if import.kind == ImportKind::Mock && matches!(resolution, Resolution::File(_)) {
                let message = format!("`{}` is a module of this repository; mocking it replaces the code under test", import.specifier);
                out.push(Finding::new(&RULE, &facts.path, import.span, &import.anchor, &import.specifier, message));
            }
        }
    }
}
