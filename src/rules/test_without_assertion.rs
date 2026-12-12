use super::{Category, Lane, Priority, Rule, Run, at_function};
use crate::finding::Finding;
use crate::model::{Effects, Program};

pub static RULE: Rule = Rule {
    id: "test-without-assertion",
    summary: "A test of three or more statements that asserts nothing, directly or through its helpers",
    help: "assert what the test is about",
    profile: None,
    priority: Priority::P1,
    category: Category::Tests,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

const MIN_STATEMENTS: u32 = 3;

fn run(program: &Program, out: &mut Vec<Finding>) {
    for id in 0..program.calls.functions.len() {
        let function = program.function(id);
        let Some(title) = &function.test else { continue };
        if function.statements < MIN_STATEMENTS || program.calls.summaries[id].effects.has(Effects::ASSERTS) {
            continue;
        }
        let message = format!("the test {title} runs {} statements and asserts nothing", function.statements);
        out.push(at_function(&RULE, program, id, message));
    }
}
