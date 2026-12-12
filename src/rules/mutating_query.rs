use super::{Category, Lane, Priority, Rule, Run, at_function};
use crate::finding::{Finding, Witness};
use crate::model::{FileFacts, FileKind, Function, Program};
use crate::program::calls::nonlocal_writes;

pub static RULE: Rule = Rule {
    id: "mutating-query",
    summary: "A function named as a query (`get*`, `is*`, `has*`, `find*`…) that changes state it does not own",
    help: "split the write out, or name the function for what it changes",
    profile: None,
    priority: Priority::P2,
    category: Category::Contracts,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

const QUERY_PREFIXES: &[&str] = &["get", "is", "has", "can", "should", "find", "compute"];
/// Names that say the query also creates what is missing.
const CREATING: &[&str] = &["OrCreate", "OrInit", "Ensure", "ensure"];

fn is_query(name: &str) -> bool {
    QUERY_PREFIXES.iter().any(|p| name.strip_prefix(p).is_some_and(|rest| rest.starts_with(|c: char| c.is_ascii_uppercase())))
        && !CREATING.iter().any(|c| name.contains(c))
}

fn run(program: &Program, out: &mut Vec<Finding>) {
    for id in 0..program.calls.functions.len() {
        let facts = &program.files[program.calls.functions[id].0];
        let function = program.function(id);
        let Some(name) = function.name.as_deref().filter(|n| is_query(n)) else { continue };
        if facts.kind != FileKind::Source || overrides(facts, function) {
            continue;
        }
        let Some(write) = nonlocal_writes(&program.files, &program.calls, id).into_iter().next() else { continue };
        let message = format!("`{name}` reads as a query but changes `{}`", write.text);
        let mut finding = at_function(&RULE, program, id, message);
        finding.witness.push(Witness { path: facts.path.clone(), span: write.span, note: "the write".to_string() });
        out.push(finding);
    }
}

/// A method of a class that extends another: its name is the base class's, such as React's
/// `getDerivedStateFromError`.
fn overrides(facts: &FileFacts, function: &Function) -> bool {
    let Some(class) = &function.class else { return false };
    facts.types.iter().any(|t| &t.name == class && !t.extends.is_empty())
}
