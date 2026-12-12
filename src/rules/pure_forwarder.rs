use super::{Category, Lane, Priority, Rule, Run, at_function, function_witness};
use crate::finding::Finding;
use crate::model::{BodyShape, FileKind, FunctionId, Program};

pub static RULE: Rule = Rule {
    id: "pure-forwarder",
    summary: "A function whose body only returns a call of another function with its own parameters, unchanged",
    help: "call the target directly, or export it under this name with `export { target as name }`",
    profile: None,
    priority: Priority::P3,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    for id in 0..program.calls.functions.len() {
        let Some(target) = forwards(program, id) else { continue };
        let (name, callee) = (program.function(id).label(), program.function(target).label());
        let mut finding = at_function(&RULE, program, id, format!("`{name}` only passes its parameters on to `{callee}`"));
        finding.witness.push(function_witness(program, target, format!("`{callee}` takes the same parameters")));
        out.push(finding);
    }
}

/// The function `id` forwards to, when `id` is a forwarder: a module-level function no root
/// exports and nothing uses as a value, whose body calls a resolved function with its own
/// parameters, unchanged, in order, at equal arity, with no parameter typed differently.
/// A method call on another object is never one: it binds `this`.
pub fn forwards(program: &Program, id: FunctionId) -> Option<FunctionId> {
    let (file, _) = program.calls.functions[id];
    let facts = &program.files[file];
    let function = program.function(id);
    let target = program.calls.forwards[id].filter(|t| *t != id)?;
    let callee = program.function(target);
    let eligible = matches!(function.body, BodyShape::Forward { args_verbatim: true, .. })
        && matches!(facts.kind, FileKind::Source | FileKind::Test | FileKind::Story)
        && function.top_level
        && !function.used_as_value
        && !(program.roots.contains(&file) && !function.exported_as.is_empty())
        && callee.params.len() == function.params.len()
        && function.params.iter().zip(&callee.params).all(|(own, theirs)| own.annotation.is_none() || own.annotation == theirs.annotation);
    eligible.then_some(target)
}
