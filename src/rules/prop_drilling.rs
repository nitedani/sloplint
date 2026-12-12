use super::{Category, Lane, Priority, Rule, Run, at_function, function_witness};
use crate::finding::Finding;
use crate::model::{BodyShape, FunctionId, Program};
use std::collections::BTreeSet;

pub static RULE: Rule = Rule {
    id: "prop-drilling",
    summary: "A value passed unchanged through four or more functions, over two or more files, before one reads it",
    help: "let the function that reads the value get it where it lives, or pass the object that owns it",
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

const HOPS: usize = 4;
/// Values a framework or a cross-cutting concern threads through every call on purpose.
const THREADED: &[&str] = &[
    "ctx",
    "context",
    "req",
    "request",
    "res",
    "response",
    "signal",
    "abortSignal",
    "logger",
    "log",
    "tracer",
    "span",
    "traceId",
    "requestId",
    "pageContext",
];

fn run(program: &Program, out: &mut Vec<Finding>) {
    let next = |(function, param): (FunctionId, usize)| -> Option<(FunctionId, usize)> {
        let facts = program.function(function).params.get(param)?;
        let (call, arg) = facts.forwarded?;
        let target = program.calls.targets[function][call]?;
        program.function(target).params.get(arg).filter(|p| !p.rest).map(|_| (target, arg))
    };
    let mut fed: BTreeSet<(FunctionId, usize)> = BTreeSet::new();
    for function in 0..program.calls.functions.len() {
        for param in 0..program.function(function).params.len() {
            fed.extend(next((function, param)));
        }
    }
    for head in 0..program.calls.functions.len() {
        for (param, facts) in program.function(head).params.iter().enumerate() {
            let Some(name) = facts.name.as_deref() else { continue };
            if fed.contains(&(head, param)) || THREADED.contains(&name) || next((head, param)).is_none() {
                continue;
            }
            let mut chain = vec![(head, param)];
            while let Some(hop) = next(*chain.last().expect("a chain starts with its head")).filter(|h| !chain.contains(h)) {
                chain.push(hop);
            }
            let forwarders = &chain[..chain.len() - 1];
            let files: BTreeSet<usize> = chain.iter().map(|(f, _)| program.calls.functions[*f].0).collect();
            let plumbing =
                forwarders.iter().all(|(f, _)| matches!(program.function(*f).body, BodyShape::Forward { args_verbatim: true, .. }));
            if forwarders.len() < HOPS || files.len() < 2 || plumbing {
                continue;
            }
            let (end, _) = chain[chain.len() - 1];
            let message = format!(
                "`{name}` passes unchanged through {} functions before `{}` reads it",
                forwarders.len(),
                program.function(end).label()
            );
            let mut finding = at_function(&RULE, program, head, message);
            finding.measure = forwarders.len() as u32;
            finding.witness =
                chain[1..].iter().map(|(f, _)| function_witness(program, *f, format!("then `{}`", program.function(*f).label()))).collect();
            out.push(finding);
        }
    }
}
