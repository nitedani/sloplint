//! A function named as a query that changes state it does not own: by itself or a callback that runs
//! as part of it, or an object a caller handed it, through any function it calls. A callee's own
//! writes to module state are its own: a cache or a log deep in a call chain is not the query's.

use super::{Category, Lane, Priority, Rule, Run, at_function};
use crate::finding::{Finding, Span, Witness};
use crate::model::{FileFacts, FileKind, Function, FunctionId, Mutation, MutationKind, Program};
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
        let Some((span, text)) = write(program, id) else { continue };
        let message = format!("`{name}` reads as a query but changes {text}");
        let mut finding = at_function(&RULE, program, id, message);
        finding.witness.push(Witness { path: facts.path.clone(), span, note: "the write".to_string() });
        out.push(finding);
    }
}

/// Local cache / memoization containers and DFS recursion guards (`visited`, `seen`, `stack`)
/// are intentional implementation mechanisms inside read-only queries, not state-mutating bugs.
fn is_benign_query_write_target(text: &str) -> bool {
    let base = text.split(['.', '[']).next().unwrap_or(text).trim();
    let lower = base.to_ascii_lowercase();
    lower.ends_with("cache")
        || lower.ends_with("memo")
        || matches!(lower.as_str(), "cache" | "memo" | "visited" | "seen" | "visiting" | "stack")
}

/// The first change the function makes to state it does not own, outside a lazy cache filling
/// itself: its own writes, then what its summary proves it changes of its parameters and `this`
/// through the functions it calls.
fn write(program: &Program, id: FunctionId) -> Option<(Span, String)> {
    if let Some(own) = nonlocal_writes(&program.files, &program.calls, id).into_iter().find(|w| !is_benign_query_write_target(&w.text)) {
        return Some((own.span, format!("`{}`", own.text)));
    }
    let summary = &program.summaries[id];
    let inner = program.calls.inner[id].iter().map(|f| program.function(*f));
    let memo: Vec<Span> = inner
        .flat_map(|f| {
            f.writes.iter().filter(|w| w.memo_guarded).map(|w| w.span).chain(f.calls.iter().filter(|c| c.memo_guarded).map(|c| c.span))
        })
        .collect();
    let changed = |m: &Mutation| m.span.filter(|s| m.kind != MutationKind::None && !memo.iter().any(|g| g.contains(*s)));
    let function = program.function(id);
    let mut found: Vec<(Span, String)> = Vec::new();
    for (i, param) in summary.params.iter().enumerate() {
        if let Some(span) = changed(&param.mutates) {
            let name = function.params.get(i).and_then(|p| p.name.as_deref()).unwrap_or("a parameter");
            if is_benign_query_write_target(name) {
                continue;
            }
            found.push((span, format!("its parameter `{name}`")));
        }
    }
    if let Some(span) = changed(&summary.this.mutates) {
        found.push((span, "`this`".to_string()));
    }
    found.into_iter().min_by_key(|(span, _)| span.start)
}

/// A method of a class that extends another: its name is the base class's, such as React's
/// `getDerivedStateFromError`.
fn overrides(facts: &FileFacts, function: &Function) -> bool {
    let Some(class) = &function.class else { return false };
    facts.types.iter().any(|t| &t.name == class && !t.extends.is_empty())
}
