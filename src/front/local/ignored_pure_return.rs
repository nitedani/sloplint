//! A call that only computes a value, made as a statement: `name.trim();` changes nothing. A call to
//! a function of the program counts when its summary proves it changes nothing, cannot throw and
//! returns a value; a call nothing resolves is judged by the string and array methods it names.

use crate::finding::{Finding, Span};
use crate::flow::interp::{self, Target};
use crate::model::{CalleeRef, Const, FileFacts, Function, FunctionId, Op, Program, PromiseFact, Term, Test, Trust, TyTag};
use crate::rules::{Category, Lane, Priority, Rule, Run};

pub static RULE: Rule = Rule {
    id: "ignored-pure-return",
    summary: "`s.trim();`, `s.replace(a, b);`, `xs.toSorted();`, `xs.filter(f);`: a call that returns a new string or array and changes nothing, used as a statement",
    help: "assign the result (`s = s.trim()`), or use the mutating form (`sort`, `reverse`, `splice`)",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

/// Methods no other common API shares, so any receiver is a string or an array.
const ALWAYS_PURE: &[&str] = &[
    "trim",
    "trimStart",
    "trimEnd",
    "toLowerCase",
    "toUpperCase",
    "toLocaleLowerCase",
    "toLocaleUpperCase",
    "padStart",
    "padEnd",
    "substring",
    "substr",
    "toSorted",
    "toReversed",
    "toSpliced",
    "slice",
    "concat",
];

fn run(program: &Program, out: &mut Vec<Finding>) {
    for id in 0..program.calls.functions.len() {
        let Some(cx) = interp::Cx::new(program, &program.summaries, id) else { continue };
        let path = program.function_path(id);
        let text = program.snapshot.text(path).map_or("", |t| &t[..]);
        // A call a branch tests (`if (!isValid(x))`) is read by the branch, not by an op.
        let tested: Vec<u32> = cx
            .body
            .blocks
            .iter()
            .filter_map(|b| match b.term {
                Term::Branch { test: Test::Call(at), .. } => Some(at),
                _ => None,
            })
            .collect();
        // A `finally` is lowered once per way into it: one call, several copies.
        let mut seen: Vec<Span> = Vec::new();
        for (at, op) in cx.body.ops.iter().enumerate() {
            let Op::Call { to, callee, this, args, new: false, .. } = op else { continue };
            let span = cx.body.spans[at];
            if cx.reads[*to as usize] > 0 || tested.contains(&(at as u32)) || seen.contains(&span) {
                continue;
            }
            seen.push(span);
            let message = match interp::resolve(&cx, at as u32) {
                Target::Function { id: target, summary } => {
                    let changes = summary.trust != Trust::Exact || !summary.effects.is_pure() || summary.throws.may();
                    // A dropped promise is `floating-promise`'s, whether or not the function is `async`.
                    let promise = summary.ret.promise != PromiseFact::NotAPromise
                        || summary.ret.tag == TyTag::Promise
                        || cx.facts.oracle_types.get(&(span.start, span.end)).is_some_and(|t| t.tag == TyTag::Promise);
                    let Some((func, has_value)) = callee_info(program, target) else { continue };
                    if changes || promise || func.is_async || !has_value {
                        continue;
                    }
                    format!("`{}(…)` only computes a value and changes nothing; this statement throws the result away", func.label())
                }
                _ => {
                    let method = match callee {
                        CalleeRef::Site(site) => cx.function.calls.get(*site as usize).map(|c| c.name.as_str()),
                        CalleeRef::Member { key } => Some(cx.atom(*key)),
                        CalleeRef::Global(_) | CalleeRef::Value(_) => None,
                    };
                    let first = args.first().and_then(|a| cx.defs[a.value as usize]).map(|d| &cx.body.ops[d as usize]);
                    let shape = Shape {
                        count: args.len(),
                        callback: matches!(first, Some(Op::Closure { .. })),
                        pattern: matches!(
                            first,
                            Some(Op::Alloc { kind: crate::model::AllocKind::Regex(_), .. } | Op::Const { value: Const::String(_), .. })
                        ),
                    };
                    let Some(method) = method.filter(|m| this.is_some() && returns_new_value(m, shape)) else { continue };
                    format!("`.{method}(…)` returns a new value and changes nothing; this statement throws the result away")
                }
            };
            let subject = text.get(span.start as usize..span.end as usize).unwrap_or_default();
            out.push(Finding::new(&RULE, path, span, &cx.function.anchor, subject, message));
        }
    }
}

/// The callee's function metadata and whether some `return` gives a value other than `undefined`,
/// supporting both program functions and demand-loaded library functions.
fn callee_info(program: &Program, id: FunctionId) -> Option<(&Function, bool)> {
    let (files, (file, index)) = if let Some(&loc) = program.calls.functions.get(id) {
        (program.files.as_slice(), loc)
    } else {
        let &loc = program.installed.library.functions.get(id.checked_sub(program.calls.functions.len())?)?;
        (program.installed.library.files.as_slice(), loc)
    };
    Some((&files[file].functions[index], returns_value(&files[file], index)))
}

/// Whether some `return` of function `index` in `facts` gives a value other than `undefined`.
fn returns_value(facts: &FileFacts, index: usize) -> bool {
    let Some(Some(body)) = facts.flows.get(index) else { return false };
    let undefined = |local: u32| {
        let defs = body.ops.iter().filter(|op| op.defines() == Some(local));
        defs.clone().count() == 1 && defs.into_iter().all(|op| matches!(op, Op::Const { value: Const::Undefined, .. }))
    };
    body.order.iter().any(|(b, _)| matches!(body.blocks[*b as usize].term, Term::Return(Some(v)) if !undefined(v)))
}

/// What a call's arguments look like.
#[derive(Clone, Copy)]
struct Shape {
    count: usize,
    /// The first is a function literal.
    callback: bool,
    /// The first is a regex or string literal.
    pattern: bool,
}

/// Whether `receiver.method(arguments)` is a string or array method that leaves its receiver as it was.
/// Names that routers, sockets and query builders share (`replace`, `join`, `filter`) count only
/// with the arguments the string or array form takes.
fn returns_new_value(method: &str, shape: Shape) -> bool {
    match method {
        m if ALWAYS_PURE.contains(&m) => true,
        "replace" | "replaceAll" => shape.count == 2 && shape.pattern,
        "split" => shape.count <= 2 && shape.pattern,
        "filter" | "flatMap" => shape.callback,
        "repeat" => shape.count == 1,
        "with" => shape.count == 2,
        "flat" => shape.count <= 1 && !shape.callback,
        _ => false,
    }
}
