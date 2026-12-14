//! A call that only computes a value, made as a statement: `name.trim();` changes nothing. A call to
//! a function of the program counts when its summary proves it changes nothing, cannot throw and
//! returns a value. A built-in needs its library declaration and every live callback.

use crate::finding::{Finding, Span};
use crate::flow::interp::{self, Target};
use crate::flow::{
    observation,
    platform::{Of, Returns},
};
use crate::model::{Const, FileFacts, FunctionId, Op, Program, PromiseFact, Term, Test, Trust, TyTag};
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
            let Op::Call { to, new: false, .. } = op else { continue };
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
                    let Some((label, is_async, has_value)) = callee_info(program, target) else { continue };
                    if changes || promise || is_async || !has_value {
                        continue;
                    }
                    format!("`{label}(…)` only computes a value and changes nothing; this statement throws the result away")
                }
                _ => {
                    let Some(row) = observation::intrinsic(&cx, at as u32) else {
                        continue;
                    };
                    let builds = match row.of {
                        Of::Method(TyTag::Array) => row.returns == Returns::Fresh && row.tag == TyTag::Array,
                        Of::Method(TyTag::String) => matches!(row.tag, TyTag::String | TyTag::Array),
                        _ => false,
                    };
                    if !builds {
                        continue;
                    }
                    format!("`.{}(…)` returns a new value that this statement discards", row.member)
                }
            };
            let subject = text.get(span.start as usize..span.end as usize).unwrap_or_default();
            out.push(Finding::new(&RULE, path, span, &cx.function.anchor, subject, message));
        }
    }
}

/// The callee's label, async flag, and whether some `return` gives a value other than `undefined`,
/// supporting both program functions and demand-loaded library functions.
fn callee_info(program: &Program, id: FunctionId) -> Option<(String, bool, bool)> {
    if let Some(&(file, index)) = program.calls.functions.get(id) {
        let func = &program.files[file].functions[index];
        Some((func.label().to_owned(), func.is_async, returns_value(&program.files[file], index)))
    } else {
        let &(lib_file, lib_index) = program.installed.library.functions.get(id.checked_sub(program.calls.functions.len())?)?;
        let func = &program.installed.library.files[lib_file].functions[lib_index];
        Some((func.label.clone(), func.is_async, func.returns_value))
    }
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
