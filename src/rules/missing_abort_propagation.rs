//! A signal in scope that a call does not get, where the callee would honor it; and a function that
//! takes a signal and never reads it, so cancelling its caller does not stop it.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Span, Witness};
use crate::flow::interp;
use crate::model::{DecisionKind, FileKind, FunctionId, Param, Program};

pub static RULE: Rule = Rule {
    id: "missing-abort-propagation",
    summary: "A call to `fetch`, or to a function of this repository that reads the signal it takes, from a function with an `AbortSignal` in scope that it does not pass; or a function that takes a signal and never reads it",
    help: "pass the signal on, so cancelling the caller cancels the work",
    profile: None,
    priority: Priority::P2,
    category: Category::Async,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

fn run(program: &Program, out: &mut Vec<Finding>) {
    for id in 0..program.calls.functions.len() {
        let before = out.len();
        calls(program, id, out);
        // A call that does not get the signal is the same fault, and the place to fix it.
        if out.len() == before {
            dropped(program, id, out);
        }
    }
}

/// Reports the calls of function `id` that do not get the signal in scope and would honor it.
fn calls(program: &Program, id: FunctionId, out: &mut Vec<Finding>) {
    use crate::model::{AsyncEventKind, Callee, Owner};

    let (file, index) = program.calls.functions[id];
    let facts = &program.files[file];
    if facts.kind != FileKind::Source {
        return;
    }
    let Some(trace) = facts.async_traces.iter().find(|t| t.function == index && t.has_signal_param) else { return };
    let function = &facts.functions[index];
    let text = program.snapshot.text(&facts.path).map_or("", |t| &t[..]);
    let aborted: Vec<Span> = facts
        .decisions
        .iter()
        .filter(|d| {
            d.kind == DecisionKind::Guard && d.anchor == function.anchor && tests_aborted(&text[d.span.start as usize..d.span.end as usize])
        })
        .map(|d| d.span)
        .collect();
    for event in trace.events.iter().filter(|e| e.kind == (AsyncEventKind::SignalCall { passes_signal: false })) {
        // Under `if (signal.aborted) return …` the signal has already fired: there is nothing left to forward.
        if aborted.iter().any(|guard| guard.contains(event.span)) {
            continue;
        }
        let Some(call_index) = event.call else { continue };
        let call = &function.calls[call_index];
        let fetch = call.name == "fetch"
            && matches!(call.callee, Callee::Unknown)
            && (call.receiver == Owner::NoReceiver || matches!(call.root.as_deref(), Some("globalThis" | "window")));
        // A callee that drops the signal it takes is reported itself; passing it one changes nothing.
        let accepts_signal = program.calls.targets[id][call_index].is_some_and(|callee| {
            let (target_file, target_index) = program.calls.functions[callee];
            let target = &program.files[target_file];
            let takes = target.functions[target_index].accepts_signal()
                || target.async_traces.iter().any(|trace| trace.function == target_index && trace.has_signal_param);
            takes && unread_signal(program, callee).is_none()
        });
        if !fetch && !accepts_signal {
            continue;
        }
        let message = format!("`{}` is called without forwarding the signal in scope", call.name);
        let mut finding = Finding::new(&RULE, &facts.path, event.span, &function.anchor, &call.name, message);
        finding.witness.push(Witness {
            path: facts.path.clone(),
            span: function.span,
            note: "a signal is in scope in this function".to_string(),
        });
        finding.witness.push(Witness {
            path: facts.path.clone(),
            span: event.span,
            note: format!("calls `{}` without a signal", call.name),
        });
        out.push(finding);
    }
}

/// `if (signal.aborted) …` or `if (options.signal?.aborted) …`: an `if` whose whole condition is an abort check.
fn tests_aborted(statement: &str) -> bool {
    let Some(open) = statement.strip_prefix("if").map(str::trim_start).and_then(|rest| rest.strip_prefix('(')) else { return false };
    let mut depth = 1;
    let Some(end) = open.char_indices().find_map(|(i, c)| {
        depth += match c {
            '(' => 1,
            ')' => -1,
            _ => 0,
        };
        (depth == 0).then_some(i)
    }) else {
        return false;
    };
    let condition = open[..end].trim();
    let reads = |c: char| c.is_alphanumeric() || "_$.?".contains(c);
    condition.split("||").any(|arm| {
        let arm = arm.trim();
        arm.ends_with(".aborted") && arm.chars().all(reads)
    })
}

/// Reports function `id` when it takes a signal and never reads it.
fn dropped(program: &Program, id: FunctionId, out: &mut Vec<Finding>) {
    let (file, index) = program.calls.functions[id];
    let facts = &program.files[file];
    let function = &facts.functions[index];
    if facts.kind != FileKind::Source || function.inline || function.class.is_some() {
        return;
    }
    let Some(param) = unread_signal(program, id) else { return };
    let Some(name) = function.params[param].name.as_deref().filter(|n| !n.starts_with('_')) else { return };
    let message = format!("`{}` takes `{name}` and never reads it, so cancelling its caller does not stop it", function.label());
    let mut finding = Finding::new(&RULE, &facts.path, function.span, &function.anchor, name, message);
    finding.content = function.content;
    out.push(finding);
}

/// The parameter of function `id` that is an `AbortSignal` its body never reads, nor a closure of it.
fn unread_signal(program: &Program, id: FunctionId) -> Option<usize> {
    let function = program.function(id);
    let param = function.params.iter().position(is_signal)?;
    let cx = interp::Cx::new(program, &program.summaries, id)?;
    let unread = !cx.body.opaque && param < usize::from(cx.body.params) && cx.reads[param] == 0 && !cx.body.locals[param].captured;
    unread.then_some(param)
}

/// A parameter that is the signal itself, `signal` or typed `AbortSignal`, not an options object holding one.
fn is_signal(param: &Param) -> bool {
    let typed = param.type_text.as_deref().is_some_and(|t| t.split(|c: char| !c.is_alphanumeric() && c != '_').any(|n| n == "AbortSignal"));
    let holds = param.type_text.as_deref().is_some_and(|t| t.contains("signal:") || t.contains("signal?:"));
    !param.rest && (param.name.as_deref() == Some("signal") || typed && !holds)
}
