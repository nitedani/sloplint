use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::Program;

pub static RULE: Rule = Rule {
    id: "missing-abort-propagation",
    summary: "A call to `fetch`, or to a function of this repository that takes a signal, from a function with an `AbortSignal` in scope that it does not pass",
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
    use crate::model::{AsyncEventKind, Callee, FileKind, Owner};

    for (id, &(file, index)) in program.calls.functions.iter().enumerate() {
        let facts = &program.files[file];
        if facts.kind != FileKind::Source {
            continue;
        }
        let Some(trace) = facts.async_traces.iter().find(|t| t.function == index && t.has_signal_param) else { continue };
        let function = &facts.functions[index];
        for event in trace.events.iter().filter(|e| e.kind == (AsyncEventKind::SignalCall { passes_signal: false })) {
            let Some(call_index) = event.call else { continue };
            let call = &function.calls[call_index];
            let fetch = call.name == "fetch"
                && matches!(call.callee, Callee::Unknown)
                && (call.receiver == Owner::NoReceiver || matches!(call.root.as_deref(), Some("globalThis" | "window")));
            let accepts_signal = program.calls.targets[id][call_index].is_some_and(|callee| {
                let (target_file, target_index) = program.calls.functions[callee];
                let target = &program.files[target_file];
                target.functions[target_index].accepts_signal()
                    || target.async_traces.iter().any(|trace| trace.function == target_index && trace.has_signal_param)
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
}
