use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Span, Witness};
use crate::model::{DecisionKind, Program};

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
        let text = program.snapshot.text(&facts.path).map_or("", |t| &t[..]);
        let aborted: Vec<Span> = facts
            .decisions
            .iter()
            .filter(|d| {
                d.kind == DecisionKind::Guard
                    && d.anchor == function.anchor
                    && tests_aborted(&text[d.span.start as usize..d.span.end as usize])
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
    condition.ends_with(".aborted") && condition.chars().all(reads)
}
