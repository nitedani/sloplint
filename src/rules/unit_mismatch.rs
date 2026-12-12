//! `setTimeout(retry, delaySeconds)` or `wait(timeoutMinutes)` for `wait(timeoutMs)`: a value in
//! one unit handed to a slot that names another, off by a factor of 1000 or 60.

use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{Owner, Program};

pub static RULE: Rule = Rule {
    id: "unit-mismatch",
    summary: "An argument whose name carries one unit passed where the parameter names another: `delaySeconds` to `setTimeout`, `sizeKb` to `maxBytes`",
    help: "convert the value, and name it after the unit it holds",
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum Unit {
    Milliseconds,
    Seconds,
    Minutes,
    Bytes,
    Kilobytes,
    Megabytes,
}

impl Unit {
    fn label(self) -> &'static str {
        match self {
            Unit::Milliseconds => "milliseconds",
            Unit::Seconds => "seconds",
            Unit::Minutes => "minutes",
            Unit::Bytes => "bytes",
            Unit::Kilobytes => "kilobytes",
            Unit::Megabytes => "megabytes",
        }
    }

    fn is_time(self) -> bool {
        matches!(self, Unit::Milliseconds | Unit::Seconds | Unit::Minutes)
    }
}

/// The unit a name ends in: `timeoutMs`, `delay_seconds`, `MAX_KB`.
fn unit(name: &str) -> Option<Unit> {
    let words = crate::front::local::words(name);
    if words.len() < 2 {
        return None;
    }
    Some(match words.last()?.as_str() {
        "ms" | "millis" | "milliseconds" => Unit::Milliseconds,
        "sec" | "secs" | "seconds" => Unit::Seconds,
        "min" | "mins" | "minutes" => Unit::Minutes,
        "bytes" => Unit::Bytes,
        "kb" | "kib" | "kilobytes" => Unit::Kilobytes,
        "mb" | "mib" | "megabytes" => Unit::Megabytes,
        _ => return None,
    })
}

/// Timer globals and the argument that holds their delay in milliseconds.
const TIMERS: &[(&str, usize)] = &[("setTimeout", 1), ("setInterval", 1)];

fn run(program: &Program, out: &mut Vec<Finding>) {
    for caller in 0..program.calls.functions.len() {
        let function = program.function(caller);
        let path = program.function_path(caller);
        for (call, target) in function.calls.iter().zip(&program.calls.targets[caller]) {
            let slots: Vec<(usize, Unit, Option<Witness>)> = match target {
                Some(target) => {
                    let callee = program.function(*target);
                    let witness =
                        Witness { path: program.function_path(*target).clone(), span: callee.span, note: "the parameter".to_string() };
                    callee
                        .params
                        .iter()
                        .enumerate()
                        .filter_map(|(i, p)| Some((i, unit(p.name.as_deref()?)?, Some(witness.clone()))))
                        .collect()
                }
                None if call.receiver == Owner::NoReceiver || call.root.as_deref() == Some("window") => {
                    TIMERS.iter().filter(|(name, _)| *name == call.name).map(|(_, i)| (*i, Unit::Milliseconds, None)).collect()
                }
                None => Vec::new(),
            };
            for (index, expected, witness) in slots {
                let Some(arg) = call.args.get(index).and_then(Option::as_deref) else { continue };
                let Some(actual) = unit(arg) else { continue };
                if actual == expected || actual.is_time() != expected.is_time() {
                    continue;
                }
                let message = format!("`{arg}` holds {} but `{}` takes {}", actual.label(), call.name, expected.label());
                let mut finding = Finding::new(&RULE, path, call.span, &function.anchor, &format!("{}:{arg}", call.name), message);
                finding.witness.extend(witness);
                out.push(finding);
            }
        }
    }
}
