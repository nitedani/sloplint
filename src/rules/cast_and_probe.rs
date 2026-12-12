use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, MODULE_ANCHOR, Witness};
use crate::model::{CastProbeFact, FileFacts, FileKind, Program};
use std::collections::BTreeMap;

pub static RULE: Rule = Rule {
    id: "cast-and-probe",
    summary: "Values cast to `Record<string, unknown>`, `any` or an index signature and then probed member by member: five or more in one function, or eight in one file",
    help: "decode the value once at the boundary with a parser or a type guard, and pass the typed result on",
    profile: None,
    priority: Priority::P2,
    category: Category::Types,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

/// Probes in one function that make a finding.
const FUNCTION_MIN: usize = 5;
/// Probes in one file that make a finding at its worst function.
const FILE_MIN: usize = 8;
/// Probes a finding lists.
const WITNESSES: usize = 6;

fn run(program: &Program, out: &mut Vec<Finding>) {
    for facts in program.files.iter().filter(|f| f.kind == FileKind::Source) {
        // A callback run in place belongs to the function it is written in.
        let mut by_function: BTreeMap<Option<usize>, Vec<&CastProbeFact>> = BTreeMap::new();
        for probe in &facts.seams.cast_probes {
            let mut function = probe.function;
            while let Some(f) = function.filter(|f| facts.functions[*f].inline) {
                function = facts.functions[f].parent;
            }
            by_function.entry(function).or_default().push(probe);
        }
        let mut reported = false;
        for (function, probes) in &by_function {
            if let Some(function) = function.filter(|_| probes.len() >= FUNCTION_MIN) {
                reported = true;
                out.push(finding(facts, Some(function), probes, probes.len(), "in this function"));
            }
        }
        let total = facts.seams.cast_probes.len();
        if !reported && total >= FILE_MIN {
            let (function, probes) = by_function.iter().max_by_key(|(_, p)| p.len()).expect("a file with probes has a worst function");
            out.push(finding(facts, *function, probes, total, "in this file"));
        }
    }
}

fn finding(facts: &FileFacts, function: Option<usize>, probes: &[&CastProbeFact], count: usize, scope: &str) -> Finding {
    let message = format!("{count} values are cast to a loose type and probed member by member {scope}");
    let mut finding = match function.map(|f| &facts.functions[f]) {
        Some(function) => {
            let mut finding = Finding::new(&RULE, &facts.path, function.span, &function.anchor, "", message);
            finding.content = function.content;
            finding
        }
        None => Finding::new(&RULE, &facts.path, probes[0].span, MODULE_ANCHOR, &probes[0].text, message),
    };
    finding.measure = count as u32;
    for probe in probes.iter().take(WITNESSES) {
        finding.witness.push(Witness { path: facts.path.clone(), span: probe.span, note: format!("`{}`", probe.text) });
    }
    finding
}
