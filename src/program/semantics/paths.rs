//! Recover concrete call paths only for observed violations. A safe sibling must reach
//! the very same operation with a known, non-nullish receiver.
use super::{Answer, Context, Observation, check, span};
use crate::finding::{Finding, MODULE_ANCHOR, RuleId, SafeCase, TraceStep};
use crate::model::{FlowFinding, FlowKind, Op, Program, Trace};
use crate::program::places::{Body, Site, Value};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

type Callers<'a> = BTreeMap<&'a Context, Vec<&'a Context>>;

/// Walk back through matched calls. A callee with shared facts can have multiple
/// real callers. Each distinct entry gets its shortest explanation.
fn entries<'a>(callers: &Callers<'a>, target: &'a Context) -> Vec<Vec<Site>> {
    if target.entry.is_none() {
        return vec![vec![]];
    }
    let mut routes = BTreeMap::new();
    let mut next = BTreeMap::new();
    let mut queue = VecDeque::from([target]);
    while let Some(c) = queue.pop_front() {
        for &parent in callers.get(c).into_iter().flatten() {
            if parent.entry.is_none() {
                let first = c.entry.expect("callee");
                routes.entry(first).or_insert_with(|| {
                    let mut path = vec![first];
                    let mut cursor = c;
                    while cursor != target {
                        cursor = next[cursor];
                        path.push(cursor.entry.expect("intermediate call"));
                    }
                    path
                });
            } else if parent != target && !next.contains_key(parent) {
                next.insert(parent, c);
                queue.push_back(parent);
            }
        }
    }
    routes.into_values().collect()
}

fn short_call_label(raw: &str) -> String {
    let collapsed: String = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    const MAX: usize = 80;
    if collapsed.chars().count() <= MAX {
        return collapsed;
    }
    let mut out: String = collapsed.chars().take(MAX - 1).collect();
    out.push('…');
    out
}

fn describe(program: &Program, at: Site, sites: &[Site], receiver: &Value) -> Trace {
    let source = |site: Site| {
        let path = &program.files[site.body.file(program)].path;
        let s = span(program, site);
        let text = &program.snapshot.text(path).expect("analyzed source")[s.start as usize..s.end as usize];
        (path.clone(), s, text)
    };
    let input = sites.first().map(|&site| source(site).2.to_owned());
    let mut trace = Trace::new(Vec::new(), input);
    for &site in sites {
        let (path, span, text) = source(site);
        let note = if matches!(site.body.flow(program).expect("solved body").ops[site.op as usize], Op::Call { .. }) {
            format!("calls `{text}`")
        } else {
            format!("`{text}` supplies the receiver")
        };
        trace.steps.push(TraceStep { path, span, note });
    }
    let (path, span, text) = source(at);
    let value = match receiver {
        Value::Null => "null",
        Value::Absent | Value::Undefined => "undefined",
        Value::Bool(true) => "true",
        Value::Bool(false) => "false",
        Value::Object(_) => "object",
        Value::Function(..) => "function",
        Value::Number(_) => "number",
        Value::Text(_) => "string",
        Value::Unknown => unreachable!("an open observation is neither path"),
    };
    let note = if receiver.nullish() {
        trace.reason = Some(format!("The receiver is `{value}` when the property is read."));
        format!("`{text}` throws on `{value}`")
    } else {
        format!("`{text}` has a non-nullish receiver")
    };
    trace.changes.entry(trace.steps.len()).or_default().insert("receiver".into(), value.into());
    trace.steps.push(TraceStep { path, span, note });
    trace
}

pub fn findings(program: &Program, modules: &mut Vec<Finding>) -> Vec<FlowFinding> {
    let model = &program.calls.semantics;
    let mut failures = BTreeMap::<Site, Vec<_>>::new();
    for (context, case) in &model.cases {
        for (&at, reasons) in &case.reasons {
            if check(model, Observation { at, context }) == Answer::Violated {
                failures.entry(at).or_default().push((context.as_ref(), reasons, &case.accesses[&at].receiver));
            }
        }
    }
    if failures.is_empty() {
        return Vec::new();
    }
    let mut callers = Callers::new();
    let mut alternatives = BTreeMap::<_, Vec<_>>::new();
    for (context, case) in &model.cases {
        for (_, child) in &case.calls {
            callers.entry(child).or_default().push(context);
        }
        if context.entry.is_some() {
            for (&at, access) in &case.accesses {
                if failures.contains_key(&at) && check(model, Observation { at, context }) == Answer::Established {
                    alternatives.entry((at, context.phase)).or_default().push((context.as_ref(), &access.receiver));
                }
            }
        }
    }
    let mut findings = Vec::new();
    let mut seen = BTreeSet::new();
    for (at, mut observations) in failures {
        if program.files[at.body.file(program)].kind == crate::model::FileKind::Test {
            continue;
        }
        let operation = span(program, at);
        let mut safe_cases = BTreeMap::new();
        // An externally callable body can also be reached by real callers. Prefer
        // their evidence to a root walk reproducing the very same failing read.
        observations.sort_by_key(|(context, _, _)| context.entry.is_none());
        let mut witnessed = BTreeSet::new();
        for (context, reasons, receiver) in observations {
            let proof = (context.phase, reasons, receiver);
            if context.entry.is_none() && witnessed.contains(&proof) {
                continue;
            }
            let safe = safe_cases.entry(context.phase).or_insert_with(|| {
                alternatives.get(&(at, context.phase))?.iter().find_map(|(other, value)| {
                    let path = entries(&callers, other).into_iter().min_by_key(Vec::len)?;
                    let trace = describe(program, at, &path, value);
                    Some(Box::new(SafeCase { input: trace.input, steps: trace.steps, changes: trace.changes }))
                })
            });
            let mut chains: Vec<_> = entries(&callers, context)
                .into_iter()
                .filter(|chain| {
                    !(matches!(at.body, Body::Function(_)) && chain.is_empty() && reasons.iter().all(|r| r.body == at.body))
                        && chain.first().is_none_or(|site| program.files[site.body.file(program)].kind != crate::model::FileKind::Test)
                })
                .collect();
            chains.sort_by_key(Vec::len);
            for mut chain in chains {
                chain.extend(reasons);
                if !seen.insert((at.body, operation, context.phase, receiver)) {
                    continue;
                }
                witnessed.insert(proof);
                let mut trace = describe(program, at, &chain, receiver);
                trace.safe.clone_from(safe);
                let label = trace.input.as_deref().map(short_call_label).unwrap_or_else(|| "this call".to_string());
                let message =
                    format!("{label} reaches a property read on `{}`", if *receiver == Value::Null { "null" } else { "undefined" });
                match at.body {
                    Body::Module(file) => {
                        let rule = RuleId::parse("null-deref-on-feasible-path").expect("registered value rule").rule();
                        let path = &program.files[file].path;
                        let text = &program.snapshot.text(path).expect("source")[operation.start as usize..operation.end as usize];
                        let mut finding = Finding::new(rule, path, operation, MODULE_ANCHOR, text, message);
                        trace.attach(&mut finding);
                        modules.push(finding);
                    }
                    Body::Function(function) => {
                        findings.push(FlowFinding { kind: FlowKind::NullDerefOnFeasiblePath, function, span: operation, message, trace })
                    }
                }
            }
        }
    }
    findings
}
