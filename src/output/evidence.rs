//! One projection of ordered observations for every structured report.
use super::{Report, position};
use crate::finding::{Changes, Finding, Span, TraceStep};
use crate::model::RepoPath;
use serde_json::{Value, json};
use std::fmt::Write;

fn steps(report: &Report, path: &[TraceStep], changes: &Changes) -> Vec<Value> {
    path.iter()
        .enumerate()
        .map(|(i, t)| {
            let function = report.program.function_at(&t.path, t.span).map(|id| report.program.function(id).label());
            json!({"path":t.path.as_str(),"span":position(t.span),"note":t.note,"function":function,"changes":changes.get(&i)})
        })
        .collect()
}

pub(super) fn project(report: &Report, f: &Finding, out: &mut Value) {
    let e = &f.evidence;
    out["causeId"] = json!(f.key().as_str());
    if f.trace.is_empty() && e.input.is_none() && e.safe.is_none() && e.reason.is_none() {
        return;
    }
    out["traceInput"] = json!(e.input);
    out["trace"] = steps(report, &f.trace, &e.changes).into();
    let safe = e.safe.as_ref().map(|s| {
        let prefix =
            f.trace.iter().zip(&s.steps).enumerate().take_while(|(i, (a, b))| a == b && e.changes.get(i) == s.changes.get(i)).count();
        json!({"traceInput":s.input,"trace":steps(report,&s.steps,&s.changes),"commonPrefix":prefix})
    });
    out["evidence"] = json!({"version":1,"reason":e.reason,"safe":safe});
}

pub(super) fn text(out: &mut String, f: &Finding, prefix: &str) {
    let e = &f.evidence;
    if let Some(reason) = &e.reason {
        let _ = writeln!(out, "{prefix}{reason}");
    }
    let mut path = |label: &str, input: &Option<String>, steps: &[TraceStep], changes: &Changes| {
        if !label.is_empty() {
            let _ = writeln!(out, "{prefix}{label}");
        }
        if let Some(input) = input {
            let _ = writeln!(out, "{prefix}Input   {input}");
        }
        for (i, t) in steps.iter().enumerate() {
            let _ = write!(out, "{prefix}= trace {}: {}:{}:{}: {}", i + 1, t.path, t.span.line, t.span.column, t.note);
            if let Some(values) = changes.get(&i) {
                for (name, value) in values {
                    let _ = write!(out, "  {name} = {value}");
                }
            }
            out.push('\n');
        }
    };
    path(if e.safe.is_some() { "Failure" } else { "" }, &e.input, &f.trace, &e.changes);
    if let Some(s) = &e.safe {
        path("Safe case", &s.input, &s.steps, &s.changes)
    }
}

pub(super) fn region(source: Option<&str>, span: Span) -> Value {
    let fallback = json!({"startLine":span.line.max(1),"startColumn":span.column.max(1)});
    let Some(text) = source else { return fallback };
    let (a, b) = (span.start as usize, span.end as usize);
    let Some(slice) = text.get(a..b) else { return fallback };
    if a == 0 && b == 0 && (span.line > 1 || span.column > 1) {
        return fallback;
    }
    let line = span.line.max(1);
    let start = text[..a].rsplit_once('\n').map_or(&text[..a], |(_, s)| s);
    let start_col = start.encode_utf16().count() + 1;
    let end_col = slice.rsplit_once('\n').map_or_else(|| start_col + slice.encode_utf16().count(), |(_, s)| 1 + s.encode_utf16().count());
    json!({"startLine":line,"startColumn":start_col,"endLine":line as usize+slice.matches('\n').count(),"endColumn":end_col,"byteOffset":a,"byteLength":b-a})
}

pub(super) fn artifact(path: &str) -> Value {
    let mut uri = String::new();
    for b in path.bytes() {
        if b.is_ascii_alphanumeric() || b"/-._~".contains(&b) {
            uri.push(b as char)
        } else {
            let _ = write!(uri, "%{b:02X}");
        }
    }
    json!({"uri":uri,"uriBaseId":"%SRCROOT%"})
}

pub(super) fn location(report: &Report, path: &RepoPath, span: Span) -> Value {
    let source = report.head.text(path).map(|s| s.as_ref());
    json!({"physicalLocation":{"artifactLocation":artifact(path.as_str()),"region":region(source,span)}})
}

pub(super) fn flows(report: &Report, f: &Finding) -> Value {
    let path = |label: &str, input: &Option<String>, steps: &[TraceStep], changes: &Changes| {
        let mut initial = json!({});
        if let Some(input) = input {
            initial["traceInput"] = json!({"text":input})
        }
        let locations = steps
            .iter()
            .enumerate()
            .map(|(i, t)| {
                let mut loc = location(report, &t.path, t.span);
                loc["message"] = json!({"text":t.note});
                let mut state = json!({});
                for (name, value) in changes.get(&i).into_iter().flatten() {
                    state[name] = json!({"text":value.to_string()});
                }
                json!({"location":loc,"executionOrder":i+1,"state":state})
            })
            .collect::<Vec<_>>();
        json!({"message":{"text":label},"initialState":initial,"locations":locations})
    };
    let e = &f.evidence;
    let mut flows = vec![path("Failure", &e.input, &f.trace, &e.changes)];
    if let Some(s) = &e.safe {
        flows.push(path("Safe case", &s.input, &s.steps, &s.changes))
    }
    json!([{"threadFlows":flows}])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{Filters, Policy};
    use crate::finding::{RuleId, SafeCase};
    use crate::model::{FlowFinding, FlowKind, Trace};
    use crate::output::{self, Format};
    use crate::snapshot::Snapshot;
    use crate::{diff, flow, impact, plan, program, targets, view};

    #[test]
    fn region_counts_utf16_units_and_preserves_original_byte_range() {
        let src = "é😀ab\r\n𐐀x";
        let span = Span { start: 6, end: 15, line: 1, column: 3 };
        assert_eq!(region(Some(src), span), json!({"startLine":1,"startColumn":4,"endLine":2,"endColumn":4,"byteOffset":6,"byteLength":9}));
    }

    #[test]
    fn full_paired_trace_through_the_flow_bridge() {
        let src = "export function read() { return '</script>' }";
        let snapshot = Snapshot::from_texts(&[("src/read.ts", src)]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let mut program = program::analyze(&snapshot, &policy).unwrap().program;
        let span = Span { start: 32, end: 43, line: 1, column: 33 };
        let steps =
            (1..=73).map(|i| TraceStep { path: RepoPath::new("src/read.ts"), span, note: format!("event {i}") }).collect::<Vec<_>>();
        let input = "🌲</script>\r\n\u{1}\\";
        let kind = FlowKind::FalsyCaughtValue;
        program.flow.findings = vec![FlowFinding {
            kind,
            function: 0,
            span,
            message: "Missing reply".into(),
            trace: Trace::new(steps.clone(), Some(input.into())),
        }];
        let rule = RuleId::parse("falsy-caught-value").unwrap().rule();
        let mut finding = flow::report::findings(&program, kind, rule).next().unwrap();
        assert_eq!(finding.trace, steps);
        assert_eq!(finding.evidence.input.as_deref(), Some(input));
        finding.evidence.changes.entry(72).or_default().insert("ready".into(), json!(false));
        let mut safe = SafeCase { input: Some("ready".into()), steps, ..Default::default() };
        safe.changes.entry(72).or_default().insert("ready".into(), json!(true));
        finding.evidence.safe = Some(Box::new(safe));
        let reported = diff::full_scan(&program, vec![finding], &policy);
        let plan = plan::Plan::default();
        let targets = targets::synthesize(&reported, &[1], &targets::Extents::default(), &snapshot);
        let report = Report {
            reported: &reported,
            impacts: &[1],
            rank: impact::rank(&plan, &[1]),
            targets: &targets,
            plan: &plan,
            program: &program,
            inherited: 0,
            head: &snapshot,
            commit: None,
            repo: "app".into(),
            branch: None,
            base: None,
            policy: &policy,
            files: output::FileCounts { analyzed: 1, generated: 0, unparsed: 0, skipped: vec![] },
            suppressions: 0,
            suppressions_added: None,
            policy_changed: false,
            coverage: Default::default(),
            closures: None,
            mass: None,
            sort: output::Sort::Priority,
            top: None,
            lane: view::LaneFilter::All,
            summary: false,
            blobs_read: 0,
            blobs_skipped: 0,
        };
        let text = output::render(Format::Text, &report);
        assert!(text.contains(input) && text.contains("trace 73:") && text.contains("Safe case") && text.contains("ready = false"));
        let json = output::json_report(&report);
        let item = &json["findings"][0];
        assert_eq!(item["traceInput"], input);
        assert_eq!(item["trace"][72]["note"], "event 73");
        assert_eq!(item["evidence"]["safe"]["commonPrefix"], 72);
        let sarif = output::sarif(&report);
        let flows = &sarif["runs"][0]["results"][0]["codeFlows"][0]["threadFlows"];
        assert_eq!(flows[0]["initialState"]["traceInput"]["text"], input);
        assert_eq!(flows[0]["locations"][72]["state"]["ready"]["text"], "false");
        assert_eq!(flows[1]["locations"][72]["state"]["ready"]["text"], "true");
        let html = output::render(Format::Html, &report);
        assert!(!html.contains("🌲</script>"));
        let data_gz = html.split_once("id=\"slopzero-data-gz\">").unwrap().1.split_once("</script>").unwrap().0;
        let raw = base64::Engine::decode(&base64::engine::general_purpose::STANDARD, data_gz).unwrap();
        let decoded: Value = serde_json::from_reader(flate2::read::GzDecoder::new(raw.as_slice())).unwrap();
        assert_eq!(decoded["findings"][0], *item);
    }
}
