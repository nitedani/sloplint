//! Renders `--study` reports as terminal text, JSON, or an offline HTML Study Laboratory.

use super::{Format, count, esc, html, pretty};
use crate::study::{StudyCase, StudyReport};
use serde_json::json;
use std::fmt::Write;

pub fn render(format: Format, compact: bool, report: &StudyReport) -> String {
    match format {
        Format::Text => text(report),
        Format::Json => pretty(&serde_json::to_value(report).expect("StudyReport serializes")),
        Format::Html => render_html(report, compact),
        Format::Sarif => {
            debug_assert!(false, "--study rejects --format sarif in CLI validation");
            pretty(&serde_json::to_value(report).expect("StudyReport serializes"))
        }
    }
}

fn text(report: &StudyReport) -> String {
    if report.cases.is_empty() {
        return format!("slopzero study ({}): 0 cases found\n", report.study.as_str());
    }
    let mut out = String::new();
    for case in &report.cases {
        write_case_text(&mut out, case);
    }
    let _ = writeln!(
        out,
        "slopzero study ({}): {} · analysis {}ms · study {}ms",
        report.study.as_str(),
        count(report.cases.len(), "case"),
        report.analysis_ms,
        report.study_ms
    );
    out
}

fn write_case_text(out: &mut String, case: &StudyCase) {
    let _ = writeln!(out, "[{}] {} ({})", case.study, case.title, case.status.label());
    if !case.headline.is_empty() {
        let _ = writeln!(out, "  {}", case.headline);
    }
    if !case.scope.is_empty() {
        let _ = writeln!(out, "  scope: {}", case.scope);
    }
    for site in &case.sites {
        let _ = writeln!(out, "  site: {}:{}:{}  {}", site.path, site.line, site.column, site.label);
        if !site.excerpt.is_empty() {
            let _ = writeln!(out, "    {}", site.excerpt);
        }
    }
    for (label, value) in &case.summary_metrics {
        let _ = writeln!(out, "  {label}: {value}");
    }
    if !case.input.is_empty() {
        let _ = writeln!(out, "  input: {}", case.input);
    }
    for obs in &case.observations {
        let _ = writeln!(out, "  - {obs}");
    }
    for alt in &case.alternatives {
        let state = if alt.breaks { "breaks" } else { "ok" };
        let _ = writeln!(out, "  alt [{}] ({state}): {}", alt.label, alt.summary);
        for line in &alt.outcome {
            let _ = writeln!(out, "    => {line}");
        }
        if let Some(code) = &alt.code {
            for line in code.lines() {
                let _ = writeln!(out, "    | {line}");
            }
        }
    }
    if !case.coverage.is_empty() {
        let _ = writeln!(out, "  coverage: {}", case.coverage);
    }
    if let Some(reason) = &case.unknown_reason {
        let _ = writeln!(out, "  unknown: {reason}");
    }
    out.push('\n');
}

fn study_identity(report: &StudyReport) -> String {
    let short = |rev: &str| rev.chars().take(7).collect::<String>();
    let rev = match (&report.base, &report.head) {
        (Some(base), Some(head)) => format!(" · {} → {}", short(base), short(head)),
        (None, Some(head)) => format!(" · {}", short(head)),
        _ => String::new(),
    };
    format!("{} / study: {}{rev}", report.repo, report.study.as_str())
}

fn study_details(report: &StudyReport) -> String {
    let mut out = String::from(
        r#"<section id="summary"><details class="menu"><summary title="Study details" aria-label="Study details"></summary><div class="panel"><h3>Study details</h3><dl>"#,
    );
    let mut row = |label: &str, value: String| {
        let _ = write!(out, "<dt>{label}</dt><dd>{}</dd>", esc(&value));
    };
    row("Study", report.study.as_str().to_string());
    row("Cases", report.cases.len().to_string());
    row("Analysis", format!("{} ms", report.analysis_ms));
    row("Study time", format!("{} ms", report.study_ms));
    if let Some(head) = &report.head {
        row("Head", head.chars().take(12).collect());
    }
    if let Some(base) = &report.base {
        row("Base", base.chars().take(12).collect());
    }
    out.push_str("</dl></div></details></section>");
    out
}

fn render_html(report: &StudyReport, compact: bool) -> String {
    let mut body = study_details(report);
    body.push_str(r#"</aside><main id="results" tabindex="-1"><section id="problems"><noscript>"#);
    if report.cases.is_empty() {
        let _ = write!(
            body,
            "<h2>slopzero study ({})</h2><p>0 cases found. Enable scripting for the interactive Study Laboratory.</p>",
            esc(report.study.as_str())
        );
    } else {
        let _ = write!(body, "<h2>slopzero study ({}) — {}</h2>", esc(report.study.as_str()), esc(&count(report.cases.len(), "case")));
        for case in &report.cases {
            let _ = write!(body, "<article><h3>{} ({})</h3><p>{}</p>", esc(&case.title), esc(case.status.label()), esc(&case.headline));
            if !case.input.is_empty() {
                let _ = write!(body, "<p>Input <code>{}</code></p>", esc(&case.input));
            }
            if !case.observations.is_empty() {
                body.push_str("<ul>");
                for obs in &case.observations {
                    let _ = write!(body, "<li>{}</li>", esc(obs));
                }
                body.push_str("</ul>");
            }
            body.push_str("</article>");
        }
        body.push_str("<p>Enable scripting to explore interactive scenarios.</p>");
    }
    body.push_str(
        r#"</noscript></section><section id="plan"></section><section id="diffs"></section><section id="targets"></section><section id="clusters"></section><section id="audit"></section><section id="advice"></section></main></div>"#,
    );
    let data = serde_json::to_value(report).expect("StudyReport serializes");
    let view = json!({ "paths": {}, "rows": [] });
    html::render_shell(&report.repo, &study_identity(report), &body, &data, &view, compact)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::study::{StudyAlternative, StudyKind, StudySite, StudyStatus};
    use base64::{Engine as _, engine::general_purpose::STANDARD};
    use flate2::read::GzDecoder;
    use serde_json::Value;

    fn sample_report() -> StudyReport {
        StudyReport {
            version: 1,
            study: StudyKind::All,
            repo: "demo".into(),
            head: Some("abcdef1234567".into()),
            base: Some("1234567abcdef".into()),
            analysis_ms: 42,
            study_ms: 7,
            cases: vec![StudyCase {
                study: "chunks".into(),
                id: "tailer-1".into(),
                title: "Chunked UTF-8 decode in JsonlTailer.pull".into(),
                headline: "240 of 256 byte splits silently alter valid JSON".into(),
                status: StudyStatus::Witness,
                scope: "append-only · full reads".into(),
                assumptions: vec!["UTF-8 input".into()],
                source_digests: vec![("src/tail.ts".into(), "sha256:abc".into())],
                sites: vec![StudySite {
                    path: "src/tail.ts".into(),
                    line: 68,
                    column: 12,
                    label: "per-chunk decode".into(),
                    excerpt: "chunk.toString('utf8')".into(),
                }],
                summary_metrics: vec![("Partitions".into(), "256".into()), ("Changed".into(), "240".into())],
                input: "\"é💡\"\n".into(),
                observations: vec!["Cuts after bytes 2, 4, 5, 6 corrupt the decoded string.".into()],
                alternatives: vec![StudyAlternative {
                    id: "split-2".into(),
                    label: "Split after byte 2".into(),
                    summary: "Produces replacement characters".into(),
                    outcome: vec!["JSON valid".into(), "Output changed".into()],
                    code: Some("chunk.toString('utf8')".into()),
                    highlight: Some("after byte 2".into()),
                    breaks: true,
                }],
                interactive: Some(json!({ "kind": "chunks", "bytes": [34, 195, 169, 34, 10] })),
                coverage: "exhaustive for 9-byte fixture".into(),
                unknown_reason: None,
            }],
        }
    }

    #[test]
    fn renders_empty_and_populated_study_reports() {
        let empty = StudyReport {
            version: 1,
            study: StudyKind::Consumers,
            repo: "demo".into(),
            head: None,
            base: None,
            analysis_ms: 10,
            study_ms: 1,
            cases: Vec::new(),
        };
        assert_eq!(render(Format::Text, false, &empty), "slopzero study (consumers): 0 cases found\n");

        let report = sample_report();
        let txt = render(Format::Text, false, &report);
        assert!(txt.contains("[chunks] Chunked UTF-8 decode in JsonlTailer.pull (witness)"), "{txt}");
        assert!(txt.contains("240 of 256 byte splits silently alter valid JSON"), "{txt}");
        assert!(txt.contains("src/tail.ts:68:12"), "{txt}");
        assert!(txt.contains("Partitions: 256"), "{txt}");

        let json_str = render(Format::Json, false, &report);
        let expected: Value = serde_json::from_str(&json_str).unwrap();
        assert_eq!(expected["study"], "all");
        assert_eq!(expected["cases"][0]["status"], "witness");

        let html = render(Format::Html, false, &report);
        let embedded =
            html.split_once(r#"<script type="application/json" id="slopzero-data">"#).unwrap().1.split_once("</script>").unwrap().0;
        let parsed: Value = serde_json::from_str(embedded).unwrap();
        assert_eq!(parsed, expected);

        let compact = render(Format::Html, true, &report);
        let gz = compact
            .split_once(r#"<script type="application/gzip+base64" id="slopzero-data-gz">"#)
            .unwrap()
            .1
            .split_once("</script>")
            .unwrap()
            .0;
        let decoded: Value = serde_json::from_reader(GzDecoder::new(STANDARD.decode(gz).unwrap().as_slice())).unwrap();
        assert_eq!(decoded, expected);
    }
}
