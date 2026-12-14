//! An offline index with a readable first result even when scripting is disabled.
use super::{Report, count, esc, identity, json_report, refactors};
use crate::finding::Span;
use crate::history::HistoryState;
use crate::model::RepoPath;
use base64::{Engine as _, engine::general_purpose::STANDARD};
use flate2::{Compression, write::GzEncoder};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

fn suffixes(paths: BTreeSet<&str>) -> BTreeMap<&str, &str> {
    let mut counts = BTreeMap::new();
    let parts = |path: &str| std::iter::once(0).chain(path.match_indices('/').map(|(i, _)| i + 1).collect::<Vec<_>>());
    for path in &paths {
        for i in parts(path) {
            *counts.entry(path[i..].to_lowercase()).or_insert(0) += 1;
        }
    }
    paths
        .into_iter()
        .map(|path| {
            let i = parts(path).rfind(|&i| counts[&path[i..].to_lowercase()] == 1).unwrap_or(0);
            (path, &path[i..])
        })
        .collect()
}

fn encode_script_json(value: &Value) -> String {
    serde_json::to_string(value)
        .expect("JSON values serialize")
        .replace('<', "\\u003c")
        .replace('\u{2028}', "\\u2028")
        .replace('\u{2029}', "\\u2029")
}

fn encode_gzip_base64(value: &Value) -> String {
    let mut encoder = GzEncoder::new(Vec::new(), Compression::new(6));
    serde_json::to_writer(&mut encoder, value).expect("JSON values serialize");
    let compressed = encoder.finish().expect("gzip finishes in memory");
    STANDARD.encode(compressed)
}

/// Viewer-only helpers (shortest path labels and interned source excerpts), kept separate from
/// `#slopzero-data` so `#slopzero-data` stays 1:1 identical to `--format json`.
fn view_data(report: &Report, data: &Value) -> Value {
    let mut paths = BTreeSet::new();
    let mut lines = BTreeMap::new();
    let mut sources = BTreeMap::new();
    let mut rows = Vec::new();
    for (_, r) in report.listed() {
        let f = &r.finding;
        paths.insert(f.path.as_str());
        paths.extend(f.witness.iter().map(|w| w.path.as_str()));
        let mut source = |path: &RepoPath, span: Span| {
            let text = report.head.text(path).map_or("", |t| t.as_ref());
            let starts = lines
                .entry(path.clone())
                .or_insert_with(|| std::iter::once(0).chain(text.match_indices('\n').map(|(i, _)| i + 1)).collect::<Vec<_>>());
            let i = span.line.saturating_sub(1) as usize;
            let start = starts.get(i).copied().unwrap_or(text.len());
            let line = text[start..starts.get(i + 1).copied().unwrap_or(text.len())].trim_end_matches(['\n', '\r']);
            let id = sources.len();
            let value = match sources.get(line) {
                Some(index) => json!(index),
                None => {
                    sources.insert(line, id);
                    json!(line)
                }
            };
            let column = |byte: u32| {
                let offset = (byte as usize).saturating_sub(start).min(line.len());
                line.get(..offset).map_or(0, |s| s.encode_utf16().count())
            };
            (value, [column(span.start), column(span.end)])
        };
        let mut trace_lines = Vec::new();
        let mut trace_marks = Vec::new();
        for t in f.trace.iter().chain(f.evidence.safe.iter().flat_map(|s| &s.steps)) {
            paths.insert(t.path.as_str());
            let (line, mark) = source(&t.path, t.span);
            trace_lines.push(line);
            trace_marks.push(mark);
        }
        let (line, mark) = source(&f.path, f.span);
        rows.push(json!([line, mark, trace_lines, trace_marks]));
    }
    paths.extend(report.targets.list.iter().map(|t| t.path.as_str()));
    for step in report.plan.moves.iter().flat_map(|m| &m.mv.steps).chain(report.plan.advice.iter().flat_map(|a| &a.steps)) {
        if let Some((file, _)) = step.at {
            paths.insert(report.program.files[file].path.as_str());
        }
        for token in step.text.split([' ', ':', '(', ')', ',', '`']) {
            if token.contains('/')
                && let Some(file) = report.program.file(&RepoPath::new(token))
            {
                paths.insert(report.program.files[file].path.as_str());
            }
        }
    }
    let mut all = paths;
    for file in data["plan"]["patches"].as_array().into_iter().flatten().flat_map(|p| p["files"].as_array().into_iter().flatten()) {
        all.extend([file["path"].as_str(), file["oldPath"].as_str()].into_iter().flatten());
    }
    json!({
        "paths": suffixes(all),
        "rows": rows,
    })
}

/// Keep the scope of the run separate from the findings. Detailed coverage
/// and comparisons are available in the embedded JSON, as in the CLI's JSON format.
fn run_details(report: &Report) -> String {
    let files = &report.files;
    let mut out = String::from(
        r#"<section id="summary"><details class="menu"><summary title="Run details" aria-label="Run details"></summary><div class="panel"><h3>Run details</h3><dl>"#,
    );
    let mut row = |label: &str, value: String| {
        let _ = write!(out, "<dt>{label}</dt><dd>{}</dd>", esc(&value));
    };
    row("Files analyzed", files.analyzed.to_string());
    if let Some(health) = report.targets.health {
        row("Health", format!("{health} / 100"));
    }
    for (name, n) in [
        ("Could not parse", files.unparsed),
        ("Skipped", files.skipped.len()),
        ("Generated", files.generated),
        ("Suppressions", report.suppressions),
        ("Inherited findings", report.inherited),
    ] {
        if n != 0 {
            row(name, n.to_string());
        }
    }
    let history = &report.head.history;
    row(
        "Git history",
        match history.state {
            HistoryState::NotGit => "Unavailable".into(),
            HistoryState::Shallow => format!("{} (shallow)", count(history.commits.len(), "commit")),
            HistoryState::Complete => count(history.commits.len(), "commit"),
        },
    );
    let lib = &report.program.installed.library;
    if lib.packages_demanded > 0 {
        row(
            "Dependencies",
            if lib.files_loaded == 0 {
                "Unavailable".into()
            } else {
                format!("{} of {} analyzed", lib.packages_summarized, lib.packages_demanded)
            },
        );
    }
    let budget = &report.plan.budget;
    if !budget.complete {
        row(
            "Fix candidates checked",
            format!(
                "{} of {} ({} verified, {} rejected, {} not reached)",
                budget.checked + budget.rejected,
                budget.found,
                budget.checked,
                budget.rejected,
                budget.not_reached
            ),
        );
    }
    out.push_str("</dl>");
    if report.policy_changed {
        out.push_str("<p>Using the base revision’s rules.</p>");
    }
    if !files.skipped.is_empty() {
        out.push_str("<details><summary>Skipped paths</summary>");
        for path in &files.skipped {
            let _ = write!(out, "<p><code>{}</code></p>", esc(path.as_str()));
        }
        out.push_str("</details>");
    }
    out.push_str("</div></details></section>");
    out
}

pub(super) fn render(report: &Report) -> String {
    render_page(report, false)
}

pub(super) fn render_compact(report: &Report) -> String {
    render_page(report, true)
}

fn render_page(report: &Report, compact: bool) -> String {
    let mut out = run_details(report);
    out.push_str(r#"</aside><main id="results" tabindex="-1">"#);
    out.push_str("<section id=\"problems\"><noscript>");
    if let Some((_, r)) = report.listed().min_by_key(|(i, _)| std::cmp::Reverse(report.impacts[*i])) {
        let f = &r.finding;
        let _ = write!(out, "<h2>{}</h2><code>{}:{}:{}</code>", esc(&f.message), esc(f.path.as_str()), f.span.line, f.span.column);
        if let Some(input) = &f.evidence.input {
            let _ = write!(out, "<p>Input <code>{}</code></p>", esc(input));
        }
    }
    let _ = write!(
        out,
        "<p>{} in {}. Enable scripting to explore the report.</p></noscript></section>",
        count(report.reported.len() as u32, "finding"),
        count(report.files.analyzed, "file"),
    );
    out.push_str(r#"<section id="plan"><noscript>"#);
    if let Some(group) = refactors::groups(report).first() {
        out.push_str("<details><summary>Refactors</summary><h3>Move</h3>");
        for e in group {
            let m = &report.plan.moves[e.mv].mv;
            let _ = write!(
                out,
                "<p>{} <b>{}</b> {}</p>",
                e.relation.label(),
                m.kind.as_str(),
                esc(m.steps.first().map_or("", |s| s.text.as_str()))
            );
        }
        out.push_str("</details>");
    }
    out.push_str(r#"</noscript></section><section id="diffs"></section><section id="targets"><noscript>"#);
    if let Some(t) = report.targets.list.first() {
        let p = t.priority.as_str();
        let _ = write!(
            out,
            r#"<details class="target"><summary><span class="badge {}">{p}</span> <code>{}</code> {}</summary>"#,
            p.to_ascii_lowercase(),
            esc(t.path.as_str()),
            esc(&t.subject)
        );
        if t.inside_total() > 0 {
            let _ = write!(out, "<details><summary>{} inside</summary></details>", count(t.inside_total() as u32, "local finding"));
        }
        out.push_str("</details>");
    }
    out.push_str("</noscript></section><section id=\"clusters\"></section><section id=\"audit\"></section><section id=\"advice\"></section></main></div>");
    let data = json_report(report);
    let view = view_data(report, &data);
    render_shell(&report.repo, &identity(report), &out, &data, &view, compact)
}

pub(super) fn render_shell(repo: &str, identity: &str, body: &str, data: &Value, view: &Value, compact: bool) -> String {
    let (data_slot, view_slot) =
        if compact { (String::new(), String::new()) } else { (encode_script_json(data), encode_script_json(view)) };
    let mut page = format!(
        include_str!("index.html"),
        repo = esc(repo),
        identity = esc(identity),
        style = include_str!("report.css"),
        // Fontsource variable 5.3.1, Latin subsets. Include the license in every offline copy.
        license = include_str!("../../assets/fonts/OFL.txt"),
        sans = STANDARD.encode(include_bytes!("../../assets/fonts/geist.woff2")),
        mono = STANDARD.encode(include_bytes!("../../assets/fonts/geist-mono.woff2")),
        body = body,
        data = data_slot,
        view = view_slot,
    );
    if compact {
        const DATA_TAG: &str = r#"<script type="application/json" id="slopzero-data"></script>"#;
        const VIEW_TAG: &str = r#"<script type="application/json" id="slopzero-view"></script>"#;
        let data_at = page.rfind(DATA_TAG).expect("data script slot");
        let data_gz = encode_gzip_base64(data);
        page.replace_range(
            data_at..data_at + DATA_TAG.len(),
            &format!(r#"<script type="application/gzip+base64" id="slopzero-data-gz">{data_gz}</script>"#),
        );
        let view_at = page.rfind(VIEW_TAG).expect("view script slot");
        let view_gz = encode_gzip_base64(view);
        page.replace_range(
            view_at..view_at + VIEW_TAG.len(),
            &format!(r#"<script type="application/gzip+base64" id="slopzero-view-gz">{view_gz}</script>"#),
        );
    }
    let at = page.rfind(" src=\"report.js\">").expect("module entry");
    page.replace_range(at..at + " src=\"report.js\">".len(), concat!(">", include_str!("report.js")));
    page
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{Filters, Policy};
    use crate::output::{self, FileCounts, Format, Sort, budget_line};
    use crate::plan::{Move, MoveKind, Payoff, Plan, Proof, Scored, Spent, Step, dag::DagNode};
    use crate::snapshot::Snapshot;
    use crate::{diff, impact, program, targets, view};

    #[test]
    fn html_embedded_data_equals_json_report_including_orinstead_alternatives() {
        let snapshot = Snapshot::from_texts(&[("src/a.ts", "export function f(a: unknown, b: unknown) { return a == b }\n")]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let analysis = program::analyze(&snapshot, &policy).unwrap();
        let reported = diff::full_scan(&analysis.program, analysis.findings, &policy);
        let impacts = vec![10; reported.len()];
        let targets = targets::synthesize(&reported, &impacts, &targets::Extents::default(), &snapshot);
        let mut plan = Plan::default();
        let mv = |step: &str, files_edited: u32| Scored {
            mv: Move {
                kind: MoveKind::ReplaceChunk,
                aims: vec![0],
                steps: vec![Step { text: step.into(), at: None }],
                edits: vec![],
                text: None,
                proof: Proof::OrderKept,
            },
            payoff: Payoff { cleared: [0, 1, 0, 0], cost: crate::plan::Cost { files_edited, ..Default::default() }, ..Default::default() },
            clears: vec![0],
            carries: vec![],
            touches: vec![],
            explanation: "1 file changed".into(),
        };
        plan.moves = vec![mv("Use strict equality", 1), mv("Normalize inputs and use strict equality", 2)];
        plan.dag.nodes = vec![
            DagNode { id: 0, move_index: 0, conflicts: vec![1], ..Default::default() },
            DagNode { id: 1, move_index: 1, conflicts: vec![0], ..Default::default() },
        ];
        plan.dag.roots = vec![0, 1];
        plan.endstate.included = vec![0];
        plan.budget = Spent {
            limit_ms: Some(20_000),
            analysis_ms: 8200,
            planning_ms: 11100,
            complete: false,
            rounds: 2,
            judge_runs: 14,
            found: 412,
            checked: 371,
            rejected: 18,
            not_reached: 23,
        };
        let report = Report {
            reported: &reported,
            impacts: &impacts,
            rank: impact::rank(&plan, &impacts),
            targets: &targets,
            plan: &plan,
            program: &analysis.program,
            inherited: 0,
            head: &snapshot,
            commit: None,
            repo: "app".into(),
            branch: None,
            base: None,
            policy: &policy,
            files: FileCounts { analyzed: 1, generated: 0, unparsed: 0, skipped: vec![] },
            suppressions: 0,
            suppressions_added: None,
            policy_changed: false,
            coverage: Default::default(),
            closures: None,
            mass: None,
            sort: Sort::Priority,
            top: None,
            lane: view::LaneFilter::All,
            summary: false,
            blobs_read: 0,
            blobs_skipped: 0,
        };
        let json = json_report(&report);
        let group = &json["plan"]["groups"][0];
        assert_eq!(group[1]["relation"], "orinstead");
        assert!(group[1]["delta"].as_str().unwrap().contains("1 more file edited"), "{group}");
        assert_eq!(group[1]["steps"], json!(["Normalize inputs and use strict equality"]));
        assert_eq!(
            json["plan"]["budget"],
            json!({
                "limit_ms": 20000,
                "analysis_ms": 8200,
                "planning_ms": 11100,
                "complete": false,
                "rounds": 2,
                "judge_runs": 14,
                "fixes": { "found": 412, "checked": 371, "rejected": 18, "not_reached": 23 }
            })
        );

        let html = output::render(Format::Html, &report);
        let embedded_data =
            html.split_once("<script type=\"application/json\" id=\"slopzero-data\">").unwrap().1.split_once("</script>").unwrap().0;
        let parsed_data: Value = serde_json::from_str(embedded_data).unwrap();
        assert_eq!(parsed_data, json, "HTML #slopzero-data must be 1:1 identical to --format json");
        assert!(parsed_data.get("paths").is_none() && parsed_data.get("rows").is_none() && parsed_data.get("scope").is_none());

        let embedded_view =
            html.split_once("<script type=\"application/json\" id=\"slopzero-view\">").unwrap().1.split_once("</script>").unwrap().0;
        let parsed_view: Value = serde_json::from_str(embedded_view).unwrap();
        assert!(parsed_view["paths"].is_object() && parsed_view["rows"].is_array());
        assert!(!html.contains("<section id=\"local\">"));

        assert_eq!(
            budget_line(&plan.budget).as_deref(),
            Some("Budget 20s: analysis 8.2s, fixes 11.1s. Checked 389 of 412 fixes; 23 not reached (run with --budget 60s to check more).")
        );
        assert_eq!(budget_line(&Spent { complete: true, ..Default::default() }), None);
    }

    fn decode_gzip_base64_json(encoded: &str) -> Value {
        let gz = STANDARD.decode(encoded).expect("valid base64");
        let decoder = flate2::read::GzDecoder::new(gz.as_slice());
        serde_json::from_reader(decoder).expect("valid gzipped JSON")
    }

    #[test]
    fn render_compact_embeds_gzipped_data_and_view_without_altering_default() {
        let snapshot = Snapshot::from_texts(&[(
            "src/a.ts",
            "export function f(a: unknown, b: unknown) { return a == b ? '</script><img src=x>' : '' }\n",
        )]);
        let policy = Policy::load(&snapshot, &Filters { strict: false, only: &[], ignore: &[], allow: None }).unwrap();
        let analysis = program::analyze(&snapshot, &policy).unwrap();
        let reported = diff::full_scan(&analysis.program, analysis.findings, &policy);
        let impacts = vec![10; reported.len()];
        let targets = targets::synthesize(&reported, &impacts, &targets::Extents::default(), &snapshot);
        let plan = Plan::default();
        let report = Report {
            reported: &reported,
            impacts: &impacts,
            rank: impact::rank(&plan, &impacts),
            targets: &targets,
            plan: &plan,
            program: &analysis.program,
            inherited: 0,
            head: &snapshot,
            commit: None,
            repo: "app".into(),
            branch: None,
            base: None,
            policy: &policy,
            files: FileCounts { analyzed: 1, generated: 0, unparsed: 0, skipped: vec![] },
            suppressions: 0,
            suppressions_added: None,
            policy_changed: false,
            coverage: Default::default(),
            closures: None,
            mass: None,
            sort: Sort::Priority,
            top: None,
            lane: view::LaneFilter::All,
            summary: false,
            blobs_read: 0,
            blobs_skipped: 0,
        };

        let expected_data = json_report(&report);
        let expected_view = view_data(&report, &expected_data);

        let plain = output::render(Format::Html, &report);
        let compact = output::render_html_compact(&report);

        assert!(plain.contains("<script type=\"application/json\" id=\"slopzero-data\">"));
        assert!(plain.contains("<script type=\"application/json\" id=\"slopzero-view\">"));
        assert!(!plain.contains("id=\"slopzero-data-gz\""));
        assert!(!plain.contains("id=\"slopzero-view-gz\""));

        assert!(!compact.contains("<script type=\"application/json\" id=\"slopzero-data\">"));
        assert!(!compact.contains("<script type=\"application/json\" id=\"slopzero-view\">"));

        let data_gz = compact
            .split_once("<script type=\"application/gzip+base64\" id=\"slopzero-data-gz\">")
            .unwrap()
            .1
            .split_once("</script>")
            .unwrap()
            .0;
        let view_gz = compact
            .split_once("<script type=\"application/gzip+base64\" id=\"slopzero-view-gz\">")
            .unwrap()
            .1
            .split_once("</script>")
            .unwrap()
            .0;

        assert_eq!(decode_gzip_base64_json(data_gz), expected_data);
        assert_eq!(decode_gzip_base64_json(view_gz), expected_view);

        // Static <noscript> preview, styles, and inline module script stay identical.
        let plain_head = plain.split_once("<script type=\"application/json\" id=\"slopzero-data\">").unwrap().0;
        let compact_head = compact.split_once("<script type=\"application/gzip+base64\" id=\"slopzero-data-gz\">").unwrap().0;
        assert_eq!(compact_head, plain_head);
        let plain_tail = plain.split_once("<script type=\"module\">").unwrap().1;
        let compact_tail = compact.split_once("<script type=\"module\">").unwrap().1;
        assert_eq!(compact_tail, plain_tail);
    }
}
