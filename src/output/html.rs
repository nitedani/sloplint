//! An offline index with a readable first result even when scripting is disabled.
use super::{Report, blockers, count, esc, footer, identity, json_report, listing, refactors};
use crate::finding::Span;
use crate::model::RepoPath;
use crate::rules::Lane;
use base64::{Engine as _, engine::general_purpose::STANDARD};
use serde_json::json;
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

fn data(report: &Report) -> String {
    let mut data = json_report(report);
    let list = listing(report);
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
        let mut marks = Vec::new();
        let mut trace = Vec::new();
        for t in f.trace.iter().chain(f.evidence.safe.iter().flat_map(|s| &s.steps)) {
            paths.insert(t.path.as_str());
            let (line, mark) = source(&t.path, t.span);
            marks.push(mark);
            trace.push(json!([t.path.as_str(), t.span.line, t.note, line]));
        }
        let (line, mark) = source(&f.path, f.span);
        rows.push(json!([r.priority.as_str(), f.rule.name(), f.path.as_str(), trace, line, marks, mark]));
    }
    paths.extend(report.targets.list.iter().take(list.shape_shown).map(|t| t.path.as_str()));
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
    data["paths"] = json!(suffixes(all));
    data["rows"] = rows.into();
    data["scope"] = json!({"targets":list.shape_shown,"local":&list.listed[..list.local_shown],"shape":report.lane.admits(Lane::Shape),"top":report.top});
    for group in data["plan"]["groups"].as_array_mut().unwrap() {
        let mut indices = Vec::new();
        for e in group.as_array_mut().unwrap() {
            let index = e["move"].as_u64().unwrap() as usize;
            if e["relation"] == "orinstead" {
                let parent: usize = indices[e["parent"].as_u64().unwrap() as usize];
                let (ours, theirs) = (&report.plan.moves[index], &report.plan.moves[parent]);
                e["delta"] = json!(refactors::delta(&ours.payoff, &theirs.payoff));
                e["steps"] = json!(refactors::own_steps(&ours.mv, &theirs.mv));
            }
            indices.push(index);
        }
    }
    serde_json::to_string(&data)
        .expect("JSON values serialize")
        .replace('<', "\\u003c")
        .replace('\u{2028}', "\\u2028")
        .replace('\u{2029}', "\\u2029")
}

pub(super) fn render(report: &Report) -> String {
    let mut out = String::new();
    let mut details = String::new();
    blockers(&mut details, report);
    footer(&mut details, report);
    let _ = write!(
        out,
        r#"<section id="summary"><details class="menu"><summary title="Run details" aria-label="Run details"></summary><div class="panel"><h3>Run details</h3><p>{} analyzed</p>"#,
        count(report.files.analyzed as u32, "file")
    );
    let c = &report.coverage;
    for (name, n, total) in [
        ("Health", report.targets.health.unwrap_or_default() as u64, if report.targets.health.is_some() { 100 } else { 0 }),
        ("Closed functions", c.closed_functions as u64, c.functions as u64),
        ("Closed types", c.closed_types as u64, c.types as u64),
        ("Resolved calls", c.resolved_calls as u64, c.calls as u64),
    ] {
        if total > 0 {
            let _ = write!(out, r#"<label>{name} {n}/{total}<meter min="0" max="{total}" value="{n}"></meter></label>"#);
        }
    }
    let _ = write!(out, r#"<pre>{}</pre></div></details></section></aside><main id="results" tabindex="-1">"#, esc(&details));
    out.push_str("<section id=\"problems\"><noscript>");
    let list = listing(report);
    let locals = report.top.map(|_| list.listed[..list.local_shown].iter().copied().collect::<BTreeSet<_>>());
    if let Some((_, r)) = report
        .listed()
        .filter(|(i, _)| {
            locals.as_ref().is_none_or(|shown| shown.contains(i) || report.targets.of[*i].is_some_and(|t| t < list.shape_shown))
        })
        .min_by_key(|(i, _)| std::cmp::Reverse(report.impacts[*i]))
    {
        let f = &r.finding;
        let _ = write!(out, "<h2>{}</h2><code>{}:{}:{}</code>", esc(&f.message), esc(f.path.as_str()), f.span.line, f.span.column);
        if let Some(input) = &f.evidence.input {
            let _ = write!(out, "<p>Input <code>{}</code></p>", esc(input));
        }
    }
    let _ = write!(
        out,
        "<p>{} in {} files. Enable scripting to explore the report.</p></noscript></section>",
        count(report.reported.len() as u32, "finding"),
        report.files.analyzed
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
    if let Some(t) = report.targets.list[..list.shape_shown].first() {
        let p = t.priority.as_str();
        let _ = write!(
            out,
            r#"<details class="target"><summary><span class="badge {}">{p}</span> <code>{}</code> {}</summary>"#,
            p.to_ascii_lowercase(),
            esc(t.path.as_str()),
            esc(&t.subject)
        );
        if t.inside_total() > 0 && report.lane.admits(Lane::Local) {
            let _ = write!(out, "<details><summary>{} inside</summary></details>", count(t.inside_total() as u32, "local finding"));
        }
        out.push_str("</details>");
    }
    out.push_str("</noscript></section><section id=\"local\"></section><section id=\"clusters\"></section><section id=\"audit\"></section><section id=\"advice\"></section></main></div>");
    let mut page = format!(
        include_str!("index.html"),
        repo = esc(&report.repo),
        identity = esc(&identity(report)),
        style = include_str!("report.css"),
        // Fontsource variable 5.3.1, Latin subsets. Include the license in every offline copy.
        license = include_str!("fonts/OFL.txt"),
        sans = STANDARD.encode(include_bytes!("fonts/geist.woff2")),
        mono = STANDARD.encode(include_bytes!("fonts/geist-mono.woff2")),
        body = out,
        data = data(report)
    );
    let at = page.rfind(" src=\"report.js\">").expect("module entry");
    page.replace_range(at..at + " src=\"report.js\">".len(), concat!(">", include_str!("report.js")));
    page
}
