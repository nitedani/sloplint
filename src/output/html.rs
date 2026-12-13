//! The HTML report's refactors, diffs, trace stepper and the data its local findings render from.

use super::refactors::{self, Relation};
use super::{Report, count, esc, move_path, payoff_summary, proof_text, prose, rules_of};
use crate::finding::{Finding, Span};
use crate::plan::{Edit, Scored, Unproven};
use crate::view;
use serde_json::{Value, json};
use std::fmt::Write;

/// `…/runtime/globalContext.ts` with the whole path on hover, for paths of more than three parts.
pub fn short_path(path: &str) -> String {
    let parts: Vec<&str> = path.split('/').collect();
    match parts.len() {
        0..=3 => format!("<code>{}</code>", esc(path)),
        n => format!("<code title=\"{}\">…/{}</code>", esc(path), esc(&parts[n - 2..].join("/"))),
    }
}

/// The refactors, grouped by independent problem, the composed end state and the advice.
pub fn plan(out: &mut String, report: &Report) {
    let plan = report.plan;
    if plan.moves.is_empty() && plan.advice.is_empty() {
        return;
    }
    let groups = refactors::groups(report);
    let _ = writeln!(
        out,
        r#"<section id="plan"><h2>Refactors</h2><p class="lede">{} independent {}. Apply them in any order or in parallel.</p>"#,
        groups.len(),
        if groups.len() == 1 { "group" } else { "groups" }
    );
    if let Some(line) = refactors::endstate_line(report) {
        let (head, rest) = line.split_once(": ").unwrap_or((&line, ""));
        let _ = writeln!(out, r#"<p class="endstate"><b>{}</b> {}</p>"#, esc(head), esc(rest));
    }
    for (n, group) in groups.iter().enumerate() {
        let root = &plan.moves[group[0].mv];
        let _ = write!(
            out,
            r#"<article class="refactor"><header><span class="index">{:02}</span><h3>{}</h3><span class="impact" title="impact of what it clears and unlocks">{}</span></header><p class="result">{}</p>"#,
            n + 1,
            short_path(move_path(report, &root.mv)),
            report.rank.value[group[0].mv] + report.rank.leverage[group[0].mv],
            esc(&payoff_summary(&root.payoff))
        );
        html_move(out, report, root);
        for (i, entry) in group.iter().enumerate().skip(1) {
            let scored = &plan.moves[entry.mv];
            let depth = entry.depth.min(3);
            match entry.relation {
                Relation::OrInstead => {
                    let parent = &plan.moves[group[entry.parent.unwrap_or(0)].mv];
                    let _ = write!(
                        out,
                        r#"<details class="follow alt d{depth}"><summary><span class="rel">Or instead</span> <b>{}</b> {}<span class="delta">{}</span></summary>"#,
                        scored.mv.kind.as_str(),
                        short_path(move_path(report, &scored.mv)),
                        esc(&refactors::delta(&scored.payoff, &parent.payoff))
                    );
                    out.push_str("<ul class=\"steps\">");
                    for step in refactors::own_steps(&scored.mv, &parent.mv) {
                        let _ = write!(out, "<li>{}</li>", prose(step));
                    }
                    out.push_str("</ul></details>");
                }
                relation => {
                    let open = if i < 3 { " open" } else { "" };
                    let _ = write!(
                        out,
                        r#"<details class="follow d{depth}"{open}><summary><span class="rel">{}</span> <b>{}</b> {}<span class="delta">{}</span></summary>"#,
                        relation.label(),
                        scored.mv.kind.as_str(),
                        short_path(move_path(report, &scored.mv)),
                        esc(&payoff_summary(&scored.payoff))
                    );
                    html_move(out, report, scored);
                    out.push_str("</details>");
                }
            }
        }
        out.push_str("</article>\n");
    }
    if !plan.advice.is_empty() {
        let _ = writeln!(
            out,
            r#"<h2 class="sub">Advice <span>{}</span></h2><p class="lede">Suggestions without an edit the checker could prove.</p>"#,
            plan.advice.len()
        );
        for a in &plan.advice {
            let path = a.aims.first().map_or(".", |&i| report.reported[i].finding.path.as_str());
            let why = match a.unproven {
                Unproven::NoEdits => "no edit to check",
                Unproven::NoGain => "clears nothing on its own",
            };
            let _ = write!(
                out,
                r#"<details class="follow advice"><summary><b>{}</b> {} <span class="delta">{why}</span></summary>"#,
                a.kind.as_str(),
                short_path(path)
            );
            for step in &a.steps {
                let _ = write!(out, "<p>{}</p>", prose(&step.text));
            }
            if let Some(text) = &a.text {
                let _ = write!(
                    out,
                    r#"<figure class="diff"><figcaption><span>Suggested text</span><span class="tools"><button type="button" class="copy">Copy</button></span></figcaption><pre class="after">{}</pre></figure>"#,
                    esc(text)
                );
            }
            out.push_str("</details>");
        }
    }
    out.push_str("</section>\n");
}

/// A move's kind, proof, steps and a before/after view of each text edit.
pub fn html_move(out: &mut String, report: &Report, scored: &Scored) {
    let mv = &scored.mv;
    let _ = write!(
        out,
        r#"<div class="move"><p class="kind"><b>{}</b><span class="proof">{}</span></p>"#,
        mv.kind.as_str(),
        esc(&proof_text(&mv.proof))
    );
    if let Some((step, conditions)) = mv.steps.split_first() {
        let _ = write!(out, "<p>{}</p>", prose(&step.text));
        if !conditions.is_empty() {
            out.push_str("<ul class=\"steps\">");
            for condition in conditions {
                let _ = write!(out, "<li>{}</li>", prose(&condition.text));
            }
            out.push_str("</ul>");
        }
    }
    let mut diffs = 0;
    for edit in &mv.edits {
        if let Edit::Rewrite { file, span, text } = edit {
            let path = &report.program.files[*file].path;
            if let Some(source) = report.head.text(path) {
                diff(out, path.as_str(), source, *span, text);
                diffs += 1;
            }
        }
    }
    if diffs == 0
        && let Some(text) = &mv.text
    {
        let _ = write!(
            out,
            r#"<figure class="diff"><figcaption><span>New text</span><span class="tools"><button type="button" class="copy">Copy</button></span></figcaption><pre class="after">{}</pre></figure>"#,
            esc(text)
        );
    }
    let names = rules_of(report, &scored.clears);
    if !names.is_empty() {
        let _ = write!(out, "<p class=\"cleared\">Clears <code>{}</code></p>", esc(&names.join(", ")));
    }
    if scored.payoff.carried != 0 {
        let _ = write!(out, "<p class=\"cleared\">Carries {} with the code</p>", count(scored.payoff.carried, "finding"));
    }
    out.push_str("</div>");
}

/// The whole lines a span covers.
fn line_span(source: &str, span: Span) -> Span {
    let start = source[..(span.start as usize).min(source.len())].rfind('\n').map_or(0, |i| i + 1);
    let end = source[(span.end as usize).min(source.len())..].find('\n').map_or(source.len(), |i| span.end as usize + i);
    Span { start: start as u32, end: end as u32, line: span.line, column: 1 }
}

/// Before and after of replacing `span` of `source` by `text`, side by side or unified.
fn diff(out: &mut String, path: &str, source: &str, span: Span, text: &str) {
    let whole = line_span(source, span);
    let before_text = &source[whole.start as usize..whole.end as usize];
    let after_text =
        format!("{}{}{}", &source[whole.start as usize..span.start as usize], text, &source[span.end as usize..whole.end as usize]);
    let before: Vec<&str> = before_text.lines().collect();
    let after: Vec<&str> = after_text.lines().collect();
    let first = whole.line;
    let _ = write!(
        out,
        r#"<figure class="diff split"><figcaption>{}<span class="where">:{first}</span><span class="tools"><button type="button" class="mode" aria-pressed="false">Unified</button><button type="button" class="copy">Copy</button></span></figcaption><div class="sides"><pre class="before" aria-label="Before">"#,
        short_path(path)
    );
    for (i, line) in before.iter().enumerate() {
        let _ = write!(out, "<del><i>{}</i>{}</del>", first as usize + i, esc(line));
    }
    out.push_str(r#"</pre><pre class="after" aria-label="After">"#);
    for (i, line) in after.iter().enumerate() {
        let _ = write!(out, "<ins><i>{}</i>{}</ins>", first as usize + i, esc(line));
    }
    let _ = write!(out, r#"</pre></div><textarea hidden>{}</textarea></figure>"#, esc(&after_text));
}

/// A flow finding's path, one step at a time, with each step's source line.
pub fn trace(out: &mut String, report: &Report, f: &Finding) {
    if f.trace.is_empty() {
        return;
    }
    let _ = write!(
        out,
        r#"<div class="trace" data-step="0"><div class="trace-bar"><b>Trace</b><span class="trace-n">1 / {}</span><button type="button" class="prev" disabled>Previous</button><button type="button" class="next">Next</button></div><ol>"#,
        f.trace.len()
    );
    for (n, step) in f.trace.iter().enumerate() {
        let line = report.head.text(&step.path).and_then(|t| t.lines().nth(step.span.line.saturating_sub(1) as usize)).unwrap_or("");
        let _ = write!(
            out,
            r#"<li{}><p>{}<span>:{}</span> {}</p><pre><i>{}</i>{}</pre></li>"#,
            if n == 0 { " class=\"on\"" } else { "" },
            short_path(step.path.as_str()),
            step.span.line,
            prose(&step.note),
            step.span.line,
            esc(line.trim_end())
        );
    }
    out.push_str("</ol></div>");
}

/// Every local finding as compact rows the page renders on demand: `[priority, rule, path, line,
/// column, message, help index, target, impact, source line, witness, trace]`.
pub fn data(report: &Report, listed: &[usize]) -> String {
    let mut helps: Vec<&str> = Vec::new();
    let mut rows = Vec::new();
    let mut folded: Vec<usize> = Vec::new();
    if report.lane.admits(crate::rules::Lane::Local) {
        folded = (0..report.reported.len())
            .filter(|&i| {
                report.targets.of[i].is_some() && view::lane(&report.reported[i]) == crate::rules::Lane::Local && !listed.contains(&i)
            })
            .collect();
    }
    for &i in listed.iter().chain(&folded) {
        let r = &report.reported[i];
        let f = &r.finding;
        let help = f.rule.rule().help;
        let h = helps.iter().position(|&x| x == help).unwrap_or_else(|| {
            helps.push(help);
            helps.len() - 1
        });
        let line = report.head.text(&f.path).and_then(|t| t.lines().nth(f.span.line.saturating_sub(1) as usize)).unwrap_or("");
        let notes: Vec<Value> = f.witness.iter().map(|w| json!([w.path.as_str(), w.span.line, w.note])).collect();
        let steps: Vec<Value> = f
            .trace
            .iter()
            .map(|t| {
                let source = report.head.text(&t.path).and_then(|s| s.lines().nth(t.span.line.saturating_sub(1) as usize)).unwrap_or("");
                json!([t.path.as_str(), t.span.line, t.note, source.trim_end()])
            })
            .collect();
        let target = if listed.contains(&i) { Value::Null } else { json!(report.targets.of[i]) };
        rows.push(json!([
            r.priority.as_str(),
            f.rule.name(),
            f.path.as_str(),
            f.span.line,
            f.span.column,
            f.message,
            h,
            target,
            report.impacts[i],
            line.trim_end(),
            notes,
            steps
        ]));
    }
    let data = json!({ "help": helps, "rows": rows });
    // `</script` and `<!--` in source lines would end or change the script element the data sits in.
    serde_json::to_string(&data).expect("JSON values serialize").replace('<', "\\u003c")
}
