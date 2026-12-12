//! Renders a run for a person (`text`), an agent loop (`json`) or code scanning (`sarif`).

use crate::config::Policy;
use crate::diff::Reported;
use crate::finding::{Level, Span, Status};
use crate::model::{Profile, RepoPath};
use crate::rules::{Priority, RULES};
use crate::snapshot::Snapshot;
use serde_json::{Value, json};
use std::fmt::Write;

#[derive(Clone, Copy, clap::ValueEnum)]
pub enum Format {
    Text,
    Json,
    Sarif,
}

#[derive(Clone, Copy, PartialEq, clap::ValueEnum)]
pub enum Sort {
    Priority,
    Path,
}

pub struct FileCounts {
    pub analyzed: usize,
    pub generated: usize,
    pub unparsed: usize,
    pub skipped: Vec<RepoPath>,
}

pub struct Report<'a> {
    /// New and worsened findings, sorted.
    pub reported: &'a [Reported],
    pub inherited: usize,
    pub head: &'a Snapshot,
    pub base: Option<&'a Snapshot>,
    pub policy: &'a Policy,
    pub files: FileCounts,
    pub suppressions: usize,
    /// Suppressions the head has beyond the base; diff mode only.
    pub suppressions_added: Option<usize>,
    /// The head edits the config or allowlist that the base's copy overrides.
    pub policy_changed: bool,
    pub sort: Sort,
    /// How many findings the text output prints.
    pub top: Option<usize>,
}

impl Report<'_> {
    fn count(&self, level: Level) -> usize {
        self.reported.iter().filter(|r| r.level == level).count()
    }

    fn by_priority(&self) -> [usize; 4] {
        Priority::ALL.map(|p| self.reported.iter().filter(|r| r.finding.rule.rule().priority == p).count())
    }
}

pub fn render(format: Format, report: &Report) -> String {
    match format {
        Format::Text => text(report),
        Format::Json => pretty(&json_report(report)),
        Format::Sarif => pretty(&sarif(report)),
    }
}

fn pretty(value: &Value) -> String {
    serde_json::to_string_pretty(value).expect("JSON values serialize") + "\n"
}

fn rev_name(snapshot: &Snapshot) -> &str {
    snapshot.rev.as_deref().unwrap_or("worktree")
}

fn text(report: &Report) -> String {
    let mut out = String::new();
    let shown = &report.reported[..report.top.unwrap_or(usize::MAX).min(report.reported.len())];
    let by_priority = report.by_priority();
    let mut group = None;
    for r in shown {
        let f = &r.finding;
        let priority = f.rule.rule().priority;
        if report.sort == Sort::Priority && group != Some(priority) {
            group = Some(priority);
            let _ = writeln!(out, "== {} {} ({}) ==\n", priority.as_str(), priority.label(), by_priority[priority as usize]);
        }
        let worsened = match r.status {
            Status::Worsened => format!(" (was {}, now {})", r.base_measure, f.measure),
            _ => String::new(),
        };
        let _ = writeln!(out, "{}[{}][{}]: {}{worsened}", r.level.as_str(), priority.as_str(), f.rule, f.message);
        let _ = writeln!(out, "  --> {}:{}:{}", f.path, f.span.line, f.span.column);
        if let Some(line) = report.head.text(&f.path).and_then(|t| t.lines().nth(f.span.line as usize - 1)) {
            let _ = writeln!(out, "{:>5} | {}", f.span.line, line);
        }
        for w in &f.witness {
            let _ = writeln!(out, "   = note: {}:{}:{}: {}", w.path, w.span.line, w.span.column, w.note);
        }
        let _ = writeln!(out, "   = help: {}\n", f.rule.rule().help);
    }
    if shown.len() < report.reported.len() {
        let _ = writeln!(
            out,
            "showing {} of {} finding(s); rerun without --top or with --format json for all",
            shown.len(),
            report.reported.len()
        );
    }
    for path in &report.files.skipped {
        let _ = writeln!(out, "skipped (over 1 MB or not UTF-8): {path}");
    }
    let files = &report.files;
    let [p1, p2, p3, p4] = by_priority;
    let _ = write!(
        out,
        "zeroslop: {} error(s), {} warning(s) (P1: {p1}, P2: {p2}, P3: {p3}, P4: {p4}); {} files analyzed, {} generated, {} skipped, {} unparsed; {} suppression(s)",
        report.count(Level::Error),
        report.count(Level::Warn),
        files.analyzed,
        files.generated,
        files.skipped.len(),
        files.unparsed,
        report.suppressions
    );
    match report.suppressions_added {
        Some(added) => {
            let _ = writeln!(out, ", {added} added");
        }
        None => out.push('\n'),
    }
    if let Some(base) = report.base {
        let _ = writeln!(
            out,
            "diff: {} against {}; {} inherited finding(s) not shown",
            rev_name(base),
            rev_name(report.head),
            report.inherited
        );
    }
    if report.policy_changed {
        out.push_str("note: this change edits .zeroslop.toml or .zeroslop.allow; the base's copy applies until it merges\n");
    }
    out
}

fn position(span: Span) -> Value {
    json!({ "line": span.line, "column": span.column, "start": span.start, "end": span.end })
}

fn json_report(report: &Report) -> Value {
    let findings: Vec<Value> = report
        .reported
        .iter()
        .map(|r| {
            let f = &r.finding;
            let witness: Vec<Value> =
                f.witness.iter().map(|w| json!({ "path": w.path.as_str(), "span": position(w.span), "note": w.note })).collect();
            let rule = f.rule.rule();
            json!({
                "rule": f.rule.name(),
                "level": r.level.as_str(),
                "priority": rule.priority.as_str(),
                "category": rule.category.as_str(),
                "rank": rule.priority.sarif_rank(),
                "status": r.status.as_str(),
                "key": f.key().as_str(),
                "measure": f.measure,
                "base_measure": r.base_measure,
                "path": f.path.as_str(),
                "span": position(f.span),
                "message": f.message,
                "help": rule.help,
                "witness": witness,
            })
        })
        .collect();
    let skipped: Vec<&str> = report.files.skipped.iter().map(RepoPath::as_str).collect();
    json!({
        "schema": 1,
        "version": env!("CARGO_PKG_VERSION"),
        "base": report.base.map(rev_name),
        "head": rev_name(report.head),
        "policy_digest": format!("{:016x}", report.policy.digest),
        "files": {
            "analyzed": report.files.analyzed,
            "generated": report.files.generated,
            "unparsed": report.files.unparsed,
            "skipped": skipped,
        },
        "summary": {
            "errors": report.count(Level::Error),
            "warnings": report.count(Level::Warn),
            "by_priority": Priority::ALL.iter().zip(report.by_priority()).map(|(p, n)| (p.as_str().to_string(), json!(n))).collect::<serde_json::Map<_, _>>(),
        },
        "suppressions": { "total": report.suppressions, "added": report.suppressions_added },
        "inherited": report.inherited,
        "findings": findings,
    })
}

fn sarif(report: &Report) -> Value {
    let rules: Vec<Value> = RULES
        .iter()
        .map(|r| {
            json!({
                "id": r.id,
                "shortDescription": { "text": r.summary },
                "help": { "text": r.help },
                "defaultConfiguration": { "level": sarif_level(r.default[Profile::App as usize]) },
                "properties": { "priority": r.priority.as_str(), "category": r.category.as_str() },
            })
        })
        .collect();
    let location = |path: &RepoPath, span: Span| {
        json!({
            "physicalLocation": {
                "artifactLocation": { "uri": path.as_str(), "uriBaseId": "%SRCROOT%" },
                "region": { "startLine": span.line, "startColumn": span.column },
            }
        })
    };
    let results: Vec<Value> = report
        .reported
        .iter()
        .map(|r| {
            let f = &r.finding;
            let related: Vec<Value> = f
                .witness
                .iter()
                .enumerate()
                .map(|(i, w)| {
                    let mut l = location(&w.path, w.span);
                    l["id"] = json!(i);
                    l["message"] = json!({ "text": w.note });
                    l
                })
                .collect();
            let rule = f.rule.rule();
            json!({
                "ruleId": f.rule.name(),
                "ruleIndex": RULES.iter().position(|rule| rule.id == f.rule.name()),
                "level": sarif_level(r.level),
                "rank": rule.priority.sarif_rank(),
                "properties": { "priority": rule.priority.as_str(), "category": rule.category.as_str() },
                "message": { "text": f.message },
                "locations": [location(&f.path, f.span)],
                "relatedLocations": related,
                "partialFingerprints": { "zeroslop/v1": f.key().as_str() },
            })
        })
        .collect();
    json!({
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [{
            "tool": { "driver": {
                "name": "zeroslop",
                "version": env!("CARGO_PKG_VERSION"),
                "informationUri": "https://github.com/nitedani/sloplint",
                "rules": rules,
            } },
            "results": results,
        }],
    })
}

fn sarif_level(level: Level) -> &'static str {
    match level {
        Level::Error => "error",
        Level::Warn => "warning",
        Level::Off => "none",
    }
}
