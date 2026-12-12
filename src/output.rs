//! Renders a run for a person (`text`), an agent loop (`json`) or code scanning (`sarif`).

use crate::closure::{Closure, Mass, Verdict};
use crate::config::Policy;
use crate::diff::Reported;
use crate::finding::{Span, Status};
use crate::history::HistoryState;
use crate::model::{Coverage, DeclId, Program, RepoPath};
use crate::plan::Plan;
use crate::rules::{Lane, Priority, RULES};
use crate::snapshot::Snapshot;
use crate::targets::{RefactorTarget, Targets};
use crate::view::{self, LaneFilter};
use serde_json::{Value, json};
use std::cmp::Reverse;
use std::collections::BTreeMap;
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
    /// New and worsened findings, in `view::arrange` order.
    pub reported: &'a [Reported],
    pub targets: &'a Targets,
    pub plan: &'a Plan,
    /// The head program, for the declarations the plan names.
    pub program: &'a Program,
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
    /// How much of the head program has every use visible.
    pub coverage: Coverage,
    /// Diff mode only: what closed each base finding the head lost, in the shown files.
    pub closures: Option<&'a [Closure]>,
    /// Diff mode only: the base's and the head's totals.
    pub mass: Option<(Mass, Mass)>,
    pub sort: Sort,
    /// How many refactor targets and findings the text output prints.
    pub top: Option<usize>,
    /// The lanes whose findings are printed; counts and the exit code keep both.
    pub lane: LaneFilter,
    /// The text lists at most `view::RULE_CAP` local findings per rule and priority.
    pub rule_cap: bool,
    /// The text prints only the overview.
    pub summary: bool,
    /// Old file versions the history pass read and skipped.
    pub blobs_read: usize,
    pub blobs_skipped: usize,
}

impl Report<'_> {
    fn by_priority(&self) -> [usize; 4] {
        Priority::ALL.map(|p| self.reported.iter().filter(|r| r.priority == p).count())
    }

    fn by_lane(&self) -> [usize; 2] {
        [Lane::Shape, Lane::Local].map(|lane| self.reported.iter().filter(|r| view::lane(r) == lane).count())
    }

    /// The findings JSON and SARIF list, by index: every one in the shown lanes.
    fn listed(&self) -> impl Iterator<Item = (usize, &Reported)> {
        self.reported.iter().enumerate().filter(|(_, r)| self.lane.admits(view::lane(r)))
    }

    fn target_id(&self, i: usize) -> Option<&str> {
        self.targets.of[i].map(|t| self.targets.list[t].id.as_str())
    }

    /// Cured, cured by a rewrite, masked and relocated closures.
    fn closed(&self) -> Option<[usize; 4]> {
        let closures = self.closures?;
        let count = |verdict: Verdict, rewrite: bool| closures.iter().filter(|c| c.verdict == verdict && (!rewrite || c.rewrite)).count();
        Some([count(Verdict::Cured, false), count(Verdict::Cured, true), count(Verdict::Masked, false), count(Verdict::Relocated, false)])
    }
}

/// Each total of the mass line, named, at the base and at the head.
fn mass_rows((base, head): (Mass, Mass)) -> [(&'static str, u64, u64); 5] {
    [
        ("complexity", base.complexity, head.complexity),
        ("state cells", base.cells, head.cells),
        ("escapes", base.escapes, head.escapes),
        ("decisions", base.decisions, head.decisions),
        ("suppressions", base.suppressions, head.suppressions),
    ]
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
    blockers(&mut out, report);
    if report.summary {
        summary(&mut out, report);
    } else if report.sort == Sort::Path {
        by_path(&mut out, report);
    } else {
        by_lane(&mut out, report);
    }
    footer(&mut out, report);
    out
}

/// P1 findings in one line, whichever lane, target or `--top` hides them.
fn blockers(out: &mut String, report: &Report) {
    let mut by_rule: BTreeMap<&str, usize> = BTreeMap::new();
    for r in report.reported.iter().filter(|r| r.priority == Priority::P1) {
        *by_rule.entry(r.finding.rule.name()).or_default() += 1;
    }
    if by_rule.is_empty() {
        return;
    }
    let counts: Vec<String> = by_rule.iter().map(|(rule, n)| format!("{rule}: {n}")).collect();
    let ids: Vec<&str> = by_rule.keys().copied().collect();
    let total: usize = by_rule.values().sum();
    let _ = writeln!(out, "P1 blockers: {total} ({}); slopzero --only {}\n", counts.join(", "), ids.join(","));
}

/// Shape first, as refactor targets, then the local findings outside them.
fn by_lane(out: &mut String, report: &Report) {
    let listed = local_listed(report);
    let targets = if report.lane.admits(Lane::Shape) { report.targets.list.len() } else { 0 };
    let page = view::page(report.reported, listed.iter().copied(), report.rule_cap);
    let (shape_shown, local_shown) = match report.top {
        Some(n) => view::split_top(n, targets, page.shown.len()),
        None => (targets, page.shown.len()),
    };
    if shape_shown > 0 {
        shape_header(out, report);
        for target in &report.targets.list[..shape_shown] {
            target_block(out, report, target);
        }
    }
    if local_shown > 0 {
        local_header(out, report, &listed);
        let mut group = None;
        for &i in &page.shown[..local_shown] {
            let r = &report.reported[i];
            if group != Some(r.priority) {
                if let Some(done) = group {
                    capped(out, &page, done);
                }
                group = Some(r.priority);
                let n = listed.iter().filter(|&&j| report.reported[j].priority == r.priority).count();
                let _ = writeln!(out, "-- {} {} ({n}) --\n", r.priority.as_str(), r.priority.label());
            }
            finding(out, report, r);
        }
        if let Some(done) = group {
            capped(out, &page, done);
        }
    }
    if shape_shown < targets || local_shown < page.shown.len() {
        let rest = "rerun without --top or with --format json for all";
        match targets {
            0 => _ = writeln!(out, "showing {local_shown} of {} finding(s); {rest}", page.shown.len()),
            _ => {
                _ = writeln!(
                    out,
                    "showing {shape_shown} of {targets} refactor target(s) and {local_shown} of {} local finding(s); {rest}",
                    page.shown.len()
                )
            }
        }
    }
}

/// The local findings the local section lists, in order: those inside a target are listed under it,
/// unless `--lane local` asks for every one.
fn local_listed(report: &Report) -> Vec<usize> {
    if !report.lane.admits(Lane::Local) {
        return Vec::new();
    }
    let folded = |i: usize| report.lane == LaneFilter::All && report.targets.of[i].is_some();
    (0..report.reported.len()).filter(|&i| view::lane(&report.reported[i]) == Lane::Local && !folded(i)).collect()
}

fn capped(out: &mut String, page: &view::Page, priority: Priority) {
    for ((_, rule), n) in page.capped.iter().filter(|((p, _), _)| *p == priority) {
        let _ = writeln!(out, "… {n} more {rule} (slopzero --only {rule})\n");
    }
}

fn shape_header(out: &mut String, report: &Report) {
    let list = &report.targets.list;
    let counts = nonzero(Priority::ALL.map(|p| list.iter().filter(|t| t.priority == p).count()));
    let _ = writeln!(out, "== Shape: {} refactor target(s) ({counts}) ==\n", list.len());
}

fn local_header(out: &mut String, report: &Report, listed: &[usize]) {
    let counts = nonzero(Priority::ALL.map(|p| listed.iter().filter(|&&i| report.reported[i].priority == p).count()));
    let local = report.reported.iter().filter(|r| view::lane(r) == Lane::Local).count();
    let folded = match local - listed.len() {
        0 => String::new(),
        n => format!("; {n} more inside the refactor targets above"),
    };
    let _ = writeln!(out, "== Local: {} finding(s) ({counts}){folded} ==\n", listed.len());
}

/// `P1: 2, P3: 1`, leaving out the priorities nothing has.
fn nonzero(counts: [usize; 4]) -> String {
    let parts: Vec<String> =
        Priority::ALL.iter().zip(counts).filter(|(_, n)| *n > 0).map(|(p, n)| format!("{}: {n}", p.as_str())).collect();
    parts.join(", ")
}

fn target_block(out: &mut String, report: &Report, target: &RefactorTarget) {
    let _ = writeln!(out, "{} target  {}  `{}`  {} line(s)", target.priority.as_str(), target.path, target.subject, target.lines);
    let width = target.causes.iter().map(|&i| report.reported[i].finding.rule.name().len()).max().unwrap_or(0);
    for &i in &target.causes {
        let r = &report.reported[i];
        let f = &r.finding;
        let _ = writeln!(out, "   {:<width$}  :{}  {}{}", f.rule.name(), f.span.line, f.message, worsened(r));
        for w in &f.witness {
            let _ = writeln!(out, "      = note: {}:{}:{}: {}", w.path, w.span.line, w.span.column, w.note);
        }
    }
    let inside = target.inside_total();
    if inside > 0 {
        let dir = target.path.as_str().rsplit_once('/').map_or(".", |(dir, _)| dir);
        let _ = writeln!(out, "   also inside: {inside} local finding(s) (fix the shape above first; slopzero --lane local {dir})");
    }
    for help in &target.help {
        let _ = writeln!(out, "   = help: {help}");
    }
    out.push('\n');
}

fn worsened(r: &Reported) -> String {
    match r.status {
        Status::Worsened => format!(" (was {}, now {})", r.base_measure, r.finding.measure),
        _ => String::new(),
    }
}

fn finding(out: &mut String, report: &Report, r: &Reported) {
    let f = &r.finding;
    let _ = writeln!(out, "{}[{}]: {}{}", r.priority.as_str(), f.rule, f.message, worsened(r));
    let _ = writeln!(out, "  --> {}:{}:{}", f.path, f.span.line, f.span.column);
    if let Some(line) = report.head.text(&f.path).and_then(|t| t.lines().nth(f.span.line as usize - 1)) {
        let _ = writeln!(out, "{:>5} | {}", f.span.line, line);
    }
    for w in &f.witness {
        let _ = writeln!(out, "   = note: {}:{}:{}: {}", w.path, w.span.line, w.span.column, w.note);
    }
    let _ = writeln!(out, "   = help: {}\n", f.rule.rule().help);
}

/// Every finding of the shown lanes by file, none folded or capped.
fn by_path(out: &mut String, report: &Report) {
    let listed: Vec<&Reported> = report.reported.iter().filter(|r| report.lane.admits(view::lane(r))).collect();
    let shown = &listed[..report.top.unwrap_or(usize::MAX).min(listed.len())];
    for r in shown {
        finding(out, report, r);
    }
    if shown.len() < listed.len() {
        let _ = writeln!(out, "showing {} of {} finding(s); rerun without --top or with --format json for all", shown.len(), listed.len());
    }
}

/// One screen: a line per target, the local findings' counts and their most frequent rules.
fn summary(out: &mut String, report: &Report) {
    const LINES: usize = 10;
    let list = &report.targets.list;
    if report.lane.admits(Lane::Shape) && !list.is_empty() {
        shape_header(out, report);
        for target in list.iter().take(LINES) {
            let mut rules: Vec<&str> = Vec::new();
            for &i in &target.causes {
                let rule = report.reported[i].finding.rule.name();
                if !rules.contains(&rule) {
                    rules.push(rule);
                }
            }
            let _ = writeln!(
                out,
                "{}  {}  `{}`  {} line(s)  {}; {} local inside",
                target.priority.as_str(),
                target.path,
                target.subject,
                target.lines,
                rules.join(", "),
                target.inside_total()
            );
        }
        if list.len() > LINES {
            let _ = writeln!(out, "… {} more refactor target(s) (slopzero --lane shape)", list.len() - LINES);
        }
        out.push('\n');
    }
    let listed = local_listed(report);
    if !listed.is_empty() {
        local_header(out, report, &listed);
        let mut by_rule: BTreeMap<&str, usize> = BTreeMap::new();
        for &i in &listed {
            *by_rule.entry(report.reported[i].finding.rule.name()).or_default() += 1;
        }
        let mut ranked: Vec<(&str, usize)> = by_rule.into_iter().collect();
        ranked.sort_by_key(|&(rule, n)| (Reverse(n), rule));
        let top: Vec<String> = ranked.iter().take(LINES).map(|(rule, n)| format!("{rule} {n}")).collect();
        let _ = writeln!(out, "top rules: {}\n", top.join(", "));
    }
}

fn footer(out: &mut String, report: &Report) {
    for path in &report.files.skipped {
        let _ = writeln!(out, "skipped (over 1 MB or not UTF-8): {path}");
    }
    let files = &report.files;
    let [p1, p2, p3, p4] = report.by_priority();
    let [shape, local] = report.by_lane();
    let _ = write!(
        out,
        "slopzero: {} finding(s) (P1: {p1}, P2: {p2}, P3: {p3}, P4: {p4}): {shape} shape in {} refactor target(s), {local} local; {} files analyzed, {} generated, {} skipped, {} unparsed; {} suppression(s)",
        report.reported.len(),
        report.targets.list.len(),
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
    if let Some([cured, rewrite, masked, relocated]) = report.closed() {
        let rewrite = if rewrite > 0 { format!(" ({rewrite} by rewrite)") } else { String::new() };
        let _ = writeln!(out, "closed: {cured} cured{rewrite}, {masked} masked, {relocated} relocated");
    }
    if let Some(mass) = report.mass {
        let rows: Vec<String> = mass_rows(mass)
            .iter()
            .map(|&(name, base, head)| match head as i64 - base as i64 {
                0 => format!("{name} {base} → {head}"),
                delta => format!("{name} {base} → {head} ({delta:+})"),
            })
            .collect();
        let _ = writeln!(out, "mass: {}", rows.join(" · "));
    }
    let coverage = &report.coverage;
    if coverage.functions > 0 || coverage.types > 0 {
        let resolved = match coverage.calls {
            0 => String::new(),
            calls => format!("; {}% of calls resolved", 100 * u64::from(coverage.resolved_calls) / u64::from(calls)),
        };
        let _ = writeln!(
            out,
            "coverage: {} of {} functions and {} of {} types are closed (every use visible){resolved}",
            coverage.closed_functions, coverage.functions, coverage.closed_types, coverage.types
        );
    }
    let history = &report.head.history;
    let _ = match history.state {
        HistoryState::NotGit => writeln!(out, "history: none (not a git repository); history rules did not run"),
        HistoryState::Shallow => {
            writeln!(out, "history: {} commits read (shallow clone — run `git fetch --unshallow` for full history)", history.commits.len())
        }
        HistoryState::Complete => writeln!(out, "history: {} commits read", history.commits.len()),
    };
    let _ = match report.targets.health {
        Some(health) => writeln!(out, "health: {health} ({}% of production lines are inside a refactor target)", 100 - health),
        None => writeln!(out, "health: none (no production source lines)"),
    };
    if report.policy_changed {
        out.push_str("note: this change edits .slopzero.toml or .slopzero.allow; the base's copy applies until it merges\n");
    }
}

fn position(span: Span) -> Value {
    json!({ "line": span.line, "column": span.column, "start": span.start, "end": span.end })
}

fn json_report(report: &Report) -> Value {
    let plan = report.plan;
    let key = |i: usize| report.reported[i].finding.key().as_str().to_string();
    let mut links: BTreeMap<usize, Vec<Value>> = BTreeMap::new();
    for link in &plan.links {
        let root = declaration(report.program, link.root);
        links.entry(link.finding).or_default().push(json!({ "relation": link.relation.as_str(), "root": root }));
    }
    let findings: Vec<Value> = report
        .listed()
        .map(|(i, r)| {
            let f = &r.finding;
            let witness: Vec<Value> =
                f.witness.iter().map(|w| json!({ "path": w.path.as_str(), "span": position(w.span), "note": w.note })).collect();
            let rule = f.rule.rule();
            json!({
                "rule": f.rule.name(),
                "priority": r.priority.as_str(),
                "lane": rule.lane.as_str(),
                "target": report.target_id(i),
                "category": rule.category.as_str(),
                "rank": r.priority.sarif_rank(),
                "status": r.status.as_str(),
                "key": f.key().as_str(),
                "measure": f.measure,
                "base_measure": r.base_measure,
                "path": f.path.as_str(),
                "span": position(f.span),
                "message": f.message,
                "help": rule.help,
                "witness": witness,
                "links": links.get(&i).cloned().unwrap_or_default(),
            })
        })
        .collect();
    let skipped: Vec<&str> = report.files.skipped.iter().map(RepoPath::as_str).collect();
    let mut by_rule: BTreeMap<&str, usize> = BTreeMap::new();
    for r in report.reported {
        *by_rule.entry(r.finding.rule.name()).or_default() += 1;
    }
    let [shape, local] = report.by_lane();
    let targets: Vec<Value> = report
        .targets
        .list
        .iter()
        .enumerate()
        .map(|(i, t)| {
            let causes: Vec<String> = t.causes.iter().map(|&i| key(i)).collect();
            json!({
                "id": t.id,
                "path": t.path.as_str(),
                "subject": t.subject,
                "priority": t.priority.as_str(),
                "lines": t.lines,
                "causes": causes,
                "inside": t.inside_local,
                "help": t.help,
                "move": plan.best.get(i).copied().flatten(),
            })
        })
        .collect();
    let moves: Vec<Value> = plan
        .moves
        .iter()
        .map(|m| {
            let steps: Vec<&str> = m.steps.iter().map(|s| s.text.as_str()).collect();
            json!({ "kind": m.kind.as_str(), "aims": m.aims.iter().map(|&i| key(i)).collect::<Vec<_>>(), "steps": steps, "text": m.text })
        })
        .collect();
    let lines: Vec<Value> = plan.lines.iter().map(|l| json!({ "moves": l.moves, "beats_next_on": l.beats_next_on })).collect();
    let clusters: Vec<Value> = plan
        .clusters
        .iter()
        .map(|c| {
            let findings: Vec<String> = c.findings.iter().map(|&i| key(i)).collect();
            json!({ "root": declaration(report.program, c.root), "relation": c.relation.as_str(), "findings": findings, "files": c.files })
        })
        .collect();
    let closures: Vec<Value> = report
        .closures
        .unwrap_or_default()
        .iter()
        .map(|c| json!({ "key": c.key.as_str(), "path": c.path.as_str(), "verdict": c.verdict.as_str(), "by_rewrite": c.rewrite }))
        .collect();
    let history = &report.head.history;
    let state = match history.state {
        HistoryState::NotGit => "not_git",
        HistoryState::Shallow => "shallow",
        HistoryState::Complete => "complete",
    };
    json!({
        "schema": 4,
        "version": env!("CARGO_PKG_VERSION"),
        "base": report.base.map(rev_name),
        "head": rev_name(report.head),
        "policy_digest": format!("{:016x}", report.policy.digest),
        "history": {
            "commits": history.commits.len(),
            "state": state,
            "blobs_read": report.blobs_read,
            "blobs_skipped": report.blobs_skipped,
        },
        "files": {
            "analyzed": report.files.analyzed,
            "generated": report.files.generated,
            "unparsed": report.files.unparsed,
            "skipped": skipped,
        },
        "summary": {
            "total": report.reported.len(),
            "by_priority": Priority::ALL.iter().zip(report.by_priority()).map(|(p, n)| (p.as_str().to_string(), json!(n))).collect::<serde_json::Map<_, _>>(),
            "by_lane": { "shape": shape, "local": local },
            "by_rule": by_rule,
            "health": report.targets.health,
            "coverage": {
                "functions": report.coverage.functions,
                "closed_functions": report.coverage.closed_functions,
                "calls": report.coverage.calls,
                "resolved_calls": report.coverage.resolved_calls,
                "types": report.coverage.types,
                "closed_types": report.coverage.closed_types,
            },
            "closed": report.closed().map(|[cured, rewrite, masked, relocated]| {
                json!({ "cured": cured, "by_rewrite": rewrite, "masked": masked, "relocated": relocated })
            }),
            "mass": report.mass.map(|mass| {
                mass_rows(mass)
                    .iter()
                    .map(|&(name, base, head)| (name.replace(' ', "_"), json!({ "base": base, "head": head })))
                    .collect::<serde_json::Map<_, _>>()
            }),
        },
        "suppressions": { "total": report.suppressions, "added": report.suppressions_added },
        "inherited": report.inherited,
        "targets": targets,
        "findings": findings,
        "closures": closures,
        "moves": moves,
        "plan": {
            "lines": lines,
            "stats": { "positions": plan.stats.positions, "blunders": plan.stats.blunders.len(), "capped": plan.stats.capped },
        },
        "clusters": clusters,
    })
}

/// A root declaration: its file and the first name it binds.
fn declaration(program: &Program, decl: DeclId) -> Value {
    let (file, index) = program.symbols.decls[decl];
    let facts = &program.files[file];
    json!({ "path": facts.path.as_str(), "name": facts.decls[index].names.first() })
}

fn sarif(report: &Report) -> Value {
    let rules: Vec<Value> = RULES
        .iter()
        .map(|r| {
            json!({
                "id": r.id,
                "shortDescription": { "text": r.summary },
                "help": { "text": r.help },
                "defaultConfiguration": { "level": sarif_level(r.priority), "rank": r.priority.sarif_rank() },
                "properties": { "priority": r.priority.as_str(), "category": r.category.as_str(), "lane": r.lane.as_str() },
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
        .listed()
        .map(|(i, r)| {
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
            let mut properties = json!({
                "priority": r.priority.as_str(),
                "category": rule.category.as_str(),
                "lane": rule.lane.as_str(),
                "status": r.status.as_str(),
            });
            if let Some(target) = report.target_id(i) {
                properties["target"] = json!(target);
            }
            json!({
                "ruleId": f.rule.name(),
                "ruleIndex": RULES.iter().position(|rule| rule.id == f.rule.name()),
                "level": sarif_level(r.priority),
                "rank": r.priority.sarif_rank(),
                "properties": properties,
                "message": { "text": f.message },
                "locations": [location(&f.path, f.span)],
                "relatedLocations": related,
                "partialFingerprints": { "slopzero/v1": f.key().as_str() },
            })
        })
        .collect();
    json!({
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [{
            "tool": { "driver": {
                "name": "slopzero",
                "version": env!("CARGO_PKG_VERSION"),
                "informationUri": "https://github.com/nitedani/slopzero",
                "rules": rules,
            } },
            "results": results,
        }],
    })
}

/// SARIF has three levels for results, so P2 and P3 share `warning`.
fn sarif_level(priority: Priority) -> &'static str {
    match priority {
        Priority::P1 => "error",
        Priority::P2 | Priority::P3 => "warning",
        Priority::P4 => "note",
    }
}
