//! Renders a run for a person (`text`, or `html` as one self-contained page), an agent loop
//! (`json`) or code scanning (`sarif`).

#[path = "output/terminal.rs"]
pub mod terminal;

use crate::closure::{Closure, Mass, Verdict};
use crate::config::Policy;
use crate::diff::Reported;
use crate::finding::{Span, Status};
use crate::history::HistoryState;
use crate::model::{Coverage, DeclId, Program, RepoPath};
use crate::plan::{Blunder, Cluster, Move, Payoff, Plan, Proof, Scored, search};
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
    Html,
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
    /// The commit `HEAD` names when the head is the worktree of a git repository.
    pub commit: Option<String>,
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
        Format::Html => html(report),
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
    plan_section(&mut out, report);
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

/// The same page of results in a terminal and a redirected text report.
struct Listing {
    listed: Vec<usize>,
    targets: usize,
    page: view::Page,
    shape_shown: usize,
    local_shown: usize,
}

fn listing(report: &Report) -> Listing {
    let listed = local_listed(report);
    let targets = if report.lane.admits(Lane::Shape) { report.targets.list.len() } else { 0 };
    let page = view::page(report.reported, listed.iter().copied(), report.rule_cap);
    let (shape_shown, local_shown) = match report.top {
        Some(n) => view::split_top(n, targets, page.shown.len()),
        None => (targets, page.shown.len()),
    };
    Listing { listed, targets, page, shape_shown, local_shown }
}

/// Shape first, as refactor targets, then the local findings outside them.
fn by_lane(out: &mut String, report: &Report) {
    let Listing { listed, targets, page, shape_shown, local_shown } = listing(report);
    if shape_shown > 0 {
        shape_header(out, report);
        for (t, target) in report.targets.list[..shape_shown].iter().enumerate() {
            target_block(out, report, t, target);
        }
    }
    clusters_section(out, report);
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

fn target_block(out: &mut String, report: &Report, t: usize, target: &RefactorTarget) {
    let _ = writeln!(out, "{} target  {}  `{}`  {} line(s)", target.priority.as_str(), target.path, target.subject, target.lines);
    let width = target.causes.iter().map(|&i| report.reported[i].finding.rule.name().len()).max().unwrap_or(0);
    for &i in &target.causes {
        let r = &report.reported[i];
        let f = &r.finding;
        let _ = writeln!(out, "   {:<width$}  :{}  {}{}", f.rule.name(), f.span.line, f.message, worsened(r));
        for w in &f.witness {
            let _ = writeln!(out, "      = note: {}:{}:{}: {}", w.path, w.span.line, w.span.column, w.note);
        }
        for (step, t) in f.trace.iter().enumerate() {
            let _ = writeln!(out, "      = trace {}: {}:{}:{}: {}", step + 1, t.path, t.span.line, t.span.column, t.note);
        }
    }
    let inside = target.inside_total();
    if inside > 0 {
        let dir = target.path.as_str().rsplit_once('/').map_or(".", |(dir, _)| dir);
        let _ = writeln!(out, "   also inside: {inside} local finding(s) (fix the shape above first; slopzero --lane local {dir})");
    }
    target_move(out, report, t);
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

/// The Plan: the best lines through the moves, each move's steps and what it proves.
fn plan_section(out: &mut String, report: &Report) {
    let plan = report.plan;
    if plan.lines.is_empty() && plan.stats.blunders.is_empty() || report.top == Some(0) {
        return;
    }
    let _ = writeln!(out, "== Plan: {} ==\n", plan_headline(plan));
    let cap = report.top.unwrap_or(10);
    for (n, line) in plan.lines.iter().take(cap).enumerate() {
        let first = &plan.moves[line.moves[0]].mv;
        let _ = writeln!(out, "{}. {}: {}", n + 1, move_path(report, first), payoff_text(&line.payoff));
        if !report.summary {
            for (k, &m) in line.moves.iter().enumerate() {
                let letter = char::from(b'a' + k as u8);
                move_steps(out, &plan.moves[m].mv, &format!("     {letter}. "), "        ");
            }
        }
        if let (Some(dimension), Some(next)) = (line.beats_next_on, plan.lines.get(n + 1)) {
            let (ours, theirs) = beat_values(dimension, &line.payoff, &next.payoff);
            let _ = writeln!(out, "     beats line {} on: {dimension} ({ours} against {theirs})", n + 2);
        }
    }
    if plan.lines.len() > cap {
        let _ = writeln!(out, "… {} more line(s) (--format html or --format json)", plan.lines.len() - cap);
    }
    out.push('\n');
}

/// `3 best line(s) of 412 positions; 9 move(s) rejected (4 would grow a cycle, …)`.
fn plan_headline(plan: &Plan) -> String {
    let stats = &plan.stats;
    let mut head = format!("{} best line(s) of {} position(s)", plan.lines.len(), stats.positions);
    let counts = rejected(plan, Blunder::would);
    if !counts.is_empty() {
        let parts: Vec<String> = counts.iter().map(|(why, n)| format!("{n} {why}")).collect();
        let _ = write!(head, "; {} move(s) rejected ({})", stats.blunders.len(), parts.join(", "));
    }
    if stats.capped {
        head.push_str("; the search stopped at its position budget");
    }
    head
}

/// Rejected candidates counted by `name` of their blunder, the most frequent first.
fn rejected(plan: &Plan, name: fn(&Blunder) -> &'static str) -> Vec<(&'static str, usize)> {
    let mut by_name: BTreeMap<&'static str, usize> = BTreeMap::new();
    for (_, blunder) in &plan.stats.blunders {
        *by_name.entry(name(blunder)).or_default() += 1;
    }
    let mut ranked: Vec<(&'static str, usize)> = by_name.into_iter().collect();
    ranked.sort_by_key(|&(name, n)| (Reverse(n), name));
    ranked
}

/// The values two payoffs have on one dimension of the order, as printed.
fn beat_values(dimension: &str, ours: &Payoff, theirs: &Payoff) -> (i128, i128) {
    let value = |p: &Payoff| search::dimensions(p).iter().find(|d| d.0 == dimension).map_or(0, |d| d.2);
    (value(ours), value(theirs))
}

/// What a payoff proves, in words: findings cleared by priority, files leaving cycles, states cut.
fn payoff_text(p: &Payoff) -> String {
    let mut parts = Vec::new();
    let cleared: u32 = p.cleared.iter().sum();
    if cleared > 0 {
        let by: Vec<String> = Priority::ALL
            .iter()
            .zip(p.cleared)
            .filter(|(_, n)| *n > 0)
            .map(|(priority, n)| format!("{} ×{n}", priority.as_str()))
            .collect();
        parts.push(format!("clears {cleared} finding(s) ({})", by.join(", ")));
    }
    match p.cyclic_files {
        0 => {}
        n if n < 0 => parts.push(format!("{} file(s) leave a cycle", -n)),
        n => parts.push(format!("{n} file(s) join a cycle")),
    }
    if p.states_cut > 0 {
        parts.push(format!("{} impossible state(s) cut", p.states_cut));
    }
    if p.carried > 0 {
        parts.push(format!("carries {} finding(s) with the code", p.carried));
    }
    match parts.is_empty() {
        true => "no finding cleared".to_string(),
        false => parts.join(", "),
    }
}

/// A short reading of a line or move, with the same measures as the plain log.
fn payoff_summary(p: &Payoff) -> String {
    let mut parts = Vec::new();
    let cleared: u32 = p.cleared.iter().sum();
    if cleared > 0 {
        parts.push(format!("{} cleared ({})", count(cleared, "finding"), nonzero(p.cleared.map(|n| n as usize))));
    }
    if p.cyclic_files != 0 {
        let direction = if p.cyclic_files < 0 { "out of" } else { "into" };
        parts.push(format!("{} {direction} a cycle", count(p.cyclic_files.unsigned_abs(), "file")));
    }
    if p.states_cut > 0 {
        parts.push(format!("{} removed", count(p.states_cut, "impossible state")));
    }
    if p.carried > 0 {
        parts.push(format!("{} carried", count(p.carried, "finding")));
    }
    if parts.is_empty() { "No finding cleared".to_owned() } else { parts.join(", ") }
}

fn count(n: impl Into<u64>, noun: &str) -> String {
    let n = n.into();
    let plural = if n == 1 { "" } else { "s" };
    format!("{n} {noun}{plural}")
}

/// What a move's proof shows: `cycle 2 → 0 files`, `states 256 → 96`.
fn proof_text(proof: &Proof) -> String {
    match proof {
        Proof::Acyclic { before, after, searched, exhaustive } => {
            let how = if *exhaustive { "exhaustive" } else { "bounded" };
            format!("cycle {before} → {after} files ({searched} positions, {how})")
        }
        Proof::Split { parts, largest_lines, crossing_names } => {
            format!("{parts} parts, the largest {largest_lines} lines, {crossing_names} names cross")
        }
        Proof::States { raw, reachable, variants } => format!("states {raw} → {reachable}, {variants} variants"),
        Proof::Demand { sites } => format!("{sites} site(s)"),
        Proof::OrderKept => "evaluation order kept".to_string(),
    }
}

/// The path the move is about: its first aim's target, else that finding's file.
fn move_path<'a>(report: &'a Report, mv: &Move) -> &'a str {
    match mv.aims.first() {
        Some(&i) => match report.targets.of[i] {
            Some(t) => report.targets.list[t].path.as_str(),
            None => report.reported[i].finding.path.as_str(),
        },
        None => mv.steps.iter().find_map(|s| s.at).map_or(".", |(file, _)| report.program.files[file].path.as_str()),
    }
}

/// A move's steps, the first with its kind and proof, then the text it synthesizes, at most 8 lines.
fn move_steps(out: &mut String, mv: &Move, first: &str, rest: &str) {
    let mut steps = mv.steps.iter();
    let head = steps.next().map_or(String::new(), |s| format!(": {}", s.text));
    let _ = writeln!(out, "{first}{}{head}   {}", mv.kind.as_str(), proof_text(&mv.proof));
    for step in steps {
        let _ = writeln!(out, "{rest}{}", step.text);
    }
    if let Some(text) = &mv.text {
        for line in text.lines().take(TEXT_LINES) {
            let _ = writeln!(out, "{rest}  {line}");
        }
        if text.lines().count() > TEXT_LINES {
            let _ = writeln!(out, "{rest}  … (slopzero --format json for the whole text)");
        }
    }
}

/// Lines of a move's synthesized text the text output prints.
const TEXT_LINES: usize = 8;

/// The refactor targets a move's aims cause or sit inside.
fn targets_of(report: &Report, mv: &Move) -> Vec<usize> {
    let mut targets: Vec<usize> = mv.aims.iter().filter_map(|&i| report.targets.of[i]).collect();
    targets.dedup();
    targets
}

/// The target's best move, or why it has none yet.
fn target_move(out: &mut String, report: &Report, t: usize) {
    let plan = report.plan;
    if let Some(m) = plan.best.get(t).copied().flatten() {
        let scored = &plan.moves[m];
        move_steps(out, &scored.mv, "   move: ", "      ");
        let rules = rules_of(report, &scored.clears);
        if !rules.is_empty() {
            let _ = writeln!(out, "      clears  {}", rules.join(", "));
        }
        if !scored.carries.is_empty() {
            let _ = writeln!(out, "      carries {} finding(s) with the code", scored.carries.len());
        }
    } else if let Some(Some(blunder)) = plan.blocked.get(t) {
        let _ = writeln!(out, "   move: none yet: {}", blocked_reason(report, t, blunder));
    }
}

fn blocked_reason(report: &Report, target: usize, blunder: &Blunder) -> String {
    let plan = report.plan;
    let line = plan.lines.iter().position(|l| l.moves.iter().any(|&m| targets_of(report, &plan.moves[m].mv).contains(&target)));
    let see = line.map_or(String::new(), |n| format!("; see Plan line {}", n + 1));
    format!("{}{see}", blunder.reason())
}

/// The rules of the given findings, each once, in order.
fn rules_of(report: &Report, findings: &[usize]) -> Vec<&'static str> {
    let mut rules: Vec<&'static str> = Vec::new();
    for &i in findings {
        let rule = report.reported[i].finding.rule.name();
        if !rules.contains(&rule) {
            rules.push(rule);
        }
    }
    rules
}

/// Findings joined across files through one root declaration, in the shape lane.
fn clusters_section(out: &mut String, report: &Report) {
    let clusters = &report.plan.clusters;
    if clusters.is_empty() || !report.lane.admits(Lane::Shape) || report.top == Some(0) {
        return;
    }
    let _ = writeln!(out, "== Clusters: {} root declaration(s) joining findings across files ==\n", clusters.len());
    for cluster in clusters {
        let _ = writeln!(out, "{}", cluster_headline(report, cluster));
        if !report.summary {
            let rules = rule_counts(cluster.findings.iter().map(|&i| &report.reported[i]));
            let counts: Vec<String> = rules.iter().map(|(rule, n)| format!("{rule} {n}")).collect();
            let _ = writeln!(out, "   {}: {}", cluster.relation.as_str(), counts.join(", "));
            for &i in representatives(report, cluster).iter() {
                let f = &report.reported[i].finding;
                let _ = writeln!(out, "   = note: {}:{}: {}: {}", f.path, f.span.line, f.rule.name(), f.message);
            }
        }
        out.push('\n');
    }
}

/// `P2 cluster  path  `name`  21 finding(s) in 13 file(s)`.
fn cluster_headline(report: &Report, cluster: &Cluster) -> String {
    let (path, name) = declaration_name(report.program, cluster.root);
    let priority = cluster.findings.iter().map(|&i| report.reported[i].priority).min().unwrap_or(Priority::P4);
    format!("{} cluster  {path}  `{name}`  {} finding(s) in {} file(s)", priority.as_str(), cluster.findings.len(), cluster.files)
}

/// The first finding of each of up to three files, in the cluster's order.
fn representatives(report: &Report, cluster: &Cluster) -> Vec<usize> {
    let mut files: Vec<&RepoPath> = Vec::new();
    let mut out = Vec::new();
    for &i in &cluster.findings {
        let path = &report.reported[i].finding.path;
        if files.len() < 3 && !files.contains(&path) {
            files.push(path);
            out.push(i);
        }
    }
    out
}

/// A root declaration's file and first name.
fn declaration_name(program: &Program, decl: DeclId) -> (&str, &str) {
    let (file, index) = program.symbols.decls[decl];
    let facts = &program.files[file];
    (facts.path.as_str(), facts.decls[index].names.first().map_or("<statement>", String::as_str))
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
    for (step, t) in f.trace.iter().enumerate() {
        let _ = writeln!(out, "   = trace {}: {}:{}:{}: {}", step + 1, t.path, t.span.line, t.span.column, t.note);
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
    clusters_section(out, report);
    let listed = local_listed(report);
    if !listed.is_empty() {
        local_header(out, report, &listed);
    }
    let ranked = rule_counts(report.reported);
    if !ranked.is_empty() {
        let all: Vec<String> = ranked.iter().map(|(rule, n)| format!("{rule} {n}")).collect();
        let _ = writeln!(out, "top rules: {}\n", all.join(", "));
    }
}

/// Every reported finding's rule with its count, the most frequent first: the JSON's `by_rule`.
fn rule_counts<'a>(reported: impl IntoIterator<Item = &'a Reported>) -> Vec<(&'static str, usize)> {
    let mut by_rule: BTreeMap<&'static str, usize> = BTreeMap::new();
    for r in reported {
        *by_rule.entry(r.finding.rule.name()).or_default() += 1;
    }
    let mut ranked: Vec<(&'static str, usize)> = by_rule.into_iter().collect();
    ranked.sort_by_key(|&(rule, n)| (Reverse(n), rule));
    ranked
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
    measures(report, |label, detail| {
        let _ = writeln!(out, "{label}: {detail}");
    });
}

fn measures(report: &Report, mut line: impl FnMut(&str, String)) {
    if let Some(base) = report.base {
        line("diff", format!("{} against {}; {} inherited finding(s) not shown", rev_name(base), rev_name(report.head), report.inherited));
    }
    if let Some([cured, rewrite, masked, relocated]) = report.closed() {
        let rewrite = if rewrite > 0 { format!(" ({rewrite} by rewrite)") } else { String::new() };
        line("closed", format!("{cured} cured{rewrite}, {masked} masked, {relocated} relocated"));
    }
    if let Some(mass) = report.mass {
        let rows: Vec<String> = mass_rows(mass)
            .iter()
            .map(|&(name, base, head)| match head as i64 - base as i64 {
                0 => format!("{name} {base} → {head}"),
                delta => format!("{name} {base} → {head} ({delta:+})"),
            })
            .collect();
        line("mass", rows.join(" · "));
    }
    let coverage = &report.coverage;
    if coverage.functions > 0 || coverage.types > 0 {
        let resolved = match coverage.calls {
            0 => String::new(),
            calls => format!("; {}% of calls resolved", 100 * u64::from(coverage.resolved_calls) / u64::from(calls)),
        };
        line(
            "coverage",
            format!(
                "{} of {} functions and {} of {} types are closed (every use visible){resolved}",
                coverage.closed_functions, coverage.functions, coverage.closed_types, coverage.types
            ),
        );
    }
    let library = &report.program.library;
    if library.packages_demanded > 0 {
        line(
            "libraries",
            match library.files_loaded {
                0 => "not installed, 0 summarized".to_string(),
                files => format!(
                    "{} of {} packages summarized ({} of {} exports, {files} files read{})",
                    library.packages_summarized,
                    library.packages_demanded,
                    library.summarized,
                    library.demanded,
                    if library.truncated { ", truncated" } else { "" }
                ),
            },
        );
    }
    let history = &report.head.history;
    line(
        "history",
        match history.state {
            HistoryState::NotGit => "none (not a git repository); history rules did not run".into(),
            HistoryState::Shallow => {
                format!("{} commits read (shallow clone — run `git fetch --unshallow` for full history)", history.commits.len())
            }
            HistoryState::Complete => format!("{} commits read", history.commits.len()),
        },
    );
    line(
        "health",
        match report.targets.health {
            Some(health) => format!("{health} ({}% of production lines are inside a refactor target)", 100 - health),
            None => "none (no production source lines)".into(),
        },
    );
    if report.policy_changed {
        line("note", "this change edits .slopzero.toml or .slopzero.allow; the base's copy applies until it merges".into());
    }
}

/// A self-contained report, including the styles and the local finding filters.
fn html(report: &Report) -> String {
    let mut out = String::from("<!doctype html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n");
    out.push_str("<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n<title>slopzero report</title>\n");
    let _ = writeln!(out, "<style>{HTML_STYLE}</style>\n</head>\n<body>\n<aside><header>");
    let head = rev_name(report.head);
    let base = report.base.map_or(String::new(), |b| format!(" against {}", revision(rev_name(b))));
    let local = local_listed(report);
    let _ = writeln!(
        out,
        r#"<h1><svg aria-hidden="true" viewBox="-54 -54 108 108"><g transform="rotate(37)">
<path d="M-13 -47.24A49 49 0 0 0-13 47.24V24.37A27.6 27.6 0 0 1-13-24.37Z
M13 -47.24A49 49 0 0 1 13 47.24V24.37A27.6 27.6 0 0 0 13-24.37ZM-6.5-57H6.5V57H-6.5Z"/>
</g></svg>slopzero</h1><span>v{}</span></header>"#,
        env!("CARGO_PKG_VERSION")
    );
    html_summary(&mut out, report, local.len());
    let commit = report
        .commit
        .as_deref()
        .filter(|&sha| report.base.and_then(|b| b.rev.as_deref()) != Some(sha))
        .map_or(String::new(), |sha| format!(" at {}", revision(sha)));
    let mut blockers_text = String::new();
    blockers(&mut blockers_text, report);
    if !blockers_text.is_empty() {
        let _ = writeln!(out, "<details class=\"blockers\"><summary>P1 blockers</summary>{}</details>", esc(blockers_text.trim_end()));
    }
    let _ = writeln!(out, "<code class=\"revision\">{}{base}{commit}</code></aside>\n<main>", revision(head));
    if report.reported.is_empty() && report.base.is_none() {
        out.push_str("<h2>No findings</h2>\n");
    } else if report.listed().next().is_none() && report.closures.is_none() && report.plan.lines.is_empty() {
        out.push_str("<h2>No findings in this lane</h2>\n");
    }
    html_plan(&mut out, report);
    if report.lane.admits(Lane::Shape) {
        html_clusters(&mut out, report);
        html_targets(&mut out, report);
    }
    if let Some([cured, rewrite, masked, relocated]) = report.closed() {
        let _ = writeln!(
            out,
            r#"<section id="audit"><h2>Closure audit</h2>
<p class="audit"><span>{cured} cured</span><span>{masked} masked</span><span>{relocated} relocated</span></p>
<p>{rewrite} cured by a rewrite. {} left out of the diff.</p>"#,
            count(report.inherited as u32, "inherited finding")
        );
        if let Some(mass) = report.mass {
            out.push_str("<dl class=\"mass\">");
            for (name, before, after) in mass_rows(mass) {
                let _ = write!(out, "<div><dt>{name}</dt><dd>{before} → {after}</dd></div>");
            }
            out.push_str("</dl>");
        }
        for closure in report.closures.into_iter().flatten() {
            let key = closure.key.as_str();
            let subject = key.rsplit_once(':').map_or(key, |(name, _)| name);
            let _ = writeln!(
                out,
                "<p class=\"closure\"><b>{}</b> <code title=\"{}\">{}</code></p>",
                closure.verdict.as_str(),
                esc(key),
                esc(subject)
            );
        }
        out.push_str("</section>\n");
    }
    html_local(&mut out, report, &local);
    let mut footer_text = String::new();
    footer(&mut footer_text, report);
    let _ = writeln!(
        out,
        "<footer><details><summary>Run details</summary><pre>{}</pre></details></footer>\n</main>\n<script>{HTML_SCRIPT}</script>\n</body>\n</html>",
        esc(&footer_text)
    );
    out
}

/// Text for HTML content and attribute values.
fn esc(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            c => out.push(c),
        }
    }
    out
}

fn revision(value: &str) -> String {
    if value.len() == 40 && value.bytes().all(|c| c.is_ascii_hexdigit()) {
        format!("<span title=\"{value}\">{}</span>", &value[..10])
    } else {
        esc(value)
    }
}

fn badge(priority: Priority) -> String {
    format!("<span class=\"badge {}\">{}</span>", priority.as_str().to_ascii_lowercase(), priority.as_str())
}

fn html_summary(out: &mut String, report: &Report, local_shown: usize) {
    let total = report.reported.len();
    let [shape, local] = report.by_lane();
    let noun = if total == 1 { "finding" } else { "findings" };
    let _ = writeln!(
        out,
        r#"<section id="summary">
<div class="overview"><h2><strong>{total}</strong> {noun}</h2>
<p>{shape} shape, {local} local</p></div>
<dl class="priorities">"#
    );
    for (p, n) in Priority::ALL.into_iter().zip(report.by_priority()) {
        let _ = writeln!(out, "<div><dt>{} {}</dt><dd>{n}</dd></div>", badge(p), p.label());
    }
    let plan = report.plan;
    let shape_shown = report.lane.admits(Lane::Shape);
    out.push_str("</dl><nav aria-label=\"Report sections\">\n");
    for (id, label, n, visible) in [
        ("plan", "Move plan", plan.lines.len(), !plan.lines.is_empty() || !plan.stats.blunders.is_empty()),
        ("clusters", "Clusters", plan.clusters.len(), shape_shown && !plan.clusters.is_empty()),
        ("targets", "Refactor targets", report.targets.list.len(), shape_shown && !report.targets.list.is_empty()),
        ("audit", "Closure audit", report.closures.map_or(0, <[_]>::len), report.closures.is_some()),
        ("local", "Local findings", local_shown, local_shown > 0),
    ] {
        if visible {
            let _ = writeln!(out, "<a href=\"#{id}\">{label}<span>{n}</span></a>");
        }
    }
    let _ = writeln!(
        out,
        r#"</nav><details class="scope" open><summary>Analysis</summary>
<p>Files analyzed <b>{}</b></p><p>Suppressions <b>{}</b></p>"#,
        report.files.analyzed, report.suppressions
    );
    let coverage = &report.coverage;
    let mut meters: Vec<(&str, u64, u64)> = Vec::new();
    if let Some(health) = report.targets.health {
        meters.push(("Health", health.into(), 100));
    }
    meters.push(("Closed functions", coverage.closed_functions.into(), coverage.functions.into()));
    meters.push(("Closed types", coverage.closed_types.into(), coverage.types.into()));
    meters.push(("Calls resolved", coverage.resolved_calls.into(), coverage.calls.into()));
    for (label, part, whole) in meters.into_iter().filter(|(_, _, whole)| *whole > 0) {
        let percent = 100 * part / whole;
        let _ =
            writeln!(out, r#"<label><span>{label}</span> <meter min="0" max="{whole}" value="{part}"></meter><b>{percent}%</b></label>"#);
    }
    out.push_str("</details></section>\n");
}

/// A rule's backtick-delimited identifiers, escaped like the rest of the message.
fn prose(text: &str) -> String {
    let mut rest = text;
    let mut html = String::new();
    while let Some((before, code)) = rest.split_once('`')
        && let Some((code, after)) = code.split_once('`')
    {
        let _ = write!(html, "{}<code>{}</code>", esc(before), esc(code));
        rest = after;
    }
    html.push_str(&esc(rest));
    html
}

fn html_plan(out: &mut String, report: &Report) {
    let plan = report.plan;
    if plan.lines.is_empty() && plan.stats.blunders.is_empty() {
        return;
    }
    let stats = &plan.stats;
    let cap = if stats.capped { " (budget reached)" } else { "" };
    let _ = writeln!(
        out,
        r#"<section id="plan">
<h2>Move plan</h2><p class="search">{} searched{cap} <span>{} rejected</span></p>"#,
        count(stats.positions, "position"),
        count(stats.blunders.len() as u32, "move")
    );
    for (why, count) in rejected(plan, Blunder::would) {
        let _ = writeln!(out, "<p class=\"blocked\">{count} {why}</p>");
    }
    for (n, line) in plan.lines.iter().enumerate() {
        let first = &plan.moves[line.moves[0]].mv;
        let _ = writeln!(
            out,
            r#"<article><h3>Line {} <code>{}</code></h3><p class="result">{}</p><ol>"#,
            n + 1,
            esc(move_path(report, first)),
            esc(&payoff_summary(&line.payoff))
        );
        for &m in &line.moves {
            out.push_str("<li>");
            html_move(out, report, &plan.moves[m]);
            out.push_str("</li>\n");
        }
        out.push_str("</ol>\n");
        if let (Some(dimension), Some(next)) = (line.beats_next_on, plan.lines.get(n + 1)) {
            let (ours, theirs) = beat_values(dimension, &line.payoff, &next.payoff);
            let _ = writeln!(out, "<p class=\"beats\">Beats line {} on {} ({ours} against {theirs})</p>", n + 2, esc(dimension));
        }
        out.push_str("</article>\n");
    }
    out.push_str("</section>\n");
}

/// A move's kind, proof, steps and synthesized text.
fn html_move(out: &mut String, report: &Report, scored: &Scored) {
    let mv = &scored.mv;
    let _ =
        write!(out, r#"<div class="move"><p><b>{}</b><span class="proof">{}</span></p>"#, mv.kind.as_str(), esc(&proof_text(&mv.proof)));
    if let Some((step, conditions)) = mv.steps.split_first() {
        let _ = write!(out, "<p>{}</p>", prose(&step.text));
        for condition in conditions {
            let _ = write!(out, "<p class=\"condition\">{}</p>", prose(&condition.text));
        }
    }
    out.push_str("<div class=\"code\">");
    if let Some((file, span)) = mv.steps.iter().find_map(|s| s.at) {
        let path = &report.program.files[file].path;
        if let Some(source) = report.head.text(path) {
            let _ = write!(out, "<figure><figcaption><code>{}:{}</code></figcaption><pre>", esc(path.as_str()), span.line);
            let start = span.line.saturating_sub(2) as usize;
            let mut context: Vec<_> = source.lines().enumerate().skip(start).take(if mv.text.is_some() { 5 } else { 3 }).collect();
            while context.last().is_some_and(|(_, line)| line.is_empty()) {
                context.pop();
            }
            for (index, line) in context.into_iter().skip_while(|(_, line)| line.is_empty()) {
                let tag = if index + 1 == span.line as usize { "mark" } else { "span" };
                let _ = write!(out, "<{tag}><i>{}</i>{}</{tag}>", index + 1, esc(line));
            }
            out.push_str("</pre></figure>");
        }
    }
    if let Some(text) = &mv.text {
        let _ = write!(
            out,
            r#"<figure><figcaption>Replacement <button type="button" class="copy" aria-live="polite">Copy</button></figcaption><pre>{}</pre></figure>"#,
            esc(text)
        );
    }
    let names = rules_of(report, &scored.clears);
    out.push_str("</div></div>");
    if names.is_empty() || scored.payoff.carried != 0 {
        let _ = write!(out, "<p class=\"payoff\">{}</p>", esc(&payoff_summary(&scored.payoff)));
    }
    if !names.is_empty() {
        let _ = write!(out, "<p class=\"cleared\">Clears <code>{}</code></p>", esc(&names.join(", ")));
    }
}

fn html_clusters(out: &mut String, report: &Report) {
    let clusters = &report.plan.clusters;
    if clusters.is_empty() {
        return;
    }
    let _ = writeln!(out, "<section id=\"clusters\">\n<h2>Clusters ({})</h2>", clusters.len());
    for (index, cluster) in clusters.iter().enumerate() {
        let rules = rule_counts(cluster.findings.iter().map(|&i| &report.reported[i]));
        let counts: Vec<String> = rules.iter().map(|(rule, n)| format!("{rule} ×{n}")).collect();
        let (path, name) = declaration_name(report.program, cluster.root);
        let open = if index == 0 { " open" } else { "" };
        let _ = write!(
            out,
            r#"<details class="cluster"{open}><summary><code>{}</code> <code>{}</code> <span>{} in {}</span></summary>
<p><code class="proof">{}</code> <code>{}</code></p><ul>"#,
            esc(name),
            esc(path),
            count(cluster.findings.len() as u32, "finding"),
            count(cluster.files, "file"),
            cluster.relation.as_str(),
            esc(&counts.join(", "))
        );
        for &i in &cluster.findings {
            let f = &report.reported[i].finding;
            let _ = write!(
                out,
                "<li><p>{} <code>{}:{}</code> <code>{}</code></p><p>{}</p>",
                badge(report.reported[i].priority),
                esc(f.path.as_str()),
                f.span.line,
                f.rule.name(),
                prose(&f.message)
            );
            if let Some(line) = report.head.text(&f.path).and_then(|source| source.lines().nth(f.span.line.saturating_sub(1) as usize)) {
                let _ = write!(out, "<pre>{}</pre>", esc(line.trim()));
            }
            out.push_str("</li>");
        }
        out.push_str("</ul></details>\n");
    }
    out.push_str("</section>\n");
}

fn html_targets(out: &mut String, report: &Report) {
    let list = &report.targets.list;
    if list.is_empty() {
        return;
    }
    let _ = writeln!(out, "<section id=\"targets\">\n<h2>Refactor targets ({})</h2>", list.len());
    let mut folded = vec![Vec::new(); list.len()];
    if report.lane.admits(Lane::Local) {
        for (i, r) in report.reported.iter().enumerate() {
            if let Some(t) = report.targets.of[i]
                && view::lane(r) == Lane::Local
            {
                folded[t].push(i);
            }
        }
    }
    for (t, target) in list.iter().enumerate() {
        let _ = write!(
            out,
            "<details class=\"target\"><summary>{} <code>{}</code> <code>{}</code> {}</summary><ul class=\"causes\">",
            badge(target.priority),
            esc(target.path.as_str()),
            esc(&target.subject),
            count(target.lines, "line")
        );
        for &i in &target.causes {
            let r = &report.reported[i];
            let f = &r.finding;
            let _ = write!(out, "<li><code>{}</code> :{} {}{}", f.rule.name(), f.span.line, prose(&f.message), esc(&worsened(r)));
            html_witness(out, f);
            out.push_str("</li>");
        }
        out.push_str("</ul>");
        let plan = report.plan;
        if let Some(m) = plan.best.get(t).copied().flatten() {
            out.push_str("<h3>Move</h3>");
            html_move(out, report, &plan.moves[m]);
        } else if let Some(Some(blunder)) = plan.blocked.get(t) {
            let _ = write!(out, "<p class=\"blocked\">move: none yet: {}</p>", esc(&blocked_reason(report, t, blunder)));
        }
        let inside = &folded[t];
        if !inside.is_empty() {
            let _ = write!(out, "<details class=\"inside\"><summary>{} local finding(s) inside</summary>", inside.len());
            html_table(out, report, inside, "");
            out.push_str("</details>");
        }
        out.push_str("<ul class=\"help\">");
        for help in &target.help {
            let _ = write!(out, "<li>{}</li>", prose(help));
        }
        out.push_str("</ul></details>\n");
    }
    out.push_str("</section>\n");
}

fn html_witness(out: &mut String, f: &crate::finding::Finding) {
    if !f.witness.is_empty() {
        out.push_str("<ul class=\"notes\">");
        for w in &f.witness {
            let _ = write!(out, "<li><code>{}:{}:{}</code> {}</li>", esc(w.path.as_str()), w.span.line, w.span.column, prose(&w.note));
        }
        out.push_str("</ul>");
    }
    // The path that proves a flow finding, step by step.
    if !f.trace.is_empty() {
        out.push_str("<ol class=\"notes trace\">");
        for t in &f.trace {
            let _ = write!(out, "<li><code>{}:{}:{}</code> {}</li>", esc(t.path.as_str()), t.span.line, t.span.column, prose(&t.note));
        }
        out.push_str("</ol>");
    }
}

/// The local findings outside the targets, with a search box and priority and rule filters.
fn html_local(out: &mut String, report: &Report, listed: &[usize]) {
    if listed.is_empty() {
        return;
    }
    let _ = writeln!(
        out,
        "<section id=\"local\">\n<h2>Local findings <span id=\"count\" aria-live=\"polite\">{}</span></h2>\n<div class=\"filters\">",
        listed.len()
    );
    out.push_str("<input type=\"search\" id=\"q\" placeholder=\"Search rules, paths and messages\" aria-label=\"Filter\">\n");
    out.push_str("<select id=\"priority\" aria-label=\"Priority\"><option value=\"\">All priorities</option>");
    for p in Priority::ALL.iter().filter(|p| listed.iter().any(|&i| report.reported[i].priority == **p)) {
        let _ = write!(out, "<option>{}</option>", p.as_str());
    }
    out.push_str("</select>\n<select id=\"rule\" aria-label=\"Rule\"><option value=\"\">All rules</option>");
    let mut rules: Vec<&str> = listed.iter().map(|&i| report.reported[i].finding.rule.name()).collect();
    rules.sort_unstable();
    rules.dedup();
    for rule in rules {
        let _ = write!(out, "<option>{rule}</option>");
    }
    out.push_str("</select>\n<button type=\"button\" id=\"reset\" disabled>Reset</button>\n</div>\n<p id=\"empty\" hidden>No findings match these filters.</p>\n");
    html_table(out, report, listed, " id=\"findings\"");
    out.push_str("</section>\n");
}

fn html_table(out: &mut String, report: &Report, findings: &[usize], id: &str) {
    let _ = write!(out, "<table{id}><thead><tr><th>Priority</th><th>Rule</th><th>Where</th><th>Message</th></tr></thead><tbody>");
    for &i in findings {
        let r = &report.reported[i];
        let f = &r.finding;
        let _ = write!(
            out,
            "<tr data-priority=\"{}\" data-rule=\"{}\"><td>{}</td><td><code>{}</code></td><td><code>{}:{}:{}</code></td><td>{}{}",
            r.priority.as_str(),
            f.rule.name(),
            badge(r.priority),
            f.rule.name(),
            esc(f.path.as_str()),
            f.span.line,
            f.span.column,
            prose(&f.message),
            esc(&worsened(r))
        );
        html_witness(out, f);
        let _ = writeln!(out, "<div class=\"help\">{}</div></td></tr>", prose(f.rule.rule().help));
    }
    out.push_str("</tbody></table>\n");
}

const HTML_STYLE: &str = include_str!("output/report.css");

const HTML_SCRIPT: &str = r"
const words = /(\b(?:interface|type|export|const|let|function|return|true|false|number|boolean|string|null|undefined)\b)/;

function showCopyResult(button, label) {
  button.textContent = label;
  setTimeout(() => { button.textContent = 'Copy'; }, 1800);
}

function copyReplacement(button) {
  const code = button.closest('figure').querySelector('pre');
  const select = () => {
    window.getSelection().selectAllChildren(code);
    showCopyResult(button, 'Selected');
  };
  if (!navigator.clipboard) {
    select();
    return;
  }
  navigator.clipboard.writeText(code.textContent).then(() => showCopyResult(button, 'Copied'), select);
}

function openReport() {
  if (matchMedia('(max-width: 760px)').matches) document.querySelector('.scope').open = false;
  const target = document.querySelector('.target');
  if (target) target.open = true;
  const links = Array.from(document.querySelectorAll('nav a'));
  const show = () => {
    const active = links.find(link => link.hash === location.hash) ?? links[0];
    for (const link of links) {
      document.getElementById(link.hash.slice(1)).hidden = link !== active;
      if (link === active) link.setAttribute('aria-current', 'location');
      else link.removeAttribute('aria-current');
    }
  };
  window.onhashchange = () => {
    show();
    document.querySelector('main').scrollIntoView();
  };
  show();
  for (const node of document.querySelectorAll('figure pre, figure pre > span, figure pre > mark')) {
    if (node.firstElementChild && node.firstElementChild.tagName !== 'I') continue;
    const text = node.lastChild;
    if (!text || text.nodeType !== Node.TEXT_NODE) continue;
    const parts = text.data.split(words);
    if (parts.length === 1) continue;
    text.replaceWith(...parts.map((word, i) => {
      if (i % 2 === 0) return word;
      const keyword = document.createElement('strong');
      keyword.textContent = word;
      return keyword;
    }));
  }
  for (const button of document.querySelectorAll('.copy')) {
    button.onclick = () => copyReplacement(button);
  }
  const q = document.getElementById('q');
  if (!q) return;
  const priority = document.getElementById('priority');
  const rule = document.getElementById('rule');
  const count = document.getElementById('count');
  const reset = document.getElementById('reset');
  const empty = document.getElementById('empty');
  const rows = Array.from(document.querySelectorAll('#findings tbody tr'));
  const apply = () => {
    const text = q.value.trim().toLowerCase();
    let shown = 0;
    for (const row of rows) {
      const ok = (!priority.value || row.dataset.priority === priority.value)
        && (!rule.value || row.dataset.rule === rule.value)
        && (!text || row.textContent.toLowerCase().includes(text));
      row.hidden = !ok;
      if (ok) shown++;
    }
    reset.disabled = !q.value && !priority.value && !rule.value;
    empty.hidden = shown !== 0;
    count.textContent = reset.disabled ? rows.length : shown + ' of ' + rows.length;
  };
  reset.addEventListener('click', () => {
    q.value = priority.value = rule.value = '';
    apply();
    q.focus();
  });
  for (const el of [q, priority, rule]) el.addEventListener('input', apply);
  apply();
}
openReport();
";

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
            let mut finding = json!({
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
            });
            if !f.trace.is_empty() {
                let trace: Vec<Value> =
                    f.trace.iter().map(|t| json!({ "path": t.path.as_str(), "span": position(t.span), "note": t.note })).collect();
                finding["trace"] = json!(trace);
            }
            finding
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
                "move": target_move_json(plan, i),
            })
        })
        .collect();
    let keys = |findings: &[usize]| -> Vec<String> { findings.iter().map(|&i| key(i)).collect() };
    let moves: Vec<Value> = plan
        .moves
        .iter()
        .map(|scored| {
            let m = &scored.mv;
            let steps: Vec<Value> = m
                .steps
                .iter()
                .map(|s| {
                    let at = s.at.map(|(file, span)| json!({ "path": report.program.files[file].path.as_str(), "span": position(span) }));
                    json!({ "text": s.text, "at": at })
                })
                .collect();
            json!({
                "kind": m.kind.as_str(),
                "aims": keys(&m.aims),
                "steps": steps,
                "text": m.text,
                "proof": proof_json(&m.proof),
                "payoff": payoff_json(&scored.payoff),
                "clears": keys(&scored.clears),
                "carries": keys(&scored.carries),
                "touches": keys(&scored.touches),
            })
        })
        .collect();
    let lines: Vec<Value> = plan
        .lines
        .iter()
        .map(|l| json!({ "moves": l.moves, "payoff": payoff_json(&l.payoff), "beats_next_on": l.beats_next_on }))
        .collect();
    let rejected_by_kind: serde_json::Map<String, Value> =
        rejected(plan, Blunder::as_str).into_iter().map(|(kind, n)| (kind.to_string(), json!(n))).collect();
    let clusters: Vec<Value> = plan
        .clusters
        .iter()
        .map(|c| {
            let findings: Vec<String> = c.findings.iter().map(|&i| key(i)).collect();
            let priority = c.findings.iter().map(|&i| report.reported[i].priority).min().map(Priority::as_str);
            json!({
                "root": declaration(report.program, c.root),
                "relation": c.relation.as_str(),
                "priority": priority,
                "findings": findings,
                "files": c.files,
            })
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
        "schema": 5,
        "version": env!("CARGO_PKG_VERSION"),
        "base": report.base.map(rev_name),
        "head": report.head.rev.as_deref().or(report.commit.as_deref()).unwrap_or("worktree"),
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
            "stats": {
                "positions": plan.stats.positions,
                "blunders": plan.stats.blunders.len(),
                "rejected": rejected_by_kind,
                "capped": plan.stats.capped,
            },
        },
        "clusters": clusters,
    })
}

/// A target's best move by index into `moves`, or the blunder that rejected its best candidate.
fn target_move_json(plan: &Plan, t: usize) -> Value {
    match (plan.best.get(t).copied().flatten(), plan.blocked.get(t).cloned().flatten()) {
        (Some(m), _) => json!(m),
        (None, Some(blunder)) => json!({ "blocked_by": blunder_json(&blunder) }),
        (None, None) => Value::Null,
    }
}

fn blunder_json(blunder: &Blunder) -> Value {
    json!({ "kind": blunder.as_str(), "reason": blunder.reason() })
}

fn proof_json(proof: &Proof) -> Value {
    match proof {
        Proof::Acyclic { before, after, searched, exhaustive } => {
            json!({ "kind": "acyclic", "before": before, "after": after, "searched": searched, "exhaustive": exhaustive })
        }
        Proof::Split { parts, largest_lines, crossing_names } => {
            json!({ "kind": "split", "parts": parts, "largest_lines": largest_lines, "crossing_names": crossing_names })
        }
        Proof::States { raw, reachable, variants } => json!({ "kind": "states", "raw": raw, "reachable": reachable, "variants": variants }),
        Proof::Demand { sites } => json!({ "kind": "demand", "sites": sites }),
        Proof::OrderKept => json!({ "kind": "order_kept" }),
    }
}

fn payoff_json(p: &Payoff) -> Value {
    let c = &p.cost;
    json!({
        "cleared": Priority::ALL.iter().zip(p.cleared).map(|(priority, n)| (priority.as_str().to_string(), json!(n))).collect::<serde_json::Map<_, _>>(),
        "targets_cleared": p.targets_cleared,
        "cyclic_files": p.cyclic_files,
        "states_cut": p.states_cut,
        "carried": p.carried,
        "touched": p.touched,
        "cost": {
            "inverted": c.inverted,
            "newly_exported": c.newly_exported,
            "callers": c.callers,
            "files_edited": c.files_edited,
            "decls_moved": c.decls_moved,
            "lines_moved": c.lines_moved,
        },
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
            let mut result = json!({
                "ruleId": f.rule.name(),
                "ruleIndex": RULES.iter().position(|rule| rule.id == f.rule.name()),
                "level": sarif_level(r.priority),
                "rank": r.priority.sarif_rank(),
                "properties": properties,
                "message": { "text": f.message },
                "locations": [location(&f.path, f.span)],
                "relatedLocations": related,
                "partialFingerprints": { "slopzero/v1": f.key().as_str() },
            });
            if !f.trace.is_empty() {
                let steps: Vec<Value> = f
                    .trace
                    .iter()
                    .map(|t| {
                        let mut l = location(&t.path, t.span);
                        l["message"] = json!({ "text": t.note });
                        json!({ "location": l })
                    })
                    .collect();
                result["codeFlows"] = json!([{ "threadFlows": [{ "locations": steps }] }]);
            }
            result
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
