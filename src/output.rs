//! Renders a run for a person (`text`, or `html` as one self-contained page), an agent loop
//! (`json`) or code scanning (`sarif`).

#[path = "output/html.rs"]
mod html;
#[path = "output/refactors.rs"]
mod refactors;
#[path = "output/terminal.rs"]
pub mod terminal;

use crate::closure::{Closure, Mass, Verdict};
use crate::config::Policy;
use crate::diff::Reported;
use crate::finding::{Span, Status};
use crate::history::HistoryState;
use crate::impact::Rank;
use crate::model::{Coverage, DeclId, Program, RepoPath};
use crate::plan::{Blunder, Cluster, Edit, Move, Payoff, Plan, Proof, Unproven};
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
    /// Per reported finding, its impact.
    pub impacts: &'a [u64],
    /// Per plan move, its value, leverage and return on cost.
    pub rank: Rank,
    pub targets: &'a Targets,
    pub plan: &'a Plan,
    /// The head program, for the declarations the plan names.
    pub program: &'a Program,
    pub inherited: usize,
    pub head: &'a Snapshot,
    /// The commit `HEAD` names when the head is the worktree of a git repository.
    pub commit: Option<String>,
    /// The repository's directory name and, in a git worktree on a branch, the branch.
    pub repo: String,
    pub branch: Option<String>,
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
    /// The highest-impact items of each list the text and HTML show; every item when `None`.
    pub top: Option<usize>,
    /// The lanes whose findings are printed; counts and the exit code keep both.
    pub lane: LaneFilter,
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
    shape_shown: usize,
    local_shown: usize,
}

fn listing(report: &Report) -> Listing {
    let listed = local_listed(report);
    let targets = if report.lane.admits(Lane::Shape) { report.targets.list.len() } else { 0 };
    let (shape_shown, local_shown) = match report.top {
        Some(n) => view::split_top(n, targets, listed.len()),
        None => (targets, listed.len()),
    };
    Listing { listed, targets, shape_shown, local_shown }
}

/// Shape first, as refactor targets, then the local findings outside them.
fn by_lane(out: &mut String, report: &Report) {
    let Listing { listed, targets, shape_shown, local_shown } = listing(report);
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
        for &i in &listed[..local_shown] {
            let r = &report.reported[i];
            if group != Some(r.priority) {
                group = Some(r.priority);
                let n = listed.iter().filter(|&&j| report.reported[j].priority == r.priority).count();
                let _ = writeln!(out, "-- {} {} ({n}) --\n", r.priority.as_str(), r.priority.label());
            }
            finding(out, report, r);
        }
    }
    if shape_shown < targets || local_shown < listed.len() {
        let rest = "rerun without --top or with --format json for all";
        match targets {
            0 => _ = writeln!(out, "showing {local_shown} of {} finding(s); {rest}", listed.len()),
            _ => {
                _ = writeln!(
                    out,
                    "showing {shape_shown} of {targets} refactor target(s) and {local_shown} of {} local finding(s); {rest}",
                    listed.len()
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
    let (path, subject, lines, score) = (&target.path, &target.subject, target.lines, target.score);
    let _ = writeln!(out, "{} target  {path}  `{subject}`  {lines} line(s), impact {score}", target.priority.as_str());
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

/// The Plan: each independent refactor once, with what it unlocks and its alternatives under it,
/// then the composed end state and the advice the Board could not prove.
fn plan_section(out: &mut String, report: &Report) {
    let plan = report.plan;
    if plan.moves.is_empty() && plan.advice.is_empty() && plan.stats.blunders.is_empty() || report.top == Some(0) {
        return;
    }
    let groups = refactors::groups(report);
    if !groups.is_empty() {
        let _ = writeln!(out, "== Refactors: {} independent group(s); apply in any order or in parallel ==\n", groups.len());
        if let Some(line) = refactors::endstate_line(report) {
            let _ = writeln!(out, "{line}\n");
        }
        for (n, group) in groups.iter().enumerate() {
            for entry in group {
                let scored = &plan.moves[entry.mv];
                let indent = "   ".repeat(entry.depth + 1);
                match entry.relation {
                    refactors::Relation::Root => {
                        let _ = writeln!(out, "{}. {}: {}", n + 1, move_path(report, &scored.mv), payoff_text(&scored.payoff));
                        let _ = writeln!(out, "   impact {}", move_value(report, entry.mv));
                        move_steps(out, &scored.mv, "   ", "   ");
                    }
                    refactors::Relation::OrInstead => {
                        let parent = &plan.moves[group[entry.parent.expect("an alternative has a parent")].mv];
                        let delta = refactors::delta(&scored.payoff, &parent.payoff);
                        let _ =
                            writeln!(out, "{indent}Or instead: {} at {}: {delta}", scored.mv.kind.as_str(), move_path(report, &scored.mv));
                        if !report.summary {
                            for step in refactors::own_steps(&scored.mv, &parent.mv) {
                                let _ = writeln!(out, "{indent}  {step}");
                            }
                        }
                    }
                    relation => {
                        let _ = writeln!(
                            out,
                            "{indent}{}: {}: {}",
                            relation.label(),
                            move_path(report, &scored.mv),
                            payoff_text(&scored.payoff)
                        );
                        if !report.summary {
                            move_steps(out, &scored.mv, &format!("{indent}  "), &format!("{indent}  "));
                        }
                    }
                }
            }
            out.push('\n');
        }
    }
    let rejected = rejected(plan, Blunder::would);
    if !rejected.is_empty() {
        let parts: Vec<String> = rejected.iter().map(|(why, n)| format!("{n} {why}")).collect();
        let _ = writeln!(out, "not offered: {}\n", parts.join(", "));
    }
    advice_section(out, report);
}

/// `value + leverage` of a plan move, its worth in findings' impact.
fn move_value(report: &Report, m: usize) -> u64 {
    report.rank.value[m] + report.rank.leverage[m]
}

/// Recommendations without an edit the Board could prove, apart from the proven refactors.
fn advice_section(out: &mut String, report: &Report) {
    let advice = &report.plan.advice;
    if advice.is_empty() {
        return;
    }
    let _ = writeln!(out, "== Advice: {} suggestion(s) without a proven edit ==\n", advice.len());
    for (n, a) in advice.iter().enumerate().take(report.top.unwrap_or(usize::MAX)) {
        let path = a.aims.first().map_or(".", |&i| report.reported[i].finding.path.as_str());
        let why = match a.unproven {
            Unproven::NoEdits => "no edit to check",
            Unproven::NoGain => "clears nothing on its own",
        };
        let _ = writeln!(out, "{}. {}: {path} ({why})", n + 1, a.kind.as_str());
        for step in &a.steps {
            let _ = writeln!(out, "   {}", step.text);
        }
        if let Some(text) = &a.text {
            for line in text.lines() {
                let _ = writeln!(out, "     {line}");
            }
        }
    }
    out.push('\n');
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
        Proof::Acyclic { before, after, .. } => format!("cycle {before} → {after} files"),
        Proof::Split { parts, largest_lines, crossing_names } => {
            format!("{parts} parts, the largest {largest_lines} lines, {crossing_names} names cross")
        }
        Proof::States { raw, reachable, variants } => format!("states {raw} → {reachable}, {variants} variants"),
        Proof::Demand { sites: 0 } => "nothing uses it".to_string(),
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

/// A move's steps, the first with its kind and proof, then the text it synthesizes.
fn move_steps(out: &mut String, mv: &Move, first: &str, rest: &str) {
    let mut steps = mv.steps.iter();
    let head = steps.next().map_or(String::new(), |s| format!(": {}", s.text));
    let _ = writeln!(out, "{first}{}{head}   {}", mv.kind.as_str(), proof_text(&mv.proof));
    for step in steps {
        let _ = writeln!(out, "{rest}{}", step.text);
    }
    if let Some(text) = &mv.text {
        for line in text.lines() {
            let _ = writeln!(out, "{rest}  {line}");
        }
    }
}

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
    let group = refactors::groups(report).iter().position(|g| g.iter().any(|e| targets_of(report, &plan.moves[e.mv].mv).contains(&target)));
    let see = group.map_or(String::new(), |n| format!("; see refactor {}", n + 1));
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
    for cluster in clusters.iter().take(report.top.unwrap_or(usize::MAX)) {
        let _ = writeln!(out, "{}", cluster_headline(report, cluster));
        if !report.summary {
            let rules = rule_counts(cluster.findings.iter().map(|&i| &report.reported[i]));
            let counts: Vec<String> = rules.iter().map(|(rule, n)| format!("{rule} {n}")).collect();
            let _ = writeln!(out, "   {}: {}", cluster.relation.as_str(), counts.join(", "));
            for &i in &cluster.findings {
                let f = &report.reported[i].finding;
                let _ = writeln!(out, "   = note: {}:{}: {}: {}", f.path, f.span.line, f.rule.name(), f.message);
            }
        }
        out.push('\n');
    }
}

/// `P2 cluster  path  `name`  21 finding(s) in 13 file(s), impact 4200`.
fn cluster_headline(report: &Report, cluster: &Cluster) -> String {
    let (path, name) = declaration_name(report.program, cluster.root);
    let priority = cluster.findings.iter().map(|&i| report.reported[i].priority).min().unwrap_or(Priority::P4);
    let (n, files, score) = (cluster.findings.len(), cluster.files, cluster_score(report, cluster));
    format!("{} cluster  {path}  `{name}`  {n} finding(s) in {files} file(s), impact {score}", priority.as_str())
}

fn cluster_score(report: &Report, cluster: &Cluster) -> u64 {
    cluster.findings.iter().map(|&i| report.impacts[i]).sum()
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
    let lines = report.top.unwrap_or(usize::MAX);
    let list = &report.targets.list;
    if report.lane.admits(Lane::Shape) && !list.is_empty() {
        shape_header(out, report);
        for target in list.iter().take(lines) {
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
        if list.len() > lines {
            let _ = writeln!(out, "… {} more refactor target(s) (rerun without --top)", list.len() - lines);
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
    let mut blockers_text = String::new();
    blockers(&mut blockers_text, report);
    if !blockers_text.is_empty() {
        let _ = writeln!(out, "<details class=\"blockers\"><summary>P1 blockers</summary>{}</details>", esc(blockers_text.trim_end()));
    }
    let _ = writeln!(out, "<p class=\"revision\">{}</p></aside>\n<main>", origin(report));
    if report.reported.is_empty() && report.base.is_none() {
        out.push_str("<h2>No findings</h2>\n");
    } else if report.listed().next().is_none() && report.closures.is_none() && report.plan.moves.is_empty() {
        out.push_str("<h2>No findings in this lane</h2>\n");
    }
    html::plan(&mut out, report);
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
        "<footer><p>{} · slopzero {}</p><details><summary>Run details</summary><pre>{}</pre></details></footer>\n</main>",
        origin(report),
        env!("CARGO_PKG_VERSION"),
        esc(&footer_text)
    );
    let _ = writeln!(
        out,
        "<script type=\"application/json\" id=\"slopzero-data\">{}</script>\n<script>{HTML_SCRIPT}</script>\n</body>\n</html>",
        html::data(report, &local)
    );
    out
}

/// `vike @ main (3f2a9c1)`, or the revisions a diff compares.
fn origin(report: &Report) -> String {
    let repo = esc(&report.repo);
    let short = |sha: &str| revision(sha);
    let head = match (&report.head.rev, &report.branch, &report.commit) {
        (Some(rev), _, _) => short(rev),
        (None, Some(branch), Some(sha)) => format!("{} ({})", esc(branch), short(sha)),
        (None, None, Some(sha)) => short(sha),
        (None, _, None) => "working tree".to_string(),
    };
    match report.base {
        Some(base) => format!("{repo} · {} → {head}", short(rev_name(base))),
        None => format!("{repo} @ {head}"),
    }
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
        format!("<code title=\"{value}\">{}</code>", &value[..7])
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
        ("plan", "Refactors", refactors::groups(report).len(), !plan.moves.is_empty() || !plan.advice.is_empty()),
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
            r#"<details class="cluster"{open}><summary><code>{}</code> {} <span>{} in {}, impact {}</span></summary>
<p><code class="proof">{}</code> <code>{}</code></p><ul>"#,
            esc(name),
            html::short_path(path),
            count(cluster.findings.len() as u32, "finding"),
            count(cluster.files, "file"),
            cluster_score(report, cluster),
            cluster.relation.as_str(),
            esc(&counts.join(", "))
        );
        for &i in &cluster.findings {
            let f = &report.reported[i].finding;
            let _ = write!(
                out,
                "<li><p>{} {}<span>:{}</span> <code>{}</code></p><p>{}</p>",
                badge(report.reported[i].priority),
                html::short_path(f.path.as_str()),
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
    for (t, target) in list.iter().enumerate().take(report.top.unwrap_or(usize::MAX)) {
        let _ = write!(
            out,
            "<details class=\"target\"><summary>{} {} <code>{}</code> <span>{}, impact {}</span></summary><ul class=\"causes\">",
            badge(target.priority),
            html::short_path(target.path.as_str()),
            esc(&target.subject),
            count(target.lines, "line"),
            target.score
        );
        for &i in &target.causes {
            let r = &report.reported[i];
            let f = &r.finding;
            let _ = write!(out, "<li><code>{}</code> :{} {}{}", f.rule.name(), f.span.line, prose(&f.message), esc(&worsened(r)));
            html_witness(out, f);
            html::trace(out, report, f);
            out.push_str("</li>");
        }
        out.push_str("</ul>");
        let plan = report.plan;
        if let Some(m) = plan.best.get(t).copied().flatten() {
            out.push_str("<h3>Move</h3>");
            html::html_move(out, report, &plan.moves[m]);
        } else if let Some(Some(blunder)) = plan.blocked.get(t) {
            let _ = write!(out, "<p class=\"blocked\">move: none yet: {}</p>", esc(&blocked_reason(report, t, blunder)));
        }
        let inside = target.inside_total();
        if inside > 0 && report.lane.admits(Lane::Local) {
            let _ = write!(
                out,
                "<details class=\"inside\" data-target=\"{t}\"><summary>{} inside</summary><div class=\"rows\"></div></details>",
                count(inside as u32, "local finding")
            );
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
}

/// The local findings outside the targets: a search box and filters over rows the page renders
/// from the embedded data, a page at a time.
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
    out.push_str("<div id=\"findings\"></div><button type=\"button\" id=\"more\" hidden>Show more</button>\n</section>\n");
}

const HTML_STYLE: &str = include_str!("output/report.css");

const HTML_SCRIPT: &str = r#"
const data = JSON.parse(document.getElementById('slopzero-data').textContent);
const PAGE = 100;

function el(tag, attrs, ...children) {
  const node = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs || {})) {
    if (k === 'class') node.className = v; else node.setAttribute(k, v);
  }
  for (const child of children) if (child != null) node.append(child);
  return node;
}

function shortPath(path) {
  const parts = path.split('/');
  const code = el('code', {}, parts.length > 3 ? '…/' + parts.slice(-2).join('/') : path);
  if (parts.length > 3) code.title = path;
  return code;
}

function prose(text) {
  const out = document.createDocumentFragment();
  text.split('`').forEach((part, i) => out.append(i % 2 ? el('code', {}, part) : part));
  return out;
}

function stepper(steps) {
  const box = el('div', { class: 'trace' });
  const n = el('span', { class: 'trace-n' });
  const prev = el('button', { type: 'button', class: 'prev' }, 'Previous');
  const next = el('button', { type: 'button', class: 'next' }, 'Next');
  box.append(el('div', { class: 'trace-bar' }, el('b', {}, 'Trace'), n, prev, next));
  const list = el('ol');
  for (const [path, line, note, source] of steps) {
    list.append(el('li', {}, el('p', {}, shortPath(path), el('span', {}, ':' + line), ' ', prose(note)), el('pre', {}, el('i', {}, String(line)), source)));
  }
  box.append(list);
  wireTrace(box);
  return box;
}

function wireTrace(box) {
  const items = Array.from(box.querySelectorAll('ol > li'));
  const n = box.querySelector('.trace-n');
  const prev = box.querySelector('.prev');
  const next = box.querySelector('.next');
  let at = 0;
  const show = () => {
    items.forEach((item, i) => item.classList.toggle('on', i === at));
    n.textContent = (at + 1) + ' / ' + items.length;
    prev.disabled = at === 0;
    next.disabled = at === items.length - 1;
  };
  prev.onclick = () => { at = Math.max(0, at - 1); show(); };
  next.onclick = () => { at = Math.min(items.length - 1, at + 1); show(); };
  show();
}

function row(r) {
  const [priority, rule, path, line, column, message, help, , impact, source, notes, steps] = r;
  const open = priority === 'P1' || priority === 'P2';
  const item = el('details', { class: 'finding' });
  item.open = open;
  item.append(el('summary', {},
    el('span', { class: 'badge ' + priority.toLowerCase() }, priority),
    el('code', { class: 'rule' }, rule),
    el('span', { class: 'msg' }, prose(message)),
    el('span', { class: 'where' }, shortPath(path), ':' + line)));
  const body = el('div', { class: 'body' });
  if (source) body.append(el('pre', {}, el('i', {}, String(line)), source));
  if (notes.length) {
    const ul = el('ul', { class: 'notes' });
    for (const [p, l, note] of notes) {
      const li = el('li', {}, shortPath(p), el('span', {}, ':' + l), ' ', prose(note));
      if (note.length > 240) {
        li.className = 'long';
        li.title = 'Click to show all';
        li.onclick = () => li.classList.toggle('long');
      }
      ul.append(li);
    }
    body.append(ul);
  }
  if (steps.length) body.append(stepper(steps));
  body.append(el('p', { class: 'help' }, prose(data.help[help])), el('p', { class: 'meta' }, 'impact ' + impact + ' · ' + path + ':' + line + ':' + column));
  item.append(body);
  return item;
}

function copyText(button) {
  const figure = button.closest('figure');
  const source = figure.querySelector('textarea') || figure.querySelector('pre.after') || figure.querySelector('pre');
  const text = source.value ?? source.textContent;
  const done = label => { button.textContent = label; setTimeout(() => { button.textContent = 'Copy'; }, 1600); };
  if (navigator.clipboard) navigator.clipboard.writeText(text).then(() => done('Copied'), () => done('Copy failed'));
  else done('Copy failed');
}

function openReport() {
  const links = Array.from(document.querySelectorAll('nav a'));
  const show = () => {
    const active = links.find(link => link.hash === location.hash) ?? links[0];
    for (const link of links) {
      document.getElementById(link.hash.slice(1)).hidden = link !== active;
      if (link === active) link.setAttribute('aria-current', 'location');
      else link.removeAttribute('aria-current');
    }
  };
  window.onhashchange = () => { show(); document.querySelector('main').scrollIntoView(); };
  if (links.length) show();
  for (const button of document.querySelectorAll('.copy')) button.onclick = () => copyText(button);
  for (const button of document.querySelectorAll('.mode')) {
    button.onclick = () => {
      const figure = button.closest('figure');
      const unified = figure.classList.toggle('unified');
      figure.classList.toggle('split', !unified);
      button.setAttribute('aria-pressed', String(unified));
      button.textContent = unified ? 'Side by side' : 'Unified';
    };
  }
  for (const box of document.querySelectorAll('.trace')) wireTrace(box);
  for (const inside of document.querySelectorAll('details.inside')) {
    inside.addEventListener('toggle', () => {
      const rows = inside.querySelector('.rows');
      if (!inside.open || rows.childElementCount) return;
      const t = Number(inside.dataset.target);
      for (const r of data.rows) if (r[7] === t) rows.append(row(r));
    });
  }
  const list = document.getElementById('findings');
  if (!list) return;
  const local = data.rows.filter(r => r[7] === null);
  const q = document.getElementById('q');
  const priority = document.getElementById('priority');
  const rule = document.getElementById('rule');
  const count = document.getElementById('count');
  const reset = document.getElementById('reset');
  const empty = document.getElementById('empty');
  const more = document.getElementById('more');
  let matches = local;
  let shown = 0;
  const page = () => {
    const end = Math.min(matches.length, shown + PAGE);
    const frag = document.createDocumentFragment();
    for (; shown < end; shown++) frag.append(row(matches[shown]));
    list.append(frag);
    more.hidden = shown >= matches.length;
    more.textContent = 'Show ' + Math.min(PAGE, matches.length - shown) + ' more of ' + (matches.length - shown);
  };
  const apply = () => {
    const text = q.value.trim().toLowerCase();
    matches = local.filter(r => (!priority.value || r[0] === priority.value)
      && (!rule.value || r[1] === rule.value)
      && (!text || (r[1] + ' ' + r[2] + ' ' + r[5]).toLowerCase().includes(text)));
    list.replaceChildren();
    shown = 0;
    page();
    reset.disabled = !q.value && !priority.value && !rule.value;
    empty.hidden = matches.length !== 0;
    count.textContent = reset.disabled ? local.length : matches.length + ' of ' + local.length;
  };
  more.onclick = page;
  reset.addEventListener('click', () => { q.value = priority.value = rule.value = ''; apply(); q.focus(); });
  for (const input of [q, priority, rule]) input.addEventListener('input', apply);
  apply();
}
openReport();
"#;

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
                "impact": report.impacts[i],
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
                "score": t.score,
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
        .enumerate()
        .map(|(index, scored)| {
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
                "edits": m.edits.iter().map(|e| edit_json(report.program, e)).collect::<Vec<_>>(),
                "text": m.text,
                "value": report.rank.value[index],
                "leverage": report.rank.leverage[index],
                "roi": report.rank.roi[index],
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
                "score": cluster_score(report, c),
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
        "schema": 6,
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
            "dag": dag_json(plan),
            "groups": refactors::groups(report).iter().map(|g| {
                g.iter().map(|e| json!({ "move": e.mv, "parent": e.parent, "relation": format!("{:?}", e.relation).to_lowercase() })).collect::<Vec<_>>()
            }).collect::<Vec<_>>(),
            "endstate": endstate_json(plan),
            "advice": plan.advice.iter().map(|a| json!({
                "kind": a.kind.as_str(),
                "aims": keys(&a.aims),
                "steps": a.steps.iter().map(|s| s.text.as_str()).collect::<Vec<_>>(),
                "edits": a.edits.iter().map(|e| edit_json(report.program, e)).collect::<Vec<_>>(),
                "text": a.text,
                "unproven": match a.unproven { Unproven::NoEdits => "no_edits", Unproven::NoGain => "no_gain" },
            })).collect::<Vec<_>>(),
            "stats": {
                "positions": plan.stats.positions,
                "blunders": plan.stats.blunders.len(),
                "rejected": rejected_by_kind,
                "capped": plan.stats.capped,
            },
        },
        "clusters": clusters,
        "libraries": {
            "packages_demanded": report.program.library.packages_demanded,
            "packages_summarized": report.program.library.packages_summarized,
            "exports_demanded": report.program.library.demanded,
            "exports_summarized": report.program.library.summarized,
        },
    })
}

fn dag_json(plan: &Plan) -> Value {
    let nodes: Vec<Value> = plan
        .dag
        .nodes
        .iter()
        .map(|n| json!({ "id": n.id, "move": n.move_index, "conflicts": n.conflicts, "requires": n.requires, "unlocks": n.unlocks }))
        .collect();
    json!({ "nodes": nodes, "roots": plan.dag.roots, "waves": plan.dag.waves, "unplayed": plan.dag.unplayed })
}

fn endstate_json(plan: &Plan) -> Value {
    let end = &plan.endstate;
    let excluded: Vec<Value> = end.excluded_for_regression.iter().map(|(node, why)| json!({ "node": node, "reason": why })).collect();
    json!({
        "included": end.included,
        "excluded": excluded,
        "cyclic_files_before": end.cyclic_files_before,
        "cyclic_files_after": end.cyclic_files_after,
        "findings_cured": end.findings_cured,
        "states_cut": end.states_cut,
        "zero_regressions": end.verified_zero_regressions,
        "greedy": end.greedy_fallback,
    })
}

/// An edit as data, declarations by file and name.
fn edit_json(program: &Program, edit: &Edit) -> Value {
    let decls = |ids: &[DeclId]| -> Vec<Value> { ids.iter().map(|&d| declaration(program, d)).collect() };
    let module = |m: usize| program.files.get(m).map_or_else(|| json!({ "new": m - program.files.len() + 1 }), |f| json!(f.path.as_str()));
    match edit {
        Edit::Move { decls: d, from, to } => json!({ "kind": "move", "decls": decls(d), "from": module(*from), "to": module(*to) }),
        Edit::Retarget { importer, via, decls: d } => {
            json!({ "kind": "retarget", "importer": module(*importer), "via": module(*via), "decls": decls(d) })
        }
        Edit::Invert { user, target } => {
            json!({ "kind": "invert", "user": declaration(program, *user), "target": declaration(program, *target) })
        }
        Edit::CutImport { file, import } => json!({ "kind": "cut_import", "path": program.files[*file].path.as_str(), "import": import }),
        Edit::Delete { decls: d } => json!({ "kind": "delete", "decls": decls(d) }),
        Edit::Unite { file, machine, slots, variants } => {
            json!({ "kind": "unite", "path": program.files[*file].path.as_str(), "machine": machine, "slots": slots, "variants": variants })
        }
        Edit::Rewrite { file, span, text } => {
            json!({ "kind": "rewrite", "path": program.files[*file].path.as_str(), "span": position(*span), "text": text })
        }
    }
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
    let mut fixes: BTreeMap<usize, Vec<Value>> = BTreeMap::new();
    for scored in &report.plan.moves {
        let replacements: Vec<Value> = scored
            .mv
            .edits
            .iter()
            .filter_map(|edit| match edit {
                Edit::Rewrite { file, span, text } => Some((&report.program.files[*file].path, *span, text)),
                _ => None,
            })
            .map(|(path, span, text)| {
                json!({
                    "artifactLocation": { "uri": path.as_str(), "uriBaseId": "%SRCROOT%" },
                    "replacements": [{
                        "deletedRegion": { "byteOffset": span.start, "byteLength": span.end - span.start },
                        "insertedContent": { "text": text },
                    }],
                })
            })
            .collect();
        if replacements.is_empty() {
            continue;
        }
        let fix =
            json!({ "description": { "text": scored.mv.steps.first().map_or("", |s| s.text.as_str()) }, "artifactChanges": replacements });
        for &i in &scored.clears {
            fixes.entry(i).or_default().push(fix.clone());
        }
    }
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
            } else if f.rule.name().ends_with("-cycle") && !f.witness.is_empty() {
                let steps: Vec<Value> = f
                    .witness
                    .iter()
                    .map(|w| {
                        let mut l = location(&w.path, w.span);
                        l["message"] = json!({ "text": w.note });
                        json!({ "location": l })
                    })
                    .collect();
                result["codeFlows"] = json!([{ "threadFlows": [{ "locations": steps }] }]);
            }
            if let Some(fixes) = fixes.get(&i) {
                result["fixes"] = json!(fixes);
            }
            result["properties"]["impact"] = json!(report.impacts[i]);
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
            "properties": { "endstate": endstate_json(report.plan), "dag": dag_json(report.plan) },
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
