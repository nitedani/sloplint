//! Interactive text. Pipes and files keep the stable line-oriented report.
use super::{
    Listing, Report, Sort, beat_values, count, listing, move_path, nonzero, payoff_summary, proof_text, representatives, rules_of, worsened,
};
use crate::diff::Reported;
use crate::finding::Finding;
use crate::plan::{Plan, Scored};
use crate::rules::{Lane, Priority};
use std::io::{self, IsTerminal};
use unicode_width::{UnicodeWidthChar, UnicodeWidthStr};

const INK: &str = "1";
const MUTED: &str = "2";
const ACCENT: &str = "1;38;5;209";
const PROOF: &str = "36";

#[derive(Clone)]
pub struct Terminal {
    width: usize,
    color: bool,
    out: String,
}

fn tone(p: Priority) -> &'static str {
    match p {
        Priority::P1 => "1;31",
        Priority::P2 => "1;33",
        Priority::P3 => "1;36",
        Priority::P4 => "1;34",
    }
}

impl Terminal {
    pub fn stdout() -> Option<Self> {
        if !io::stdout().is_terminal() || std::env::var("TERM").as_deref() == Ok("dumb") {
            return None;
        }
        let width = terminal_size::terminal_size_of(io::stdout()).map_or(80, |(w, _)| usize::from(w.0));
        Some(Self { width: width.clamp(24, 110), color: std::env::var_os("NO_COLOR").is_none(), out: String::new() })
    }

    fn ink(&self, style: &str, text: &str) -> String {
        if self.color && !style.is_empty() { format!("\x1b[{style}m{text}\x1b[0m") } else { text.to_owned() }
    }

    fn row(&mut self, style: &str, label: &str, text: &str) {
        self.styled(style, label, "", text);
    }

    /// Wrap before adding color. A long path may itself be wider than the screen.
    fn styled(&mut self, style: &str, label: &str, body: &str, text: &str) {
        let indent = label.width().min(self.width / 3);
        let mut col = 0;
        for (tone, part) in [(style, label), (body, text)] {
            if part.is_empty() {
                continue;
            }
            let mut line = String::new();
            for word in part.split_inclusive(' ') {
                if col > indent && col + word.trim_end().width() > self.width {
                    line.push('\n');
                    line.push_str(&" ".repeat(indent));
                    col = indent;
                }
                for ch in word.chars() {
                    let width = ch.width().unwrap_or(0);
                    if col + width > self.width {
                        if ch == ' ' {
                            continue;
                        }
                        line.push('\n');
                        line.push_str(&" ".repeat(indent));
                        col = indent;
                    }
                    if !ch.is_control() {
                        line.push(ch);
                        col += width;
                    }
                }
            }
            self.out.push_str(&self.ink(tone, &line));
        }
        self.out.push('\n');
    }

    fn heading(&mut self, title: &str, detail: &str) {
        self.out.push('\n');
        self.row(ACCENT, &format!("== {title} ==  "), detail);
    }

    fn evidence(&mut self, finding: &Finding) {
        for w in &finding.witness {
            self.row(MUTED, "    │ ", &format!("{}:{}:{}  {}", w.path, w.span.line, w.span.column, w.note));
        }
    }

    fn finding(&mut self, report: &Report, r: &Reported) {
        let f = &r.finding;
        self.out.push('\n');
        self.styled(
            tone(r.priority),
            &format!("{}[{}]  ", r.priority.as_str(), f.rule),
            INK,
            &format!("{}:{}:{}", f.path, f.span.line, f.span.column),
        );
        self.row("", "    ", &format!("{}{}", f.message, worsened(r)));
        if let Some(line) = report.head.text(&f.path).and_then(|t| t.lines().nth(f.span.line as usize - 1)) {
            self.styled(MUTED, "    │ ", INK, &line.trim().replace('\t', "  "));
        }
        self.evidence(f);
        self.row(PROOF, "    help  ", f.rule.rule().help);
    }

    fn play(&mut self, label: &str, scored: &Scored) {
        let mv = &scored.mv;
        self.styled(ACCENT, label, INK, mv.kind.as_str());
        self.styled(MUTED, "       proof  ", PROOF, &proof_text(&mv.proof));
        for step in &mv.steps {
            self.row(MUTED, "       │ ", &step.text);
        }
        if let Some(code) = &mv.text {
            for line in code.lines().take(super::TEXT_LINES) {
                self.styled(MUTED, "       │ ", INK, &line.replace('\t', "  "));
            }
            if code.lines().count() > super::TEXT_LINES {
                self.row(MUTED, "       │ ", "… slopzero --format json for the complete replacement");
            }
        }
    }

    fn plan(&mut self, report: &Report) {
        let Plan { stats, lines, moves, .. } = report.plan;
        if lines.is_empty() && stats.blunders.is_empty() || report.top == Some(0) {
            return;
        }
        let limit = if stats.capped { " (budget reached)" } else { "" };
        self.heading(
            "Plan",
            &format!("{} searched{limit}, {} rejected", count(stats.positions, "position"), count(stats.blunders.len() as u32, "move")),
        );
        for (why, n) in super::rejected(report.plan, crate::plan::Blunder::would) {
            self.row(MUTED, "    ", &format!("{n} {why}"));
        }
        let cap = report.top.unwrap_or(10);
        for (index, line) in lines.iter().take(cap).enumerate() {
            let path = move_path(report, &moves[line.moves[0]].mv);
            self.row(INK, &format!("  {}. {path}  ", index + 1), &payoff_summary(&line.payoff));
            if !report.summary {
                for (i, &m) in line.moves.iter().enumerate() {
                    let letter = char::from(b'a' + i as u8);
                    self.play(&format!("    {letter}. move: "), &moves[m]);
                }
            }
            if let (Some(dimension), Some(next)) = (line.beats_next_on, lines.get(index + 1)) {
                let (ours, theirs) = beat_values(dimension, &line.payoff, &next.payoff);
                self.row(MUTED, "    ", &format!("Beats line {} on {dimension} ({ours} against {theirs})", index + 2));
            }
        }
        if lines.len() > cap {
            self.row(MUTED, "  ", &format!("… {} more line(s) (--format html or --format json)", lines.len() - cap));
        }
    }

    fn clusters(&mut self, report: &Report) {
        let clusters = &report.plan.clusters;
        if clusters.is_empty() || !report.lane.admits(Lane::Shape) || report.top == Some(0) {
            return;
        }
        self.heading("Clusters", &count(clusters.len() as u32, "root declaration"));
        for cluster in clusters {
            let (path, name) = super::declaration_name(report.program, cluster.root);
            let priority = cluster.findings.iter().map(|&i| report.reported[i].priority).min().unwrap_or(Priority::P4);
            self.row(
                tone(priority),
                &format!("  {}  ", priority.as_str()),
                &format!("{path}  {name}  {} in {}", count(cluster.findings.len() as u32, "finding"), count(cluster.files, "file")),
            );
            if !report.summary {
                let rules = super::rule_counts(cluster.findings.iter().map(|&i| &report.reported[i]));
                self.row(
                    PROOF,
                    &format!("      {}  ", cluster.relation.as_str()),
                    &rules.iter().map(|(rule, n)| format!("{rule} ×{n}")).collect::<Vec<_>>().join(", "),
                );
                for i in representatives(report, cluster) {
                    let f = &report.reported[i].finding;
                    self.row(INK, &format!("      │ {}:{}  ", f.path, f.span.line), &format!("{}  {}", f.rule, f.message));
                }
            }
        }
    }

    fn targets(&mut self, report: &Report, shown: usize) {
        if shown == 0 {
            return;
        }
        let targets = &report.targets.list;
        self.heading("Shape", &count(targets.len() as u32, "refactor target"));
        for (index, target) in targets.iter().take(shown).enumerate() {
            let p = target.priority;
            let inside = target.inside_total();
            self.row(
                tone(p),
                &format!("  {}  ", p.as_str()),
                &format!("{}  {}  {}", target.path, target.subject, count(target.lines, "line")),
            );
            if report.summary {
                self.row(MUTED, "      ", &format!("{}, {inside} local inside", rules_of(report, &target.causes).join(", ")));
                continue;
            }
            for &i in &target.causes {
                let r = &report.reported[i];
                let f = &r.finding;
                self.row(INK, &format!("    {}:{}  ", f.rule, f.span.line), &format!("{}{}", f.message, worsened(r)));
                self.evidence(f);
            }
            if inside > 0 {
                let dir = target.path.as_str().rsplit_once('/').map_or(".", |(dir, _)| dir);
                self.row(MUTED, "    inside  ", &format!("{inside} local (slopzero --lane local {dir})"));
            }
            let plan = report.plan;
            if let Some(m) = plan.best.get(index).copied().flatten() {
                let scored = &plan.moves[m];
                self.play("    move: ", scored);
                if !scored.clears.is_empty() {
                    self.row(PROOF, "       clears  ", &rules_of(report, &scored.clears).join(", "));
                }
                if !scored.carries.is_empty() {
                    self.row(MUTED, "       carries  ", &count(scored.carries.len() as u32, "finding"));
                }
            } else if let Some(Some(reason)) = plan.blocked.get(index) {
                self.row(ACCENT, "    move: ", &format!("none yet, {}", super::blocked_reason(report, index, reason)));
            }
            for help in &target.help {
                self.row(PROOF, "    help  ", help);
            }
            if index + 1 < shown {
                self.out.push('\n');
            }
        }
    }

    fn lanes(&mut self, report: &Report) {
        self.clusters(report);
        let Listing { listed, targets, page, shape_shown, local_shown } = listing(report);
        self.targets(report, shape_shown);
        if local_shown > 0 {
            self.heading("Local", &count(listed.len() as u32, "finding"));
            for &i in &page.shown[..local_shown] {
                self.finding(report, &report.reported[i]);
            }
            for ((p, rule), n) in page.capped {
                self.row(tone(p), "  … ", &format!("{n} more {rule} (slopzero --only {rule})"));
            }
        }
        if shape_shown < targets || local_shown < page.shown.len() {
            self.row(
                MUTED,
                "  ",
                &format!(
                    "Showing {shape_shown} of {targets} targets and {local_shown} of {} local findings. Omit --top for more.",
                    page.shown.len()
                ),
            );
        }
    }

    pub fn report(mut self, report: &Report) -> String {
        let total = count(report.reported.len() as u32, "finding");
        let counts = nonzero(report.by_priority());
        let title = if counts.is_empty() { total } else { format!("{total}  {counts}") };
        self.row(ACCENT, "∅ slopzero  ", &title);
        let mut blockers = String::new();
        super::blockers(&mut blockers, report);
        if !blockers.is_empty() {
            self.row(tone(Priority::P1), "  └ ", blockers.trim_end());
        }
        self.plan(report);
        if report.summary {
            self.clusters(report);
            if report.lane.admits(Lane::Shape) {
                let n = report.targets.list.len();
                self.targets(report, n.min(10));
                if n > 10 {
                    self.row(MUTED, "  … ", &format!("{} more targets (slopzero --lane shape)", n - 10));
                }
            }
            let local = super::local_listed(report);
            if !local.is_empty() {
                self.heading("Local", &count(local.len() as u32, "finding"));
            }
            let rules = super::rule_counts(report.reported);
            if !rules.is_empty() {
                self.heading("Rules", &rules.iter().map(|(rule, n)| format!("{rule} {n}")).collect::<Vec<_>>().join(", "));
            }
        } else if report.sort == Sort::Path {
            let limit = report.top.unwrap_or(usize::MAX);
            for (_, r) in report.listed().take(limit) {
                self.finding(report, r);
            }
            if limit < report.listed().count() {
                self.row(MUTED, "  ", &format!("Showing {limit} of {} findings. Omit --top for all.", report.listed().count()));
            }
        } else {
            self.lanes(report);
        }
        let files = &report.files;
        self.out.push('\n');
        for path in &files.skipped {
            self.row(MUTED, "skipped:  ", &format!("{path} (over 1 MB or not UTF-8)"));
        }
        let [shape, local] = report.by_lane();
        let added = report.suppressions_added.map_or(String::new(), |n| format!(" ({n} added)"));
        self.row(
            INK,
            "findings:  ",
            &format!(
                "{shape} shape in {}, {local} local, {}{added}",
                count(report.targets.list.len() as u32, "target"),
                count(report.suppressions as u32, "suppression")
            ),
        );
        self.row(
            INK,
            "files:     ",
            &format!(
                "{} analyzed, {} generated, {} skipped, {} unparsed",
                files.analyzed,
                files.generated,
                files.skipped.len(),
                files.unparsed
            ),
        );
        super::measures(report, |label, detail| {
            let title = format!("{label}:");
            self.row(if label == "closed" { ACCENT } else { INK }, &format!("{title:<11}"), &detail);
        });
        self.out
    }

    pub fn rule_line(&self, rule: &crate::rules::Rule) -> String {
        let mut screen = self.clone();
        let p = rule.priority;
        screen.row(tone(p), &format!("{}  ", p.as_str()), &format!("{}  {} / {}", rule.id, rule.lane.as_str(), rule.category.as_str()));
        screen.row("", "    ", rule.summary);
        screen.out
    }

    pub fn rule(&self, rule: &crate::rules::Rule, directives: &[String], setting: &str, choices: &str) -> String {
        let mut screen = self.clone();
        let p = rule.priority;
        screen.row(tone(p), &format!("{}  ", p.as_str()), rule.id);
        screen.row(MUTED, "    ", &format!("{} / {} / {}", p.label(), rule.lane.as_str(), rule.category.as_str()));
        screen.heading("Check", rule.summary);
        screen.heading("Fix", rule.help);
        if let Some(max) = rule.max {
            screen.heading("Limit", &format!("max = {max}"));
        }
        if directives.is_empty() {
            screen.heading("Suppress", "No directive can suppress this rule.");
        } else {
            screen.heading("Suppress", "Give a reason of at least two words.");
            for line in directives {
                screen.styled("", "    ", INK, line);
            }
        }
        screen.heading("Configure", crate::config::CONFIG_FILE);
        screen.row("", "    ", "[rules]");
        screen.styled("", "    ", INK, setting);
        screen.styled("", "    ", MUTED, &format!("# {choices}"));
        screen.out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn narrow_text_preserves_indentation_and_wraps_wide_paths_before_styling() {
        let mut screen = Terminal { width: 30, color: false, out: String::new() };
        screen.styled(ACCENT, "    │ ", INK, "  | { ok: true; id: string }");
        screen.row(INK, "  1. packages/子目录/long-component-name.ts  ", "three findings");
        assert!(screen.out.starts_with("    │   | { ok: true;"));
        assert!(screen.out.lines().all(|line| line.width() <= 30));
        assert!(!screen.out.contains('\x1b'));
        assert!(screen.out.split_whitespace().collect::<String>().contains("packages/子目录/long-component-name.ts"));
    }

    #[test]
    fn source_text_cannot_supply_terminal_control_sequences() {
        let mut screen = Terminal { width: 80, color: false, out: String::new() };
        screen.row(INK, "  ", "x\x1b[2J\r");
        assert_eq!(screen.out, "  x[2J\n");
    }
}
