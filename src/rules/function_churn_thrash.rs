use super::patch_pileup::{owner, short};
use super::{Category, Lane, Priority, Rule, Run};
use crate::finding::{Finding, Witness};
use crate::model::{FileFacts, FileKind, Lineage, Program, Step, Subject};

pub static RULE: Rule = Rule {
    id: "function-churn-thrash",
    summary: "A function rewritten in six or more commits within 30 days without growing, a third or more of its body replaced each time",
    help: "settle what the function must do and write down the contract its callers rely on",
    profile: None,
    priority: Priority::P3,
    category: Category::Architecture,
    lane: Lane::Shape,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Program(run),
    rewitness: None,
};

const STATEMENTS: u32 = 8;
const COMMITS: usize = 6;
const WINDOW: i64 = 30 * 86_400;
/// Percent of the body a rewrite replaces.
const TURNOVER: u8 = 30;
const REWRITES: usize = 3;
/// Percent the statement count may vary across the window and stay "not growing".
const SPREAD: u32 = 25;

fn run(program: &Program, out: &mut Vec<Finding>) {
    for (file, lineages) in program.evolution.lineages.iter().enumerate() {
        let facts = &program.files[file];
        if facts.kind != FileKind::Source {
            continue;
        }
        for lineage in lineages {
            out.extend(thrashed(program, facts, lineage));
        }
    }
}

fn thrashed(program: &Program, facts: &FileFacts, lineage: &Lineage) -> Option<Finding> {
    let Subject::Function(anchor) = &lineage.subject else { return None };
    let function = owner(facts, anchor)?;
    if function.statements < STATEMENTS {
        return None;
    }
    let commits = &program.snapshot.history.commits;
    let time = |step: &Step| commits[step.commit].time;
    // The busiest 30 days: steps are newest first, so each window starts at a step and reaches back.
    let window = (0..lineage.steps.len())
        .map(|i| {
            let end = time(&lineage.steps[i]);
            let len = lineage.steps[i..].iter().take_while(|s| end - time(s) <= WINDOW).count();
            &lineage.steps[i..i + len]
        })
        .max_by_key(|w| w.len())?;
    let rewrites = window.iter().filter(|s| s.turnover >= TURNOVER).count();
    let sizes = window.iter().map(|s| s.statements).chain([function.statements]);
    let (least, most) = sizes.fold((u32::MAX, 0), |(lo, hi), n| (lo.min(n), hi.max(n)));
    if window.len() < COMMITS || rewrites < REWRITES || most * 100 > least * (100 + SPREAD) {
        return None;
    }
    let message = format!(
        "`{}` changed in {} commits within 30 days, {rewrites} of them replacing a third or more of its body, while it stayed at {least} to {most} statements",
        function.label(),
        window.len()
    );
    let mut finding = Finding::new(&RULE, &facts.path, function.span, &function.anchor, anchor, message);
    finding.measure = window.len() as u32;
    for step in window {
        let commit = &commits[step.commit];
        let note = format!("{} {} replaced {}% of the body", short(commit), date(commit.time), step.turnover);
        finding.witness.push(Witness { path: facts.path.clone(), span: function.span, note });
    }
    Some(finding)
}

/// `YYYY-MM-DD` in UTC, after Howard Hinnant's `civil_from_days`.
fn date(seconds: i64) -> String {
    let z = seconds.div_euclid(86_400) + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + i64::from(month <= 2);
    format!("{year:04}-{month:02}-{day:02}")
}

#[cfg(test)]
mod tests {
    #[test]
    fn dates_are_utc_days() {
        assert_eq!(super::date(0), "1970-01-01");
        assert_eq!(super::date(951_782_400), "2000-02-29");
        assert_eq!(super::date(1_797_119_999), "2026-12-12");
    }
}
