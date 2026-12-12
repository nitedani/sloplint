//! The command line and its exit codes: 0 nothing at or above `--fail-on`, 1 something is, 2 the
//! input was wrong (flags, config, allowlist, git).

use crate::config::{self, Filters, Policy};
use crate::diff::{self, Reported};
use crate::finding::{Level, Status};
use crate::front::PARSE_ERROR;
use crate::model::{FileKind, Program, RepoPath};
use crate::output::{self, FileCounts, Format, Report, Sort};
use crate::program;
use crate::rules::RULES;
use crate::snapshot::{self, Snapshot};
use clap::{Parser, ValueEnum};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::process::ExitCode;

#[derive(Clone, Copy, PartialEq, ValueEnum)]
enum FailOn {
    Error,
    Warn,
    None,
}

#[derive(Parser)]
#[command(name = "zeroslop", version, about = "TypeScript anti-slop linter that gates what a change adds")]
struct Cli {
    /// Directory to lint. The whole repository is analyzed; findings under this path are shown
    #[arg(default_value = ".")]
    path: PathBuf,

    /// Report only what a change adds: `<base>` (its merge-base with HEAD, against the worktree),
    /// `<base>..<head>` or `<base>...<head>`
    #[arg(long, alias = "base")]
    diff: Option<String>,

    #[arg(long, value_enum, default_value_t = Format::Text)]
    format: Format,

    /// Lowest level that makes the exit code 1
    #[arg(long, value_enum, default_value_t = FailOn::Error)]
    fail_on: FailOn,

    /// Shorthand for `--fail-on warn`
    #[arg(long)]
    strict: bool,

    /// Comma-separated rule ids to skip
    #[arg(long, value_delimiter = ',')]
    ignore: Vec<String>,

    /// Comma-separated rule ids to run alone
    #[arg(long, value_delimiter = ',')]
    only: Vec<String>,

    /// Allowlist of finding keys to mute [default: .zeroslop.allow at the root]
    #[arg(long)]
    allow: Option<PathBuf>,

    /// Write the key of every current finding to this allowlist and exit
    #[arg(long, conflicts_with = "diff")]
    update_allow: Option<PathBuf>,

    /// Order of the findings: errors first, then by priority and rule; or by file
    #[arg(long, value_enum, default_value_t = Sort::Priority)]
    sort: Sort,

    /// Print only the first N findings in text output; the exit code, counts, JSON and SARIF keep all
    #[arg(long)]
    top: Option<usize>,

    /// Print every rule and exit
    #[arg(long)]
    list_rules: bool,
}

pub fn run() -> ExitCode {
    let cli = Cli::parse();
    if cli.list_rules {
        for rule in RULES {
            let [app, library] = rule.default;
            let level = if app == library { app.as_str().to_string() } else { format!("{}/{}", app.as_str(), library.as_str()) };
            println!("{:<32} {:<10} {:<3} {:<13} {}", rule.id, level, rule.priority.as_str(), rule.category.as_str(), rule.summary);
        }
        return ExitCode::SUCCESS;
    }
    lint(&cli).unwrap_or_else(|e| {
        eprintln!("zeroslop: {e}");
        ExitCode::from(2)
    })
}

fn lint(cli: &Cli) -> Result<ExitCode, String> {
    let location = snapshot::locate(&cli.path)?;
    let root = &location.root;
    let (head_snapshot, base_snapshot) = match &cli.diff {
        None => {
            let mut head = Snapshot::from_worktree(&location)?;
            if location.in_git {
                head.history = snapshot::history(root, "HEAD", None);
            }
            (head, None)
        }
        Some(_) if !location.in_git => return Err(format!("--diff needs a git repository; {} is not in one", root.display())),
        Some(spec) => {
            let (base, head_rev) = snapshot::revisions(root, spec)?;
            let mut head = match &head_rev {
                Some(rev) => Snapshot::from_tree(root, rev)?,
                None => Snapshot::from_worktree(&location)?,
            };
            head.history = snapshot::history(root, head_rev.as_deref().unwrap_or("HEAD"), Some(&base));
            let mut base_snapshot = Snapshot::from_tree(root, &base)?;
            base_snapshot.history = snapshot::history(root, &base, None);
            (head, Some(base_snapshot))
        }
    };
    let filters = Filters { strict: cli.strict, only: &cli.only, ignore: &cli.ignore, allow: cli.allow.as_deref() };
    let policy = Policy::load(base_snapshot.as_ref().unwrap_or(&head_snapshot), &filters)?;
    if base_snapshot.is_some() {
        // The base's policy applies, but a head that breaks it would fail every run once merged.
        Policy::load(&head_snapshot, &filters).map_err(|e| format!("{e} (in the change)"))?;
    }
    let (head, base) =
        rayon::join(|| program::analyze(&head_snapshot, &policy), || base_snapshot.as_ref().map(|s| program::analyze(s, &policy)));
    let (head, base) = (head?, base.transpose()?);

    let shown = |path: &RepoPath| path.is_under(&location.prefix);
    let files = file_counts(&head.program, &head_snapshot, &shown);
    let suppressions = directive_counts(&head.program, &shown);
    let suppressions_added = base.as_ref().map(|b| {
        let at_base = directive_counts(&b.program, &shown);
        suppressions.iter().map(|(text, n)| n.saturating_sub(at_base.get(text).copied().unwrap_or(0))).sum()
    });
    let policy_changed = base_snapshot.as_ref().is_some_and(|b| {
        [config::CONFIG_FILE, config::ALLOW_FILE].iter().any(|f| b.text(&RepoPath::new(*f)) != head_snapshot.text(&RepoPath::new(*f)))
    });

    let all = match (&base, &base_snapshot) {
        (Some(base), Some(base_snapshot)) => diff::report(head, base, &policy, |path| head_snapshot.text(path) != base_snapshot.text(path)),
        _ => diff::full_scan(head, &policy),
    };
    let inherited = all.iter().filter(|r| r.status == Status::Inherited && shown(&r.finding.path)).count();
    let mutable = |r: &Reported| !std::ptr::eq(r.finding.rule.rule(), &PARSE_ERROR);
    let mut reported: Vec<Reported> = all
        .into_iter()
        .filter(|r| r.status != Status::Inherited && shown(&r.finding.path))
        .filter(|r| !mutable(r) || !policy.allow.contains(r.finding.key().as_str()))
        .collect();
    match cli.sort {
        Sort::Priority => reported.sort_by(|a, b| priority_key(a).cmp(&priority_key(b))),
        Sort::Path => reported.sort_by(|a, b| {
            let (a, b) = (&a.finding, &b.finding);
            (&a.path, a.span, a.rule).cmp(&(&b.path, b.span, b.rule))
        }),
    }

    if let Some(target) = &cli.update_allow {
        let keys: BTreeSet<String> = reported.iter().filter(|r| mutable(r)).map(|r| r.finding.key().as_str().to_string()).collect();
        config::write_allowlist(target, &keys)?;
        eprintln!("zeroslop: wrote {} keys to {}", keys.len(), target.display());
        return Ok(ExitCode::SUCCESS);
    }

    let report = Report {
        reported: &reported,
        inherited,
        head: &head_snapshot,
        base: base_snapshot.as_ref(),
        policy: &policy,
        files,
        suppressions: suppressions.values().sum(),
        suppressions_added,
        policy_changed,
        sort: cli.sort,
        top: cli.top,
    };
    print!("{}", output::render(cli.format, &report));

    let threshold = match (policy.strict, cli.fail_on) {
        (_, FailOn::None) => return Ok(ExitCode::SUCCESS),
        (true, _) | (false, FailOn::Warn) => Level::Warn,
        (false, FailOn::Error) => Level::Error,
    };
    let failed = reported.iter().any(|r| r.level >= threshold);
    Ok(if failed { ExitCode::from(1) } else { ExitCode::SUCCESS })
}

/// What fails the run first, then the most critical rules, each rule's findings worst first.
fn priority_key(r: &Reported) -> impl Ord + '_ {
    let f = &r.finding;
    let status = match r.status {
        Status::New => 0,
        _ => 1,
    };
    (Reverse(r.level), f.rule.rule().priority, f.rule, status, Reverse(f.measure), &f.path, f.span, f.content)
}

fn file_counts(program: &Program, snapshot: &Snapshot, shown: &impl Fn(&RepoPath) -> bool) -> FileCounts {
    let files: Vec<_> = program.files.iter().filter(|f| shown(&f.path)).collect();
    FileCounts {
        analyzed: files.len(),
        generated: files.iter().filter(|f| f.kind == FileKind::Generated).count(),
        unparsed: files.iter().filter(|f| !f.parsed).count(),
        skipped: snapshot.skipped.iter().filter(|p| shown(p)).cloned().collect(),
    }
}

/// How many directives of each text the shown files hold, so the head's extra ones can be counted.
fn directive_counts(program: &Program, shown: &impl Fn(&RepoPath) -> bool) -> BTreeMap<String, usize> {
    let mut counts = BTreeMap::new();
    for suppression in program.files.iter().filter(|f| shown(&f.path)).flat_map(|f| &f.suppressions) {
        *counts.entry(suppression.text.clone()).or_default() += 1;
    }
    counts
}
