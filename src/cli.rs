//! The command line and its exit codes: 0 nothing at or above `--fail-on`, 1 something is, 2 the
//! input was wrong (flags, config, allowlist, git).

use crate::config::{self, FailOn, Filters, Policy};
use crate::diff::{self, Reported};
use crate::finding::Status;
use crate::front::PARSE_ERROR;
use crate::history;
use crate::model::{FileKind, Program, RepoPath};
use crate::output::{self, FileCounts, Format, Report, Sort};
use crate::program;
use crate::rules::RULES;
use crate::snapshot::{self, Snapshot};
use crate::update;
use clap::Parser;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::process::ExitCode;

#[derive(Parser)]
#[command(name = "slopzero", version, about = "TypeScript anti-slop linter that gates what a change adds")]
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

    /// Lowest priority that makes the exit code 1 [default: `fail_on` in .slopzero.toml, else p1]
    #[arg(long, value_enum)]
    fail_on: Option<FailOn>,

    /// Shorthand for `--fail-on p4`, with one-line comments only
    #[arg(long)]
    strict: bool,

    /// Comma-separated rule ids to skip
    #[arg(long, value_delimiter = ',')]
    ignore: Vec<String>,

    /// Comma-separated rule ids to run alone
    #[arg(long, value_delimiter = ',')]
    only: Vec<String>,

    /// Allowlist of finding keys to mute [default: .slopzero.allow at the root]
    #[arg(long)]
    allow: Option<PathBuf>,

    /// Write the key of every current finding to this allowlist and exit
    #[arg(long, conflicts_with = "diff")]
    update_allow: Option<PathBuf>,

    /// Order of the findings: by priority, then rule; or by file
    #[arg(long, value_enum, default_value_t = Sort::Priority)]
    sort: Sort,

    /// Print only the first N findings in text output; the exit code, counts, JSON and SARIF keep all
    #[arg(long)]
    top: Option<usize>,

    /// Print every rule and exit
    #[arg(long)]
    list_rules: bool,

    /// Update slopzero to the latest GitHub release and exit
    #[arg(long)]
    update: bool,

    /// Print nothing while updating; the background check passes it
    #[arg(long, hide = true)]
    quiet: bool,
}

pub fn run() -> ExitCode {
    let cli = Cli::parse();
    if cli.list_rules {
        for rule in RULES {
            println!(
                "{:<32} {:<3} {:<5} {:<13} {}",
                rule.id,
                rule.priority.as_str(),
                rule.lane.as_str(),
                rule.category.as_str(),
                rule.summary
            );
        }
        return ExitCode::SUCCESS;
    }
    if cli.update {
        return match update::run(cli.quiet) {
            Err(e) if !cli.quiet => {
                eprintln!("slopzero: {e}");
                ExitCode::from(2)
            }
            _ => ExitCode::SUCCESS,
        };
    }
    update::maybe_spawn_background();
    lint(&cli).unwrap_or_else(|e| {
        eprintln!("slopzero: {e}");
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
                head.history = history::load(root, "HEAD", None);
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
            head.history = history::load(root, head_rev.as_deref().unwrap_or("HEAD"), Some(&base));
            let mut base_snapshot = Snapshot::from_tree(root, &base)?;
            base_snapshot.history = history::load(root, &base, None);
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
        eprintln!("slopzero: wrote {} keys to {}", keys.len(), target.display());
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

    let fail_on = match (cli.fail_on, policy.strict) {
        (Some(FailOn::None), _) => FailOn::None,
        (_, true) => FailOn::P4,
        (fail_on, false) => fail_on.or(policy.fail_on).unwrap_or(FailOn::P1),
    };
    let failed = fail_on.threshold().is_some_and(|threshold| reported.iter().any(|r| r.priority <= threshold));
    Ok(if failed { ExitCode::from(1) } else { ExitCode::SUCCESS })
}

/// The most critical findings first, each rule's together, the worst first.
fn priority_key(r: &Reported) -> impl Ord + '_ {
    let f = &r.finding;
    let status = match r.status {
        Status::New => 0,
        _ => 1,
    };
    (r.priority, f.rule, status, Reverse(f.measure), &f.path, f.span, f.content)
}

fn file_counts(program: &Program, snapshot: &Snapshot, shown: &impl Fn(&RepoPath) -> bool) -> FileCounts {
    let files: Vec<_> = program.files.iter().filter(|f| shown(&f.path)).collect();
    FileCounts {
        analyzed: files.len() + program.docs.iter().filter(|d| shown(&d.path)).count(),
        generated: files.iter().filter(|f| f.kind == FileKind::Generated).count(),
        unparsed: files.iter().filter(|f| !f.parsed).count(),
        skipped: snapshot.skipped.iter().filter(|p| shown(p)).cloned().collect(),
    }
}

/// How many directives of each text the shown files hold, so the head's extra ones can be counted.
fn directive_counts(program: &Program, shown: &impl Fn(&RepoPath) -> bool) -> BTreeMap<String, usize> {
    let mut counts = BTreeMap::new();
    for suppression in program.suppressions().filter(|(path, _)| shown(path)).flat_map(|(_, s)| s) {
        *counts.entry(suppression.text.clone()).or_default() += 1;
    }
    counts
}
