//! The command line and its exit codes: 0 nothing at or above `--fail-on`, 1 something is, 2 the
//! input was wrong (flags, config, allowlist, git).

use crate::closure;
use crate::config::{self, FailOn, Filters, Policy};
use crate::diff::{self, Reported};
use crate::finding::{RuleId, Status};
use crate::front::PARSE_ERROR;
use crate::history;
use crate::model::{FileKind, Program, RepoPath};
use crate::output::{self, FileCounts, Format, Report, Sort};
use crate::plan;
use crate::program;
use crate::rules::{RULES, Rule, Run};
use crate::snapshot::{self, Snapshot};
use crate::targets::{self, Extents};
use crate::update;
use crate::view::{self, LaneFilter};
use clap::Parser;
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::path::PathBuf;
use std::process::ExitCode;

const RECIPES: &str = concat!(
    "  slopzero                          everything the default set finds, shape first\n",
    "  slopzero --lane shape --summary   an architecture review in one screen\n",
    "  slopzero --diff origin/main       what this change adds (the PR gate)\n",
    "  slopzero --diff <start> --lane shape --top 1\n",
    "                                    an agent loop's next step; <start> is the commit the loop began at,\n",
    "                                    so a finding masked or split in any step still fails",
);

#[derive(Parser)]
#[command(
    name = "slopzero",
    version,
    about = "TypeScript anti-slop linter that gates what a change adds",
    after_help = format!("Recipes:\n{RECIPES}")
)]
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

    /// Print only the first N refactor targets and findings in text output, 60% of them refactor
    /// targets; the exit code, counts, JSON and SARIF keep all
    #[arg(long)]
    top: Option<usize>,

    /// Show one lane's findings, in every format; the exit code and counts keep both
    #[arg(long, value_enum, default_value_t = LaneFilter::All)]
    lane: LaneFilter,

    /// Print only the overview in text output: a line per refactor target and Plan line, every
    /// rule's count, history and health
    #[arg(long)]
    summary: bool,

    /// Print every rule and exit
    #[arg(long)]
    list_rules: bool,

    /// Print what a rule checks, its settings and how to suppress or configure it, and exit
    #[arg(long, value_name = "RULE")]
    explain: Option<String>,

    /// Write a commented .slopzero.toml at the repository root, print how to run slopzero, and exit
    #[arg(long)]
    init: bool,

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
    if let Some(id) = &cli.explain {
        let Some(rule) = RuleId::parse(id) else {
            eprintln!("slopzero: `{id}` is not a slopzero rule; slopzero --list-rules prints them");
            return ExitCode::from(2);
        };
        print!("{}", explain(rule.rule()));
        return ExitCode::SUCCESS;
    }
    if cli.init {
        return init(&cli).unwrap_or_else(|e| {
            eprintln!("slopzero: {e}");
            ExitCode::from(2)
        });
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
    let extents = Extents::of(&head.program, shown);
    let evolution = &head.program.evolution;
    let (blobs_read, blobs_skipped) = (evolution.blobs_read, evolution.blobs_skipped);
    let suppressions = directive_counts(&head.program, &shown);
    let suppressions_added = base.as_ref().map(|b| {
        let at_base = directive_counts(&b.program, &shown);
        suppressions.iter().map(|(text, n)| n.saturating_sub(at_base.get(text).copied().unwrap_or(0))).sum()
    });
    let coverage = head.program.frontier.coverage;
    let mass = base.as_ref().map(|b| (closure::mass(&b.program, &shown), closure::mass(&head.program, &shown)));
    let policy_changed = base_snapshot.as_ref().is_some_and(|b| {
        [config::CONFIG_FILE, config::ALLOW_FILE].iter().any(|f| b.text(&RepoPath::new(*f)) != head_snapshot.text(&RepoPath::new(*f)))
    });

    let program::Analysis { program, findings } = head;
    let (all, closures) = match (&base, &base_snapshot) {
        (Some(base), Some(base_snapshot)) => {
            let changed = |path: &RepoPath| head_snapshot.text(path) != base_snapshot.text(path);
            let (all, closures) = diff::report(&program, findings, base, &policy, changed);
            (all, Some(closures.into_iter().filter(|c| shown(&c.path)).collect::<Vec<_>>()))
        }
        _ => (diff::full_scan(&program, findings, &policy), None),
    };
    let inherited = all.iter().filter(|r| r.status == Status::Inherited && shown(&r.finding.path)).count();
    let mutable = |r: &Reported| !std::ptr::eq(r.finding.rule.rule(), &PARSE_ERROR);
    let mut reported: Vec<Reported> = all
        .into_iter()
        .filter(|r| r.status != Status::Inherited && shown(&r.finding.path))
        .filter(|r| !mutable(r) || !policy.allow.contains(r.finding.key().as_str()))
        .collect();
    view::arrange(&mut reported, cli.sort);

    if let Some(target) = &cli.update_allow {
        let keys: BTreeSet<String> = reported.iter().filter(|r| mutable(r)).map(|r| r.finding.key().as_str().to_string()).collect();
        config::write_allowlist(target, &keys)?;
        eprintln!("slopzero: wrote {} keys to {}", keys.len(), target.display());
        return Ok(ExitCode::SUCCESS);
    }

    let targets = targets::synthesize(&reported, &extents, &head_snapshot);
    let plan = plan::run(&program, &reported, &targets);
    let report = Report {
        reported: &reported,
        targets: &targets,
        plan: &plan,
        program: &program,
        inherited,
        head: &head_snapshot,
        commit: head_commit(&location, &head_snapshot),
        base: base_snapshot.as_ref(),
        policy: &policy,
        files,
        suppressions: suppressions.values().sum(),
        suppressions_added,
        policy_changed,
        coverage,
        closures: closures.as_deref(),
        mass,
        sort: cli.sort,
        top: cli.top,
        lane: cli.lane,
        rule_cap: cli.only.is_empty() && cli.lane != LaneFilter::Local,
        summary: cli.summary,
        blobs_read,
        blobs_skipped,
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

/// The commit `HEAD` names when the head is a git repository's worktree.
fn head_commit(location: &snapshot::Location, head: &Snapshot) -> Option<String> {
    let worktree = location.in_git && head.rev.is_none();
    worktree
        .then(|| snapshot::git(&location.root, &["rev-parse", "--verify", "--quiet", "HEAD"]).ok())
        .flatten()
        .map(|sha| sha.trim().to_string())
}

/// The rule's card: what it checks, its settings, and the lines that suppress or configure it.
fn explain(rule: &Rule) -> String {
    let mut out = format!("{}\n\n{}\n\n", rule.id, rule.summary);
    let mut field = |name: &str, value: &str| out.push_str(&format!("  {name:<9} {value}\n"));
    field("priority", &format!("{} ({})", rule.priority.as_str(), rule.priority.label()));
    field("lane", rule.lane.as_str());
    field("category", rule.category.as_str());
    if let Some(max) = rule.max {
        field("limit", &format!("max = {max}"));
    }
    field("help", rule.help);
    let id = rule.id;
    if rule.suppressible {
        out.push_str("\nSuppress one finding, with a reason of two or more words:\n");
        if !matches!(rule.run, Run::Markdown(_)) {
            out.push_str(&format!("  // slopzero-ignore {id}: <reason>\n"));
        }
        if matches!(rule.run, Run::Markdown(_) | Run::LocalAndMarkdown(..)) {
            out.push_str(&format!("  <!-- slopzero-ignore {id}: <reason> -->\n"));
        }
    } else {
        out.push_str("\nNo directive can suppress it.\n");
    }
    out.push_str(&format!("\nChange it in {}:\n  [rules]\n", config::CONFIG_FILE));
    let choices = match std::ptr::eq(rule, &PARSE_ERROR) {
        true => "or \"p1\" … \"p4\"; it cannot be turned off",
        false => "or \"off\", \"on\", \"p1\" … \"p4\"",
    };
    match rule.max {
        Some(max) => out.push_str(&format!("  \"{id}\" = {{ priority = \"p3\", max = {max} }}   # {choices}\n")),
        None => out.push_str(&format!("  \"{id}\" = \"p3\"   # {choices}\n")),
    }
    out
}

const INIT_CONFIG: &str = r#"# slopzero settings: every rule is on by default, so this file holds only the exceptions.
# `slopzero --explain <rule>` prints a rule's settings; `slopzero --list-rules` lists every rule.

# fail_on = "p2"                 # p1 (default), p2, p3, p4 or none; --fail-on overrides it
# exclude = ["scripts/**"]       # added to node_modules, dist, build and the other built-in excludes

[rules]
# "console-log" = "off"          # off, on, p1, p2, p3 or p4
# "cognitive-complexity" = { priority = "p2", max = 30 }   # rules with a limit take `max`
"#;

/// Writes the starter config at the repository root, never over an existing one.
fn init(cli: &Cli) -> Result<ExitCode, String> {
    let location = snapshot::locate(&cli.path)?;
    let path = location.root.join(config::CONFIG_FILE);
    let mut file = std::fs::OpenOptions::new().write(true).create_new(true).open(&path).map_err(|e| match e.kind() {
        std::io::ErrorKind::AlreadyExists => format!("{} already exists; slopzero --init never overwrites it", path.display()),
        _ => format!("cannot write {}: {e}", path.display()),
    })?;
    file.write_all(INIT_CONFIG.as_bytes()).map_err(|e| format!("cannot write {}: {e}", path.display()))?;
    println!("slopzero: wrote {}\n\nRecipes:\n{RECIPES}\n", path.display());
    println!("To adopt slopzero in a large codebase, mute what exists today and work through it later:");
    println!("  slopzero --update-allow {}\n", config::ALLOW_FILE);
    println!("In CI (GitHub Actions):");
    println!(
        "  - uses: actions/checkout@v4\n    with:\n      fetch-depth: 0\n  - run: npx slopzero --diff origin/${{{{ github.base_ref }}}}"
    );
    Ok(ExitCode::SUCCESS)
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
