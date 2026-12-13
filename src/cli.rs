//! The command line and its exit codes: 0 nothing at or above `--fail-on`, 1 something is, 2 the
//! input was wrong (flags, config, allowlist, git).

#[path = "cli/github.rs"]
mod github;

use crate::closure;
use crate::config::{self, FailOn, Filters, Policy};
use crate::diff::{self, Reported};
use crate::finding::{RuleId, Status};
use crate::front::PARSE_ERROR;
use crate::gate;
use crate::history;
use crate::impact;
use crate::model::{FileKind, Program, RepoPath};
use crate::output::terminal::Terminal;
use crate::output::{self, FileCounts, Format, Report, Sort};
use crate::plan;
use crate::program;
use crate::rules::{RULES, Rule, Run};
use crate::snapshot::{self, Snapshot};
use crate::targets::{self, Extents};
use crate::update;
use crate::view::{self, LaneFilter};
use clap::Parser;
use clap::builder::styling::{AnsiColor, Styles};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::path::PathBuf;
use std::process::ExitCode;

const RECIPES: &str = concat!(
    "  slopzero                          Review moves and findings\n",
    "  slopzero --lane shape --summary   See refactor targets\n",
    "  slopzero --diff origin/main       Check a pull request\n",
    "  slopzero --format html > report.html   Review in T3 Code or a browser\n",
    "  slopzero --explain module-cycle",
);

#[derive(Parser)]
#[command(
    name = "slopzero",
    version = env!("SLOPZERO_VERSION"),
    about = "Find bugs and plan refactors across TypeScript and JavaScript files.",
    max_term_width = 100,
    styles = Styles::styled()
        .header(AnsiColor::Cyan.on_default().bold())
        .usage(AnsiColor::Cyan.on_default().bold())
        .literal(AnsiColor::Yellow.on_default().bold())
        .placeholder(clap::builder::styling::Style::new()),
    after_help = format!("Examples\n{RECIPES}\n\nExit codes\n  0  Below threshold\n  1  At or above threshold\n  2  Invalid input")
)]
struct Cli {
    /// Analyze the repository and show findings under PATH
    #[arg(default_value = ".")]
    path: PathBuf,

    /// Show changes since the merge base with REV, or compare A..B or A...B
    #[arg(help_heading = "Report", value_name = "REV", long, alias = "base")]
    diff: Option<String>,

    /// Use HTML for interactive agent interfaces like T3 Code, JSON for automation
    #[arg(help_heading = "Report", value_name = "FORMAT", long, value_enum, default_value_t = Format::Text)]
    format: Format,

    /// Exit 1 at this priority or higher (default from .slopzero.toml, otherwise p1)
    #[arg(help_heading = "Rules and thresholds", value_name = "LEVEL", long, value_enum)]
    fail_on: Option<FailOn>,

    /// Fail at p4 and allow only single-line comments
    #[arg(help_heading = "Rules and thresholds", long)]
    strict: bool,

    /// Comma-separated rule ids to skip
    #[arg(help_heading = "Rules and thresholds", value_name = "RULES", long, value_delimiter = ',')]
    ignore: Vec<String>,

    /// Comma-separated rule ids to run alone
    #[arg(help_heading = "Rules and thresholds", value_name = "RULES", long, value_delimiter = ',')]
    only: Vec<String>,

    /// Allowlist of finding keys to mute [default: .slopzero.allow at the root]
    #[arg(help_heading = "Rules and thresholds", value_name = "PATH", long)]
    allow: Option<PathBuf>,

    /// Write the key of every current finding to this allowlist and exit
    #[arg(help_heading = "Rules and thresholds", value_name = "PATH", long, conflicts_with = "diff")]
    update_allow: Option<PathBuf>,

    /// Order findings by priority and impact or by file
    #[arg(help_heading = "Report", value_name = "ORDER", long, value_enum, default_value_t = Sort::Priority)]
    sort: Sort,

    /// Show only the N highest-impact items of each list in text and HTML. Counts and exit status stay unchanged
    #[arg(help_heading = "Report", value_name = "N", long)]
    top: Option<usize>,

    /// Filter findings by lane. Both lanes count toward the exit status
    #[arg(help_heading = "Report", value_name = "LANE", long, value_enum, default_value_t = LaneFilter::All)]
    lane: LaneFilter,

    /// Summarize the plan, targets, rule counts, history and health in text output
    #[arg(help_heading = "Report", long)]
    summary: bool,

    /// Print every rule and exit
    #[arg(help_heading = "Reference and setup", long)]
    list_rules: bool,

    /// Show a rule, its fix, settings and suppression syntax
    #[arg(help_heading = "Reference and setup", long, value_name = "RULE")]
    explain: Option<String>,

    /// Write a starter .slopzero.toml at the repository root
    #[arg(help_heading = "Reference and setup", long)]
    init: bool,

    /// Add a GitHub Actions PR review workflow, or print a prefilled GitHub editor link
    #[arg(help_heading = "Reference and setup", long, num_args=0..=1, default_missing_value="file", require_equals=true, value_enum, conflicts_with = "init")]
    init_github: Option<github::Setup>,

    /// Update slopzero to the latest GitHub release and exit
    #[arg(help_heading = "Reference and setup", long)]
    update: bool,

    /// Print nothing while updating; the background check passes it
    #[arg(long, hide = true)]
    quiet: bool,

    /// Print the lowering counts and the lowered bodies of the files whose path ends with PATH, and exit
    #[arg(long, hide = true, value_name = "PATH")]
    dump_flow: Option<String>,
}

pub fn run() -> ExitCode {
    let cli = Cli::parse();
    if cli.list_rules {
        let terminal = Terminal::stdout();
        for rule in RULES {
            if let Some(screen) = &terminal {
                print!("{}", screen.rule_line(rule));
                continue;
            }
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
    if let Some(setup) = cli.init_github {
        return github::init(&cli.path, setup).unwrap_or_else(|e| {
            eprintln!("slopzero: {e}");
            ExitCode::from(2)
        });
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
    let mut profile = program::profile::Clock::default();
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
    profile.mark("snapshot");
    let base = base_snapshot.as_ref().map(|s| program::analyze(s, &policy)).transpose()?;
    let (program, mut raw) = match &base {
        Some(base) => {
            let changed = head_snapshot
                .texts()
                .filter(|(path, text)| base.program.snapshot.text(path) != Some(text))
                .map(|(path, _)| path.clone())
                .collect();
            program::rebuild(&base.program, &head_snapshot, &policy, &changed)?
        }
        None => program::build(&head_snapshot, &policy)?,
    };
    // The verifier compares the unfiltered program with an overlay of that same program.
    // Review-only deltas belong to the requested base and must stay out of this comparison.
    let baseline = raw.clone();
    if let Some(base) = &base {
        raw.extend(diff::delta(&program, &base.program));
    }
    let head = program::Analysis { findings: gate::gate(&program, raw, &policy), program };
    if let Some(path) = &cli.dump_flow {
        print!("{}", crate::flow::dump::dump(&head.program, path));
        return Ok(ExitCode::SUCCESS);
    }

    profile.mark("analysis");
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
    let model = impact::Model::new(&program);
    view::arrange(&mut reported, cli.sort, &model);
    let impacts: Vec<u64> = reported.iter().map(|r| model.impact(r)).collect();

    if let Some(target) = &cli.update_allow {
        let keys: BTreeSet<String> = reported.iter().filter(|r| mutable(r)).map(|r| r.finding.key().as_str().to_string()).collect();
        config::write_allowlist(target, &keys)?;
        eprintln!("slopzero: wrote {} keys to {}", keys.len(), target.display());
        return Ok(ExitCode::SUCCESS);
    }

    let mut targets = targets::synthesize(&reported, &impacts, &extents, &head_snapshot);
    if files.unparsed != 0 || !files.skipped.is_empty() {
        targets.health = None;
    }
    profile.mark("compare-rank");
    let mut plan = plan::run(&program, &policy, &reported, &targets, baseline);
    plan.clusters.sort_by_cached_key(|c| (Reverse(c.findings.iter().map(|&i| impacts[i]).sum::<u64>()), c.root));
    profile.mark("plan");
    let report = Report {
        reported: &reported,
        impacts: &impacts,
        rank: impact::rank(&plan, &impacts),
        targets: &targets,
        plan: &plan,
        program: &program,
        inherited,
        head: &head_snapshot,
        commit: head_commit(&location, &head_snapshot),
        repo: location.root.file_name().map_or_else(|| ".".to_string(), |name| name.to_string_lossy().into_owned()),
        branch: head_branch(&location, &head_snapshot),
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
        summary: cli.summary,
        blobs_read,
        blobs_skipped,
    };
    let output = match cli.format {
        Format::Text if let Some(terminal) = Terminal::stdout() => terminal.report(&report),
        format => output::render(format, &report),
    };
    profile.mark("render");
    print!("{output}");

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

/// The branch `HEAD` is on when the head is the worktree of a git repository.
fn head_branch(location: &snapshot::Location, head: &Snapshot) -> Option<String> {
    let worktree = location.in_git && head.rev.is_none();
    let name = worktree.then(|| snapshot::git(&location.root, &["symbolic-ref", "--quiet", "--short", "HEAD"]).ok()).flatten()?;
    Some(name.trim().to_string()).filter(|name| !name.is_empty())
}

/// The rule's card: what it checks, its settings, and the lines that suppress or configure it.
fn explain(rule: &Rule) -> String {
    let id = rule.id;
    let mut directives = Vec::new();
    if rule.suppressible {
        if !matches!(rule.run, Run::Markdown(_)) {
            directives.push(format!("// slopzero-ignore {id}: <reason>"));
        }
        if matches!(rule.run, Run::Markdown(_) | Run::LocalAndMarkdown(..)) {
            directives.push(format!("<!-- slopzero-ignore {id}: <reason> -->"));
        }
    }
    let choices = match std::ptr::eq(rule, &PARSE_ERROR) {
        true => "or \"p1\" … \"p4\"; it cannot be turned off",
        false => "or \"off\", \"on\", \"p1\" … \"p4\"",
    };
    let setting = match rule.max {
        Some(max) => format!("\"{id}\" = {{ priority = \"p3\", max = {max} }}"),
        None => format!("\"{id}\" = \"p3\""),
    };
    if let Some(terminal) = Terminal::stdout() {
        return terminal.rule(rule, &directives, &setting, choices);
    }
    let mut out = format!("{}\n\n{}\n\n", rule.id, rule.summary);
    let mut field = |name: &str, value: &str| out.push_str(&format!("  {name:<9} {value}\n"));
    field("priority", &format!("{} ({})", rule.priority.as_str(), rule.priority.label()));
    field("lane", rule.lane.as_str());
    field("category", rule.category.as_str());
    if let Some(max) = rule.max {
        field("limit", &format!("max = {max}"));
    }
    field("help", rule.help);
    if rule.suppressible {
        out.push_str("\nSuppress one finding, with a reason of two or more words:\n");
        for directive in directives {
            out.push_str(&format!("  {directive}\n"));
        }
    } else {
        out.push_str("\nNo directive can suppress it.\n");
    }
    out.push_str(&format!("\nChange it in {}:\n  [rules]\n  {setting}   # {choices}\n", config::CONFIG_FILE));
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
    println!("To review ready pull requests in GitHub Actions, run slopzero --init-github");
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
