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
use std::time::{Duration, Instant};

const RECIPES: &str = concat!(
    "  Scan a repository                     slopzero\n",
    "  Apply verified fixes and refactors    slopzero --fix\n",
    "  Preview fixes without writing         slopzero --fix --dry-run\n",
    "  Export fixes as a git patch           slopzero --patch fixes.patch\n",
    "  Check a branch or pull request        slopzero --diff origin/main\n",
    "  HTML report (required for AI agents)  slopzero --format html > report.html\n",
    "  CI and scripts                        slopzero --format json --budget 60s > report.json\n",
    "  Code scanning                         slopzero --format sarif > report.sarif",
);

const AFTER_HELP: &str = concat!(
    "For AI agents (hard rule)\n",
    "  ALWAYS use HTML when presenting results to a user, and run slopzero ONCE:\n",
    "      slopzero --format html > report.html\n",
    "  1. Present report.html to the user (interactive diffs, traces, filters, refactor plans).\n",
    "  2. Parse the exact --format json document embedded inside report.html (gzip+base64):\n",
    "      <script type=\"application/gzip+base64\" id=\"slopzero-data-gz\"> ... </script>\n",
    "  NEVER run slopzero twice for json + text, and NEVER replace the HTML report with a text dump.\n\n",
    "Which command to run\n",
    "  Scan a repository                     slopzero\n",
    "  Apply verified fixes and refactors    slopzero --fix\n",
    "  Preview fixes without writing         slopzero --fix --dry-run\n",
    "  Export fixes as a git patch           slopzero --patch fixes.patch\n",
    "  Check a branch or pull request        slopzero --diff origin/main\n",
    "  HTML report (human + agent JSON)      slopzero --format html > report.html\n",
    "  CI and scripts                        slopzero --format json --budget 60s > report.json\n",
    "  Code scanning                         slopzero --format sarif > report.sarif\n\n",
    "Reading the report from a program\n",
    "  --format html embeds the exact --format json document gzip+base64-encoded inside <script type=\"application/gzip+base64\" id=\"slopzero-data-gz\">.\n",
    "  findings lists every finding. moves lists every checked fix with its patch.\n",
    "  plan.budget says how many possible fixes were checked and how many were not reached.\n\n",
    "Exit codes\n",
    "  0  No finding at or above --fail-on\n",
    "  1  A finding at or above --fail-on\n",
    "  2  Invalid arguments, configuration or git revision",
);

#[derive(Clone, Copy)]
struct BudgetArg(Option<Duration>);

fn parse_budget_arg(raw: &str) -> Result<BudgetArg, String> {
    plan::budget::parse_budget(raw).map(BudgetArg)
}

#[derive(Parser)]
#[command(
    name = "slopzero",
    version = env!("SLOPZERO_VERSION"),
    about = "Find bugs and plan verified fixes across TypeScript and JavaScript files.\n\nAI AGENTS: ALWAYS run `slopzero --format html > report.html` ONCE when presenting results to a user. Present the HTML report and parse its embedded gzip+base64 JSON (<script type=\"application/gzip+base64\" id=\"slopzero-data-gz\">) directly. NEVER run slopzero twice for json + text.",
    max_term_width = 100,
    styles = Styles::styled()
        .header(AnsiColor::Cyan.on_default().bold())
        .usage(AnsiColor::Cyan.on_default().bold())
        .literal(AnsiColor::Yellow.on_default().bold())
        .placeholder(clap::builder::styling::Style::new()),
    after_help = AFTER_HELP
)]
struct Cli {
    /// Analyze the whole repository and report the findings under PATH
    #[arg(default_value = ".")]
    path: PathBuf,

    /// Report only what changed since the merge base with REV, or between A..B or A...B
    #[arg(help_heading = "Report", value_name = "REV", long, alias = "base")]
    diff: Option<String>,

    /// html (REQUIRED for AI agents presenting to users; embeds gzip+base64 JSON in #slopzero-data-gz), text (terminal), json (headless CI/scripts), sarif (code scanning)
    #[arg(help_heading = "Report", value_name = "FORMAT", long, value_enum, default_value_t = Format::Text)]
    format: Format,

    /// Stop looking for more fixes after this long: none, 20s, 60s, or 1m. Every rule always runs and every finding is always reported [default: none]
    #[arg(help_heading = "Report", value_name = "DURATION", long, value_parser = parse_budget_arg)]
    budget: Option<BudgetArg>,

    /// Write every verified fix and refactor from the combined end-state directly to disk (like eslint --fix)
    #[arg(help_heading = "Report", long, conflicts_with_all = ["diff", "update_allow", "dump_flow"])]
    fix: bool,

    /// Preview what --fix would change without modifying any files on disk
    #[arg(help_heading = "Report", long, requires = "fix")]
    dry_run: bool,

    /// Write the composed verified fixes as a git-applyable unified diff without mutating the repository
    #[arg(help_heading = "Report", value_name = "FILE", long, conflicts_with_all = ["update_allow", "dump_flow"])]
    patch: Option<PathBuf>,

    /// Limit --fix or --patch to moves addressing these comma-separated rule IDs
    #[arg(help_heading = "Report", value_name = "RULES", long, value_delimiter = ',')]
    fix_rules: Vec<String>,

    /// Exit 1 when a finding has this priority or higher: p1 (highest) to p4, or none [default: fail_on in .slopzero.toml, otherwise p1]
    #[arg(help_heading = "Rules and thresholds", value_name = "LEVEL", long, value_enum)]
    fail_on: Option<FailOn>,

    /// Apply the strict limits and exit 1 on any finding
    #[arg(help_heading = "Rules and thresholds", long)]
    strict: bool,

    /// Report only these comma-separated rules
    #[arg(help_heading = "Rules and thresholds", value_name = "RULES", long, value_delimiter = ',')]
    only: Vec<String>,

    /// Skip these comma-separated rules
    #[arg(help_heading = "Rules and thresholds", value_name = "RULES", long, value_delimiter = ',')]
    ignore: Vec<String>,

    /// Mute the finding keys listed in this file [default: .slopzero.allow]
    #[arg(help_heading = "Rules and thresholds", value_name = "PATH", long, conflicts_with = "diff")]
    allow: Option<PathBuf>,

    /// Write the key of every current finding to this file and exit
    #[arg(help_heading = "Rules and thresholds", value_name = "PATH", long, conflicts_with = "diff")]
    update_allow: Option<PathBuf>,

    /// Print every rule and exit
    #[arg(help_heading = "Reference and setup", long)]
    list_rules: bool,

    /// Show a rule, its fix, its settings and how to suppress it
    #[arg(help_heading = "Reference and setup", long, value_name = "RULE")]
    explain: Option<String>,

    /// Write a starter .slopzero.toml at the repository root
    #[arg(help_heading = "Reference and setup", long)]
    init: bool,

    /// Add a GitHub Actions review workflow (file), or print an editor link (link)
    #[arg(help_heading = "Reference and setup", long, value_name = "MODE", num_args=0..=1, default_missing_value="file", require_equals=true, value_enum, conflicts_with = "init")]
    init_github: Option<github::Setup>,

    /// Update slopzero to the latest release and exit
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
    let started = Instant::now();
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
    if cli.dump_flow.is_none() && cli.update_allow.is_none() {
        update::maybe_spawn_background();
    }
    lint(&cli, started).unwrap_or_else(|e| {
        eprintln!("slopzero: {e}");
        ExitCode::from(2)
    })
}

fn lint(cli: &Cli, started: Instant) -> Result<ExitCode, String> {
    if !cli.fix_rules.is_empty() && !cli.fix && cli.patch.is_none() {
        return Err("--fix-rules requires --fix or --patch".to_string());
    }
    let fix_rules = parse_fix_rules(&cli.fix_rules)?;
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
    let will_plan = cli.dump_flow.is_none() && cli.update_allow.is_none();
    let baseline = will_plan.then(|| raw.clone());
    if let Some(base) = &base {
        raw.extend(diff::delta(&program, &base.program));
    }
    let head = program::Analysis { findings: gate::gate(&program, raw, &policy), program };
    let analysis_ms = started.elapsed().as_millis().min(u64::MAX as u128) as u64;
    if let Some(path) = &cli.dump_flow {
        print!("{}", crate::flow::dump::dump(&head.program, path));
        return Ok(ExitCode::SUCCESS);
    }

    profile.mark("analysis");
    let shown = |path: &RepoPath| path.is_under(&location.prefix);
    if let Some(target) = &cli.update_allow {
        let keys: BTreeSet<String> = head
            .findings
            .iter()
            .filter(|f| shown(&f.path) && !std::ptr::eq(f.rule.rule(), &PARSE_ERROR))
            .filter(|f| !policy.allow.contains(f.key().as_str()))
            .map(|f| f.key().as_str().to_string())
            .collect();
        config::write_allowlist(target, &keys)?;
        eprintln!("slopzero: wrote {} keys to {}", keys.len(), target.display());
        return Ok(ExitCode::SUCCESS);
    }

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
    view::arrange(&mut reported, Sort::Priority, &model);
    let impacts: Vec<u64> = reported.iter().map(|r| model.impact(r)).collect();

    let mut targets = targets::synthesize(&reported, &impacts, &extents, &head_snapshot);
    if files.unparsed != 0 || !files.skipped.is_empty() {
        targets.health = None;
    }
    profile.mark("compare-rank");
    let budget_limit = match (cli.budget, policy.budget) {
        (Some(arg), _) => arg.0,
        (None, Some(cfg)) => cfg,
        (None, None) => None,
    };
    let _plan_run: fn(&Program, &Policy, &[Reported], &targets::Targets, Vec<crate::finding::Finding>) -> plan::Plan = plan::run;
    let budget = plan::Budget::from_option(budget_limit, started);
    let mut plan = plan::run_with_budget(&program, &policy, &reported, &targets, baseline.unwrap_or_default(), budget, analysis_ms);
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
        commit: (!matches!(cli.format, Format::Sarif)).then(|| head_commit(&location, &head_snapshot)).flatten(),
        repo: repo_name(&location),
        branch: matches!(cli.format, Format::Text | Format::Html).then(|| head_branch(&location, &head_snapshot)).flatten(),
        base: base_snapshot.as_ref(),
        policy: &policy,
        files,
        suppressions: suppressions.values().sum(),
        suppressions_added,
        policy_changed,
        coverage,
        closures: closures.as_deref(),
        mass,
        sort: Sort::Priority,
        top: None,
        lane: LaneFilter::All,
        summary: false,
        blobs_read,
        blobs_skipped,
    };
    let output = match cli.format {
        Format::Text if let Some(terminal) = Terminal::stdout() => terminal.report(&report),
        format => output::render(format, &report),
    };
    profile.mark("render");
    let mut cured_indices: BTreeSet<usize> = BTreeSet::new();
    if cli.fix || cli.patch.is_some() {
        let selected = select_fixes(&program, &plan, &reported, &fix_rules);
        if !fix_rules.is_empty() && selected.nodes.is_empty() {
            let requested: Vec<&str> = fix_rules.iter().map(|r| r.name()).collect();
            eprintln!("slopzero: warning: --fix-rules matched 0 verified fix(es) (requested: {})", requested.join(", "));
        }
        if let Some(patch_path) = &cli.patch {
            write_patch_file(patch_path, &selected.patch)?;
            if !selected.patch.files.is_empty() {
                eprintln!(
                    "slopzero: wrote patch for {} verified fix(es) across {} file(s) to {}",
                    selected.nodes.len(),
                    selected.patch.files.len(),
                    patch_path.display()
                );
            } else {
                eprintln!("slopzero: no verified fixes; wrote empty patch to {}", patch_path.display());
            }
        }
        if cli.fix {
            if cli.dry_run {
                print_dry_run(&selected);
            } else {
                let applied_files = apply_patch(&location.root, &selected.patch)?;
                if applied_files > 0 {
                    cured_indices = selected.cured;
                    eprintln!(
                        "slopzero: applied {} verified fix(es) across {} file(s) ({} finding(s) cured)",
                        selected.nodes.len(),
                        applied_files,
                        cured_indices.len()
                    );
                } else {
                    eprintln!("slopzero: no verified fixes to apply");
                }
            }
        }
    }
    print!("{output}");

    let fail_on = match (cli.fail_on, policy.strict) {
        (Some(FailOn::None), _) => FailOn::None,
        (_, true) => FailOn::P4,
        (fail_on, false) => fail_on.or(policy.fail_on).unwrap_or(FailOn::P1),
    };
    let failed = fail_on
        .threshold()
        .is_some_and(|threshold| reported.iter().enumerate().any(|(idx, r)| !cured_indices.contains(&idx) && r.priority <= threshold));
    Ok(if failed { ExitCode::from(1) } else { ExitCode::SUCCESS })
}

struct SelectedFixes {
    nodes: Vec<usize>,
    patch: plan::patch::Patch,
    cured: BTreeSet<usize>,
    rules: BTreeSet<&'static str>,
}

fn parse_fix_rules(ids: &[String]) -> Result<BTreeSet<RuleId>, String> {
    ids.iter()
        .map(|id| id.trim())
        .filter(|id| !id.is_empty())
        .map(|id| RuleId::parse(id).ok_or_else(|| format!("--fix-rules: `{id}` is not a slopzero rule")))
        .collect()
}

fn move_matches_rules(scored: &plan::Scored, reported: &[Reported], filter: &BTreeSet<RuleId>) -> bool {
    scored.clears.iter().chain(&scored.mv.aims).any(|&idx| reported.get(idx).is_some_and(|r| filter.contains(&r.finding.rule)))
}

fn collect_prereqs(
    node_id: usize,
    dag: &plan::dag::RefactorDag,
    moves: &[plan::Scored],
    reported: &[Reported],
    filter: &BTreeSet<RuleId>,
    chosen: &[usize],
    visiting: &mut BTreeSet<usize>,
) -> Option<Vec<usize>> {
    if chosen.contains(&node_id) {
        return Some(Vec::new());
    }
    if !visiting.insert(node_id) {
        return None;
    }
    let node = dag.nodes.get(node_id)?;
    if node.conflicts.iter().any(|c| chosen.contains(c) || visiting.contains(c)) {
        visiting.remove(&node_id);
        return None;
    }
    let mut added = Vec::new();
    if !node.requirements.is_empty() {
        let mut satisfied = None;
        for term in &node.requirements {
            let mut term_added = Vec::new();
            let mut ok = true;
            for &dep in term {
                if chosen.contains(&dep) || term_added.contains(&dep) {
                    continue;
                }
                let dep_move = moves.get(dag.nodes[dep].move_index)?;
                let clears_unrequested =
                    dep_move.clears.iter().any(|&idx| reported.get(idx).is_some_and(|r| !filter.contains(&r.finding.rule)));
                if clears_unrequested && !move_matches_rules(dep_move, reported, filter) {
                    ok = false;
                    break;
                }
                let mut sub_chosen = chosen.to_vec();
                sub_chosen.extend_from_slice(&term_added);
                let Some(sub) = collect_prereqs(dep, dag, moves, reported, filter, &sub_chosen, visiting) else {
                    ok = false;
                    break;
                };
                for s in sub {
                    if !term_added.contains(&s) {
                        term_added.push(s);
                    }
                }
            }
            if ok {
                satisfied = Some(term_added);
                break;
            }
        }
        let Some(term_added) = satisfied else {
            visiting.remove(&node_id);
            return None;
        };
        added.extend(term_added);
    }
    visiting.remove(&node_id);
    if !added.contains(&node_id) {
        added.push(node_id);
    }
    Some(added)
}

fn compose_patches(base: &Snapshot, patches: &[plan::patch::Patch], ids: &[usize]) -> Result<plan::patch::Patch, plan::patch::Blocker> {
    if ids.is_empty() {
        return Ok(plan::patch::Patch::default());
    }
    let mut snapshot = base.clone();
    let mut pending = ids.to_vec();
    let mut first = true;
    let mut patch = loop {
        let (ready, later): (Vec<_>, Vec<_>) =
            pending.into_iter().partition(|&id| patches[id].files.iter().all(|f| snapshot.text(&f.path) == f.before.as_ref()));
        if ready.is_empty()
            && let Some(file) = later.iter().flat_map(|&id| &patches[id].files).find(|f| snapshot.text(&f.path) != f.before.as_ref())
        {
            return Err(plan::patch::Blocker::Source(file.path.clone()));
        }
        let ops = ready.iter().flat_map(|&id| patches[id].ops.iter().cloned()).collect();
        let delta = plan::patch::Patch::from_ops(&snapshot, ops)?;
        if first && later.is_empty() {
            break delta;
        }
        snapshot = delta.apply(&snapshot)?;
        if later.is_empty() {
            break plan::patch::Patch::between(base, &snapshot)?;
        }
        pending = later;
        first = false;
    };
    for &id in ids {
        patch.mapping.extend(patches[id].mapping.clone());
    }
    patch.ensure_unified();
    Ok(patch)
}

fn select_fixes(program: &Program, plan: &plan::Plan, reported: &[Reported], filter: &BTreeSet<RuleId>) -> SelectedFixes {
    if filter.is_empty() {
        if !plan.endstate.verified_zero_regressions || plan.endstate.patch.files.is_empty() {
            return SelectedFixes {
                nodes: Vec::new(),
                patch: plan::patch::Patch::default(),
                cured: BTreeSet::new(),
                rules: BTreeSet::new(),
            };
        }
        let mut patch = plan.endstate.patch.clone();
        patch.ensure_unified();
        let (cured, rules) = collect_cured_and_rules(&plan.endstate.included, plan, reported);
        return SelectedFixes { nodes: plan.endstate.included.clone(), patch, cured, rules };
    }

    let mut ordered_candidates = Vec::new();
    let mut seen = BTreeSet::new();
    if plan.endstate.verified_zero_regressions {
        for &node in &plan.endstate.included {
            if seen.insert(node) {
                ordered_candidates.push(node);
            }
        }
    }
    for node in &plan.dag.nodes {
        if seen.insert(node.id) {
            ordered_candidates.push(node.id);
        }
    }

    let mut chosen: Vec<usize> = Vec::new();
    let mut composed = plan::patch::Patch::default();
    for node_id in ordered_candidates {
        if chosen.contains(&node_id) {
            continue;
        }
        let Some(node) = plan.dag.nodes.get(node_id) else { continue };
        let Some(scored) = plan.moves.get(node.move_index) else { continue };
        if !move_matches_rules(scored, reported, filter) {
            continue;
        }
        let mut visiting = BTreeSet::new();
        let Some(added) = collect_prereqs(node_id, &plan.dag, &plan.moves, reported, filter, &chosen, &mut visiting) else {
            continue;
        };
        let mut trial = chosen.clone();
        trial.extend(added);
        let move_ids: Vec<usize> = trial.iter().map(|&n| plan.dag.nodes[n].move_index).collect();
        if let Ok(patch) = compose_patches(&program.snapshot, &plan.patches, &move_ids) {
            let needs_index_proof = move_ids
                .iter()
                .any(|&id| matches!(plan.moves[id].mv.proof, plan::Proof::Semantic { strategy: "consolidate-index-policy", .. }));
            if needs_index_proof && !crate::front::rewrite::index_policy::verify_composed_patch(program, &patch) {
                continue;
            }
            let needs_import_proof = move_ids
                .iter()
                .any(|&id| matches!(plan.moves[id].mv.proof, plan::Proof::Semantic { strategy: "consolidate-import-emission", .. }));
            if needs_import_proof && !crate::front::rewrite::import_emission::verify_composed_patch(program, &patch) {
                continue;
            }
            let needs_response_encoding_proof = move_ids
                .iter()
                .any(|&id| matches!(plan.moves[id].mv.proof, plan::Proof::Semantic { strategy: "consolidate-response-encoding", .. }));
            if needs_response_encoding_proof && !crate::front::rewrite::response_encoding::verify_composed_patch(program, &patch) {
                continue;
            }
            let needs_generated_encoder_proof = move_ids
                .iter()
                .any(|&id| matches!(plan.moves[id].mv.proof, plan::Proof::Semantic { strategy: "consolidate-generated-encoder", .. }));
            if needs_generated_encoder_proof && !crate::front::rewrite::generated_encoder::verify_composed_patch(program, &patch) {
                continue;
            }
            let needs_retry_snapshot_proof = move_ids
                .iter()
                .any(|&id| matches!(plan.moves[id].mv.proof, plan::Proof::Semantic { strategy: "consolidate-retry-snapshot", .. }));
            if needs_retry_snapshot_proof && !crate::front::rewrite::retry_snapshot::verify_composed_patch(program, &patch) {
                continue;
            }
            let needs_issue_path_proof = move_ids
                .iter()
                .any(|&id| matches!(plan.moves[id].mv.proof, plan::Proof::Semantic { strategy: "consolidate-issue-path", .. }));
            if needs_issue_path_proof && !crate::front::rewrite::issue_path::verify_composed_patch(program, &patch) {
                continue;
            }
            let needs_length_unit_proof = move_ids
                .iter()
                .any(|&id| matches!(plan.moves[id].mv.proof, plan::Proof::Semantic { strategy: "consolidate-length-unit", .. }));
            if needs_length_unit_proof && !crate::front::rewrite::length_unit::verify_composed_patch(program, &patch) {
                continue;
            }
            chosen = trial;
            composed = patch;
        }
    }

    let (cured, rules) = collect_cured_and_rules(&chosen, plan, reported);
    SelectedFixes { nodes: chosen, patch: composed, cured, rules }
}

fn collect_cured_and_rules(nodes: &[usize], plan: &plan::Plan, reported: &[Reported]) -> (BTreeSet<usize>, BTreeSet<&'static str>) {
    let mut cured = BTreeSet::new();
    let mut rules = BTreeSet::new();
    for &node in nodes {
        if let Some(m) = plan.moves.get(plan.dag.nodes[node].move_index) {
            for &idx in &m.clears {
                cured.insert(idx);
                if let Some(r) = reported.get(idx) {
                    rules.insert(r.finding.rule.name());
                }
            }
            for &idx in &m.mv.aims {
                if let Some(r) = reported.get(idx) {
                    rules.insert(r.finding.rule.name());
                }
            }
        }
    }
    (cured, rules)
}

fn diff_line_stats(unified: &str) -> (usize, usize) {
    let mut added = 0usize;
    let mut removed = 0usize;
    for line in unified.lines() {
        if line.starts_with("+++") || line.starts_with("---") || line.starts_with("diff --git ") || line.starts_with("@@") {
            continue;
        }
        if line.starts_with('+') {
            added += 1;
        } else if line.starts_with('-') {
            removed += 1;
        }
    }
    (added, removed)
}

fn print_dry_run(selected: &SelectedFixes) {
    if selected.patch.files.is_empty() {
        eprintln!("slopzero: dry-run: no verified fixes to apply");
        return;
    }
    let rules_list: Vec<&str> = selected.rules.iter().copied().collect();
    eprintln!(
        "slopzero: dry-run: would apply {} verified fix(es) across {} file(s) ({} finding(s) cured; rules: {})",
        selected.nodes.len(),
        selected.patch.files.len(),
        selected.cured.len(),
        if rules_list.is_empty() { "none".to_string() } else { rules_list.join(", ") }
    );
    for file in &selected.patch.files {
        let action = match (&file.before, &file.after) {
            (None, Some(_)) => "create",
            (Some(_), None) => "delete",
            _ => "modify",
        };
        let (added, removed) = diff_line_stats(&file.unified);
        eprintln!("  {action} {} (+{added} -{removed})", file.path);
    }
}

/// Formats `patch` as a `git apply`-compatible unified diff covering modified, created and deleted files.
fn format_git_patch(patch: &plan::patch::Patch) -> String {
    let mut out = String::new();
    for file in &patch.files {
        let path = file.path.as_str();
        if file.unified.starts_with("diff --git ") {
            out.push_str(&file.unified);
        } else {
            let _ = std::fmt::Write::write_fmt(&mut out, format_args!("diff --git a/{path} b/{path}\n"));
            if file.before.is_none() {
                out.push_str("new file mode 100644\n");
            } else if file.after.is_none() {
                out.push_str("deleted file mode 100644\n");
            }
            out.push_str(&file.unified);
        }
        if !out.ends_with('\n') {
            out.push('\n');
        }
    }
    out
}

fn write_patch_file(path: &std::path::Path, patch: &plan::patch::Patch) -> Result<(), String> {
    if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
        std::fs::create_dir_all(parent).map_err(|e| format!("cannot create directory for {}: {e}", path.display()))?;
    }
    let text = format_git_patch(patch);
    std::fs::write(path, text.as_bytes()).map_err(|e| format!("cannot write patch {}: {e}", path.display()))
}

/// Writes `patch` to disk after confirming every file's preimage still matches what was analyzed,
/// so concurrent edits are never overwritten.
fn apply_patch(root: &std::path::Path, patch: &plan::patch::Patch) -> Result<usize, String> {
    if patch.files.is_empty() {
        return Ok(0);
    }
    for change in &patch.files {
        let full = root.join(change.path.as_str());
        match &change.before {
            Some(expected) => {
                let current =
                    std::fs::read_to_string(&full).map_err(|e| format!("cannot read {} before applying fix: {e}", change.path))?;
                if current.as_str() != expected.as_ref() {
                    return Err(format!("refusing --fix: {} changed on disk since analysis started", change.path));
                }
            }
            None => {
                if full.exists() {
                    return Err(format!("refusing --fix: target new file {} already exists on disk", change.path));
                }
            }
        }
    }
    for change in &patch.files {
        let full = root.join(change.path.as_str());
        match &change.after {
            Some(text) => {
                if let Some(parent) = full.parent() {
                    std::fs::create_dir_all(parent).map_err(|e| format!("cannot create directory for {}: {e}", change.path))?;
                }
                std::fs::write(&full, text.as_bytes()).map_err(|e| format!("cannot write {}: {e}", change.path))?;
            }
            None => {
                if full.exists() {
                    std::fs::remove_file(&full).map_err(|e| format!("cannot remove {}: {e}", change.path))?;
                }
            }
        }
    }
    Ok(patch.files.len())
}

/// The repository's display name: resolves linked git worktrees back to the main repository name.
fn repo_name(location: &snapshot::Location) -> String {
    if location.in_git
        && let Ok(common) = snapshot::git(&location.root, &["rev-parse", "--git-common-dir"])
    {
        let raw = common.trim();
        if !raw.is_empty() {
            let path = std::path::Path::new(raw);
            let resolved = if path.is_absolute() { path.to_path_buf() } else { location.root.join(path) };
            let canonical = resolved.canonicalize().unwrap_or(resolved);
            if canonical.file_name().and_then(|n| n.to_str()) == Some(".git")
                && let Some(name) = canonical.parent().and_then(|p| p.file_name()).map(|n| n.to_string_lossy().into_owned())
            {
                return name;
            }
        }
    }
    location.root.file_name().map_or_else(|| ".".to_string(), |name| name.to_string_lossy().into_owned())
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
# budget = "none"                # max time spent checking fixes: none (default), 20s, 60s or 1m; --budget overrides it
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
