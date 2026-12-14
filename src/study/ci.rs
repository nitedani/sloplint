//! CI Typecheck Observability Prover (`--study ci`).
//!
//! Discovers which `tsconfig*.json` projects a repository's actual CI / `package.json`
//! typecheck commands select, constructs each configured TypeScript program offline,
//! injects verifiable semantic type-error overlays into uncovered files covered by a
//! declared sibling `tsconfig*.json`, proves `0` effective CI programs reject the error,
//! and computes the minimal set cover of declared `tsconfig*.json` invocations.

use crate::front::oracle::job::{
    CheckOverride, JobDiagnostic, MutantCandidate, ProjectInfo, check_file_in_tsconfig, check_tsconfig_overlay, count_project_diagnostics,
    generate_mutants, inspect_tsconfig, is_checkable_ts_path,
};
use crate::model::{FileKind, Program, RepoPath};
use crate::study::{StudyAlternative, StudyCase, StudySite, StudyStatus};
use crate::workspace::{self, tsconfig};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};
use xxhash_rust::xxh3::xxh3_128;
use yaml_rust2::{Yaml, YamlLoader};

const MAX_WITNESSES: usize = 64;
const MAX_COMPILER_RUNS: usize = 64;
const MAX_EXACT_COVER_CANDIDATES: usize = 12;
const MAX_SCRIPT_EXPANSION_DEPTH: usize = 8;

const TYPECHECK_SCRIPT_NAMES: &[&str] = &[
    "test:types",
    "typecheck",
    "type-check",
    "type:check",
    "check-types",
    "check:types",
    "types:check",
    "types",
    "tsc",
    "ts:check",
    "verify:types",
    "lint:types",
];

#[derive(Debug, Clone, PartialEq, Eq)]
struct CommandSource {
    path: RepoPath,
    line: u32,
    label: String,
    raw_command: String,
}

#[derive(Debug, Clone)]
struct CiInvocation {
    tsconfig: RepoPath,
    build_mode: bool,
    cli_no_check: bool,
    ignores_exit: bool,
    bypass_reason: Option<String>,
}

#[derive(Debug, Clone)]
struct UnknownCommand {
    source: CommandSource,
    reason: String,
}

#[derive(Debug, Default)]
struct CiDiscovery {
    sources: Vec<CommandSource>,
    invocations: Vec<CiInvocation>,
    unknowns: Vec<UnknownCommand>,
}

#[derive(Debug, Clone)]
struct BlindWitness {
    path: RepoPath,
    mutant: MutantCandidate,
    primary_sibling: RepoPath,
    primary_diag: JobDiagnostic,
    catching_configs: BTreeSet<RepoPath>,
    regression_from_base: bool,
    base_ci_programs: Vec<RepoPath>,
}

#[derive(Debug, Clone)]
struct CoverItem {
    tsconfig: RepoPath,
    command: String,
    covers: Vec<RepoPath>,
    unmodified_diags: usize,
    needs_no_check_false: bool,
}

struct EvaluatedRepo {
    discovery: CiDiscovery,
    declared_configs: Vec<RepoPath>,
    projects: BTreeMap<RepoPath, ProjectInfo>,
    ci_selected: BTreeSet<RepoPath>,
    effective_ci: BTreeSet<RepoPath>,
    bypassed_ci: BTreeMap<RepoPath, String>,
    effective_ci_files: BTreeMap<RepoPath, Vec<RepoPath>>,
    witnesses: Vec<BlindWitness>,
    cover: Vec<CoverItem>,
    extra_unknowns: Vec<String>,
    compiler_runs: usize,
}

/// Runs the CI Typecheck Observability Prover on `head` (and optional `base`).
pub fn run(head: &Program, base: Option<&Program>) -> Vec<StudyCase> {
    let discovery = discover_ci_plan(head);
    if discovery.sources.is_empty() && discovery.invocations.is_empty() && discovery.unknowns.is_empty() {
        return Vec::new();
    }

    let base_coverage = base.map(compute_effective_ci_coverage);
    let evaluated = evaluate_plan(head, discovery, base_coverage.as_ref());
    vec![build_study_case(head, base.is_some(), &evaluated, base_coverage.as_ref())]
}

// ---------------------------------------------------------------------------
// 1. CI Command Discovery (GitHub Actions + package.json)
// ---------------------------------------------------------------------------

fn discover_ci_plan(program: &Program) -> CiDiscovery {
    let mut workflow_plan = CiDiscovery::default();
    let workflows: Vec<(&RepoPath, &str)> = program
        .snapshot
        .texts()
        .filter(|(p, _)| {
            let s = p.as_str();
            s.starts_with(".github/workflows/") && (s.ends_with(".yml") || s.ends_with(".yaml"))
        })
        .map(|(p, t)| (p, t.as_ref()))
        .collect();

    for (path, text) in workflows {
        discover_workflow(program, path, text, &mut workflow_plan);
    }

    if !workflow_plan.sources.is_empty() || !workflow_plan.invocations.is_empty() || !workflow_plan.unknowns.is_empty() {
        return workflow_plan;
    }

    // Fall back to root package.json typecheck scripts when no workflow defines typecheck steps.
    let mut pkg_plan = CiDiscovery::default();
    let root_pkg_path = RepoPath::new("package.json");
    if let Some(pkg) = program.workspace.packages.iter().find(|p| p.dir.is_empty())
        && let Some(scripts) = pkg.manifest["scripts"].as_object()
    {
        let pkg_text = program.snapshot.text(&root_pkg_path).map(AsRef::as_ref).unwrap_or("");
        for (name, val) in scripts {
            let Some(cmd) = val.as_str() else { continue };
            if !is_typecheck_script_name(name) {
                continue;
            }
            let line = find_json_script_line(pkg_text, name);
            let source = CommandSource {
                path: root_pkg_path.clone(),
                line,
                label: format!("package.json script `{name}`"),
                raw_command: cmd.trim().to_owned(),
            };
            pkg_plan.sources.push(source.clone());
            let mut ctx = LowerCtx { program, visited: BTreeSet::from([(String::new(), name.clone())]), out: &mut pkg_plan };
            ctx.lower_shell_script(cmd, "", false, false, &source, 0);
        }
    }
    pkg_plan
}

fn discover_workflow(program: &Program, path: &RepoPath, text: &str, out: &mut CiDiscovery) {
    let Ok(docs) = YamlLoader::load_from_str(text) else { return };
    let Some(doc) = docs.first() else { return };
    let Some(jobs) = doc["jobs"].as_hash() else { return };

    for (job_key, job_val) in jobs {
        let Some(job_name) = job_key.as_str() else { continue };
        let job_display = job_val["name"].as_str().unwrap_or(job_name);
        let job_is_typecheck = looks_like_typecheck_label(job_name) || looks_like_typecheck_label(job_display);
        let job_continue = yaml_bool(&job_val["continue-on-error"]);
        let job_wd = job_val["defaults"]["run"]["working-directory"].as_str().unwrap_or("");

        let Some(steps) = job_val["steps"].as_vec() else { continue };
        for (idx, step) in steps.iter().enumerate() {
            let Some(run_cmd) = step["run"].as_str() else { continue };
            let step_name = step["name"].as_str().unwrap_or("");
            let step_is_typecheck = job_is_typecheck || looks_like_typecheck_label(step_name);
            let step_mentions_tc = command_mentions_typecheck(run_cmd);
            if !step_is_typecheck && !step_mentions_tc {
                continue;
            }
            let step_continue = job_continue || yaml_bool(&step["continue-on-error"]);
            let wd = step["working-directory"].as_str().unwrap_or(job_wd);
            let normalized_wd = workspace::join("", wd).unwrap_or_default();
            let line = find_yaml_run_line(text, run_cmd);
            let label = if step_name.is_empty() {
                format!("workflow `{job_name}` step {}", idx + 1)
            } else {
                format!("workflow `{job_name}` / `{step_name}`")
            };
            let source = CommandSource { path: path.clone(), line, label, raw_command: run_cmd.trim().to_owned() };
            out.sources.push(source.clone());
            let mut ctx = LowerCtx { program, visited: BTreeSet::new(), out };
            ctx.lower_shell_script(run_cmd, &normalized_wd, step_continue, true, &source, 0);
        }
    }
}

fn yaml_bool(val: &Yaml) -> bool {
    match val {
        Yaml::Boolean(b) => *b,
        Yaml::String(s) => s.trim().eq_ignore_ascii_case("true"),
        _ => false,
    }
}

fn is_typecheck_script_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    TYPECHECK_SCRIPT_NAMES.contains(&lower.as_str())
}

fn looks_like_typecheck_label(label: &str) -> bool {
    let lower = label.to_ascii_lowercase();
    lower.contains("typecheck")
        || lower.contains("type-check")
        || lower.contains("type check")
        || lower.contains("check-types")
        || lower.contains("test:types")
        || lower.contains("test-types")
        || lower == "types"
        || lower == "tsc"
}

fn command_mentions_typecheck(cmd: &str) -> bool {
    let lower = cmd.to_ascii_lowercase();
    lower.contains("tsc")
        || lower.contains("test-types")
        || TYPECHECK_SCRIPT_NAMES.iter().any(|name| lower.contains(name))
        || lower.contains("typecheck_cmd")
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ChainOp {
    None,
    And,
    Or,
    Semi,
}

#[derive(Debug, Clone)]
struct ShellSegment {
    tokens: Vec<String>,
    raw: String,
    ignores_exit: bool,
    bypass_reason: Option<String>,
    in_group_ignore: bool,
}

struct LowerCtx<'a> {
    program: &'a Program,
    visited: BTreeSet<(String, String)>,
    out: &'a mut CiDiscovery,
}

impl LowerCtx<'_> {
    fn lower_shell_script(
        &mut self,
        script: &str,
        initial_wd: &str,
        parent_ignores_exit: bool,
        errexit_default: bool,
        source: &CommandSource,
        depth: usize,
    ) {
        if depth > MAX_SCRIPT_EXPANSION_DEPTH {
            self.out.unknowns.push(UnknownCommand {
                source: source.clone(),
                reason: format!("Exceeded script expansion depth ({MAX_SCRIPT_EXPANSION_DEPTH}) while lowering `{}`", source.raw_command),
            });
            return;
        }

        let logical_lines = join_logical_lines(script);
        let mut wd = initial_wd.to_owned();
        let mut errexit = errexit_default;

        for (line_idx, raw_line) in logical_lines.iter().enumerate() {
            let trimmed = raw_line.trim();
            if trimmed.is_empty() || trimmed.starts_with('#') {
                continue;
            }
            if trimmed == "set +e" || trimmed.starts_with("set +e ") {
                errexit = false;
                continue;
            }
            if trimmed == "set -e" || trimmed.starts_with("set -e ") || trimmed.contains("set -eu") {
                errexit = true;
                continue;
            }
            if let Some(reason) = detect_dynamic_shell(trimmed) {
                self.out.unknowns.push(UnknownCommand { source: source.clone(), reason });
                continue;
            }

            let is_last_line = line_idx + 1 == logical_lines.len();
            let line_ignores_exit = parent_ignores_exit || (!errexit && !is_last_line);
            let segments = parse_shell_line(trimmed, line_ignores_exit);
            for mut seg in segments {
                if seg.tokens.is_empty() {
                    continue;
                }
                seg.ignores_exit |= seg.in_group_ignore;
                if seg.bypass_reason.is_none() {
                    seg.bypass_reason = if parent_ignores_exit {
                        Some("CI step sets continue-on-error or ignores exit status".to_string())
                    } else if seg.ignores_exit {
                        Some("shell command swallows non-zero exit status".to_string())
                    } else {
                        None
                    };
                }
                self.lower_segment(&seg, &mut wd, source, depth);
            }
        }
    }

    fn lower_segment(&mut self, seg: &ShellSegment, wd: &mut String, source: &CommandSource, depth: usize) {
        // Strip leading env var assignments (`NODE_OPTIONS=...`).
        let mut idx = 0;
        while idx < seg.tokens.len() && is_env_assignment(&seg.tokens[idx]) {
            idx += 1;
        }
        let slice = &seg.tokens[idx..];
        if slice.is_empty() {
            return;
        }

        // Track `cd <dir>` within a command chain.
        if slice[0] == "cd" {
            if let Some(target) = slice.get(1)
                && let Some(next_wd) = workspace::join(wd, target)
            {
                *wd = next_wd;
            }
            return;
        }

        // Ignore harmless setup/helper commands in multi-step workflow `run:` blocks.
        if is_benign_setup_command(slice) {
            return;
        }

        // Check package-manager script invocations (`pnpm run X`, `npm run X`, `yarn X`, `bun run X`, etc.).
        if let Some((target_dirs, script_name)) = parse_package_script_call(self.program, slice, wd) {
            let mut expanded_any = false;
            for dir in target_dirs {
                if let Some(script_cmd) = lookup_package_script(self.program, &dir, &script_name) {
                    expanded_any = true;
                    if !self.visited.insert((dir.clone(), script_name.clone())) {
                        continue;
                    }
                    let pkg_path =
                        if dir.is_empty() { RepoPath::new("package.json") } else { RepoPath::new(format!("{dir}/package.json")) };
                    let pkg_text = self.program.snapshot.text(&pkg_path).map(AsRef::as_ref).unwrap_or("");
                    let sub_source = CommandSource {
                        path: pkg_path,
                        line: find_json_script_line(pkg_text, &script_name),
                        label: format!("script `{script_name}` (via {})", source.label),
                        raw_command: script_cmd.trim().to_owned(),
                    };
                    self.lower_shell_script(&script_cmd, &dir, seg.ignores_exit, false, &sub_source, depth + 1);
                }
            }
            if !expanded_any {
                self.out.unknowns.push(UnknownCommand {
                    source: source.clone(),
                    reason: format!("Referenced package script `{script_name}` in `{}` was not found in snapshot package.json", seg.raw),
                });
            }
            return;
        }

        // Unwrap runner prefixes (`pnpm exec`, `npx`, `yarn exec`, `bunx`, `npm exec --`, `./node_modules/.bin/`).
        let cmd_tokens = strip_runner_prefix(slice);
        if cmd_tokens.is_empty() {
            return;
        }
        let bin = cmd_tokens[0].rsplit('/').next().unwrap_or(cmd_tokens[0].as_str());

        if bin == "test-types" || bin == "@brillout/test-types" {
            let configs = discover_test_types_configs(self.program, wd);
            if configs.is_empty() {
                self.out.unknowns.push(UnknownCommand {
                    source: source.clone(),
                    reason: format!("`{}` discovered 0 `tsconfig.json` files under `{}`", seg.raw, if wd.is_empty() { "." } else { wd }),
                });
                return;
            }
            for tsconfig in configs {
                self.out.invocations.push(CiInvocation {
                    tsconfig,
                    build_mode: false,
                    cli_no_check: false,
                    ignores_exit: seg.ignores_exit,
                    bypass_reason: seg.bypass_reason.clone(),
                });
            }
            return;
        }

        if bin == "tsc" || bin == "tsgo" {
            self.lower_tsc_invocation(&cmd_tokens[1..], wd, seg, source);
            return;
        }

        // Unrecognized binary inside a typecheck script/step: report unknown rather than guessing!
        self.out.unknowns.push(UnknownCommand {
            source: source.clone(),
            reason: format!("Cannot statically resolve custom typecheck command `{}`", seg.raw),
        });
    }

    fn lower_tsc_invocation(&mut self, args: &[String], wd: &str, seg: &ShellSegment, source: &CommandSource) {
        let mut cli_no_check = false;
        let mut build_mode = false;
        let mut projects: Vec<String> = Vec::new();
        let mut i = 0;

        while i < args.len() {
            let arg = args[i].as_str();
            match arg {
                "-p" | "--project" => {
                    if let Some(p) = args.get(i + 1) {
                        projects.push(p.clone());
                        i += 2;
                        continue;
                    }
                }
                "-b" | "--build" => {
                    build_mode = true;
                }
                "--noCheck" => {
                    if args.get(i + 1).is_some_and(|v| v.eq_ignore_ascii_case("false")) {
                        cli_no_check = false;
                        i += 2;
                        continue;
                    }
                    cli_no_check = true;
                    if args.get(i + 1).is_some_and(|v| v.eq_ignore_ascii_case("true")) {
                        i += 2;
                        continue;
                    }
                }
                "--noCheck=true" => cli_no_check = true,
                "--noCheck=false" => cli_no_check = false,
                _ if arg.starts_with("--project=") => {
                    projects.push(arg["--project=".len()..].to_owned());
                }
                _ if arg.starts_with('-') => {
                    if matches!(
                        arg,
                        "--outDir" | "--outFile" | "--rootDir" | "--target" | "-t" | "--module" | "-m" | "--jsx" | "--tsBuildInfoFile"
                    ) {
                        i += 2;
                        continue;
                    }
                }
                _ if build_mode => {
                    projects.push(arg.to_owned());
                }
                _ => {}
            }
            i += 1;
        }

        let effective_bypass = if cli_no_check {
            Some("CLI passes `--noCheck`, disabling semantic typechecking".to_string())
        } else {
            seg.bypass_reason.clone()
        };

        if projects.is_empty() {
            if let Some(tsconfig) = resolve_tsconfig_arg(self.program, wd, "tsconfig.json") {
                self.out.invocations.push(CiInvocation {
                    tsconfig,
                    build_mode,
                    cli_no_check,
                    ignores_exit: seg.ignores_exit,
                    bypass_reason: effective_bypass,
                });
            } else {
                self.out.unknowns.push(UnknownCommand {
                    source: source.clone(),
                    reason: format!(
                        "`{}` targets default `tsconfig.json` under `{}` which does not exist in snapshot",
                        seg.raw,
                        if wd.is_empty() { "." } else { wd }
                    ),
                });
            }
            return;
        }

        for proj in projects {
            if let Some(tsconfig) = resolve_tsconfig_arg(self.program, wd, &proj) {
                self.out.invocations.push(CiInvocation {
                    tsconfig,
                    build_mode,
                    cli_no_check,
                    ignores_exit: seg.ignores_exit,
                    bypass_reason: effective_bypass.clone(),
                });
            } else {
                self.out.unknowns.push(UnknownCommand {
                    source: source.clone(),
                    reason: format!("`{}` references tsconfig `{proj}` which does not exist in snapshot", seg.raw),
                });
            }
        }
    }
}

fn join_logical_lines(script: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut buf = String::new();
    for line in script.lines() {
        let trimmed_end = line.trim_end();
        if let Some(prefix) = trimmed_end.strip_suffix('\\') {
            buf.push_str(prefix);
            buf.push(' ');
        } else {
            buf.push_str(line);
            out.push(std::mem::take(&mut buf));
        }
    }
    if !buf.trim().is_empty() {
        out.push(buf);
    }
    out
}

fn detect_dynamic_shell(line: &str) -> Option<String> {
    let trimmed = line.trim();
    if trimmed.contains("${{") {
        return Some(format!("GitHub Actions dynamic expression in `{trimmed}` cannot be statically resolved"));
    }
    if trimmed.contains("$(") || trimmed.contains('`') {
        return Some(format!("Command substitution in `{trimmed}` cannot be statically resolved"));
    }
    let first = trimmed.split_whitespace().next().unwrap_or("");
    if matches!(first, "eval" | "for" | "while" | "if" | "case" | "source" | ".") {
        return Some(format!("Dynamic shell construct `{first}` in `{trimmed}` cannot be statically resolved"));
    }
    if has_unquoted_or_expanded_var(trimmed) {
        return Some(format!("Runtime shell variable expansion in `{trimmed}` cannot be statically resolved"));
    }
    None
}

fn has_unquoted_or_expanded_var(line: &str) -> bool {
    let bytes = line.as_bytes();
    let mut in_single = false;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'\'' => in_single = !in_single,
            b'\\' if !in_single => {
                i += 2;
                continue;
            }
            b'$' if !in_single => {
                if let Some(&next) = bytes.get(i + 1)
                    && (next.is_ascii_alphabetic() || next == b'_' || next == b'{')
                {
                    return true;
                }
            }
            _ => {}
        }
        i += 1;
    }
    false
}

/// Splits one shell line into command segments connected by `&&`, `||`, and `;`,
/// annotating segments whose exit code is swallowed (e.g. `|| true`, `; true`, `! cmd`).
fn parse_shell_line(line: &str, default_ignores_exit: bool) -> Vec<ShellSegment> {
    let trimmed = line.trim();
    // Unwrap a single outer subshell `( ... ) || true` if present.
    if let Some((inner, group_ignore, group_reason)) = unwrap_outer_group(trimmed) {
        let mut segs = parse_shell_line(inner, default_ignores_exit || group_ignore);
        if group_ignore {
            for seg in &mut segs {
                seg.in_group_ignore = true;
                if seg.bypass_reason.is_none() {
                    seg.bypass_reason = group_reason.clone();
                }
            }
        }
        return segs;
    }

    let mut raw_parts: Vec<(String, ChainOp)> = Vec::new();
    let mut cur = String::new();
    let bytes = trimmed.as_bytes();
    let mut i = 0;
    let mut quote: Option<u8> = None;
    let mut paren_depth = 0usize;

    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = quote {
            cur.push(b as char);
            if b == b'\\' && q == b'"' && i + 1 < bytes.len() {
                i += 1;
                cur.push(bytes[i] as char);
            } else if b == q {
                quote = None;
            }
            i += 1;
            continue;
        }
        match b {
            b'\'' | b'"' => {
                quote = Some(b);
                cur.push(b as char);
                i += 1;
            }
            b'(' => {
                paren_depth += 1;
                cur.push('(');
                i += 1;
            }
            b')' => {
                paren_depth = paren_depth.saturating_sub(1);
                cur.push(')');
                i += 1;
            }
            b'&' if paren_depth == 0 && bytes.get(i + 1) == Some(&b'&') => {
                raw_parts.push((std::mem::take(&mut cur), ChainOp::And));
                i += 2;
            }
            b'|' if paren_depth == 0 && bytes.get(i + 1) == Some(&b'|') => {
                raw_parts.push((std::mem::take(&mut cur), ChainOp::Or));
                i += 2;
            }
            b';' if paren_depth == 0 => {
                raw_parts.push((std::mem::take(&mut cur), ChainOp::Semi));
                i += 1;
            }
            b'#' if paren_depth == 0 && cur.chars().last().is_none_or(char::is_whitespace) => {
                break;
            }
            _ => {
                cur.push(b as char);
                i += 1;
            }
        }
    }
    if !cur.trim().is_empty() {
        raw_parts.push((cur, ChainOp::None));
    }

    let mut out = Vec::new();
    for idx in 0..raw_parts.len() {
        let (part_raw, op) = &raw_parts[idx];
        let mut tokens = split_shell_words(part_raw);
        if tokens.is_empty() {
            continue;
        }
        // Skip pure exit-swallowing RHS tokens like `true`, `:`, `exit 0` after `||` or `;`.
        if idx > 0 && matches!(raw_parts[idx - 1].1, ChainOp::Or | ChainOp::Semi) && is_exit_swallow_rhs(&tokens) {
            continue;
        }

        let mut ignores_exit = default_ignores_exit;
        let mut bypass_reason = None;

        if tokens.first().map(String::as_str) == Some("!") {
            tokens.remove(0);
            ignores_exit = true;
            bypass_reason = Some("leading `!` negates non-zero exit status".to_string());
        }

        // Check if any following `|| true` / `|| :` / `|| exit 0` / `; true` swallows this segment's exit.
        if *op == ChainOp::Or
            && let Some((next_raw, _)) = raw_parts.get(idx + 1)
        {
            let next_tokens = split_shell_words(next_raw);
            if is_exit_swallow_rhs(&next_tokens) {
                ignores_exit = true;
                bypass_reason = Some(format!("trailing `|| {}` swallows typecheck exit code", next_raw.trim()));
            }
        }
        if *op == ChainOp::Semi && idx + 1 < raw_parts.len() {
            ignores_exit = true;
            bypass_reason = Some("semicolon `;` discards preceding typecheck exit code".to_string());
        }
        // In shell `a && b || true`, `|| true` catches failure of both `a` and `b`.
        if !ignores_exit && *op == ChainOp::And {
            for j in (idx + 1)..raw_parts.len() {
                match raw_parts[j].1 {
                    ChainOp::And => continue,
                    ChainOp::Or => {
                        if let Some((rhs, _)) = raw_parts.get(j + 1)
                            && is_exit_swallow_rhs(&split_shell_words(rhs))
                        {
                            ignores_exit = true;
                            bypass_reason = Some(format!("chained `|| {}` swallows typecheck exit code", rhs.trim()));
                        }
                        break;
                    }
                    ChainOp::Semi => {
                        if j + 1 < raw_parts.len() {
                            ignores_exit = true;
                            bypass_reason = Some("semicolon `;` discards preceding typecheck exit code".to_string());
                        }
                        break;
                    }
                    ChainOp::None => break,
                }
            }
        }

        out.push(ShellSegment { tokens, raw: part_raw.trim().to_owned(), ignores_exit, bypass_reason, in_group_ignore: false });
    }
    out
}

fn unwrap_outer_group(line: &str) -> Option<(&str, bool, Option<String>)> {
    if !line.starts_with('(') {
        return None;
    }
    let bytes = line.as_bytes();
    let mut depth = 0usize;
    let mut close_idx = None;
    for (i, &b) in bytes.iter().enumerate() {
        if b == b'(' {
            depth += 1;
        } else if b == b')' {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                close_idx = Some(i);
                break;
            }
        }
    }
    let close = close_idx?;
    let inner = line[1..close].trim();
    let rest = line[close + 1..].trim();
    if rest.is_empty() {
        return Some((inner, false, None));
    }
    if let Some(rhs) = rest.strip_prefix("||").map(str::trim)
        && is_exit_swallow_rhs(&split_shell_words(rhs))
    {
        return Some((inner, true, Some(format!("trailing `|| {rhs}` swallows group exit code"))));
    }
    None
}

fn is_exit_swallow_rhs(tokens: &[String]) -> bool {
    match tokens.first().map(String::as_str) {
        Some("true" | ":" | "echo") => true,
        Some("exit") => tokens.get(1).is_none_or(|c| c == "0"),
        _ => false,
    }
}

fn split_shell_words(input: &str) -> Vec<String> {
    let mut words = Vec::new();
    let mut cur = String::new();
    let mut in_word = false;
    let mut quote: Option<char> = None;
    let mut chars = input.chars().peekable();
    while let Some(c) = chars.next() {
        if let Some(q) = quote {
            if c == '\\'
                && q == '"'
                && let Some(next) = chars.next()
            {
                cur.push(next);
            } else if c == q {
                quote = None;
            } else {
                cur.push(c);
            }
            continue;
        }
        match c {
            '\'' | '"' => {
                quote = Some(c);
                in_word = true;
            }
            '\\' => {
                if let Some(next) = chars.next() {
                    cur.push(next);
                    in_word = true;
                }
            }
            c if c.is_whitespace() => {
                if in_word {
                    words.push(std::mem::take(&mut cur));
                    in_word = false;
                }
            }
            _ => {
                cur.push(c);
                in_word = true;
            }
        }
    }
    if in_word {
        words.push(cur);
    }
    words
}

fn is_env_assignment(token: &str) -> bool {
    let Some((key, _)) = token.split_once('=') else { return false };
    !key.is_empty() && key.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

fn is_benign_setup_command(tokens: &[String]) -> bool {
    let Some(first) = tokens.first().map(String::as_str) else { return false };
    if matches!(first, "echo" | "printf" | "true" | ":" | "mkdir" | "export" | "corepack") {
        return true;
    }
    matches!(first, "pnpm" | "npm" | "yarn" | "bun")
        && tokens.get(1).is_some_and(|sub| matches!(sub.as_str(), "install" | "ci" | "i" | "fetch" | "store"))
}

fn strip_runner_prefix(tokens: &[String]) -> &[String] {
    match tokens.first().map(String::as_str) {
        Some("npx" | "bunx") => {
            let mut i = 1;
            while i < tokens.len() && (tokens[i].starts_with('-') || tokens[i] == "--") {
                if tokens[i] == "--" {
                    i += 1;
                    break;
                }
                i += 1;
            }
            &tokens[i..]
        }
        Some("pnpm" | "yarn" | "npm" | "bun") if tokens.get(1).map(String::as_str) == Some("exec") => {
            let mut i = 2;
            if tokens.get(i).map(String::as_str) == Some("--") {
                i += 1;
            }
            &tokens[i..]
        }
        Some("pnpm" | "yarn") if tokens.get(1).is_some_and(|t| matches!(t.as_str(), "tsc" | "tsgo" | "test-types")) => &tokens[1..],
        _ => tokens,
    }
}

fn parse_package_script_call(program: &Program, tokens: &[String], wd: &str) -> Option<(Vec<String>, String)> {
    let pm = tokens.first()?.as_str();
    if !matches!(pm, "pnpm" | "npm" | "yarn" | "bun") {
        return None;
    }
    let mut i = 1;
    let mut target_dir: Option<String> = None;
    let mut recursive = false;
    let mut filter_pkg: Option<String> = None;

    while i < tokens.len() {
        match tokens[i].as_str() {
            "-r" | "--recursive" | "--workspaces" | "-ws" => {
                recursive = true;
                i += 1;
            }
            "-C" | "--dir" | "--prefix" => {
                if let Some(d) = tokens.get(i + 1) {
                    target_dir = workspace::join(wd, d);
                }
                i += 2;
            }
            "--filter" | "-F" | "--workspace" | "-w" => {
                if let Some(f) = tokens.get(i + 1) {
                    filter_pkg = Some(f.clone());
                }
                i += 2;
            }
            "--silent" | "-s" | "--if-present" => {
                i += 1;
            }
            _ => break,
        }
    }

    let sub = tokens.get(i)?.as_str();
    let script_name = if sub == "run" {
        tokens.get(i + 1)?.clone()
    } else if matches!(sub, "exec" | "dlx" | "install" | "add" | "ci" | "i" | "tsc" | "tsgo" | "test-types") {
        return None;
    } else if matches!(pm, "pnpm" | "yarn" | "bun") {
        // Shorthand `pnpm test:types` only when it matches an existing package.json script.
        let check_dir = target_dir.as_deref().unwrap_or(wd);
        if lookup_package_script(program, check_dir, sub).is_some() || recursive || filter_pkg.is_some() {
            sub.to_owned()
        } else {
            return None;
        }
    } else {
        return None;
    };

    let dirs = if recursive {
        program.workspace.packages.iter().filter(|p| p.manifest["scripts"][&script_name].is_string()).map(|p| p.dir.clone()).collect()
    } else if let Some(filter) = filter_pkg {
        program
            .workspace
            .packages
            .iter()
            .filter(|p| p.name.as_deref() == Some(filter.as_str()) || p.dir == filter.trim_start_matches("./"))
            .map(|p| p.dir.clone())
            .collect()
    } else {
        vec![target_dir.unwrap_or_else(|| wd.to_owned())]
    };

    Some((dirs, script_name))
}

fn lookup_package_script(program: &Program, dir: &str, script_name: &str) -> Option<String> {
    program
        .workspace
        .packages
        .iter()
        .find(|p| p.dir == dir)
        .and_then(|p| p.manifest["scripts"][script_name].as_str())
        .map(ToOwned::to_owned)
}

/// `@brillout/test-types` discovers `**/tsconfig.json` only (never `tsconfig.*.json`).
fn discover_test_types_configs(program: &Program, wd: &str) -> Vec<RepoPath> {
    program.snapshot.paths().iter().filter(|p| p.file_name() == "tsconfig.json" && (wd.is_empty() || p.is_under(wd))).cloned().collect()
}

fn resolve_tsconfig_arg(program: &Program, wd: &str, arg: &str) -> Option<RepoPath> {
    let joined = workspace::join(wd, arg)?;
    let direct = RepoPath::new(&joined);
    if program.snapshot.paths().contains(&direct) {
        return Some(direct);
    }
    let as_dir = if joined.is_empty() { RepoPath::new("tsconfig.json") } else { RepoPath::new(format!("{joined}/tsconfig.json")) };
    if program.snapshot.paths().contains(&as_dir) {
        return Some(as_dir);
    }
    None
}

fn find_json_script_line(text: &str, script_name: &str) -> u32 {
    let needle = format!("\"{script_name}\"");
    for (idx, line) in text.lines().enumerate() {
        if line.contains(&needle) {
            return (idx + 1) as u32;
        }
    }
    1
}

fn find_yaml_run_line(text: &str, run_cmd: &str) -> u32 {
    let first_line = run_cmd.lines().find(|l| !l.trim().is_empty()).unwrap_or(run_cmd).trim();
    if !first_line.is_empty() {
        for (idx, line) in text.lines().enumerate() {
            if line.contains(first_line) {
                return (idx + 1) as u32;
            }
        }
    }
    1
}

// ---------------------------------------------------------------------------
// 2. Program Inspection, Membership & Mutant Proving
// ---------------------------------------------------------------------------

fn compute_effective_ci_coverage(program: &Program) -> BTreeMap<RepoPath, Vec<RepoPath>> {
    let discovery = discover_ci_plan(program);
    let mut coverage: BTreeMap<RepoPath, Vec<RepoPath>> = BTreeMap::new();
    let mut inspected: BTreeMap<RepoPath, ProjectInfo> = BTreeMap::new();
    let mut queue: Vec<(RepoPath, bool, bool)> = Vec::new();
    let mut visited = BTreeSet::new();

    for inv in &discovery.invocations {
        if inv.ignores_exit || inv.cli_no_check {
            continue;
        }
        queue.push((inv.tsconfig.clone(), inv.build_mode, false));
    }

    let mut runs = 0usize;
    while let Some((cfg, build_mode, _)) = queue.pop() {
        if runs >= MAX_COMPILER_RUNS || !visited.insert((cfg.clone(), build_mode)) {
            continue;
        }
        let info = if let Some(cached) = inspected.get(&cfg) {
            cached.clone()
        } else {
            runs += 1;
            match inspect_tsconfig(program, &cfg, CheckOverride::RespectConfig) {
                Ok(info) => {
                    inspected.insert(cfg.clone(), info.clone());
                    info
                }
                Err(_) => continue,
            }
        };
        if info.valid && !info.no_check {
            for file in &info.included_files {
                if is_checkable_ts_path(file) {
                    let list = coverage.entry(file.clone()).or_default();
                    if !list.contains(&cfg) {
                        list.push(cfg.clone());
                    }
                }
            }
        }
        if build_mode {
            for reference in &info.references {
                queue.push((reference.clone(), true, false));
            }
        }
    }
    coverage
}

fn evaluate_plan(head: &Program, discovery: CiDiscovery, base_coverage: Option<&BTreeMap<RepoPath, Vec<RepoPath>>>) -> EvaluatedRepo {
    let declared_configs: Vec<RepoPath> = head.snapshot.paths().iter().filter(|p| tsconfig::is_root(p)).cloned().collect();

    let mut projects: BTreeMap<RepoPath, ProjectInfo> = BTreeMap::new();
    let mut ci_selected = BTreeSet::new();
    let mut effective_ci = BTreeSet::new();
    let mut bypassed_ci: BTreeMap<RepoPath, String> = BTreeMap::new();
    let mut extra_unknowns = Vec::new();
    let mut compiler_runs = 0usize;

    // 1. Inspect all CI-selected tsconfigs (expanding `-b` project references transitively).
    let mut ci_queue: Vec<(RepoPath, bool, bool, bool, Option<String>)> = discovery
        .invocations
        .iter()
        .map(|inv| (inv.tsconfig.clone(), inv.build_mode, inv.cli_no_check, inv.ignores_exit, inv.bypass_reason.clone()))
        .collect();
    let mut expanded_build = BTreeSet::new();

    while let Some((cfg, build_mode, cli_no_check, ignores_exit, bypass_reason)) = ci_queue.pop() {
        ci_selected.insert(cfg.clone());
        if !projects.contains_key(&cfg) {
            if compiler_runs >= MAX_COMPILER_RUNS {
                extra_unknowns.push(format!("Compiler build budget ({MAX_COMPILER_RUNS}) exhausted before inspecting `{cfg}`"));
                continue;
            }
            compiler_runs += 1;
            match inspect_tsconfig(head, &cfg, CheckOverride::RespectConfig) {
                Ok(info) => {
                    projects.insert(cfg.clone(), info);
                }
                Err(err) => {
                    extra_unknowns.push(format!("Failed to construct program for `{cfg}`: {err}"));
                    continue;
                }
            }
        }
        let info = &projects[&cfg];
        if !info.valid {
            extra_unknowns.push(format!("CI tsconfig `{cfg}` failed to parse: {}", info.error.as_deref().unwrap_or("invalid config")));
            continue;
        }
        let effective = !ignores_exit && !cli_no_check && !info.no_check;
        if effective {
            effective_ci.insert(cfg.clone());
            bypassed_ci.remove(&cfg);
        } else if !effective_ci.contains(&cfg) {
            let reason = if cli_no_check {
                "CLI passes `--noCheck`, disabling semantic typechecking".to_string()
            } else if info.no_check {
                "`compilerOptions.noCheck` disables semantic typechecking".to_string()
            } else {
                bypass_reason.clone().unwrap_or_else(|| "CI command ignores typecheck exit status".to_string())
            };
            bypassed_ci.entry(cfg.clone()).or_insert(reason);
        }

        if build_mode && expanded_build.insert(cfg.clone()) {
            for reference in info.references.clone() {
                ci_queue.push((reference, true, cli_no_check, ignores_exit, bypass_reason.clone()));
            }
        }
    }

    // If any command in the CI plan is dynamic/unresolvable, stop before fabricating coverage claims.
    if !discovery.unknowns.is_empty() {
        return EvaluatedRepo {
            discovery,
            declared_configs,
            projects,
            ci_selected,
            effective_ci,
            bypassed_ci,
            effective_ci_files: BTreeMap::new(),
            witnesses: Vec::new(),
            cover: Vec::new(),
            extra_unknowns,
            compiler_runs,
        };
    }

    // 2. Inspect remaining declared sibling `tsconfig*.json` configs.
    for cfg in &declared_configs {
        if projects.contains_key(cfg) {
            continue;
        }
        if compiler_runs >= MAX_COMPILER_RUNS {
            extra_unknowns.push(format!("Compiler build budget ({MAX_COMPILER_RUNS}) exhausted before inspecting `{cfg}`"));
            break;
        }
        compiler_runs += 1;
        if let Ok(info) = inspect_tsconfig(head, cfg, CheckOverride::RespectConfig) {
            projects.insert(cfg.clone(), info);
        }
    }

    // 3. Build effective CI file membership map.
    let mut effective_ci_files: BTreeMap<RepoPath, Vec<RepoPath>> = BTreeMap::new();
    for cfg in &effective_ci {
        if let Some(info) = projects.get(cfg) {
            for file in &info.included_files {
                if is_checkable_ts_path(file) {
                    effective_ci_files.entry(file.clone()).or_default().push(cfg.clone());
                }
            }
        }
    }

    // 4. Find candidate files covered by at least one valid declared tsconfig, but NOT by effective CI.
    let mut sibling_coverers: BTreeMap<RepoPath, Vec<RepoPath>> = BTreeMap::new();
    for (cfg, info) in &projects {
        if !info.valid {
            continue;
        }
        for file in &info.included_files {
            if !is_checkable_ts_path(file) || effective_ci_files.contains_key(file) {
                continue;
            }
            if head.file(file).is_some_and(|id| head.files[id].kind == FileKind::Generated) {
                continue;
            }
            sibling_coverers.entry(file.clone()).or_default().push(cfg.clone());
        }
    }

    let mut blind_candidates: Vec<(RepoPath, Vec<RepoPath>)> = sibling_coverers.into_iter().collect();
    blind_candidates.sort_by(|(a, _), (b, _)| {
        let a_test = head.file(a).is_some_and(|id| head.files[id].kind == FileKind::Test);
        let b_test = head.file(b).is_some_and(|id| head.files[id].kind == FileKind::Test);
        b_test.cmp(&a_test).then_with(|| a.cmp(b))
    });
    blind_candidates.truncate(MAX_WITNESSES);

    // 5. Inject and verify semantic type-error overlays for each candidate blind file.
    let mut witnesses = Vec::new();
    for (file, coverers) in blind_candidates {
        let Some(source) = head.snapshot.text(&file) else { continue };
        let mutants = generate_mutants(&file, source);
        if mutants.is_empty() {
            continue;
        }
        let Some(primary_cfg) = coverers.first() else { continue };
        if compiler_runs >= MAX_COMPILER_RUNS {
            extra_unknowns.push(format!("Compiler build budget ({MAX_COMPILER_RUNS}) exhausted before probing `{file}`"));
            break;
        }
        let check_mode = if projects[primary_cfg].no_check { CheckOverride::ForceCheck } else { CheckOverride::RespectConfig };
        compiler_runs += 1;
        let Ok(unmodified) = check_file_in_tsconfig(head, primary_cfg, &file, check_mode) else { continue };
        if !unmodified.file_included || unmodified.has_syntax_error {
            continue;
        }

        for mutant in mutants {
            if !unmodified.diagnostics_on_line(mutant.line).is_empty() {
                continue;
            }
            if compiler_runs >= MAX_COMPILER_RUNS {
                extra_unknowns.push(format!("Compiler build budget ({MAX_COMPILER_RUNS}) exhausted while probing `{file}`"));
                break;
            }
            compiler_runs += 1;
            let Ok(mutated_check) = check_tsconfig_overlay(head, primary_cfg, &file, &mutant.mutated_source, check_mode) else {
                continue;
            };
            if !mutated_check.file_included || mutated_check.has_syntax_error {
                continue;
            }
            let sem_diags = mutated_check.semantic_diagnostics_on_line(mutant.line);
            let Some(primary_diag) = sem_diags.into_iter().next() else { continue };

            // Prove 0 effective CI programs reject this exact mutated overlay.
            let mut caught_by_ci = false;
            for ci_cfg in &effective_ci {
                let ci_includes = projects.get(ci_cfg).is_some_and(|p| p.included_files.contains(&file));
                if !ci_includes && effective_ci.len() > 8 {
                    continue;
                }
                if compiler_runs >= MAX_COMPILER_RUNS {
                    break;
                }
                compiler_runs += 1;
                if let Ok(ci_check) = check_tsconfig_overlay(head, ci_cfg, &file, &mutant.mutated_source, CheckOverride::RespectConfig)
                    && ci_check.file_included
                    && !ci_check.no_check
                    && !ci_check.semantic_diagnostics_on_line(mutant.line).is_empty()
                {
                    caught_by_ci = true;
                    break;
                }
            }
            if caught_by_ci {
                break;
            }

            // Record every declared tsconfig covering this file that catches this exact mutant.
            let mut catching_configs = BTreeSet::new();
            catching_configs.insert(primary_cfg.clone());
            for other_cfg in coverers.iter().skip(1) {
                if compiler_runs >= MAX_COMPILER_RUNS {
                    break;
                }
                let mode = if projects[other_cfg].no_check { CheckOverride::ForceCheck } else { CheckOverride::RespectConfig };
                compiler_runs += 1;
                if let Ok(other_check) = check_tsconfig_overlay(head, other_cfg, &file, &mutant.mutated_source, mode)
                    && other_check.file_included
                    && !other_check.has_syntax_error
                    && !other_check.semantic_diagnostics_on_line(mutant.line).is_empty()
                {
                    catching_configs.insert(other_cfg.clone());
                }
            }

            let base_ci_programs = base_coverage.and_then(|m| m.get(&file)).cloned().unwrap_or_default();
            let regression_from_base = !base_ci_programs.is_empty();
            witnesses.push(BlindWitness {
                path: file.clone(),
                mutant,
                primary_sibling: primary_cfg.clone(),
                primary_diag,
                catching_configs,
                regression_from_base,
                base_ci_programs,
            });
            break;
        }
    }

    // 6. Solve minimal set cover of declared tsconfig*.json invocations.
    let cover = solve_minimal_cover(head, &projects, &witnesses, &mut compiler_runs);

    EvaluatedRepo {
        discovery,
        declared_configs,
        projects,
        ci_selected,
        effective_ci,
        bypassed_ci,
        effective_ci_files,
        witnesses,
        cover,
        extra_unknowns,
        compiler_runs,
    }
}

// ---------------------------------------------------------------------------
// 3. Minimal Set-Cover Solver
// ---------------------------------------------------------------------------

struct CoverCandidate {
    tsconfig: RepoPath,
    command: String,
    mask: u64,
    unmodified_diags: usize,
    needs_no_check_false: bool,
}

fn solve_minimal_cover(
    head: &Program,
    projects: &BTreeMap<RepoPath, ProjectInfo>,
    witnesses: &[BlindWitness],
    compiler_runs: &mut usize,
) -> Vec<CoverItem> {
    if witnesses.is_empty() {
        return Vec::new();
    }
    let count = witnesses.len().min(64);
    let mut masks: BTreeMap<RepoPath, u64> = BTreeMap::new();
    for (idx, w) in witnesses.iter().take(count).enumerate() {
        for cfg in &w.catching_configs {
            *masks.entry(cfg.clone()).or_insert(0) |= 1u64 << idx;
        }
    }

    let mut candidates: Vec<CoverCandidate> = masks
        .into_iter()
        .map(|(tsconfig, mask)| {
            let needs_no_check_false = projects.get(&tsconfig).is_some_and(|p| p.no_check);
            let command = if needs_no_check_false {
                format!("tsc --noEmit --noCheck false -p {tsconfig}")
            } else {
                format!("tsc --noEmit -p {tsconfig}")
            };
            let unmodified_diags = if *compiler_runs < MAX_COMPILER_RUNS {
                *compiler_runs += 1;
                count_project_diagnostics(head, &tsconfig).unwrap_or(0)
            } else {
                0
            };
            CoverCandidate { tsconfig, command, mask, unmodified_diags, needs_no_check_false }
        })
        .collect();

    // Remove strictly dominated candidates before exact search.
    let dominated: Vec<bool> = (0..candidates.len())
        .map(|i| {
            candidates.iter().enumerate().any(|(j, other)| {
                i != j
                    && (candidates[i].mask & other.mask) == candidates[i].mask
                    && (other.mask != candidates[i].mask
                        || (other.unmodified_diags, other.command.len(), &other.tsconfig)
                            < (candidates[i].unmodified_diags, candidates[i].command.len(), &candidates[i].tsconfig))
            })
        })
        .collect();
    candidates = candidates.into_iter().zip(dominated).filter(|(_, dom)| !*dom).map(|(c, _)| c).collect();

    let target_mask = candidates.iter().fold(0u64, |acc, c| acc | c.mask);
    if target_mask == 0 {
        return Vec::new();
    }

    let chosen_indices = if candidates.len() <= MAX_EXACT_COVER_CANDIDATES {
        exact_min_cover(&candidates, target_mask)
    } else {
        greedy_min_cover(&candidates, target_mask)
    };

    let mut items: Vec<CoverItem> = chosen_indices
        .into_iter()
        .map(|idx| {
            let c = &candidates[idx];
            let covers = (0..count).filter(|bit| (c.mask & (1u64 << bit)) != 0).map(|bit| witnesses[bit].path.clone()).collect();
            CoverItem {
                tsconfig: c.tsconfig.clone(),
                command: c.command.clone(),
                covers,
                unmodified_diags: c.unmodified_diags,
                needs_no_check_false: c.needs_no_check_false,
            }
        })
        .collect();
    items.sort_by(|a, b| a.tsconfig.cmp(&b.tsconfig));
    items
}

fn exact_min_cover(candidates: &[CoverCandidate], target_mask: u64) -> Vec<usize> {
    let n = candidates.len();
    let total = 1usize << n;
    let mut best: Option<(usize, usize, usize, Vec<usize>)> = None;

    for bits in 1..total {
        let card = bits.count_ones() as usize;
        if best.as_ref().is_some_and(|b| card > b.0) {
            continue;
        }
        let mut mask = 0u64;
        let mut diags = 0usize;
        let mut cmd_len = 0usize;
        let mut indices = Vec::with_capacity(card);
        for (i, cand) in candidates.iter().enumerate() {
            if (bits & (1usize << i)) != 0 {
                mask |= cand.mask;
                diags = diags.saturating_add(cand.unmodified_diags);
                cmd_len += cand.command.len();
                indices.push(i);
            }
        }
        if mask != target_mask {
            continue;
        }
        let replace = match &best {
            None => true,
            Some((b_card, b_diags, b_len, b_idx)) => (card, diags, cmd_len, &indices) < (*b_card, *b_diags, *b_len, b_idx),
        };
        if replace {
            best = Some((card, diags, cmd_len, indices));
        }
    }
    best.map(|b| b.3).unwrap_or_default()
}

fn greedy_min_cover(candidates: &[CoverCandidate], target_mask: u64) -> Vec<usize> {
    let mut remaining = target_mask;
    let mut chosen = Vec::new();
    let mut used = vec![false; candidates.len()];
    while remaining != 0 {
        let best = (0..candidates.len()).filter(|&i| !used[i] && (candidates[i].mask & remaining) != 0).min_by_key(|&i| {
            let gain = (candidates[i].mask & remaining).count_ones();
            (std::cmp::Reverse(gain), candidates[i].unmodified_diags, candidates[i].command.len(), &candidates[i].tsconfig)
        });
        let Some(idx) = best else { break };
        used[idx] = true;
        remaining &= !candidates[idx].mask;
        chosen.push(idx);
    }
    chosen
}

// ---------------------------------------------------------------------------
// 4. StudyCase Assembly
// ---------------------------------------------------------------------------

fn build_study_case(
    head: &Program,
    has_base: bool,
    eval: &EvaluatedRepo,
    base_coverage: Option<&BTreeMap<RepoPath, Vec<RepoPath>>>,
) -> StudyCase {
    let current_cmd = eval.discovery.sources.iter().map(|s| s.raw_command.as_str()).collect::<Vec<_>>().join(" && ");

    let has_unknowns = !eval.discovery.unknowns.is_empty() || !eval.extra_unknowns.is_empty();
    let status = if has_unknowns {
        StudyStatus::Unknown
    } else if !eval.witnesses.is_empty() {
        StudyStatus::Witness
    } else {
        StudyStatus::ExhaustiveWithinScope
    };

    let regression_count = eval.witnesses.iter().filter(|w| w.regression_from_base).count();
    let cover_cmd = synthesize_cover_command(&current_cmd, eval);
    let primary_diag_code = eval.witnesses.first().map(|w| format!("TS{}", w.primary_diag.code));

    let title = match status {
        StudyStatus::Unknown => "CI typecheck observability (unresolvable command)".to_string(),
        StudyStatus::Witness if regression_count > 0 => "CI typecheck blind-spot regression".to_string(),
        StudyStatus::Witness => "CI typecheck blind spot across declared tsconfigs".to_string(),
        StudyStatus::ExhaustiveWithinScope => "CI typecheck observability across declared tsconfigs".to_string(),
    };

    let headline = match status {
        StudyStatus::Unknown => eval
            .discovery
            .unknowns
            .first()
            .map(|u| u.reason.clone())
            .or_else(|| eval.extra_unknowns.first().cloned())
            .unwrap_or_else(|| "CI typecheck command could not be statically resolved.".to_string()),
        StudyStatus::Witness => {
            let w0 = &eval.witnesses[0];
            let n_blind = eval.witnesses.len();
            let n_eff = eval.effective_ci.len();
            let file_word = if n_blind == 1 { "file" } else { "files" };
            let prog_word = if n_eff == 1 { "program" } else { "programs" };
            if regression_count > 0 {
                format!(
                    "{regression_count} {file_word} became blind to CI since base: 0 of {n_eff} effective CI {prog_word} reject injected TS{} in `{}` (caught by `{}`)",
                    w0.primary_diag.code, w0.path, w0.primary_sibling
                )
            } else {
                format!(
                    "{n_blind} {file_word} blind to CI: 0 of {n_eff} effective CI {prog_word} reject injected TS{} in `{}` (caught by `{}`)",
                    w0.primary_diag.code, w0.path, w0.primary_sibling
                )
            }
        }
        StudyStatus::ExhaustiveWithinScope => format!(
            "All {} declared tsconfig TypeScript files are observed by {} effective CI program(s) (0 blind witnesses)",
            eval.effective_ci_files.len(),
            eval.effective_ci.len()
        ),
    };

    let ci_programs_metric = if eval.bypassed_ci.is_empty() {
        eval.effective_ci.len().to_string()
    } else {
        format!("{} effective ({} bypassed)", eval.effective_ci.len(), eval.bypassed_ci.len())
    };
    let mut summary_metrics = vec![
        ("CI programs".to_string(), ci_programs_metric),
        ("Blind files".to_string(), eval.witnesses.len().to_string()),
        ("Cover added".to_string(), eval.cover.len().to_string()),
        (
            "Mutant diagnostic".to_string(),
            match status {
                StudyStatus::Witness => primary_diag_code.unwrap_or_else(|| "TS2322".to_string()),
                StudyStatus::ExhaustiveWithinScope => "none".to_string(),
                StudyStatus::Unknown => "unproven".to_string(),
            },
        ),
    ];
    if has_base && regression_count > 0 {
        summary_metrics.push(("Regressions".to_string(), regression_count.to_string()));
    }

    let sites = build_sites(head, eval);
    let source_digests = build_source_digests(head, eval);
    let observations = build_observations(eval, base_coverage, &cover_cmd);
    let alternatives = build_alternatives(status, &current_cmd, &cover_cmd, eval);
    let interactive = build_interactive_json(&current_cmd, &cover_cmd, eval);

    let input = match status {
        StudyStatus::Witness => {
            let w = &eval.witnesses[0];
            format!("{}:{} ({})", w.path, w.mutant.line, w.mutant.description)
        }
        StudyStatus::ExhaustiveWithinScope => current_cmd.clone(),
        StudyStatus::Unknown => eval.discovery.unknowns.first().map(|u| u.source.raw_command.clone()).unwrap_or(current_cmd),
    };

    let unknown_reason = if has_unknowns {
        let mut reasons: Vec<String> = eval.discovery.unknowns.iter().map(|u| u.reason.clone()).collect();
        reasons.extend(eval.extra_unknowns.iter().cloned());
        Some(reasons.join("; "))
    } else {
        None
    };

    let assumptions = vec![
        "Offline TypeScript program construction uses snapshot files, declared tsconfig*.json configs, and relative extends/references without executing repository scripts.".to_string(),
        "A file counts as observed only when an effective CI-selected tsconfig includes it (directly or via import) without `--noCheck` or swallowed exit status.".to_string(),
        "Mutant witnesses require 0 unmodified diagnostics on the mutated line and a new semantic type diagnostic on that exact line under a declared sibling tsconfig.".to_string(),
    ];

    let scope = format!(
        "static CI discovery · {} declared tsconfig(s) · {} compiler run(s) (cap {MAX_COMPILER_RUNS})",
        eval.declared_configs.len(),
        eval.compiler_runs
    );
    let coverage = match status {
        StudyStatus::Unknown => "incomplete: unresolved dynamic or invalid CI command prevents a full coverage claim".to_string(),
        StudyStatus::Witness => format!(
            "verified {} blind witness(es) across {} effective CI program(s) and {} declared tsconfig(s)",
            eval.witnesses.len(),
            eval.effective_ci.len(),
            eval.declared_configs.len()
        ),
        StudyStatus::ExhaustiveWithinScope => format!(
            "exhaustive over {} declared tsconfig(s) and {} observed TypeScript file(s)",
            eval.declared_configs.len(),
            eval.effective_ci_files.len()
        ),
    };

    StudyCase {
        study: "ci".to_string(),
        id: "ci:typecheck-observability".to_string(),
        title,
        headline,
        status,
        scope,
        assumptions,
        source_digests,
        sites,
        summary_metrics,
        input,
        observations,
        alternatives,
        interactive: Some(interactive),
        coverage,
        unknown_reason,
    }
}

fn synthesize_cover_command(current_cmd: &str, eval: &EvaluatedRepo) -> String {
    if eval.cover.is_empty() {
        return current_cmd.to_owned();
    }
    let added: Vec<&str> = eval.cover.iter().map(|c| c.command.as_str()).collect();
    if eval.effective_ci.is_empty() && !eval.bypassed_ci.is_empty() {
        return added.join(" && ");
    }
    if current_cmd.is_empty() {
        return added.join(" && ");
    }
    format!("{current_cmd} && {}", added.join(" && "))
}

fn build_sites(head: &Program, eval: &EvaluatedRepo) -> Vec<StudySite> {
    let mut sites = Vec::new();
    for w in eval.witnesses.iter().take(8) {
        let label = if w.regression_from_base {
            format!("regression: blind to CI in head (was covered in base; caught by {})", w.primary_sibling)
        } else {
            format!("blind to CI (caught by {})", w.primary_sibling)
        };
        sites.push(StudySite {
            path: w.path.as_str().to_owned(),
            line: w.mutant.line,
            column: w.mutant.column,
            label,
            excerpt: if w.mutant.before_excerpt.is_empty() { w.mutant.after_excerpt.clone() } else { w.mutant.before_excerpt.clone() },
        });
    }
    for src in eval.discovery.sources.iter().take(4) {
        sites.push(StudySite {
            path: src.path.as_str().to_owned(),
            line: src.line,
            column: 1,
            label: src.label.clone(),
            excerpt: src.raw_command.clone(),
        });
    }
    for item in eval.cover.iter().take(4) {
        let excerpt = head
            .snapshot
            .text(&item.tsconfig)
            .and_then(|t| t.lines().take(3).map(str::trim).collect::<Vec<_>>().join(" ").into())
            .unwrap_or_default();
        sites.push(StudySite {
            path: item.tsconfig.as_str().to_owned(),
            line: 1,
            column: 1,
            label: format!("cover tsconfig ({} blind file(s))", item.covers.len()),
            excerpt,
        });
    }
    sites
}

fn build_source_digests(head: &Program, eval: &EvaluatedRepo) -> Vec<(String, String)> {
    let mut paths = BTreeSet::new();
    for s in &eval.discovery.sources {
        paths.insert(s.path.clone());
    }
    for cfg in &eval.declared_configs {
        paths.insert(cfg.clone());
    }
    for w in &eval.witnesses {
        paths.insert(w.path.clone());
    }
    paths
        .into_iter()
        .filter_map(|p| {
            let text = head.snapshot.text(&p)?;
            Some((p.as_str().to_owned(), format!("xxh3:{:032x}", xxh3_128(text.as_bytes()))))
        })
        .collect()
}

fn build_observations(eval: &EvaluatedRepo, base_coverage: Option<&BTreeMap<RepoPath, Vec<RepoPath>>>, cover_cmd: &str) -> Vec<String> {
    let mut obs = Vec::new();
    for src in &eval.discovery.sources {
        obs.push(format!("Discovered CI typecheck command `{}` in `{}`:{}.", src.raw_command, src.path, src.line));
    }
    if !eval.ci_selected.is_empty() {
        let names: Vec<&str> = eval.ci_selected.iter().map(RepoPath::as_str).collect();
        obs.push(format!("CI command selected {} tsconfig(s): {}.", names.len(), names.join(", ")));
    }
    for (cfg, reason) in &eval.bypassed_ci {
        obs.push(format!("CI invocation of `{cfg}` is bypassed: {reason}."));
    }
    for u in &eval.discovery.unknowns {
        obs.push(format!("Unresolved command in `{}`:{}: {}.", u.source.path, u.source.line, u.reason));
    }
    for w in &eval.witnesses {
        obs.push(format!(
            "Mutated `{}`:{} ({}) -> `{}` reports TS{} ({}), while 0 of {} effective CI program(s) reject it.",
            w.path,
            w.mutant.line,
            w.mutant.description,
            w.primary_sibling,
            w.primary_diag.code,
            w.primary_diag.message,
            eval.effective_ci.len()
        ));
        if w.regression_from_base {
            let prev: Vec<&str> = w.base_ci_programs.iter().map(RepoPath::as_str).collect();
            obs.push(format!("Regression since base: `{}` was covered by {} in base and became blind in head.", w.path, prev.join(", ")));
        }
    }
    if eval.witnesses.is_empty() && eval.discovery.unknowns.is_empty() && eval.extra_unknowns.is_empty() {
        if let Some(base_map) = base_coverage {
            let newly_covered = eval.effective_ci_files.keys().filter(|f| !base_map.contains_key(*f)).count();
            if newly_covered > 0 {
                obs.push(format!("Head added effective CI typecheck coverage for {newly_covered} file(s) not covered in base."));
            }
        }
        obs.push(format!(
            "Every checkable TypeScript file across {} declared tsconfig(s) is covered by at least one effective CI program.",
            eval.declared_configs.len()
        ));
    }
    if !eval.cover.is_empty() {
        let added: Vec<&str> = eval.cover.iter().map(|c| c.command.as_str()).collect();
        obs.push(format!("Minimal cover ({} invocation(s)): `{}` -> full command: `{cover_cmd}`.", added.len(), added.join(" && ")));
    }
    obs
}

fn build_alternatives(status: StudyStatus, current_cmd: &str, cover_cmd: &str, eval: &EvaluatedRepo) -> Vec<StudyAlternative> {
    let mut alts = Vec::new();
    match status {
        StudyStatus::Witness => {
            let w0 = &eval.witnesses[0];
            alts.push(StudyAlternative {
                id: "current-ci".to_string(),
                label: "Current CI command".to_string(),
                summary: format!("0 of {} effective CI program(s) reject injected TS{}", eval.effective_ci.len(), w0.primary_diag.code),
                outcome: vec![
                    format!("Blind files: {}", eval.witnesses.len()),
                    format!("Bypassed CI configs: {}", eval.bypassed_ci.len()),
                    format!("Witness `{}`:{} passes CI unchecked", w0.path, w0.mutant.line),
                ],
                code: Some(current_cmd.to_owned()),
                highlight: Some(format!("0/{} CI programs caught TS{}", eval.effective_ci.len(), w0.primary_diag.code)),
                breaks: true,
            });
            if !eval.cover.is_empty() {
                alts.push(StudyAlternative {
                    id: "minimal-cover".to_string(),
                    label: "Minimal tsconfig cover".to_string(),
                    summary: format!("Adds {} declared tsconfig invocation(s) to close all blind spots", eval.cover.len()),
                    outcome: vec![
                        format!("Blind files closed: {}/{}", eval.witnesses.len(), eval.witnesses.len()),
                        format!("Sibling `{}` reports TS{} on `{}`:{}", w0.primary_sibling, w0.primary_diag.code, w0.path, w0.mutant.line),
                    ],
                    code: Some(cover_cmd.to_owned()),
                    highlight: Some(format!("+{} tsconfig invocation(s)", eval.cover.len())),
                    breaks: false,
                });
            }
        }
        StudyStatus::ExhaustiveWithinScope => {
            alts.push(StudyAlternative {
                id: "current-ci".to_string(),
                label: "Current CI command".to_string(),
                summary: format!("All {} declared tsconfig file(s) are covered", eval.effective_ci_files.len()),
                outcome: vec![format!("Effective CI programs: {}", eval.effective_ci.len()), "Blind files: 0".to_string()],
                code: Some(current_cmd.to_owned()),
                highlight: Some("0 blind spots".to_string()),
                breaks: false,
            });
        }
        StudyStatus::Unknown => {
            alts.push(StudyAlternative {
                id: "current-ci".to_string(),
                label: "Unresolved CI command".to_string(),
                summary: "Static CI command lowering could not prove tsconfig selection".to_string(),
                outcome: eval.discovery.unknowns.iter().map(|u| u.reason.clone()).collect(),
                code: Some(current_cmd.to_owned()),
                highlight: Some("coverage unknown".to_string()),
                breaks: true,
            });
        }
    }
    alts
}

fn build_interactive_json(current_cmd: &str, cover_cmd: &str, eval: &EvaluatedRepo) -> serde_json::Value {
    let cover_set: BTreeSet<&RepoPath> = eval.cover.iter().map(|c| &c.tsconfig).collect();

    let programs: Vec<serde_json::Value> = eval
        .declared_configs
        .iter()
        .map(|cfg| {
            let info = eval.projects.get(cfg);
            let catches = eval.witnesses.iter().filter(|w| w.catching_configs.contains(cfg)).count();
            let included_count = info.map_or(0, |p| p.included_files.iter().filter(|f| is_checkable_ts_path(f)).count());
            json!({
                "tsconfig": cfg.as_str(),
                "selected_by_ci": eval.ci_selected.contains(cfg),
                "effective": eval.effective_ci.contains(cfg),
                "in_cover": cover_set.contains(cfg),
                "bypass_reason": eval.bypassed_ci.get(cfg),
                "included_count": included_count,
                "catches_witnesses": catches,
            })
        })
        .collect();

    let mut files: Vec<serde_json::Value> = Vec::new();
    for w in &eval.witnesses {
        let covered_by_cover = eval.cover.iter().any(|c| c.covers.contains(&w.path));
        let sibling_programs: Vec<&str> = w.catching_configs.iter().map(RepoPath::as_str).collect();
        files.push(json!({
            "path": w.path.as_str(),
            "covered_by_ci": false,
            "covered_by_cover": covered_by_cover,
            "regression": w.regression_from_base,
            "ci_programs": Vec::<&str>::new(),
            "sibling_programs": sibling_programs,
            "mutant": {
                "line": w.mutant.line,
                "column": w.mutant.column,
                "description": w.mutant.description,
                "before": w.mutant.before_excerpt,
                "after": w.mutant.after_excerpt,
                "diagnostic": format!("TS{}: {}", w.primary_diag.code, w.primary_diag.message),
            },
        }));
    }
    for (file, ci_cfgs) in eval.effective_ci_files.iter().take(24) {
        let ci_programs: Vec<&str> = ci_cfgs.iter().map(RepoPath::as_str).collect();
        files.push(json!({
            "path": file.as_str(),
            "covered_by_ci": true,
            "covered_by_cover": true,
            "regression": false,
            "ci_programs": ci_programs,
            "sibling_programs": Vec::<&str>::new(),
            "mutant": serde_json::Value::Null,
        }));
    }

    let cover: Vec<serde_json::Value> = eval
        .cover
        .iter()
        .map(|item| {
            let covers: Vec<&str> = item.covers.iter().map(RepoPath::as_str).collect();
            json!({
                "tsconfig": item.tsconfig.as_str(),
                "command": item.command,
                "covers": covers,
                "unmodified_diagnostics": item.unmodified_diags,
                "needs_no_check_false": item.needs_no_check_false,
            })
        })
        .collect();

    json!({
        "kind": "ci",
        "current_command": current_cmd,
        "cover_command": cover_cmd,
        "programs": programs,
        "files": files,
        "cover": cover,
    })
}
