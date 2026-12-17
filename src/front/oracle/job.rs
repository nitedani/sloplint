//! Native TypeScript 7.1 `tsconfig*.json` job program prover and semantic mutant
//! generator for `--study ci`. Only owned Rust data crosses out of `src/front/`.

use super::super::local::LineIndex;
use super::consumer::{format_diagnostic_message, is_semantic_type_error};
use super::{Owner, SnapshotFs, aliases, typecheck};
use crate::model::{FileId, Program, RepoPath};
use oxc_allocator::Allocator;
use oxc_ast::ast::{ArrowFunctionBody, Declaration, Expression, ObjectPropertyKind, Statement};
use oxc_parser::Parser;
use oxc_span::SourceType;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex};
use tsrs_compiler::{Context, ProgramOptions};
use tsrs_core::{P, Tristate, tspath};
use tsrs_lint::engine::ConfigHost;
use tsrs_vfs::{FS, bundled};

const MAX_LITERAL_CANDIDATES: usize = 8;
const TS_NO_INPUTS_CODE: i32 = 18003;

/// Owned diagnostic emitted by a real `tsconfig*.json` TypeScript 7.1 program.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct JobDiagnostic {
    pub path: RepoPath,
    pub code: u32,
    pub message: String,
    pub line: u32,
    pub column: u32,
}

/// Membership and configuration facts for one real `tsconfig*.json` invocation.
#[derive(Debug, Clone)]
pub struct ProjectInfo {
    /// Snapshot files included in this program (directly via `files`/`include` or via imports).
    pub included_files: BTreeSet<RepoPath>,
    /// True when the tsconfig parsed cleanly without blocking config diagnostics.
    pub valid: bool,
    pub error: Option<String>,
    /// True when `compilerOptions.noCheck` or `--noCheck` disables semantic checking.
    pub no_check: bool,
    /// Project references declared by this tsconfig, resolved to snapshot `tsconfig*.json` paths.
    pub references: Vec<RepoPath>,
}

/// Outcome of checking one file (unmodified or mutated overlay) in a `tsconfig*.json` program.
#[derive(Debug, Clone)]
pub struct OverlayCheck {
    pub file_included: bool,
    pub no_check: bool,
    pub has_syntax_error: bool,
    pub diagnostics: Vec<JobDiagnostic>,
}

impl OverlayCheck {
    /// Semantic type diagnostics reported on `line` (excluding syntax and import/env errors).
    pub fn semantic_diagnostics_on_line(&self, line: u32) -> Vec<JobDiagnostic> {
        self.diagnostics.iter().filter(|d| d.line == line && is_semantic_type_error(d.code)).cloned().collect()
    }

    /// Any diagnostic reported on `line`.
    pub fn diagnostics_on_line(&self, line: u32) -> Vec<JobDiagnostic> {
        self.diagnostics.iter().filter(|d| d.line == line).cloned().collect()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MutantKind {
    LiteralFlip,
    TypedSentinel,
}

/// One candidate semantic type-error overlay for a TypeScript file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MutantCandidate {
    pub path: RepoPath,
    pub line: u32,
    pub column: u32,
    pub before_excerpt: String,
    pub after_excerpt: String,
    pub description: String,
    pub mutated_source: String,
    pub kind: MutantKind,
}

/// How `noCheck` is evaluated for a `tsconfig*.json` invocation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CheckOverride {
    /// Respect `compilerOptions.noCheck` as declared in the tsconfig.
    RespectConfig,
    /// CLI passed `--noCheck`, disabling semantic typechecking.
    CliNoCheck,
    /// Override `noCheck` off (`--noCheck false`) to verify a reference project.
    ForceCheck,
}

/// Inspects a declared `tsconfig*.json` using native `tsrs` config resolution and program
/// construction without adding any synthetic root files.
pub fn inspect_tsconfig(program: &Program, tsconfig: &RepoPath, check: CheckOverride) -> Result<ProjectInfo, String> {
    let run = run_tsconfig_program(program, tsconfig, None, check, None)?;
    Ok(run.info)
}

/// Checks `targets` (or all snapshot `.ts`/`.tsx`/`.mts`/`.cts` files in the project when `None`)
/// in the unmodified `tsconfig*.json` program and returns total semantic diagnostic count.
pub fn count_project_diagnostics(program: &Program, tsconfig: &RepoPath) -> Result<usize, String> {
    let run = run_tsconfig_program(program, tsconfig, None, CheckOverride::ForceCheck, Some(TargetScope::AllIncluded))?;
    if !run.info.valid || run.info.no_check {
        return Ok(usize::MAX);
    }
    Ok(run.diagnostics.values().flat_map(|v| v.iter()).filter(|d| is_semantic_type_error(d.code)).count())
}

/// Checks `target` unmodified inside `tsconfig*.json` without adding `target` as a synthetic root.
pub fn check_file_in_tsconfig(
    program: &Program,
    tsconfig: &RepoPath,
    target: &RepoPath,
    check: CheckOverride,
) -> Result<OverlayCheck, String> {
    let run = run_tsconfig_program(program, tsconfig, None, check, Some(TargetScope::Single(target.clone())))?;
    let file_included = run.info.included_files.contains(target);
    let diagnostics = run.diagnostics.get(target).cloned().unwrap_or_default();
    let has_syntax_error = run.syntax_error_files.contains(target);
    Ok(OverlayCheck { file_included, no_check: run.info.no_check, has_syntax_error, diagnostics })
}

/// Overlays `overlay_source` at `overlay_path` and runs the real `tsconfig*.json` program
/// (without adding `overlay_path` as a root) to observe diagnostics on `overlay_path`.
pub fn check_tsconfig_overlay(
    program: &Program,
    tsconfig: &RepoPath,
    overlay_path: &RepoPath,
    overlay_source: &str,
    check: CheckOverride,
) -> Result<OverlayCheck, String> {
    let run = run_tsconfig_program(
        program,
        tsconfig,
        Some((overlay_path, overlay_source)),
        check,
        Some(TargetScope::Single(overlay_path.clone())),
    )?;
    let file_included = run.info.included_files.contains(overlay_path);
    let diagnostics = run.diagnostics.get(overlay_path).cloned().unwrap_or_default();
    let has_syntax_error = run.syntax_error_files.contains(overlay_path);
    Ok(OverlayCheck { file_included, no_check: run.info.no_check, has_syntax_error, diagnostics })
}

#[derive(Clone)]
enum TargetScope {
    Single(RepoPath),
    AllIncluded,
}

struct ProgramRun {
    info: ProjectInfo,
    diagnostics: BTreeMap<RepoPath, Vec<JobDiagnostic>>,
    syntax_error_files: BTreeSet<RepoPath>,
}

fn run_tsconfig_program(
    program: &Program,
    tsconfig: &RepoPath,
    overlay: Option<(&RepoPath, &str)>,
    check: CheckOverride,
    target_scope: Option<TargetScope>,
) -> Result<ProgramRun, String> {
    let root = typecheck::root(program);
    let mut files: BTreeMap<String, Arc<str>> = (*typecheck::sources(program)).clone();
    if let Some((path, source)) = overlay {
        files.insert(path.as_str().to_owned(), Arc::from(source));
    }
    let snapshot_paths: BTreeSet<String> = files.keys().cloned().collect();
    let installed = program.snapshot.root.as_ref().filter(|_| program.snapshot.rev.is_none()).map(|_| root.clone());
    let all_ids: Vec<FileId> = (0..program.files.len()).collect();
    let workspace_aliases = aliases(program, &root, &all_ids);
    let tsconfig_owned = tsconfig.clone();

    let _permit = super::projects::TsrsPermit::acquire();
    typecheck::on_checker_thread(move || -> Result<ProgramRun, String> {
        let region = tsrs_core::arena::Region::new_scratch(1 << 20);
        let _entered = region.enter();
        let snapshot_fs = Arc::new(SnapshotFs::new(root.clone(), Arc::new(files), None, installed));
        let fs: Arc<dyn FS> = Arc::new(bundled::wrap_fs(snapshot_fs));
        let config_host = ConfigHost::new(Arc::clone(&fs), root.clone());
        let abs_tsconfig = format!("{root}/{}", tsconfig_owned.as_str());

        let (parsed, config_diags) = tsrs_tsoptions::get_parsed_command_line_of_config_file(&abs_tsconfig, None, None, &config_host, None);
        let blocking_error = config_diags.iter().find(|d| d.code() != TS_NO_INPUTS_CODE).map(format_diagnostic_message).or_else(|| {
            parsed.as_ref().and_then(|cfg| {
                cfg.config_file.as_ref().and_then(|file| file.source_file.diagnostics().first().map(format_diagnostic_message))
            })
        });

        let Some(mut config) = parsed else {
            return Ok(ProgramRun {
                info: ProjectInfo {
                    included_files: BTreeSet::new(),
                    valid: false,
                    error: blocking_error.or_else(|| Some("failed to parse tsconfig".to_string())),
                    no_check: check == CheckOverride::CliNoCheck,
                    references: Vec::new(),
                },
                diagnostics: BTreeMap::new(),
                syntax_error_files: BTreeSet::new(),
            });
        };

        let references = resolve_references(&root, config.project_references(), &snapshot_paths);
        let mut options = (*config.compiler_options().expect("a parsed config has compiler options")).clone();
        let no_check = match check {
            CheckOverride::RespectConfig => options.no_check.is_true(),
            CheckOverride::CliNoCheck => true,
            CheckOverride::ForceCheck => false,
        };
        if check == CheckOverride::ForceCheck {
            options.no_check = Tristate::False;
        }

        if let Some(error) = blocking_error {
            return Ok(ProgramRun {
                info: ProjectInfo { included_files: BTreeSet::new(), valid: false, error: Some(error), no_check, references },
                diagnostics: BTreeMap::new(),
                syntax_error_files: BTreeSet::new(),
            });
        }

        if config.file_names().is_empty() {
            return Ok(ProgramRun {
                info: ProjectInfo { included_files: BTreeSet::new(), valid: true, error: None, no_check, references },
                diagnostics: BTreeMap::new(),
                syntax_error_files: BTreeSet::new(),
            });
        }

        options.no_emit = Tristate::True;
        let paths = Arc::make_mut(options.paths.get_or_insert_with(Default::default));
        for (name, targets) in workspace_aliases {
            paths.entry(name).or_insert(targets);
        }
        config.parsed_config.compiler_options = Some(P::new(options));

        let directory = tspath::get_directory_path(&abs_tsconfig);
        let host = tsrs_compiler::new_compiler_host(&directory, Arc::clone(&fs), &bundled::default_lib_path(), None, None, None);
        let mut prog_opts = ProgramOptions::new(P::new(config), host);
        prog_opts.use_source_of_project_reference = true;
        let loaders = Arc::new(tsrs_compiler::ProgramRegions::default());
        prog_opts.regions = Some(Arc::clone(&loaders));
        prog_opts.checker_regions = true;
        prog_opts.checker_diagnostic_regions = true;

        let tsrs = tsrs_compiler::new_program(&Context::default(), prog_opts).expect("a program without cancellation is always created");
        let owner = Owner { program: tsrs, _loaders: loaders };

        let mut included_files = BTreeSet::new();
        let mut sf_by_path: BTreeMap<RepoPath, P<tsrs_ast::SourceFile>> = BTreeMap::new();
        for &sf in owner.program.get_source_files() {
            if let Some(rel) = relative_snapshot_path(&root, sf.file_name(), &snapshot_paths) {
                let repo_path = RepoPath::new(rel);
                included_files.insert(repo_path.clone());
                sf_by_path.insert(repo_path, sf);
            }
        }

        let mut diagnostics = BTreeMap::new();
        let mut syntax_error_files = BTreeSet::new();

        if !no_check && let Some(scope) = target_scope {
            let target_sfs: Vec<(RepoPath, P<tsrs_ast::SourceFile>)> = match scope {
                TargetScope::Single(path) => sf_by_path.get(&path).map(|&sf| vec![(path, sf)]).unwrap_or_default(),
                TargetScope::AllIncluded => {
                    sf_by_path.iter().filter(|(p, _)| is_checkable_ts_path(p)).map(|(p, &sf)| (p.clone(), sf)).collect()
                }
            };
            if !target_sfs.is_empty() {
                owner.program.bind_source_files();
                let ctx = Context::default();
                let list: Vec<_> = target_sfs.iter().map(|&(_, sf)| sf).collect();
                let slots: Vec<Mutex<(Vec<JobDiagnostic>, bool)>> = target_sfs.iter().map(|_| Mutex::default()).collect();
                let pooled = owner.program.for_each_checker_group(&ctx, &list, |checker, idx, sf| {
                    let path = &target_sfs[idx].0;
                    let line_index = LineIndex::new(sf.text());
                    let syntactic = owner.program.get_syntactic_diagnostics(&ctx, Some(sf));
                    let has_syntax = syntactic.iter().any(|d| d.file() == Some(sf));
                    let mut diags = Vec::new();
                    for d in syntactic.into_iter().chain(owner.program.get_semantic_diagnostics_with_checker(&ctx, checker, sf)) {
                        if d.file() != Some(sf) {
                            continue;
                        }
                        let Ok(code) = u32::try_from(d.code()) else { continue };
                        let start = d.pos().unwrap_or(0);
                        let end = d.end().unwrap_or(start);
                        let span = line_index.span(start, end);
                        diags.push(JobDiagnostic {
                            path: path.clone(),
                            code,
                            message: format_diagnostic_message(&d),
                            line: span.line,
                            column: span.column,
                        });
                    }
                    diags.sort();
                    diags.dedup();
                    *slots[idx].lock().unwrap_or_else(|e| e.into_inner()) = (diags, has_syntax);
                });
                assert!(pooled, "a program tsrs_compiler creates has a checker pool");
                for ((path, _), slot) in target_sfs.into_iter().zip(slots) {
                    let (diags, has_syntax) = slot.into_inner().unwrap_or_else(|e| e.into_inner());
                    if has_syntax {
                        syntax_error_files.insert(path.clone());
                    }
                    diagnostics.insert(path, diags);
                }
            }
        }

        drop(owner);
        Ok(ProgramRun {
            info: ProjectInfo { included_files, valid: true, error: None, no_check, references },
            diagnostics,
            syntax_error_files,
        })
    })?
}

fn relative_snapshot_path(root: &str, file_name: &str, snapshot_paths: &BTreeSet<String>) -> Option<String> {
    let norm = tspath::normalize_path(file_name);
    let rel = if root.is_empty() { norm.strip_prefix('/') } else { norm.strip_prefix(root)?.strip_prefix('/') }?;
    if rel.split('/').any(|s| s == "node_modules") {
        return None;
    }
    snapshot_paths.contains(rel).then(|| rel.to_owned())
}

fn resolve_references(root: &str, refs: &[tsrs_core::ProjectReference], snapshot_paths: &BTreeSet<String>) -> Vec<RepoPath> {
    let mut out = Vec::new();
    for reference in refs {
        let resolved = tsrs_core::resolve_project_reference_path(reference);
        if let Some(rel) = relative_snapshot_path(root, &resolved, snapshot_paths) {
            out.push(RepoPath::new(rel));
        } else if let Some(rel) = relative_snapshot_path(root, &reference.path, snapshot_paths) {
            out.push(RepoPath::new(rel));
        }
    }
    out.sort();
    out.dedup();
    out
}

/// True when `path` is a non-declaration TypeScript source file.
pub fn is_checkable_ts_path(path: &RepoPath) -> bool {
    let name = path.file_name();
    if name.ends_with(".d.ts") || name.ends_with(".d.mts") || name.ends_with(".d.cts") {
        return false;
    }
    [".ts", ".tsx", ".mts", ".cts"].iter().any(|ext| name.ends_with(ext))
}

/// Generates ranked semantic type-error overlay candidates for `source`, preferring
/// annotated/discriminated literal flips and falling back to a typed `never` sentinel.
pub fn generate_mutants(path: &RepoPath, source: &str) -> Vec<MutantCandidate> {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path.as_str()).unwrap_or_default();
    let parsed = Parser::new(&allocator, source, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return Vec::new();
    }

    let lines = LineIndex::new(source);
    let mut raw: Vec<(u8, u32, u32, u32, u32, &'static str, String)> = Vec::new();
    for stmt in &parsed.program.body {
        collect_stmt_mutants(stmt, false, &mut raw);
    }

    // Deduplicate and sort by (priority rank, start offset, replacement).
    raw.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)).then_with(|| a.5.cmp(b.5)));
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for (_, start, end, _, _, replacement, desc) in raw {
        if out.len() >= MAX_LITERAL_CANDIDATES {
            break;
        }
        if !seen.insert((start, end, replacement)) {
            continue;
        }
        let Some(mutated) = replace_byte_span(source, start as usize, end as usize, replacement) else { continue };
        let span = lines.span(start, end);
        let before_excerpt = line_text(source, span.line);
        let after_excerpt = line_text(&mutated, span.line);
        out.push(MutantCandidate {
            path: path.clone(),
            line: span.line,
            column: span.column,
            before_excerpt,
            after_excerpt,
            description: desc,
            mutated_source: mutated,
            kind: MutantKind::LiteralFlip,
        });
    }

    // Fallback: append a minimal typed sentinel if no literal flip triggers a semantic diagnostic.
    let sentinel = "const __slopzero_ci_probe: never = 0; void __slopzero_ci_probe;";
    let (mutated_sentinel, sentinel_line) = if source.ends_with('\n') || source.is_empty() {
        let count = source.lines().count() as u32;
        let line = count + 1;
        (format!("{source}{sentinel}\n"), line)
    } else {
        let count = source.lines().count() as u32;
        let line = count + 1;
        (format!("{source}\n{sentinel}\n"), line)
    };
    out.push(MutantCandidate {
        path: path.clone(),
        line: sentinel_line,
        column: 1,
        before_excerpt: String::new(),
        after_excerpt: sentinel.to_string(),
        description: "append typed sentinel `const __slopzero_ci_probe: never = 0`".to_string(),
        mutated_source: mutated_sentinel,
        kind: MutantKind::TypedSentinel,
    });
    out
}

fn replace_byte_span(source: &str, start: usize, end: usize, replacement: &str) -> Option<String> {
    if start > end || end > source.len() || !source.is_char_boundary(start) || !source.is_char_boundary(end) {
        return None;
    }
    let mut out = String::with_capacity(source.len() - (end - start) + replacement.len());
    out.push_str(&source[..start]);
    out.push_str(replacement);
    out.push_str(&source[end..]);
    Some(out)
}

fn line_text(source: &str, line: u32) -> String {
    source.lines().nth(line.saturating_sub(1) as usize).unwrap_or("").trim().to_owned()
}

type RawMutant = (u8, u32, u32, u32, u32, &'static str, String);

fn collect_stmt_mutants(stmt: &Statement<'_>, in_typed_return: bool, out: &mut Vec<RawMutant>) {
    match stmt {
        Statement::VariableDeclaration(var) => collect_var_decl_mutants(var, out),
        Statement::ExportDeclaration(exp) => match &exp.declaration {
            Declaration::VariableDeclaration(var) => collect_var_decl_mutants(var, out),
            Declaration::FunctionDeclaration(f) => {
                let typed_ret = f.return_type.is_some();
                if let Some(body) = &f.body {
                    for s in &body.statements {
                        collect_stmt_mutants(s, typed_ret, out);
                    }
                }
            }
            _ => {}
        },
        Statement::FunctionDeclaration(f) => {
            let typed_ret = f.return_type.is_some();
            if let Some(body) = &f.body {
                for s in &body.statements {
                    collect_stmt_mutants(s, typed_ret, out);
                }
            }
        }
        Statement::ExpressionStatement(es) => collect_expr_mutants(&es.expression, None, out),
        Statement::ReturnStatement(ret) => {
            if let Some(arg) = &ret.argument {
                collect_expr_mutants(arg, in_typed_return.then_some(1), out);
            }
        }
        Statement::BlockStatement(block) => {
            for s in &block.body {
                collect_stmt_mutants(s, in_typed_return, out);
            }
        }
        Statement::IfStatement(ifs) => {
            collect_stmt_mutants(&ifs.consequent, in_typed_return, out);
            if let Some(alt) = &ifs.alternate {
                collect_stmt_mutants(alt, in_typed_return, out);
            }
        }
        Statement::TryStatement(ts) => {
            for s in &ts.block.body {
                collect_stmt_mutants(s, in_typed_return, out);
            }
            if let Some(handler) = &ts.handler {
                for s in &handler.body.body {
                    collect_stmt_mutants(s, in_typed_return, out);
                }
            }
            if let Some(finalizer) = &ts.finalizer {
                for s in &finalizer.body {
                    collect_stmt_mutants(s, in_typed_return, out);
                }
            }
        }
        Statement::ForStatement(fs) => collect_stmt_mutants(&fs.body, in_typed_return, out),
        Statement::ForOfStatement(fs) => collect_stmt_mutants(&fs.body, in_typed_return, out),
        Statement::ForInStatement(fs) => collect_stmt_mutants(&fs.body, in_typed_return, out),
        Statement::WhileStatement(ws) => collect_stmt_mutants(&ws.body, in_typed_return, out),
        _ => {}
    }
}

fn collect_var_decl_mutants(var: &oxc_ast::ast::VariableDeclaration<'_>, out: &mut Vec<RawMutant>) {
    for decl in &var.declarations {
        if let Some(init) = &decl.init {
            let rank = decl.type_annotation.is_some().then_some(0);
            collect_expr_mutants(init, rank, out);
        }
    }
}

fn collect_expr_mutants(expr: &Expression<'_>, typed_rank: Option<u8>, out: &mut Vec<RawMutant>) {
    match expr {
        Expression::BooleanLiteral(b) => {
            if let Some(rank) = typed_rank {
                let flipped = if b.value { "false" } else { "true" };
                let from = if b.value { "true" } else { "false" };
                out.push((rank, b.span.start, b.span.end, 0, 0, flipped, format!("flip literal `{from}` to `{flipped}`")));
                out.push((
                    rank.saturating_add(3),
                    b.span.start,
                    b.span.end,
                    0,
                    0,
                    "\"__slopzero_ci_probe__\"",
                    format!("replace boolean literal `{from}` with string"),
                ));
            }
        }
        Expression::NumericLiteral(n) => {
            if let Some(rank) = typed_rank {
                out.push((
                    rank.saturating_add(1),
                    n.span.start,
                    n.span.end,
                    0,
                    0,
                    "\"__slopzero_ci_probe__\"",
                    format!("replace numeric literal `{}` with string", n.raw.as_deref().unwrap_or("number")),
                ));
            }
        }
        Expression::StringLiteral(s) => {
            if let Some(rank) = typed_rank {
                out.push((
                    rank.saturating_add(1),
                    s.span.start,
                    s.span.end,
                    0,
                    0,
                    "\"__slopzero_ci_probe__\"",
                    format!("replace string literal `{}` with probe value", s.raw.as_deref().unwrap_or("string")),
                ));
                out.push((
                    rank.saturating_add(2),
                    s.span.start,
                    s.span.end,
                    0,
                    0,
                    "0",
                    format!("replace string literal `{}` with number `0`", s.raw.as_deref().unwrap_or("string")),
                ));
            }
        }
        Expression::TSSatisfiesExpression(sat) => {
            collect_expr_mutants(&sat.expression, Some(0), out);
        }
        Expression::ParenthesizedExpression(paren) => {
            collect_expr_mutants(&paren.expression, typed_rank, out);
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop {
                    collect_expr_mutants(&p.value, typed_rank, out);
                }
            }
        }
        Expression::ArrayExpression(arr) => {
            for elem in &arr.elements {
                if let Some(e) = elem.as_expression() {
                    collect_expr_mutants(e, typed_rank, out);
                }
            }
        }
        Expression::CallExpression(call) => {
            for arg in &call.arguments {
                if let Some(arg_expr) = arg.as_expression() {
                    let arg_rank = match arg_expr {
                        Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) => None,
                        _ => Some(typed_rank.unwrap_or(1)),
                    };
                    collect_expr_mutants(arg_expr, arg_rank, out);
                }
            }
            collect_expr_mutants(&call.callee, None, out);
        }
        Expression::NewExpression(new_expr) => {
            for arg in &new_expr.arguments {
                if let Some(arg_expr) = arg.as_expression() {
                    collect_expr_mutants(arg_expr, Some(typed_rank.unwrap_or(1)), out);
                }
            }
        }
        Expression::ArrowFunctionExpression(arrow) => {
            let typed_ret = arrow.return_type.is_some();
            match &arrow.body {
                ArrowFunctionBody::FunctionBody(body) => {
                    for s in &body.statements {
                        collect_stmt_mutants(s, typed_ret, out);
                    }
                }
                expr_body => {
                    if let Some(expr) = expr_body.as_expression() {
                        collect_expr_mutants(expr, typed_ret.then_some(1), out);
                    }
                }
            }
        }
        Expression::FunctionExpression(f) => {
            let typed_ret = f.return_type.is_some();
            if let Some(body) = &f.body {
                for s in &body.statements {
                    collect_stmt_mutants(s, typed_ret, out);
                }
            }
        }
        Expression::AwaitExpression(aw) => collect_expr_mutants(&aw.argument, typed_rank, out),
        Expression::StaticMemberExpression(mem) => collect_expr_mutants(&mem.object, None, out),
        Expression::ComputedMemberExpression(mem) => collect_expr_mutants(&mem.object, None, out),
        _ => {}
    }
}
