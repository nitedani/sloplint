//! Front-end Oxc AST extractor for `histogram-bucket-conservation`.
//!
//! Extracts histogram producers (bucket allocation, sample update, cumulative
//! snapshot construction, and finite-only vs explicit `+Infinity` boundary
//! builders) and joins them across files (via imports, type-only imports, and
//! re-exports) to every reachable numeric (OTLP / OpenTelemetry style) and
//! text (Prometheus exposition style) histogram exporter.
//!
//! All Oxc AST inspection stays inside `src/front/`; `src/study/histogram.rs`
//! consumes only the parser-free IR defined below.

use crate::front::local::LineIndex;
use crate::model::{FileId, FileKind, Program, Resolution, Uses};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrayExpressionElement, ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern,
    CallExpression, ChainElement, Class, ClassElement, Declaration, ExportDefaultDeclarationKind, Expression, ForStatementInit,
    ForStatementLeft, FormalParameters, FunctionBody, LogicalOperator, ObjectPropertyKind, PropertyKey, SimpleAssignmentTarget, Statement,
    UnaryOperator, UpdateOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_CUTS: usize = 32;
pub const MAX_EXPORTERS: usize = 8;

const MAX_CANDIDATE_FILES: usize = 96;
const MAX_RESOLVE_DEPTH: usize = 6;
const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

// ---------------------------------------------------------------------------
// Public Parser-Free IR (consumed by `src/study/histogram.rs`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HistogramSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BucketAllocationKind {
    /// Allocates `boundaries.length + 1` count slots (finite buckets + overflow slot).
    BoundariesPlusOverflow,
    /// Allocates only `boundaries.length` count slots (no overflow slot).
    BoundariesOnly,
    /// Allocation length cannot be proved statically.
    Unmodeled(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BucketUpdateKind {
    /// Increments the first bucket whose bound is `>= sample`, else the overflow slot, and increments total.
    FirstBoundAtLeastSample,
    /// Increments every bucket whose bound is `>= sample` directly (already cumulative), plus total.
    CumulativeOnWrite,
    /// Update behavior cannot be proved statically.
    Unmodeled(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SnapshotShapeKind {
    /// Emits `[bound, cumulative]` pairs for every supplied boundary plus a separate total count.
    CumulativePairsWithTotal,
    /// Truncates the last boundary when producing the snapshot.
    CumulativeTruncatedLast,
    /// Emits non-cumulative `[bound, count]` pairs alongside total.
    NonCumulativePairsWithTotal,
    /// Snapshot shape cannot be proved statically.
    Unmodeled(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SentinelCapabilities {
    pub allows_finite_only: bool,
    pub allows_explicit_infinity: bool,
    pub finite_only_site: Option<HistogramSite>,
    pub explicit_infinity_site: Option<HistogramSite>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HistogramProducerIr {
    pub path: String,
    pub name: String,
    pub source_digest: String,
    pub buckets_prop: String,
    pub total_prop: String,
    pub allocation: BucketAllocationKind,
    pub update: BucketUpdateKind,
    pub snapshot: SnapshotShapeKind,
    pub sentinels: SentinelCapabilities,
    pub allocation_site: HistogramSite,
    pub update_site: Option<HistogramSite>,
    pub snapshot_site: HistogramSite,
    pub blockers: Vec<(String, Option<HistogramSite>)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NumericBoundPolicy {
    /// Unconditionally drops the last entry's boundary (`i < len - 1`, `slice(0, -1)`).
    DropLastIndex,
    /// Skips `+Infinity` / non-finite boundaries and keeps every finite boundary.
    SkipPosInfinity,
    /// Emits every boundary unconditionally (including `+Infinity` if present).
    EmitAll,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NumericCountStep {
    /// Emits per-bucket difference `count - prev` and updates `prev = count`.
    CumulativeDiff,
    /// Emits raw cumulative `count` without subtracting `prev`.
    RawCumulative,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NumericTailPolicy {
    /// Appends no extra overflow bucket after the loop.
    None,
    /// Appends `total - prev` (remaining tail mass) after the loop.
    TotalMinusLastCumulative,
    /// Appends full `total` without subtracting `prev` (overstates mass whenever any finite bucket is non-zero).
    FullTotal,
    /// Appends literal `0` after the loop.
    ConstantZero,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NumericLoopIr {
    pub bound_policy: NumericBoundPolicy,
    pub count_step: NumericCountStep,
    pub tail_policy: NumericTailPolicy,
    pub skip_count_when_bound_skipped: bool,
    pub loop_excludes_last_entry: bool,
    pub exports_total: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TextBoundPolicy {
    /// Formats every input boundary directly (`le="${bound}"`, printing `le="Infinity"` for `+Infinity`).
    PrintAllRaw,
    /// Skips `+Infinity` / non-finite boundaries in the loop.
    SkipPosInfinity,
    /// Maps `+Infinity` / non-finite boundaries to `"+Inf"` inside the loop.
    MapPosInfinityToPlusInf,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TextTailPolicy {
    /// Always appends a terminal `le="+Inf"` line carrying total count after the loop.
    AppendPlusInfTotal,
    /// Appends `le="+Inf"` after the loop only when no `+Infinity` entry was seen.
    AppendPlusInfIfMissing,
    /// Appends no terminal `le="+Inf"` line after the loop.
    None,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TextLoopIr {
    pub bound_policy: TextBoundPolicy,
    pub tail_policy: TextTailPolicy,
    pub emits_cumulative: bool,
    pub exports_total: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExporterKind {
    Numeric(NumericLoopIr),
    Text(TextLoopIr),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HistogramExporterIr {
    pub path: String,
    pub name: String,
    pub source_digest: String,
    pub kind: ExporterKind,
    pub buckets_prop_hint: Option<String>,
    pub total_prop_hint: Option<String>,
    pub site: HistogramSite,
    pub loop_site: HistogramSite,
    pub tail_site: Option<HistogramSite>,
    pub blockers: Vec<(String, Option<HistogramSite>)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HistogramPipelineIr {
    pub producer: HistogramProducerIr,
    pub exporters: Vec<HistogramExporterIr>,
    pub source_digests: Vec<(String, String)>,
    pub blockers: Vec<(String, Option<HistogramSite>)>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct HistogramProgramIr {
    pub pipelines: Vec<HistogramPipelineIr>,
    /// Standalone exporters whose producer cannot be resolved or whose boundary ordering is outside any modeled producer.
    pub orphan_blockers: Vec<(HistogramExporterIr, String)>,
}

// ---------------------------------------------------------------------------
// Public Entry Point
// ---------------------------------------------------------------------------

/// Extracts histogram producers and joins each to all reachable numeric/text exporters across `program`.
pub fn extract_program(program: &Program) -> HistogramProgramIr {
    let mut path_to_id: BTreeMap<&str, FileId> = BTreeMap::new();
    let mut prod_files: BTreeSet<FileId> = BTreeSet::new();
    for (idx, file) in program.files.iter().enumerate() {
        if file.kind == FileKind::Source && file.parsed && !is_non_prod_path(file.path.as_str()) {
            path_to_id.insert(file.path.as_str(), idx);
            prod_files.insert(idx);
        }
    }

    // 1. Fast pre-filter for files that may hold a histogram producer or exporter.
    let mut seed_files: BTreeSet<FileId> = BTreeSet::new();
    for &fid in &prod_files {
        let Some(text) = program.snapshot.text(&program.files[fid].path) else { continue };
        if looks_like_histogram_candidate(text) {
            seed_files.insert(fid);
        }
    }
    if seed_files.is_empty() {
        return HistogramProgramIr::default();
    }

    // 2. Build forward and reverse import adjacency across production files.
    let mut forward_edges: BTreeMap<FileId, Vec<FileId>> = BTreeMap::new();
    let mut reverse_edges: BTreeMap<FileId, Vec<FileId>> = BTreeMap::new();
    for &fid in &prod_files {
        if let Some(resolutions) = program.resolutions.get(fid) {
            for res in resolutions {
                if let Resolution::File(p) = res
                    && let Some(&tid) = path_to_id.get(p.as_str())
                    && prod_files.contains(&tid)
                {
                    forward_edges.entry(fid).or_default().push(tid);
                    reverse_edges.entry(tid).or_default().push(fid);
                }
            }
        }
    }

    // Include direct neighbors of seed files so helper boundary builders or barrel re-exports are parsed too.
    let mut files_to_parse: BTreeSet<FileId> = BTreeSet::new();
    let mut queue: Vec<FileId> = seed_files.iter().copied().collect();
    while let Some(fid) = queue.pop() {
        if files_to_parse.len() >= MAX_CANDIDATE_FILES || !files_to_parse.insert(fid) {
            continue;
        }
        if let Some(targets) = forward_edges.get(&fid) {
            for &tid in targets {
                if !files_to_parse.contains(&tid) && seed_files.contains(&fid) {
                    queue.push(tid);
                }
            }
        }
        if let Some(callers) = reverse_edges.get(&fid) {
            for &cid in callers {
                if !files_to_parse.contains(&cid)
                    && let Some(text) = program.snapshot.text(&program.files[cid].path)
                    && looks_like_histogram_candidate(text)
                {
                    queue.push(cid);
                }
            }
        }
    }

    // 3. Parse each selected file once with Oxc and extract per-file producers, boundary helpers, and exporters.
    let mut file_extractions: BTreeMap<FileId, FileHistogramExtract> = BTreeMap::new();
    for &fid in &files_to_parse {
        let path = program.files[fid].path.as_str();
        let Some(text) = program.snapshot.text(&program.files[fid].path) else { continue };
        let ext = extract_file(path, text);
        file_extractions.insert(fid, ext);
    }

    // 4. Merge boundary-helper sentinel info from imported modules into each producer.
    let mut producers: Vec<(FileId, HistogramProducerIr)> = Vec::new();
    for (&fid, ext) in &file_extractions {
        for prod in &ext.producers {
            let mut merged = prod.clone();
            let reachable_imports = collect_reachable(fid, &forward_edges, MAX_RESOLVE_DEPTH);
            for dep_fid in reachable_imports {
                if dep_fid == fid {
                    continue;
                }
                if let Some(dep_ext) = file_extractions.get(&dep_fid) {
                    if !merged.sentinels.allows_explicit_infinity && dep_ext.sentinel_hints.allows_explicit_infinity {
                        merged.sentinels.allows_explicit_infinity = true;
                        if merged.sentinels.explicit_infinity_site.is_none() {
                            merged.sentinels.explicit_infinity_site = dep_ext.sentinel_hints.explicit_infinity_site.clone();
                        }
                    }
                    if !merged.sentinels.allows_finite_only && dep_ext.sentinel_hints.allows_finite_only {
                        merged.sentinels.allows_finite_only = true;
                        if merged.sentinels.finite_only_site.is_none() {
                            merged.sentinels.finite_only_site = dep_ext.sentinel_hints.finite_only_site.clone();
                        }
                    }
                    for b in &dep_ext.file_blockers {
                        push_unique_blocker(&mut merged.blockers, b.clone());
                    }
                }
            }
            producers.push((fid, merged));
        }
    }
    producers.sort_by(|a, b| {
        a.1.path.cmp(&b.1.path).then_with(|| a.1.allocation_site.line.cmp(&b.1.allocation_site.line)).then_with(|| a.1.name.cmp(&b.1.name))
    });

    // Collect all exporters with their file IDs.
    let mut all_exporters: Vec<(FileId, HistogramExporterIr)> = Vec::new();
    for (&fid, ext) in &file_extractions {
        for exp in &ext.exporters {
            all_exporters.push((fid, exp.clone()));
        }
    }
    all_exporters.sort_by(|a, b| {
        a.1.path
            .cmp(&b.1.path)
            .then_with(|| a.1.loop_site.line.cmp(&b.1.loop_site.line))
            .then_with(|| a.1.loop_site.column.cmp(&b.1.loop_site.column))
            .then_with(|| a.1.name.cmp(&b.1.name))
    });

    // 5. Join each producer to all reachable exporters (same file, import graph, or matching exported symbol/shape).
    let mut pipelines = Vec::new();
    let mut linked_exporter_indices: BTreeSet<usize> = BTreeSet::new();

    for (prod_fid, producer) in producers {
        let reachable_importers = collect_reachable(prod_fid, &reverse_edges, MAX_RESOLVE_DEPTH);
        let prod_exports: BTreeSet<String> = program.files[prod_fid].exports.iter().map(|e| e.name.clone()).collect();

        let mut linked: Vec<HistogramExporterIr> = Vec::new();
        let mut digests: BTreeMap<String, String> = BTreeMap::new();
        digests.insert(producer.path.clone(), producer.source_digest.clone());
        let mut blockers = producer.blockers.clone();

        for (exp_idx, (exp_fid, exp)) in all_exporters.iter().enumerate() {
            let directly_linked = *exp_fid == prod_fid || reachable_importers.contains(exp_fid);
            let symbol_linked = !directly_linked && exporter_matches_producer_symbol(program, *exp_fid, &prod_exports, &producer, exp);
            if directly_linked || symbol_linked {
                linked_exporter_indices.insert(exp_idx);
                digests.insert(exp.path.clone(), exp.source_digest.clone());
                for b in &exp.blockers {
                    push_unique_blocker(&mut blockers, b.clone());
                }
                linked.push(exp.clone());
            }
        }

        if linked.is_empty() {
            continue;
        }
        if linked.len() > MAX_EXPORTERS {
            push_unique_blocker(
                &mut blockers,
                (
                    format!("exporter count ({}) exceeds verification scope bound ({MAX_EXPORTERS})", linked.len()),
                    linked.get(MAX_EXPORTERS).map(|e| e.site.clone()),
                ),
            );
            linked.truncate(MAX_EXPORTERS);
        }

        pipelines.push(HistogramPipelineIr { producer, exporters: linked, source_digests: digests.into_iter().collect(), blockers });
    }

    // 6. Any standalone exporter with explicit blockers (e.g. unsorted literal boundaries or delta reset)
    //    is surfaced as an orphan blocker so `Unknown` is reported cleanly.
    let mut orphan_blockers = Vec::new();
    for (exp_idx, (_exp_fid, exp)) in all_exporters.into_iter().enumerate() {
        if !linked_exporter_indices.contains(&exp_idx)
            && let Some((reason, _)) = exp.blockers.first()
        {
            orphan_blockers.push((exp.clone(), reason.clone()));
        }
    }

    HistogramProgramIr { pipelines, orphan_blockers }
}

fn exporter_matches_producer_symbol(
    program: &Program,
    exp_fid: FileId,
    prod_exports: &BTreeSet<String>,
    producer: &HistogramProducerIr,
    exp: &HistogramExporterIr,
) -> bool {
    let props_match = exp.buckets_prop_hint.as_deref().is_some_and(|p| p == producer.buckets_prop)
        && exp.total_prop_hint.as_deref().is_none_or(|p| p == producer.total_prop);
    if !props_match {
        return false;
    }
    let Some(imports) = program.files.get(exp_fid).map(|f| &f.imports) else { return false };
    let Some(resolutions) = program.resolutions.get(exp_fid) else { return false };
    for (imp, res) in imports.iter().zip(resolutions.iter()) {
        if matches!(res, Resolution::External(_) | Resolution::Unresolved) {
            let spec_tail = imp.specifier.rsplit('/').next().unwrap_or("");
            let prod_stem =
                producer.path.rsplit('/').next().unwrap_or("").trim_end_matches(".ts").trim_end_matches(".tsx").trim_end_matches(".js");
            if !spec_tail.is_empty() && spec_tail.eq_ignore_ascii_case(prod_stem) {
                return true;
            }
            if let Uses::Names(names) = &imp.uses
                && names.iter().any(|n| prod_exports.contains(n.name.as_str()))
            {
                return true;
            }
        }
    }
    false
}

fn collect_reachable(start: FileId, edges: &BTreeMap<FileId, Vec<FileId>>, max_depth: usize) -> BTreeSet<FileId> {
    let mut visited = BTreeSet::new();
    let mut frontier = vec![(start, 0usize)];
    visited.insert(start);
    while let Some((node, depth)) = frontier.pop() {
        if depth >= max_depth {
            continue;
        }
        if let Some(nexts) = edges.get(&node) {
            for &nxt in nexts {
                if visited.insert(nxt) {
                    frontier.push((nxt, depth + 1));
                }
            }
        }
    }
    visited
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn looks_like_histogram_candidate(text: &str) -> bool {
    let has_inf = text.contains("POSITIVE_INFINITY") || text.contains("Infinity") || text.contains("isFinite");
    let has_text_exp = text.contains("le=") || text.contains("+Inf");
    let has_bucket_loop = text.contains(".length") && (text.contains(".push(") || text.contains("+="));
    let has_diff_loop =
        text.contains(".push(") && text.contains('-') && (text.contains("for ") || text.contains("for(") || text.contains(".forEach("));
    has_text_exp
        || (has_inf && (text.contains("length") || text.contains("push") || text.contains("for") || text.contains("return")))
        || (has_bucket_loop && (text.contains("<=") || text.contains(">=") || text.contains("slice(")))
        || has_diff_loop
}

fn push_unique_blocker(list: &mut Vec<(String, Option<HistogramSite>)>, item: (String, Option<HistogramSite>)) {
    if !list.iter().any(|(r, _)| r == &item.0) {
        list.push(item);
    }
}

// ---------------------------------------------------------------------------
// Per-File Oxc AST Extraction
// ---------------------------------------------------------------------------

#[derive(Default)]
struct FileHistogramExtract {
    producers: Vec<HistogramProducerIr>,
    exporters: Vec<HistogramExporterIr>,
    sentinel_hints: SentinelHints,
    file_blockers: Vec<(String, Option<HistogramSite>)>,
}

#[derive(Default, Clone)]
struct SentinelHints {
    allows_finite_only: bool,
    allows_explicit_infinity: bool,
    finite_only_site: Option<HistogramSite>,
    explicit_infinity_site: Option<HistogramSite>,
    strips_infinity_in_constructor: bool,
    forces_infinity_in_constructor: bool,
}

struct FileCtx<'a> {
    path: &'a str,
    text: &'a str,
    lines: LineIndex<'a>,
    digest: String,
}

impl<'a> FileCtx<'a> {
    fn site(&self, span: Span, label: impl Into<String>) -> HistogramSite {
        let s = self.lines.span(span.start, span.end);
        let excerpt = slice_excerpt(self.text, span);
        HistogramSite { path: self.path.to_string(), line: s.line, column: s.column, label: label.into(), excerpt }
    }
}

fn extract_file(path: &str, text: &str) -> FileHistogramExtract {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return FileHistogramExtract::default();
    }
    let ctx = FileCtx { path, text, lines: LineIndex::new(text), digest: digest_text(text) };

    let mut out = FileHistogramExtract::default();

    // Pass 1: Collect sentinel hints (finite-only builders vs +Infinity builders) and file-level boundary blockers.
    collect_sentinel_hints_in_stmts(&ctx, &parsed.program.body, &mut out.sentinel_hints, &mut out.file_blockers);

    // Pass 2: Extract histogram producers (classes, factory functions, or module-level function groups).
    extract_producers(&ctx, &parsed.program.body, &out.sentinel_hints, &out.file_blockers, &mut out.producers);

    // Pass 3: Extract numeric and text histogram exporters from every function/method in the file.
    extract_exporters_in_stmts(&ctx, &parsed.program.body, &mut out.exporters);

    out
}

// ---------------------------------------------------------------------------
// Sentinel & Boundary Builder Analysis
// ---------------------------------------------------------------------------

fn collect_sentinel_hints_in_stmts(
    ctx: &FileCtx<'_>,
    stmts: &[Statement<'_>],
    hints: &mut SentinelHints,
    blockers: &mut Vec<(String, Option<HistogramSite>)>,
) {
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    let name = f.id.as_ref().map_or("<anon>", |id| id.name.as_str());
                    inspect_boundary_fn(ctx, name, &f.params, &body.statements, f.span, hints, blockers);
                }
            }
            Statement::VariableDeclaration(decl) => {
                inspect_boundary_var_decl(ctx, decl, hints, blockers);
            }
            Statement::ClassDeclaration(cls) => {
                inspect_boundary_class(ctx, cls, hints, blockers);
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(body) = &f.body {
                        let name = f.id.as_ref().map_or("<anon>", |id| id.name.as_str());
                        inspect_boundary_fn(ctx, name, &f.params, &body.statements, f.span, hints, blockers);
                    }
                }
                Declaration::VariableDeclaration(v) => inspect_boundary_var_decl(ctx, v, hints, blockers),
                Declaration::ClassDeclaration(c) => inspect_boundary_class(ctx, c, hints, blockers),
                _ => {}
            },
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some(body) = &f.body {
                        let name = f.id.as_ref().map_or("default", |id| id.name.as_str());
                        inspect_boundary_fn(ctx, name, &f.params, &body.statements, f.span, hints, blockers);
                    }
                }
                ExportDefaultDeclarationKind::ClassDeclaration(c) => inspect_boundary_class(ctx, c, hints, blockers),
                ExportDefaultDeclarationKind::ArrowFunctionExpression(a) => {
                    if let Some(stmts) = arrow_body_stmts(&a.body) {
                        inspect_boundary_fn(ctx, "default", &a.params, stmts, a.span, hints, blockers);
                    }
                }
                _ => {}
            },
            Statement::BlockStatement(b) => collect_sentinel_hints_in_stmts(ctx, &b.body, hints, blockers),
            _ => {}
        }
    }
}

fn inspect_boundary_var_decl(
    ctx: &FileCtx<'_>,
    decl: &VariableDeclaration<'_>,
    hints: &mut SentinelHints,
    blockers: &mut Vec<(String, Option<HistogramSite>)>,
) {
    for d in &decl.declarations {
        let name = binding_ident(&d.id).unwrap_or("<anon>");
        let Some(init) = &d.init else { continue };
        match unwrap_expr(init) {
            Expression::ArrowFunctionExpression(a) => {
                if let Some(stmts) = arrow_body_stmts(&a.body) {
                    inspect_boundary_fn(ctx, name, &a.params, stmts, a.span, hints, blockers);
                }
            }
            Expression::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    inspect_boundary_fn(ctx, name, &f.params, &body.statements, f.span, hints, blockers);
                }
            }
            Expression::ObjectExpression(obj) => {
                for prop in &obj.properties {
                    match prop {
                        ObjectPropertyKind::ObjectProperty(p) => {
                            let pname = property_key_name(&p.key).unwrap_or("<prop>");
                            match unwrap_expr(&p.value) {
                                Expression::ArrowFunctionExpression(a) => {
                                    if let Some(stmts) = arrow_body_stmts(&a.body) {
                                        inspect_boundary_fn(ctx, pname, &a.params, stmts, a.span, hints, blockers);
                                    }
                                }
                                Expression::FunctionExpression(f) => {
                                    if let Some(body) = &f.body {
                                        inspect_boundary_fn(ctx, pname, &f.params, &body.statements, f.span, hints, blockers);
                                    }
                                }
                                _ => {}
                            }
                        }
                        ObjectPropertyKind::MethodProperty(mp) => {
                            let pname = property_key_name(&mp.key).unwrap_or("<method>");
                            if let Some(body) = &mp.value.body {
                                inspect_boundary_fn(ctx, pname, &mp.value.params, &body.statements, mp.span, hints, blockers);
                            }
                        }
                        ObjectPropertyKind::SpreadProperty(_) => {}
                    }
                }
            }
            Expression::ArrayExpression(arr) => {
                check_literal_bounds_array(ctx, arr, blockers);
            }
            _ => {}
        }
    }
}

fn inspect_boundary_class(
    ctx: &FileCtx<'_>,
    cls: &Class<'_>,
    hints: &mut SentinelHints,
    blockers: &mut Vec<(String, Option<HistogramSite>)>,
) {
    for elem in &cls.body.body {
        if let ClassElement::MethodDefinition(m) = elem
            && let Some(body) = &m.value.body
        {
            let name = property_key_name(&m.key).unwrap_or("<method>");
            inspect_boundary_fn(ctx, name, &m.value.params, &body.statements, m.span, hints, blockers);
        }
    }
}

fn inspect_boundary_fn(
    ctx: &FileCtx<'_>,
    _name: &str,
    params: &FormalParameters<'_>,
    stmts: &[Statement<'_>],
    fn_span: Span,
    hints: &mut SentinelHints,
    blockers: &mut Vec<(String, Option<HistogramSite>)>,
) {
    let mut inf_site: Option<Span> = None;
    let mut strips_inf = false;
    let mut pushes_inf_unconditionally = false;
    let mut has_desc_sort_or_reverse = false;
    let mut desc_span: Option<Span> = None;
    let mut has_nan = false;
    let mut nan_span: Option<Span> = None;

    walk_stmts_exprs(stmts, &mut |expr| {
        if is_pos_infinity_expr(expr) && inf_site.is_none() {
            inf_site = Some(expr.span());
        }
        if is_nan_expr(expr) && !has_nan {
            has_nan = true;
            nan_span = Some(expr.span());
        }
        if let Expression::ArrayExpression(arr) = unwrap_expr(expr) {
            check_literal_bounds_array(ctx, arr, blockers);
            if arr.elements.iter().any(|el| match el {
                ArrayExpressionElement::SpreadElement(_) | ArrayExpressionElement::Elision(_) => false,
                other => other.as_expression().is_some_and(is_pos_infinity_expr),
            }) {
                pushes_inf_unconditionally = true;
                if inf_site.is_none() {
                    inf_site = Some(arr.span);
                }
            }
        }
        if let Expression::CallExpression(call) = unwrap_expr(expr) {
            if let Some(m) = callee_method_name(call) {
                if (m == "push" || m == "concat") && call.arguments.iter().any(|a| a.as_expression().is_some_and(is_pos_infinity_expr)) {
                    pushes_inf_unconditionally = true;
                    if inf_site.is_none() {
                        inf_site = Some(call.span);
                    }
                }
                if m == "filter" && call.arguments.first().is_some_and(arg_filters_out_infinity) {
                    strips_inf = true;
                }
                if m == "reverse" || (m == "sort" && call.arguments.first().is_some_and(arg_is_descending_comparator)) {
                    has_desc_sort_or_reverse = true;
                    desc_span = Some(call.span);
                }
            }
            if is_is_nan_call(call) && !has_nan {
                has_nan = true;
                nan_span = Some(call.span);
            }
        }
    });

    if let Some(span) = inf_site
        && pushes_inf_unconditionally
    {
        hints.allows_explicit_infinity = true;
        if hints.explicit_infinity_site.is_none() {
            hints.explicit_infinity_site = Some(ctx.site(span, "explicit +Infinity boundary builder"));
        }
    }

    // A boundary helper accepting a numeric array/iterable without appending +Infinity allows finite-only bounds.
    let takes_array_like_param = params.items.iter().any(|p| {
        p.type_annotation.as_ref().is_some_and(|ta| type_looks_like_number_collection(ctx.text, ta.span))
            || matches!(&p.pattern, BindingPattern::BindingIdentifier(_))
    });
    if takes_array_like_param && !pushes_inf_unconditionally && body_returns_or_stores_bounds(stmts) {
        hints.allows_finite_only = true;
        if hints.finite_only_site.is_none() {
            hints.finite_only_site = Some(ctx.site(fn_span, "finite-only boundary builder"));
        }
    }
    if strips_inf {
        hints.strips_infinity_in_constructor = true;
    }
    if has_desc_sort_or_reverse {
        push_unique_blocker(
            blockers,
            (
                "unsorted or descending boundary ordering outside modeled strictly-increasing producer".to_string(),
                desc_span.map(|s| ctx.site(s, "non-ascending boundary order")),
            ),
        );
    }
    if has_nan {
        push_unique_blocker(
            blockers,
            (
                "NaN handling in boundary or bucket logic is outside the ordered real-line conservation model".to_string(),
                nan_span.map(|s| ctx.site(s, "NaN handling")),
            ),
        );
    }
}

fn check_literal_bounds_array(
    ctx: &FileCtx<'_>,
    arr: &oxc_ast::ast::ArrayExpression<'_>,
    blockers: &mut Vec<(String, Option<HistogramSite>)>,
) {
    if arr.elements.len() < 2 {
        return;
    }
    let mut nums: Vec<f64> = Vec::with_capacity(arr.elements.len());
    for el in &arr.elements {
        let Some(expr) = el.as_expression() else { return };
        if let Some(n) = eval_numeric_literal(expr) {
            nums.push(n);
        } else {
            return;
        }
    }
    for pair in nums.windows(2) {
        if pair[0].is_nan() || pair[1].is_nan() {
            push_unique_blocker(
                blockers,
                (
                    "NaN literal in boundary list is outside the ordered real-line conservation model".to_string(),
                    Some(ctx.site(arr.span, "NaN boundary literal")),
                ),
            );
            return;
        }
        if pair[0] >= pair[1] {
            push_unique_blocker(
                blockers,
                (
                    format!("unsorted or duplicate boundary literals ({} >= {}) outside modeled producer", pair[0], pair[1]),
                    Some(ctx.site(arr.span, "unsorted or duplicate boundaries")),
                ),
            );
            return;
        }
    }
}

fn body_returns_or_stores_bounds(stmts: &[Statement<'_>]) -> bool {
    let mut found = false;
    walk_stmts_exprs(stmts, &mut |expr| {
        if let Expression::CallExpression(call) = unwrap_expr(expr)
            && let Some(m) = callee_method_name(call)
            && matches!(m, "sort" | "from" | "slice" | "map" | "filter" | "fill")
        {
            found = true;
        }
        if matches!(unwrap_expr(expr), Expression::NewExpression(_)) {
            found = true;
        }
    });
    found
}

// ---------------------------------------------------------------------------
// Producer Extraction
// ---------------------------------------------------------------------------

fn extract_producers(
    ctx: &FileCtx<'_>,
    stmts: &[Statement<'_>],
    hints: &SentinelHints,
    file_blockers: &[(String, Option<HistogramSite>)],
    out: &mut Vec<HistogramProducerIr>,
) {
    // 1. Check classes in the file.
    for stmt in stmts {
        match stmt {
            Statement::ClassDeclaration(cls) => {
                if let Some(p) = try_extract_class_producer(ctx, cls, hints, file_blockers) {
                    out.push(p);
                }
            }
            Statement::ExportDeclaration(exp) => {
                if let Declaration::ClassDeclaration(cls) = &exp.declaration
                    && let Some(p) = try_extract_class_producer(ctx, cls, hints, file_blockers)
                {
                    out.push(p);
                }
            }
            Statement::ExportDefaultDeclaration(exp) => {
                if let ExportDefaultDeclarationKind::ClassDeclaration(cls) = &exp.declaration
                    && let Some(p) = try_extract_class_producer(ctx, cls, hints, file_blockers)
                {
                    out.push(p);
                }
            }
            _ => {}
        }
    }

    // 2. Check factory functions (closure-based histogram producers returning { update, snapshot }).
    visit_top_functions(stmts, &mut |name, params, body_stmts, span| {
        if let Some(p) = try_extract_factory_producer(ctx, name, params, body_stmts, span, hints, file_blockers) {
            out.push(p);
        }
    });

    // 3. Check module-level split functions (create + update + snapshot in the same file).
    if out.is_empty()
        && let Some(p) = try_extract_module_split_producer(ctx, stmts, hints, file_blockers)
    {
        out.push(p);
    }
}

struct AllocFact {
    kind: BucketAllocationKind,
    site: HistogramSite,
    strips_infinity: bool,
    forces_infinity: bool,
    blockers: Vec<(String, Option<HistogramSite>)>,
}

struct UpdateFact {
    kind: BucketUpdateKind,
    site: HistogramSite,
    blockers: Vec<(String, Option<HistogramSite>)>,
}

struct SnapshotFact {
    kind: SnapshotShapeKind,
    buckets_prop: String,
    total_prop: String,
    site: HistogramSite,
    blockers: Vec<(String, Option<HistogramSite>)>,
}

fn try_extract_class_producer(
    ctx: &FileCtx<'_>,
    cls: &Class<'_>,
    hints: &SentinelHints,
    file_blockers: &[(String, Option<HistogramSite>)],
) -> Option<HistogramProducerIr> {
    let class_name = cls.id.as_ref().map_or("<anon-class>", |id| id.name.as_str());
    let mut alloc: Option<AllocFact> = None;
    let mut update: Option<UpdateFact> = None;
    let mut snapshot: Option<SnapshotFact> = None;

    for elem in &cls.body.body {
        if let ClassElement::MethodDefinition(m) = elem
            && let Some(body) = &m.value.body
        {
            if alloc.is_none() {
                alloc = find_bucket_allocation(ctx, &body.statements);
            }
            if update.is_none() {
                update = find_bucket_update(ctx, &body.statements);
            }
            if snapshot.is_none() {
                snapshot = find_bucket_snapshot(ctx, &body.statements);
            }
        }
    }

    build_producer_from_parts(ctx, class_name, alloc?, update, snapshot?, hints, file_blockers)
}

fn try_extract_factory_producer(
    ctx: &FileCtx<'_>,
    fn_name: &str,
    _params: &FormalParameters<'_>,
    body_stmts: &[Statement<'_>],
    _fn_span: Span,
    hints: &SentinelHints,
    file_blockers: &[(String, Option<HistogramSite>)],
) -> Option<HistogramProducerIr> {
    let alloc = find_bucket_allocation(ctx, body_stmts)?;
    let mut update = find_bucket_update(ctx, body_stmts);
    let mut snapshot = find_bucket_snapshot(ctx, body_stmts);

    // Inspect nested functions/methods inside the factory (e.g., returned object `{ update(...) {}, snapshot() {} }`).
    walk_nested_fn_bodies(body_stmts, &mut |nested_stmts| {
        if update.is_none() {
            update = find_bucket_update(ctx, nested_stmts);
        }
        if snapshot.is_none() {
            snapshot = find_bucket_snapshot(ctx, nested_stmts);
        }
    });

    build_producer_from_parts(ctx, fn_name, alloc, update, snapshot?, hints, file_blockers)
}

fn try_extract_module_split_producer(
    ctx: &FileCtx<'_>,
    stmts: &[Statement<'_>],
    hints: &SentinelHints,
    file_blockers: &[(String, Option<HistogramSite>)],
) -> Option<HistogramProducerIr> {
    let mut alloc: Option<(String, AllocFact)> = None;
    let mut update: Option<UpdateFact> = None;
    let mut snapshot: Option<SnapshotFact> = None;

    visit_top_functions(stmts, &mut |name, _params, body_stmts, _span| {
        if alloc.is_none()
            && let Some(a) = find_bucket_allocation(ctx, body_stmts)
        {
            alloc = Some((name.to_string(), a));
        }
        if update.is_none() {
            update = find_bucket_update(ctx, body_stmts);
        }
        if snapshot.is_none() {
            snapshot = find_bucket_snapshot(ctx, body_stmts);
        }
    });

    let (name, alloc_fact) = alloc?;
    build_producer_from_parts(ctx, &name, alloc_fact, update, snapshot?, hints, file_blockers)
}

fn build_producer_from_parts(
    ctx: &FileCtx<'_>,
    name: &str,
    alloc: AllocFact,
    update: Option<UpdateFact>,
    snapshot: SnapshotFact,
    hints: &SentinelHints,
    file_blockers: &[(String, Option<HistogramSite>)],
) -> Option<HistogramProducerIr> {
    let mut blockers = file_blockers.to_vec();
    for b in alloc.blockers {
        push_unique_blocker(&mut blockers, b);
    }
    if let Some(u) = &update {
        for b in &u.blockers {
            push_unique_blocker(&mut blockers, b.clone());
        }
    }
    for b in snapshot.blockers {
        push_unique_blocker(&mut blockers, b);
    }

    let strips_inf = alloc.strips_infinity || hints.strips_infinity_in_constructor;
    let forces_inf = alloc.forces_infinity || hints.forces_infinity_in_constructor;
    let allows_finite_only = !forces_inf;
    let allows_explicit_infinity = !strips_inf && (hints.allows_explicit_infinity || forces_inf);

    let sentinels = SentinelCapabilities {
        allows_finite_only,
        allows_explicit_infinity,
        finite_only_site: hints.finite_only_site.clone().or_else(|| Some(alloc.site.clone())),
        explicit_infinity_site: hints.explicit_infinity_site.clone(),
    };

    Some(HistogramProducerIr {
        path: ctx.path.to_string(),
        name: name.to_string(),
        source_digest: ctx.digest.clone(),
        buckets_prop: snapshot.buckets_prop,
        total_prop: snapshot.total_prop,
        allocation: alloc.kind,
        update: update.as_ref().map_or(BucketUpdateKind::FirstBoundAtLeastSample, |u| u.kind.clone()),
        snapshot: snapshot.kind,
        sentinels,
        allocation_site: alloc.site,
        update_site: update.map(|u| u.site),
        snapshot_site: snapshot.site,
        blockers,
    })
}

fn find_bucket_allocation(ctx: &FileCtx<'_>, stmts: &[Statement<'_>]) -> Option<AllocFact> {
    let mut len_aliases: BTreeSet<String> = BTreeSet::new();
    let mut found_plus_one: Option<Span> = None;
    let mut found_exact: Option<Span> = None;
    let mut strips_infinity = false;
    let mut forces_infinity = false;
    let mut blockers: Vec<(String, Option<HistogramSite>)> = Vec::new();

    // Track `const size = bounds.length` aliases.
    for stmt in stmts {
        if let Statement::VariableDeclaration(decl) = stmt {
            for d in &decl.declarations {
                if let Some(id) = binding_ident(&d.id)
                    && let Some(init) = &d.init
                    && is_length_access(unwrap_expr(init))
                {
                    len_aliases.insert(id.to_string());
                }
            }
        }
    }

    walk_stmts_exprs(stmts, &mut |expr| {
        let u = unwrap_expr(expr);
        // Detect fixed-width typed array bucket counts (counter wrap soundness blocker).
        if let Expression::NewExpression(ne) = u
            && let Some(ctor) = ident_name(&ne.callee)
        {
            if is_fixed_width_typed_array(ctor) {
                push_unique_blocker(
                    &mut blockers,
                    (
                        format!("counter wrap: fixed-width `{ctor}` bucket counts can wrap modulo 2^W"),
                        Some(ctx.site(ne.span, "fixed-width counter allocation")),
                    ),
                );
                if found_plus_one.is_none()
                    && ne.arguments.first().and_then(|a| a.as_expression()).is_some_and(|e| is_len_plus_one(e, &len_aliases))
                {
                    found_plus_one = Some(ne.span);
                }
            }
            if ctor == "Array"
                && let Some(arg0) = ne.arguments.first().and_then(|a| a.as_expression())
            {
                if is_len_plus_one(arg0, &len_aliases) {
                    found_plus_one = Some(ne.span);
                } else if is_len_expr(arg0, &len_aliases) && found_exact.is_none() {
                    found_exact = Some(ne.span);
                }
            }
        }
        if let Expression::CallExpression(call) = u {
            if let Some(ctor) = ident_name(&call.callee)
                && ctor == "Array"
                && let Some(arg0) = call.arguments.first().and_then(|a| a.as_expression())
            {
                if is_len_plus_one(arg0, &len_aliases) {
                    found_plus_one = Some(call.span);
                } else if is_len_expr(arg0, &len_aliases) && found_exact.is_none() {
                    found_exact = Some(call.span);
                }
            }
            if let Some(m) = callee_method_name(call) {
                if m == "from"
                    && let Some(arg0) = call.arguments.first().and_then(|a| a.as_expression())
                    && let Expression::ObjectExpression(obj) = unwrap_expr(arg0)
                {
                    for p in &obj.properties {
                        if let ObjectPropertyKind::ObjectProperty(prop) = p
                            && property_key_name(&prop.key) == Some("length")
                        {
                            if is_len_plus_one(&prop.value, &len_aliases) {
                                found_plus_one = Some(call.span);
                            } else if is_len_expr(&prop.value, &len_aliases) && found_exact.is_none() {
                                found_exact = Some(call.span);
                            }
                        }
                    }
                }
                if m == "filter" && call.arguments.first().is_some_and(arg_filters_out_infinity) {
                    strips_infinity = true;
                }
                if (m == "push" || m == "concat") && call.arguments.iter().any(|a| a.as_expression().is_some_and(is_pos_infinity_expr)) {
                    forces_infinity = true;
                }
            }
        }
        // Detect `[...bounds.map(() => 0), 0]`
        if let Expression::ArrayExpression(arr) = u
            && arr.elements.len() == 2
            && matches!(arr.elements[0], ArrayExpressionElement::SpreadElement(_))
            && arr.elements[1].as_expression().and_then(eval_numeric_literal) == Some(0.0)
        {
            found_plus_one = Some(arr.span);
        }
    });

    if let Some(span) = found_plus_one {
        return Some(AllocFact {
            kind: BucketAllocationKind::BoundariesPlusOverflow,
            site: ctx.site(span, "histogram bucket allocation (boundaries.length + 1)"),
            strips_infinity,
            forces_infinity,
            blockers,
        });
    }
    if let Some(span) = found_exact {
        // Also check if a separate `values.push(0)` follows in the same block!
        let has_extra_zero_push = stmts_have_push_zero(stmts);
        let kind = if has_extra_zero_push { BucketAllocationKind::BoundariesPlusOverflow } else { BucketAllocationKind::BoundariesOnly };
        return Some(AllocFact { kind, site: ctx.site(span, "histogram bucket allocation"), strips_infinity, forces_infinity, blockers });
    }
    None
}

fn find_bucket_update(ctx: &FileCtx<'_>, stmts: &[Statement<'_>]) -> Option<UpdateFact> {
    let mut has_bound_cmp = false;
    let mut has_bucket_inc = false;
    let mut has_count_inc = false;
    let mut has_break_or_bsearch = false;
    let mut update_span: Option<Span> = None;
    let mut blockers: Vec<(String, Option<HistogramSite>)> = Vec::new();

    for stmt in stmts {
        if matches!(stmt, Statement::WhileStatement(_)) {
            has_break_or_bsearch = true;
        }
    }

    walk_stmts_exprs(stmts, &mut |expr| {
        let u = unwrap_expr(expr);
        if let Expression::BinaryExpression(bin) = u {
            if matches!(
                bin.operator,
                BinaryOperator::LessEqualThan | BinaryOperator::GreaterEqualThan | BinaryOperator::LessThan | BinaryOperator::GreaterThan
            ) && (contains_computed_index(&bin.left) || contains_computed_index(&bin.right))
            {
                has_bound_cmp = true;
                if update_span.is_none() {
                    update_span = Some(bin.span);
                }
            }
            if matches!(bin.operator, BinaryOperator::Remainder | BinaryOperator::BitwiseAnd | BinaryOperator::BitwiseOR)
                && is_counter_wrap_rhs(&bin.right)
            {
                push_unique_blocker(
                    &mut blockers,
                    (
                        "counter wrap: modulo or bitmask arithmetic on bucket counts".to_string(),
                        Some(ctx.site(bin.span, "counter wrap arithmetic")),
                    ),
                );
            }
        }
        if let Expression::AssignmentExpression(assign) = u {
            let is_inc = matches!(assign.operator, AssignmentOperator::Addition)
                || (matches!(assign.operator, AssignmentOperator::Assign) && is_add_one(&assign.right));
            if is_inc {
                match &assign.left {
                    AssignmentTarget::ComputedMemberExpression(_) => {
                        has_bucket_inc = true;
                        if update_span.is_none() {
                            update_span = Some(assign.span);
                        }
                    }
                    AssignmentTarget::AssignmentTargetIdentifier(_) | AssignmentTarget::StaticMemberExpression(_) => {
                        has_count_inc = true;
                    }
                    _ => {}
                }
            }
        }
        if let Expression::UpdateExpression(upd) = u
            && matches!(upd.operator, UpdateOperator::Increment)
        {
            match &upd.argument {
                SimpleAssignmentTarget::ComputedMemberExpression(_) => {
                    has_bucket_inc = true;
                    if update_span.is_none() {
                        update_span = Some(upd.span);
                    }
                }
                SimpleAssignmentTarget::AssignmentTargetIdentifier(_) | SimpleAssignmentTarget::StaticMemberExpression(_) => {
                    has_count_inc = true;
                }
                _ => {}
            }
        }
        if is_nan_expr(u) || matches!(u, Expression::CallExpression(c) if is_is_nan_call(c)) {
            push_unique_blocker(
                &mut blockers,
                (
                    "NaN handling in histogram update is outside the ordered real-line conservation model".to_string(),
                    Some(ctx.site(u.span(), "NaN handling in update")),
                ),
            );
        }
    });

    if !has_break_or_bsearch {
        has_break_or_bsearch = stmts_contain_break_or_return_in_loop(stmts);
    }

    if has_bound_cmp && has_bucket_inc && has_count_inc {
        let kind = if has_break_or_bsearch { BucketUpdateKind::FirstBoundAtLeastSample } else { BucketUpdateKind::CumulativeOnWrite };
        Some(UpdateFact { kind, site: ctx.site(update_span.unwrap_or_default(), "histogram sample update"), blockers })
    } else {
        None
    }
}

fn find_bucket_snapshot(ctx: &FileCtx<'_>, stmts: &[Statement<'_>]) -> Option<SnapshotFact> {
    let mut pair_push_var: Option<String> = None;
    let mut pair_push_span: Option<Span> = None;
    let mut has_prefix_sum = false;
    let mut truncates_last = false;
    let mut blockers: Vec<(String, Option<HistogramSite>)> = Vec::new();

    // Check for temporal delta resets inside snapshot (`values.fill(0)` or `count = 0`).
    walk_stmts_exprs(stmts, &mut |expr| {
        let u = unwrap_expr(expr);
        if let Expression::CallExpression(call) = u
            && callee_method_name(call) == Some("fill")
            && call.arguments.first().and_then(|a| a.as_expression()).and_then(eval_numeric_literal) == Some(0.0)
        {
            push_unique_blocker(
                &mut blockers,
                (
                    "temporal delta reset: snapshot clears bucket counters via `.fill(0)`".to_string(),
                    Some(ctx.site(call.span, "temporal reset in snapshot")),
                ),
            );
        }
    });

    // Look for a loop pushing `[bound, count]` 2-tuples into an array.
    for stmt in stmts {
        if let Statement::ForStatement(f) = stmt {
            if let Some(test) = &f.test
                && is_len_minus_one_test(test)
            {
                truncates_last = true;
            }
            inspect_snapshot_loop_body(&f.body, &mut pair_push_var, &mut pair_push_span, &mut has_prefix_sum);
        } else if let Statement::ForOfStatement(f) = stmt {
            inspect_snapshot_loop_body(&f.body, &mut pair_push_var, &mut pair_push_span, &mut has_prefix_sum);
        }
    }

    let buckets_var = pair_push_var?;
    let snap_span = pair_push_span?;

    // Find the returned object literal containing the buckets array variable and a total count property.
    let mut buckets_prop: Option<String> = None;
    let mut total_prop: Option<String> = None;
    let mut ret_span = snap_span;

    for stmt in stmts {
        if let Statement::ReturnStatement(ret) = stmt
            && let Some(arg) = &ret.argument
            && let Expression::ObjectExpression(obj) = unwrap_expr(arg)
        {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop
                    && let Some(key) = property_key_name(&p.key)
                {
                    let val = unwrap_expr(&p.value);
                    if ident_name(val) == Some(buckets_var.as_str()) {
                        buckets_prop = Some(key.to_string());
                        ret_span = obj.span;
                    } else if total_prop.is_none() && looks_like_total_prop(key, val) {
                        total_prop = Some(key.to_string());
                    }
                }
            }
            // Fallback: pick any scalar field that isn't buckets/min/max/sum if total_prop wasn't matched by shape.
            if buckets_prop.is_some() && total_prop.is_none() {
                for prop in &obj.properties {
                    if let ObjectPropertyKind::ObjectProperty(p) = prop
                        && let Some(key) = property_key_name(&p.key)
                        && buckets_prop.as_deref() != Some(key)
                        && !matches!(key, "sum" | "min" | "max")
                    {
                        total_prop = Some(key.to_string());
                        break;
                    }
                }
            }
        }
    }

    let buckets_prop = buckets_prop?;
    let total_prop = total_prop?;
    let kind = if truncates_last {
        SnapshotShapeKind::CumulativeTruncatedLast
    } else if has_prefix_sum {
        SnapshotShapeKind::CumulativePairsWithTotal
    } else {
        SnapshotShapeKind::NonCumulativePairsWithTotal
    };

    Some(SnapshotFact { kind, buckets_prop, total_prop, site: ctx.site(ret_span, "histogram cumulative snapshot"), blockers })
}

fn inspect_snapshot_loop_body(
    body: &Statement<'_>,
    pair_push_var: &mut Option<String>,
    pair_push_span: &mut Option<Span>,
    has_prefix_sum: &mut bool,
) {
    let slice = std::slice::from_ref(body);
    walk_stmts_exprs(slice, &mut |expr| {
        let u = unwrap_expr(expr);
        if let Expression::AssignmentExpression(assign) = u
            && matches!(assign.operator, AssignmentOperator::Addition)
            && matches!(assign.left, AssignmentTarget::AssignmentTargetIdentifier(_))
            && contains_computed_index(&assign.right)
        {
            *has_prefix_sum = true;
        }
        if let Expression::CallExpression(call) = u
            && callee_method_name(call) == Some("push")
            && call.arguments.len() == 1
            && let Some(arg0) = call.arguments[0].as_expression()
            && let Expression::ArrayExpression(pair) = unwrap_expr(arg0)
            && pair.elements.len() == 2
            && let Some(recv) = callee_object_ident(call)
        {
            *pair_push_var = Some(recv.to_string());
            *pair_push_span = Some(call.span);
        }
    });
}

fn looks_like_total_prop(key: &str, val: &Expression<'_>) -> bool {
    let key_lower = key.to_ascii_lowercase();
    if key_lower.contains("count") || key_lower.contains("total") || key_lower.contains("obs") || key_lower.contains("sample") {
        return true;
    }
    if let Some(id) = ident_name(val) {
        let id_lower = id.to_ascii_lowercase();
        return id_lower.contains("count") || id_lower.contains("total");
    }
    if let Expression::StaticMemberExpression(sm) = val {
        let p_lower = sm.property.name.as_str().to_ascii_lowercase();
        return p_lower.contains("count") || p_lower.contains("total");
    }
    false
}

// ---------------------------------------------------------------------------
// Exporter Extraction (Numeric OTLP/OTel & Text Prometheus)
// ---------------------------------------------------------------------------

fn extract_exporters_in_stmts(ctx: &FileCtx<'_>, stmts: &[Statement<'_>], out: &mut Vec<HistogramExporterIr>) {
    visit_all_functions(stmts, &mut |name, params, body_stmts, span| {
        let mut param_names: BTreeSet<String> = BTreeSet::new();
        for p in &params.items {
            collect_binding_idents(&p.pattern, &mut param_names);
        }
        let mut found_in_fn = false;
        visit_stmt_blocks(body_stmts, &mut |block_stmts| {
            if let Some(exp) = try_extract_text_exporter(ctx, name, &param_names, block_stmts, span) {
                if !out.iter().any(|e| e.loop_site == exp.loop_site) {
                    out.push(exp);
                }
                found_in_fn = true;
            } else if let Some(exp) = try_extract_numeric_exporter(ctx, name, &param_names, block_stmts, span) {
                if !out.iter().any(|e| e.loop_site == exp.loop_site) {
                    out.push(exp);
                }
                found_in_fn = true;
            }
        });
        let _ = found_in_fn;
    });
}

fn visit_stmt_blocks<'a>(stmts: &'a [Statement<'a>], visit: &mut impl FnMut(&'a [Statement<'a>])) {
    visit(stmts);
    for stmt in stmts {
        match stmt {
            Statement::BlockStatement(b) => visit_stmt_blocks(&b.body, visit),
            Statement::IfStatement(ifs) => {
                visit_stmt_blocks(stmt_as_slice(&ifs.consequent), visit);
                if let Some(alt) = &ifs.alternate {
                    visit_stmt_blocks(stmt_as_slice(alt), visit);
                }
            }
            Statement::SwitchStatement(sw) => {
                for case in &sw.cases {
                    visit_stmt_blocks(&case.consequent, visit);
                }
            }
            Statement::TryStatement(t) => {
                visit_stmt_blocks(&t.block.body, visit);
                if let Some(h) = &t.handler {
                    visit_stmt_blocks(&h.body.body, visit);
                }
                if let Some(fin) = &t.finalizer {
                    visit_stmt_blocks(&fin.body, visit);
                }
            }
            _ => {}
        }
    }
}

/// Information about a single bucket iteration loop over `[bound, count]` pairs.
struct BucketLoopView<'a> {
    stmt_index: usize,
    span: Span,
    buckets_prop_hint: Option<String>,
    bound_var: Option<String>,
    count_var: Option<String>,
    tuple_var: Option<String>,
    index_var: Option<String>,
    loop_excludes_last_entry: bool,
    pre_filtered_skip_infinity: bool,
    body_stmts: &'a [Statement<'a>],
}

fn try_extract_numeric_exporter(
    ctx: &FileCtx<'_>,
    fn_name: &str,
    param_names: &BTreeSet<String>,
    stmts: &[Statement<'_>],
    fn_span: Span,
) -> Option<HistogramExporterIr> {
    // Collect `const size = state.buckets.length` aliases and `let prev = 0` accumulators before loops.
    let mut len_aliases: BTreeMap<String, String> = BTreeMap::new();
    let mut zero_inits: BTreeSet<String> = BTreeSet::new();

    for stmt in stmts {
        if let Statement::VariableDeclaration(decl) = stmt {
            for d in &decl.declarations {
                if let Some(id) = binding_ident(&d.id)
                    && let Some(init) = &d.init
                {
                    let u = unwrap_expr(init);
                    if let Some(base) = length_access_base(u) {
                        len_aliases.insert(id.to_string(), base);
                    }
                    if eval_numeric_literal(u) == Some(0.0) {
                        zero_inits.insert(id.to_string());
                    }
                }
            }
        }
    }

    // Try every candidate bucket loop in `stmts` until one matches numeric bounds + counts pushes.
    let candidates = find_bucket_loops(stmts, &len_aliases);
    for loop_view in candidates {
        let mut index_vars: BTreeSet<String> = BTreeSet::new();
        if let Some(iv) = &loop_view.index_var {
            index_vars.insert(iv.clone());
        }
        for v in &zero_inits {
            if stmts_increment_ident(loop_view.body_stmts, v) {
                index_vars.insert(v.clone());
            }
        }

        let (bound_var, count_var, tuple_var) = resolve_loop_pair_vars(&loop_view);
        let loop_analysis = analyze_numeric_loop_stmts(
            loop_view.body_stmts,
            bound_var.as_deref(),
            count_var.as_deref(),
            tuple_var.as_deref(),
            &index_vars,
            &len_aliases,
            &zero_inits,
        );

        let (Some(counts_arr), Some(_bounds_arr), Some(count_step)) =
            (loop_analysis.counts_array, loop_analysis.bounds_array, loop_analysis.count_step)
        else {
            continue;
        };
        let prev_var = loop_analysis.prev_var;

        let mut bound_policy = if loop_view.pre_filtered_skip_infinity {
            NumericBoundPolicy::SkipPosInfinity
        } else if loop_view.loop_excludes_last_entry {
            NumericBoundPolicy::DropLastIndex
        } else {
            NumericBoundPolicy::EmitAll
        };
        let mut skip_count_when_bound_skipped = loop_view.pre_filtered_skip_infinity;
        if let Some(bp) = loop_analysis.bound_policy {
            bound_policy = bp;
            skip_count_when_bound_skipped = loop_analysis.skip_count_when_bound_skipped;
        }

        // Inspect statements AFTER the loop for tail bucket append (`counts.push(...)` or `[...counts, tail]`).
        let after_stmts = &stmts[loop_view.stmt_index + 1..];
        let mut tail_policy = NumericTailPolicy::None;
        let mut tail_site: Option<HistogramSite> = None;
        let mut total_prop_hint: Option<String> = None;
        let mut loop_excludes_last_entry = loop_view.loop_excludes_last_entry;

        walk_stmts_exprs(after_stmts, &mut |expr| {
            let u = unwrap_expr(expr);
            if let Expression::CallExpression(call) = u
                && callee_method_name(call) == Some("push")
                && callee_chain_key(call).as_deref() == Some(counts_arr.as_str())
                && let Some(arg0) = call.arguments.first().and_then(|a| a.as_expression())
            {
                classify_tail_expr(
                    ctx,
                    arg0,
                    call.span,
                    prev_var.as_deref(),
                    &mut loop_excludes_last_entry,
                    &mut bound_policy,
                    &mut skip_count_when_bound_skipped,
                    &mut tail_policy,
                    &mut tail_site,
                    &mut total_prop_hint,
                );
            }
            if let Expression::ArrayExpression(arr) = u
                && arr.elements.len() == 2
                && let ArrayExpressionElement::SpreadElement(sp) = &arr.elements[0]
                && expr_chain_key(unwrap_expr(&sp.argument)).as_deref() == Some(counts_arr.as_str())
                && let Some(tail_e) = arr.elements[1].as_expression()
            {
                classify_tail_expr(
                    ctx,
                    tail_e,
                    arr.span,
                    prev_var.as_deref(),
                    &mut loop_excludes_last_entry,
                    &mut bound_policy,
                    &mut skip_count_when_bound_skipped,
                    &mut tail_policy,
                    &mut tail_site,
                    &mut total_prop_hint,
                );
            }
        });

        if total_prop_hint.is_none() {
            total_prop_hint = find_total_prop_in_stmts(after_stmts);
        }

        let mut blockers = collect_exporter_blockers(ctx, stmts, param_names, &counts_arr);
        if loop_analysis.has_blocker {
            for b in loop_analysis.blockers {
                push_unique_blocker(&mut blockers, b);
            }
        }

        return Some(HistogramExporterIr {
            path: ctx.path.to_string(),
            name: fn_name.to_string(),
            source_digest: ctx.digest.clone(),
            kind: ExporterKind::Numeric(NumericLoopIr {
                bound_policy,
                count_step,
                tail_policy,
                skip_count_when_bound_skipped,
                loop_excludes_last_entry,
                exports_total: true,
            }),
            buckets_prop_hint: loop_view.buckets_prop_hint,
            total_prop_hint,
            site: ctx.site(fn_span, format!("numeric histogram exporter `{fn_name}`")),
            loop_site: ctx.site(loop_view.span, "numeric exporter bucket loop"),
            tail_site,
            blockers,
        });
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn classify_tail_expr(
    ctx: &FileCtx<'_>,
    tail_expr: &Expression<'_>,
    span: Span,
    prev_var: Option<&str>,
    loop_excludes_last_entry: &mut bool,
    bound_policy: &mut NumericBoundPolicy,
    skip_count_when_bound_skipped: &mut bool,
    tail_policy: &mut NumericTailPolicy,
    tail_site: &mut Option<HistogramSite>,
    total_prop_hint: &mut Option<String>,
) {
    let inner = unwrap_math_max_zero(unwrap_expr(tail_expr));
    if let Expression::BinaryExpression(bin) = inner
        && matches!(bin.operator, BinaryOperator::Subtraction)
    {
        let subtrahend_is_prev = prev_var.is_some_and(|pv| ident_name(&bin.right) == Some(pv));
        if subtrahend_is_prev {
            if is_last_bucket_count_access(&bin.left) {
                *loop_excludes_last_entry = false;
                *bound_policy = NumericBoundPolicy::DropLastIndex;
                *skip_count_when_bound_skipped = false;
                *tail_policy = NumericTailPolicy::None;
                *tail_site = Some(ctx.site(span, "tail count from last bucket entry only"));
            } else {
                *tail_policy = NumericTailPolicy::TotalMinusLastCumulative;
                *tail_site = Some(ctx.site(span, "tail count (total - last cumulative)"));
                if let Some(prop) = extract_total_prop_name(&bin.left) {
                    *total_prop_hint = Some(prop);
                }
            }
        }
    } else if eval_numeric_literal(inner) == Some(0.0) {
        *tail_policy = NumericTailPolicy::ConstantZero;
        *tail_site = Some(ctx.site(span, "constant zero tail count"));
    } else if let Some(prop) = extract_total_prop_name(inner) {
        *tail_policy = NumericTailPolicy::FullTotal;
        *tail_site = Some(ctx.site(span, "tail count using full total without subtracting prev"));
        *total_prop_hint = Some(prop);
    } else if prev_var.is_none_or(|pv| ident_name(inner) != Some(pv)) && ident_name(inner).is_some() {
        *tail_policy = NumericTailPolicy::FullTotal;
        *tail_site = Some(ctx.site(span, "tail count using full total"));
    }
}

fn try_extract_text_exporter(
    ctx: &FileCtx<'_>,
    fn_name: &str,
    param_names: &BTreeSet<String>,
    stmts: &[Statement<'_>],
    fn_span: Span,
) -> Option<HistogramExporterIr> {
    let fn_text = slice_raw(ctx.text, fn_span);
    if !fn_text.contains("le=") && !fn_text.contains("+Inf") {
        return None;
    }

    let mut len_aliases: BTreeMap<String, String> = BTreeMap::new();
    for stmt in stmts {
        if let Statement::VariableDeclaration(decl) = stmt {
            for d in &decl.declarations {
                if let Some(id) = binding_ident(&d.id)
                    && let Some(init) = &d.init
                    && let Some(base) = length_access_base(unwrap_expr(init))
                {
                    len_aliases.insert(id.to_string(), base);
                }
            }
        }
    }

    let candidates = find_bucket_loops(stmts, &len_aliases);
    for loop_view in candidates {
        let (bound_var, count_var, tuple_var) = resolve_loop_pair_vars(&loop_view);
        let loop_text = slice_raw(ctx.text, loop_view.span);
        let after_stmts = &stmts[loop_view.stmt_index + 1..];
        let after_has_plus_inf = stmts_mention_plus_inf(after_stmts);
        let loop_has_le = loop_text.contains("le=") || loop_text.contains("\"le\"") || loop_text.contains("'le'");
        if !loop_has_le {
            continue;
        }
        // Require either `le="+Inf"` after/in the loop or `le=` formatting referencing the loop's bound variable.
        let loop_formats_bound = bound_var.as_deref().is_some_and(|b| loop_text.contains(b))
            || tuple_var.as_deref().is_some_and(|t| loop_text.contains(t))
            || after_has_plus_inf;
        if !loop_formats_bound {
            continue;
        }

        let mut bound_policy =
            if loop_view.pre_filtered_skip_infinity { TextBoundPolicy::SkipPosInfinity } else { TextBoundPolicy::PrintAllRaw };

        if bound_policy == TextBoundPolicy::PrintAllRaw {
            if loop_body_skips_pos_infinity(loop_view.body_stmts, bound_var.as_deref(), tuple_var.as_deref()) {
                bound_policy = TextBoundPolicy::SkipPosInfinity;
            } else if loop_body_maps_infinity_to_plus_inf(loop_view.body_stmts, bound_var.as_deref(), tuple_var.as_deref()) {
                bound_policy = TextBoundPolicy::MapPosInfinityToPlusInf;
            }
        }

        let mut tail_policy = TextTailPolicy::None;
        let mut tail_site: Option<HistogramSite> = None;
        for stmt in after_stmts {
            if stmt_mentions_plus_inf(stmt) {
                let guarded = matches!(stmt, Statement::IfStatement(_));
                tail_policy = if guarded { TextTailPolicy::AppendPlusInfIfMissing } else { TextTailPolicy::AppendPlusInfTotal };
                tail_site = Some(ctx.site(stmt.span(), "terminal le=\"+Inf\" emission"));
                break;
            }
        }

        let emits_cumulative = !loop_body_subtracts_prev_from_count(loop_view.body_stmts, count_var.as_deref());
        let total_prop_hint = find_total_prop_in_stmts(after_stmts);
        let blockers = collect_exporter_blockers(ctx, stmts, param_names, "");

        return Some(HistogramExporterIr {
            path: ctx.path.to_string(),
            name: fn_name.to_string(),
            source_digest: ctx.digest.clone(),
            kind: ExporterKind::Text(TextLoopIr { bound_policy, tail_policy, emits_cumulative, exports_total: true }),
            buckets_prop_hint: loop_view.buckets_prop_hint,
            total_prop_hint,
            site: ctx.site(fn_span, format!("text histogram exporter `{fn_name}`")),
            loop_site: ctx.site(loop_view.span, "text exporter bucket loop"),
            tail_site,
            blockers,
        });
    }
    None
}

fn find_bucket_loops<'a>(stmts: &'a [Statement<'a>], len_aliases: &BTreeMap<String, String>) -> Vec<BucketLoopView<'a>> {
    let mut out = Vec::new();
    for (idx, stmt) in stmts.iter().enumerate() {
        match stmt {
            Statement::ForOfStatement(f) => {
                let (base_expr, excludes_last, pre_filtered_inf) = unwrap_bucket_iterable(&f.right);
                let (bound_var, count_var, tuple_var) = extract_for_of_left(&f.left);
                let body_stmts = stmt_as_slice(&f.body);
                if bound_var.is_some() || tuple_var.is_some() {
                    out.push(BucketLoopView {
                        stmt_index: idx,
                        span: f.span,
                        buckets_prop_hint: extract_member_prop_name(base_expr),
                        bound_var,
                        count_var,
                        tuple_var,
                        index_var: None,
                        loop_excludes_last_entry: excludes_last,
                        pre_filtered_skip_infinity: pre_filtered_inf,
                        body_stmts,
                    });
                }
            }
            Statement::ForStatement(f) => {
                let index_var = f.init.as_ref().and_then(extract_for_init_ident);
                let excludes_last = f.test.as_ref().is_some_and(is_len_minus_one_test);
                let body_stmts = stmt_as_slice(&f.body);
                if let Some((_base_expr, prop_hint)) = find_indexed_buckets_in_for(f.test.as_ref(), body_stmts, len_aliases) {
                    out.push(BucketLoopView {
                        stmt_index: idx,
                        span: f.span,
                        buckets_prop_hint: prop_hint,
                        bound_var: None,
                        count_var: None,
                        tuple_var: None,
                        index_var,
                        loop_excludes_last_entry: excludes_last,
                        pre_filtered_skip_infinity: false,
                        body_stmts,
                    });
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::CallExpression(call) = unwrap_expr(&es.expression)
                    && callee_method_name(call) == Some("forEach")
                    && let Some(recv) = callee_object_expr(call)
                    && let Some(cb) = call.arguments.first().and_then(|a| a.as_expression())
                {
                    let (base_expr, excludes_last, pre_filtered_inf) = unwrap_bucket_iterable(recv);
                    if let Some(parts) = extract_callback_loop(cb) {
                        out.push(BucketLoopView {
                            stmt_index: idx,
                            span: es.span,
                            buckets_prop_hint: extract_member_prop_name(base_expr),
                            bound_var: parts.bound_var,
                            count_var: parts.count_var,
                            tuple_var: parts.tuple_var,
                            index_var: parts.index_var,
                            loop_excludes_last_entry: excludes_last,
                            pre_filtered_skip_infinity: pre_filtered_inf,
                            body_stmts: parts.body_stmts,
                        });
                    }
                }
            }
            _ => {}
        }
    }
    out
}

fn unwrap_bucket_iterable<'a>(expr: &'a Expression<'a>) -> (&'a Expression<'a>, bool, bool) {
    let u = unwrap_expr(expr);
    if let Expression::CallExpression(call) = u
        && let Some(m) = callee_method_name(call)
        && let Some(recv) = callee_object_expr(call)
    {
        if m == "slice" && is_slice_drop_last(call) {
            let (base, _, pre_inf) = unwrap_bucket_iterable(recv);
            return (base, true, pre_inf);
        }
        if m == "filter" && call.arguments.first().is_some_and(arg_filters_out_infinity) {
            let (base, ex_last, _) = unwrap_bucket_iterable(recv);
            return (base, ex_last, true);
        }
    }
    (u, false, false)
}

fn is_slice_drop_last(call: &CallExpression<'_>) -> bool {
    if call.arguments.len() != 2 {
        return false;
    }
    let a0 = call.arguments[0].as_expression().and_then(eval_numeric_literal);
    let a1 = call.arguments[1].as_expression();
    if a0 != Some(0.0) {
        return false;
    }
    let Some(a1) = a1 else { return false };
    if eval_numeric_literal(a1) == Some(-1.0) {
        return true;
    }
    if let Expression::BinaryExpression(bin) = unwrap_expr(a1)
        && matches!(bin.operator, BinaryOperator::Subtraction)
        && eval_numeric_literal(&bin.right) == Some(1.0)
        && is_length_access(unwrap_expr(&bin.left))
    {
        return true;
    }
    false
}

fn resolve_loop_pair_vars(loop_view: &BucketLoopView<'_>) -> (Option<String>, Option<String>, Option<String>) {
    let mut bound_var = loop_view.bound_var.clone();
    let mut count_var = loop_view.count_var.clone();
    let mut tuple_var = loop_view.tuple_var.clone();
    if bound_var.is_some() && count_var.is_some() {
        return (bound_var, count_var, tuple_var);
    }
    for stmt in loop_view.body_stmts {
        if let Statement::VariableDeclaration(decl) = stmt {
            for d in &decl.declarations {
                if let BindingPattern::ArrayPattern(ap) = &d.id
                    && ap.elements.len() >= 2
                {
                    if bound_var.is_none() {
                        bound_var = ap.elements[0].as_binding_pattern().and_then(binding_ident).map(str::to_string);
                    }
                    if count_var.is_none() {
                        count_var = ap.elements[1].as_binding_pattern().and_then(binding_ident).map(str::to_string);
                    }
                }
                if let Some(id) = binding_ident(&d.id)
                    && let Some(init) = &d.init
                    && let Expression::ComputedMemberExpression(cm) = unwrap_expr(init)
                {
                    let idx_num = eval_numeric_literal(&cm.expression);
                    if idx_num == Some(0.0) && bound_var.is_none() {
                        bound_var = Some(id.to_string());
                    } else if idx_num == Some(1.0) && count_var.is_none() {
                        count_var = Some(id.to_string());
                    } else if idx_num.is_none() && tuple_var.is_none() {
                        tuple_var = Some(id.to_string());
                    }
                }
            }
        }
    }
    (bound_var, count_var, tuple_var)
}

struct NumericLoopAnalysis {
    bounds_array: Option<String>,
    counts_array: Option<String>,
    prev_var: Option<String>,
    count_step: Option<NumericCountStep>,
    bound_policy: Option<NumericBoundPolicy>,
    skip_count_when_bound_skipped: bool,
    has_blocker: bool,
    blockers: Vec<(String, Option<HistogramSite>)>,
}

fn analyze_numeric_loop_stmts(
    stmts: &[Statement<'_>],
    bound_var: Option<&str>,
    count_var: Option<&str>,
    tuple_var: Option<&str>,
    index_vars: &BTreeSet<String>,
    len_aliases: &BTreeMap<String, String>,
    zero_inits: &BTreeSet<String>,
) -> NumericLoopAnalysis {
    let mut out = NumericLoopAnalysis {
        bounds_array: None,
        counts_array: None,
        prev_var: None,
        count_step: None,
        bound_policy: None,
        skip_count_when_bound_skipped: false,
        has_blocker: false,
        blockers: Vec::new(),
    };

    let mut seen_early_inf_skip = false;
    let mut seen_counts_push = false;

    for stmt in stmts {
        // 1. Check top-level `if (cond) continue / break` early skip guards!
        if let Statement::IfStatement(ifs) = stmt {
            let early_exit = stmt_is_continue_or_break(&ifs.consequent);
            if early_exit && is_skip_pos_infinity_cond(&ifs.test, bound_var, tuple_var) {
                out.bound_policy = Some(NumericBoundPolicy::SkipPosInfinity);
                seen_early_inf_skip = true;
                if !seen_counts_push {
                    out.skip_count_when_bound_skipped = true;
                }
                continue;
            }
            if !early_exit && is_keep_finite_cond(&ifs.test, bound_var, tuple_var) {
                let inner_slice = stmt_as_slice(&ifs.consequent);
                let has_b = stmts_push_bound(inner_slice, bound_var, tuple_var, &mut out.bounds_array);
                let has_c = stmts_push_count(
                    inner_slice,
                    count_var,
                    tuple_var,
                    zero_inits,
                    &mut out.counts_array,
                    &mut out.prev_var,
                    &mut out.count_step,
                );
                if has_b {
                    out.bound_policy = Some(NumericBoundPolicy::SkipPosInfinity);
                    if has_c {
                        out.skip_count_when_bound_skipped = true;
                        seen_counts_push = true;
                    }
                }
                continue;
            }
            if !early_exit && is_not_last_index_cond(&ifs.test, index_vars, len_aliases) {
                let inner_slice = stmt_as_slice(&ifs.consequent);
                let has_b = stmts_push_bound(inner_slice, bound_var, tuple_var, &mut out.bounds_array);
                let has_c = stmts_push_count(
                    inner_slice,
                    count_var,
                    tuple_var,
                    zero_inits,
                    &mut out.counts_array,
                    &mut out.prev_var,
                    &mut out.count_step,
                );
                if has_b {
                    out.bound_policy = Some(NumericBoundPolicy::DropLastIndex);
                    out.skip_count_when_bound_skipped = has_c;
                    if has_c {
                        seen_counts_push = true;
                    }
                }
                continue;
            }
        }

        // 2. Check unconditional pushes in this statement.
        let slice = std::slice::from_ref(stmt);
        stmts_push_bound(slice, bound_var, tuple_var, &mut out.bounds_array);
        if stmts_push_count(slice, count_var, tuple_var, zero_inits, &mut out.counts_array, &mut out.prev_var, &mut out.count_step) {
            seen_counts_push = true;
            if seen_early_inf_skip {
                out.skip_count_when_bound_skipped = true;
            }
        }
    }

    out
}

fn stmts_push_bound(stmts: &[Statement<'_>], bound_var: Option<&str>, tuple_var: Option<&str>, bounds_array: &mut Option<String>) -> bool {
    let mut found = false;
    walk_stmts_exprs(stmts, &mut |expr| {
        if let Expression::CallExpression(call) = unwrap_expr(expr)
            && callee_method_name(call) == Some("push")
            && call.arguments.len() == 1
            && let Some(arg0) = call.arguments[0].as_expression()
            && expr_is_bound_ref(unwrap_expr(arg0), bound_var, tuple_var)
            && let Some(recv) = callee_chain_key(call)
        {
            *bounds_array = Some(recv);
            found = true;
        }
    });
    found
}

fn stmts_push_count(
    stmts: &[Statement<'_>],
    count_var: Option<&str>,
    tuple_var: Option<&str>,
    zero_inits: &BTreeSet<String>,
    counts_array: &mut Option<String>,
    prev_var: &mut Option<String>,
    count_step: &mut Option<NumericCountStep>,
) -> bool {
    let mut found = false;
    walk_stmts_exprs(stmts, &mut |expr| {
        if let Expression::CallExpression(call) = unwrap_expr(expr)
            && callee_method_name(call) == Some("push")
            && call.arguments.len() == 1
            && let Some(arg0) = call.arguments[0].as_expression()
            && let Some(recv) = callee_chain_key(call)
        {
            let u = unwrap_math_max_zero(unwrap_expr(arg0));
            if let Expression::BinaryExpression(bin) = u
                && matches!(bin.operator, BinaryOperator::Subtraction)
                && expr_is_count_ref(unwrap_expr(&bin.left), count_var, tuple_var)
                && let Some(pv) = ident_name(&bin.right)
            {
                if zero_inits.contains(pv) || prev_var.is_none() {
                    *counts_array = Some(recv);
                    *prev_var = Some(pv.to_string());
                    *count_step = Some(NumericCountStep::CumulativeDiff);
                    found = true;
                }
            } else if expr_is_count_ref(u, count_var, tuple_var) {
                *counts_array = Some(recv);
                if count_step.is_none() {
                    *count_step = Some(NumericCountStep::RawCumulative);
                }
                found = true;
            } else if let Expression::CallExpression(inner_call) = u
                && let Some(inner_arg) = inner_call.arguments.first().and_then(|a| a.as_expression())
            {
                let iu = unwrap_expr(inner_arg);
                if let Expression::BinaryExpression(bin) = iu
                    && matches!(bin.operator, BinaryOperator::Subtraction)
                    && expr_is_count_ref(unwrap_expr(&bin.left), count_var, tuple_var)
                    && let Some(pv) = ident_name(&bin.right)
                {
                    *counts_array = Some(recv);
                    *prev_var = Some(pv.to_string());
                    *count_step = Some(NumericCountStep::CumulativeDiff);
                    found = true;
                } else if expr_is_count_ref(iu, count_var, tuple_var) {
                    *counts_array = Some(recv);
                    if count_step.is_none() {
                        *count_step = Some(NumericCountStep::RawCumulative);
                    }
                    found = true;
                }
            }
        }
    });
    found
}

fn collect_exporter_blockers(
    ctx: &FileCtx<'_>,
    stmts: &[Statement<'_>],
    param_names: &BTreeSet<String>,
    counts_arr: &str,
) -> Vec<(String, Option<HistogramSite>)> {
    let mut blockers = Vec::new();
    walk_stmts_exprs(stmts, &mut |expr| {
        let u = unwrap_expr(expr);
        // 1. NaN checks/literals
        if is_nan_expr(u) || matches!(u, Expression::CallExpression(c) if is_is_nan_call(c)) {
            push_unique_blocker(
                &mut blockers,
                (
                    "NaN handling in exporter is outside the ordered real-line conservation model".to_string(),
                    Some(ctx.site(u.span(), "NaN handling in exporter")),
                ),
            );
        }
        // 2. Counter wrap (fixed-width typed arrays or modulo/bitmask wrap)
        if let Expression::NewExpression(ne) = u
            && let Some(ctor) = ident_name(&ne.callee)
            && is_fixed_width_typed_array(ctor)
        {
            push_unique_blocker(
                &mut blockers,
                (
                    format!("counter wrap: fixed-width `{ctor}` counts in exporter can wrap"),
                    Some(ctx.site(ne.span, "fixed-width counter array")),
                ),
            );
        }
        if let Expression::BinaryExpression(bin) = u
            && matches!(bin.operator, BinaryOperator::Remainder | BinaryOperator::BitwiseAnd | BinaryOperator::BitwiseOR)
            && is_counter_wrap_rhs(&bin.right)
        {
            push_unique_blocker(
                &mut blockers,
                ("counter wrap: modulo or bitmask wrapping in exporter".to_string(), Some(ctx.site(bin.span, "counter wrap arithmetic"))),
            );
        }
        // 3. Temporal delta resets (calling `.fill(0)` / `.clear()` / reading & updating a previous-snapshot map for delta temporality)
        if let Expression::CallExpression(call) = u {
            if let Some(m) = callee_method_name(call) {
                if m == "fill" && call.arguments.first().and_then(|a| a.as_expression()).and_then(eval_numeric_literal) == Some(0.0) {
                    push_unique_blocker(
                        &mut blockers,
                        (
                            "temporal delta reset: exporter resets bucket counts".to_string(),
                            Some(ctx.site(call.span, "temporal delta reset")),
                        ),
                    );
                }
                if m == "reverse" || (m == "sort" && call.arguments.first().is_some_and(arg_is_descending_comparator)) {
                    push_unique_blocker(
                        &mut blockers,
                        (
                            "unsorted or descending boundaries inside exporter".to_string(),
                            Some(ctx.site(call.span, "non-ascending boundaries")),
                        ),
                    );
                }
                if (m == "get" || m == "set")
                    && let Some(obj) = callee_object_ident(call)
                    && (obj.to_ascii_lowercase().contains("prev")
                        || obj.to_ascii_lowercase().contains("delta")
                        || obj.to_ascii_lowercase().contains("last"))
                {
                    push_unique_blocker(
                        &mut blockers,
                        (
                            "temporal delta reset: stateful previous-snapshot subtraction is outside cumulative single-snapshot conservation".to_string(),
                            Some(ctx.site(call.span, "temporal delta state lookup")),
                        ),
                    );
                }
            }
            // 4. Unresolved custom aggregation: calling a parameter callback (`aggregate(...)`, `options.transform(...)`, etc.)
            if let Some(callee_id) = ident_name(&call.callee)
                && param_names.contains(callee_id)
                && callee_id != counts_arr
            {
                push_unique_blocker(
                    &mut blockers,
                    (
                        format!("unresolved custom aggregation callback `{callee_id}(...)`"),
                        Some(ctx.site(call.span, "unresolved custom aggregation callback")),
                    ),
                );
            }
            if let Expression::StaticMemberExpression(sm) = unwrap_expr(&call.callee)
                && let Some(obj_id) = ident_name(&sm.object)
                && param_names.contains(obj_id)
                && !matches!(sm.property.name.as_str(), "push" | "slice" | "map" | "filter" | "forEach" | "join" | "toString" | "at")
            {
                push_unique_blocker(
                    &mut blockers,
                    (
                        format!("unresolved custom aggregation `{obj_id}.{}(...)`", sm.property.name),
                        Some(ctx.site(call.span, "unresolved custom aggregation")),
                    ),
                );
            }
        }
        if let Expression::ArrayExpression(arr) = u {
            check_literal_bounds_array(ctx, arr, &mut blockers);
        }
    });
    blockers
}

// ---------------------------------------------------------------------------
// Text Loop Semantic Helpers
// ---------------------------------------------------------------------------

fn loop_body_skips_pos_infinity(stmts: &[Statement<'_>], bound_var: Option<&str>, tuple_var: Option<&str>) -> bool {
    for stmt in stmts {
        if let Statement::IfStatement(ifs) = stmt {
            if stmt_is_continue_or_break(&ifs.consequent) && is_skip_pos_infinity_cond(&ifs.test, bound_var, tuple_var) {
                return true;
            }
            if !stmt_is_continue_or_break(&ifs.consequent) && is_keep_finite_cond(&ifs.test, bound_var, tuple_var) {
                return true;
            }
        }
    }
    false
}

fn loop_body_maps_infinity_to_plus_inf(stmts: &[Statement<'_>], bound_var: Option<&str>, tuple_var: Option<&str>) -> bool {
    let mut maps = false;
    walk_stmts_exprs(stmts, &mut |expr| {
        if let Expression::ConditionalExpression(cond) = unwrap_expr(expr) {
            let tests_inf =
                is_skip_pos_infinity_cond(&cond.test, bound_var, tuple_var) || is_keep_finite_cond(&cond.test, bound_var, tuple_var);
            if tests_inf && (expr_mentions_plus_inf(&cond.consequent) || expr_mentions_plus_inf(&cond.alternate)) {
                maps = true;
            }
        }
    });
    maps
}

fn loop_body_subtracts_prev_from_count(stmts: &[Statement<'_>], count_var: Option<&str>) -> bool {
    let Some(cv) = count_var else { return false };
    let mut sub = false;
    walk_stmts_exprs(stmts, &mut |expr| {
        if let Expression::BinaryExpression(bin) = unwrap_expr(expr)
            && matches!(bin.operator, BinaryOperator::Subtraction)
            && ident_name(&bin.left) == Some(cv)
        {
            sub = true;
        }
    });
    sub
}

fn stmts_mention_plus_inf(stmts: &[Statement<'_>]) -> bool {
    stmts.iter().any(stmt_mentions_plus_inf)
}

fn stmt_mentions_plus_inf(stmt: &Statement<'_>) -> bool {
    let mut found = false;
    walk_stmts_exprs(std::slice::from_ref(stmt), &mut |expr| {
        if expr_mentions_plus_inf(expr) {
            found = true;
        }
    });
    found
}

fn expr_mentions_plus_inf(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => s.value.as_str().is_some_and(|v| v.contains("+Inf")),
        Expression::TemplateLiteral(t) => t.quasis.iter().any(|q| q.value.raw.contains("+Inf")),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Condition & Expression Predicates
// ---------------------------------------------------------------------------

fn is_pos_infinity_expr(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => id.name == "Infinity",
        Expression::UnaryExpression(u) => matches!(u.operator, UnaryOperator::UnaryPlus) && is_pos_infinity_expr(&u.argument),
        Expression::StaticMemberExpression(sm) => {
            (sm.property.name == "POSITIVE_INFINITY" && ident_name(&sm.object) == Some("Number"))
                || (sm.property.name == "Infinity" && matches!(ident_name(&sm.object), Some("globalThis" | "window" | "self")))
        }
        Expression::ComputedMemberExpression(cm) => {
            ident_name(&cm.object) == Some("Number")
                && matches!(unwrap_expr(&cm.expression), Expression::StringLiteral(s) if s.value.as_str() == Some("POSITIVE_INFINITY"))
        }
        _ => false,
    }
}

fn is_nan_expr(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => id.name == "NaN",
        Expression::StaticMemberExpression(sm) => sm.property.name == "NaN" && ident_name(&sm.object) == Some("Number"),
        _ => false,
    }
}

fn is_is_nan_call(call: &CallExpression<'_>) -> bool {
    ident_name(&call.callee) == Some("isNaN")
        || matches!(unwrap_expr(&call.callee), Expression::StaticMemberExpression(sm) if ident_name(&sm.object) == Some("Number") && sm.property.name == "isNaN")
}

fn is_is_finite_call(call: &CallExpression<'_>, bound_var: Option<&str>, tuple_var: Option<&str>) -> bool {
    let is_fn = ident_name(&call.callee) == Some("isFinite")
        || matches!(unwrap_expr(&call.callee), Expression::StaticMemberExpression(sm) if ident_name(&sm.object) == Some("Number") && sm.property.name == "isFinite");
    is_fn && call.arguments.first().and_then(|a| a.as_expression()).is_some_and(|e| expr_is_bound_ref(unwrap_expr(e), bound_var, tuple_var))
}

fn is_skip_pos_infinity_cond(test: &Expression<'_>, bound_var: Option<&str>, tuple_var: Option<&str>) -> bool {
    match unwrap_expr(test) {
        Expression::UnaryExpression(u) if matches!(u.operator, UnaryOperator::LogicalNot) => {
            is_keep_finite_cond(&u.argument, bound_var, tuple_var)
        }
        Expression::BinaryExpression(bin) => {
            let l_is_b = expr_is_bound_ref(unwrap_expr(&bin.left), bound_var, tuple_var);
            let r_is_b = expr_is_bound_ref(unwrap_expr(&bin.right), bound_var, tuple_var);
            let l_is_inf = is_pos_infinity_expr(&bin.left);
            let r_is_inf = is_pos_infinity_expr(&bin.right);
            match bin.operator {
                BinaryOperator::StrictEquality | BinaryOperator::Equality => (l_is_b && r_is_inf) || (r_is_b && l_is_inf),
                BinaryOperator::GreaterEqualThan => l_is_b && r_is_inf,
                BinaryOperator::LessEqualThan => l_is_inf && r_is_b,
                _ => false,
            }
        }
        Expression::CallExpression(call) => {
            // `Object.is(bound, Infinity)`
            matches!(unwrap_expr(&call.callee), Expression::StaticMemberExpression(sm) if ident_name(&sm.object) == Some("Object") && sm.property.name == "is")
                && call.arguments.len() == 2
                && {
                    let a0 = call.arguments[0].as_expression();
                    let a1 = call.arguments[1].as_expression();
                    match (a0, a1) {
                        (Some(x), Some(y)) => {
                            (expr_is_bound_ref(unwrap_expr(x), bound_var, tuple_var) && is_pos_infinity_expr(y))
                                || (expr_is_bound_ref(unwrap_expr(y), bound_var, tuple_var) && is_pos_infinity_expr(x))
                        }
                        _ => false,
                    }
                }
        }
        Expression::LogicalExpression(log) if matches!(log.operator, LogicalOperator::Or) => {
            is_skip_pos_infinity_cond(&log.left, bound_var, tuple_var) || is_skip_pos_infinity_cond(&log.right, bound_var, tuple_var)
        }
        _ => false,
    }
}

fn is_keep_finite_cond(test: &Expression<'_>, bound_var: Option<&str>, tuple_var: Option<&str>) -> bool {
    match unwrap_expr(test) {
        Expression::CallExpression(call) => is_is_finite_call(call, bound_var, tuple_var),
        Expression::UnaryExpression(u) if matches!(u.operator, UnaryOperator::LogicalNot) => {
            is_skip_pos_infinity_cond(&u.argument, bound_var, tuple_var)
        }
        Expression::BinaryExpression(bin) => {
            let l_is_b = expr_is_bound_ref(unwrap_expr(&bin.left), bound_var, tuple_var);
            let r_is_b = expr_is_bound_ref(unwrap_expr(&bin.right), bound_var, tuple_var);
            let l_is_inf = is_pos_infinity_expr(&bin.left);
            let r_is_inf = is_pos_infinity_expr(&bin.right);
            match bin.operator {
                BinaryOperator::StrictInequality | BinaryOperator::Inequality => (l_is_b && r_is_inf) || (r_is_b && l_is_inf),
                BinaryOperator::LessThan => l_is_b && r_is_inf,
                BinaryOperator::GreaterThan => l_is_inf && r_is_b,
                _ => false,
            }
        }
        Expression::LogicalExpression(log) if matches!(log.operator, LogicalOperator::And) => {
            is_keep_finite_cond(&log.left, bound_var, tuple_var) || is_keep_finite_cond(&log.right, bound_var, tuple_var)
        }
        _ => false,
    }
}

fn is_not_last_index_cond(test: &Expression<'_>, index_vars: &BTreeSet<String>, len_aliases: &BTreeMap<String, String>) -> bool {
    let Expression::BinaryExpression(bin) = unwrap_expr(test) else { return false };
    let is_idx = |e: &Expression<'_>| ident_name(unwrap_expr(e)).is_some_and(|n| index_vars.contains(n));
    let is_len_m1 = |e: &Expression<'_>| {
        if let Expression::BinaryExpression(b) = unwrap_expr(e)
            && matches!(b.operator, BinaryOperator::Subtraction)
            && eval_numeric_literal(&b.right) == Some(1.0)
        {
            is_length_access(unwrap_expr(&b.left)) || ident_name(&b.left).is_some_and(|n| len_aliases.contains_key(n))
        } else {
            false
        }
    };
    let is_len_m2 = |e: &Expression<'_>| {
        if let Expression::BinaryExpression(b) = unwrap_expr(e)
            && matches!(b.operator, BinaryOperator::Subtraction)
            && eval_numeric_literal(&b.right) == Some(2.0)
        {
            is_length_access(unwrap_expr(&b.left)) || ident_name(&b.left).is_some_and(|n| len_aliases.contains_key(n))
        } else {
            false
        }
    };
    let is_idx_p1 = |e: &Expression<'_>| {
        if let Expression::BinaryExpression(b) = unwrap_expr(e)
            && matches!(b.operator, BinaryOperator::Addition)
        {
            (is_idx(&b.left) && eval_numeric_literal(&b.right) == Some(1.0))
                || (is_idx(&b.right) && eval_numeric_literal(&b.left) == Some(1.0))
        } else {
            false
        }
    };
    let is_len =
        |e: &Expression<'_>| is_length_access(unwrap_expr(e)) || ident_name(unwrap_expr(e)).is_some_and(|n| len_aliases.contains_key(n));

    match bin.operator {
        BinaryOperator::LessThan => (is_idx(&bin.left) && is_len_m1(&bin.right)) || (is_idx_p1(&bin.left) && is_len(&bin.right)),
        BinaryOperator::GreaterThan => (is_len_m1(&bin.left) && is_idx(&bin.right)) || (is_len(&bin.left) && is_idx_p1(&bin.right)),
        BinaryOperator::StrictInequality | BinaryOperator::Inequality => {
            (is_idx(&bin.left) && is_len_m1(&bin.right)) || (is_len_m1(&bin.left) && is_idx(&bin.right))
        }
        BinaryOperator::LessEqualThan => is_idx(&bin.left) && is_len_m2(&bin.right),
        BinaryOperator::GreaterEqualThan => is_len_m2(&bin.left) && is_idx(&bin.right),
        _ => false,
    }
}

fn is_len_minus_one_test(test: &Expression<'_>) -> bool {
    let Expression::BinaryExpression(bin) = unwrap_expr(test) else { return false };
    matches!(bin.operator, BinaryOperator::LessThan)
        && matches!(
            unwrap_expr(&bin.right),
            Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::Subtraction) && eval_numeric_literal(&b.right) == Some(1.0)
        )
}

fn expr_is_bound_ref(expr: &Expression<'_>, bound_var: Option<&str>, tuple_var: Option<&str>) -> bool {
    if let Some(bv) = bound_var
        && ident_name(expr) == Some(bv)
    {
        return true;
    }
    if let Expression::ComputedMemberExpression(cm) = expr
        && eval_numeric_literal(&cm.expression) == Some(0.0)
    {
        if let Some(tv) = tuple_var
            && ident_name(&cm.object) == Some(tv)
        {
            return true;
        }
        if matches!(unwrap_expr(&cm.object), Expression::ComputedMemberExpression(_)) {
            return true;
        }
    }
    false
}

fn expr_is_count_ref(expr: &Expression<'_>, count_var: Option<&str>, tuple_var: Option<&str>) -> bool {
    if let Some(cv) = count_var
        && ident_name(expr) == Some(cv)
    {
        return true;
    }
    if let Expression::ComputedMemberExpression(cm) = expr
        && eval_numeric_literal(&cm.expression) == Some(1.0)
    {
        if let Some(tv) = tuple_var
            && ident_name(&cm.object) == Some(tv)
        {
            return true;
        }
        if matches!(unwrap_expr(&cm.object), Expression::ComputedMemberExpression(_)) {
            return true;
        }
    }
    false
}

fn arg_filters_out_infinity(arg: &Argument<'_>) -> bool {
    let Some(expr) = arg.as_expression() else { return false };
    let u = unwrap_expr(expr);
    // `.filter(Number.isFinite)` or `.filter(isFinite)`
    if ident_name(u) == Some("isFinite")
        || matches!(u, Expression::StaticMemberExpression(sm) if ident_name(&sm.object) == Some("Number") && sm.property.name == "isFinite")
    {
        return true;
    }
    // `.filter((b) => Number.isFinite(b))` or `.filter(([b]) => b !== Infinity)`
    if let Expression::ArrowFunctionExpression(a) = u {
        let param0 = a.params.items.first().and_then(|p| match &p.pattern {
            BindingPattern::BindingIdentifier(id) => Some(id.name.as_str()),
            BindingPattern::ArrayPattern(ap) => ap.elements.first().and_then(|e| e.as_binding_pattern()).and_then(binding_ident),
            _ => None,
        });
        match &a.body {
            ArrowFunctionBody::FunctionBody(fb) => {
                for s in &fb.statements {
                    if let Statement::ReturnStatement(r) = s
                        && let Some(e) = &r.argument
                        && is_keep_finite_cond(e, param0, None)
                    {
                        return true;
                    }
                }
            }
            other => {
                if let Some(e) = other.as_expression() {
                    return is_keep_finite_cond(e, param0, None);
                }
            }
        }
    }
    false
}

fn arg_is_descending_comparator(arg: &Argument<'_>) -> bool {
    let Some(expr) = arg.as_expression() else { return false };
    if let Expression::ArrowFunctionExpression(a) = unwrap_expr(expr)
        && a.params.items.len() >= 2
        && let (Some(p0), Some(p1)) = (binding_ident(&a.params.items[0].pattern), binding_ident(&a.params.items[1].pattern))
    {
        let body_expr = match &a.body {
            ArrowFunctionBody::FunctionBody(fb) => fb.statements.iter().find_map(|s| match s {
                Statement::ReturnStatement(r) => r.argument.as_ref(),
                _ => None,
            }),
            other => other.as_expression(),
        };
        if let Some(Expression::BinaryExpression(bin)) = body_expr.map(unwrap_expr)
            && matches!(bin.operator, BinaryOperator::Subtraction)
            && ident_name(&bin.left) == Some(p1)
            && ident_name(&bin.right) == Some(p0)
        {
            return true;
        }
    }
    false
}

// ---------------------------------------------------------------------------
// Generic AST Utilities
// ---------------------------------------------------------------------------

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(t) => expr = &t.expression,
            Expression::TSSatisfiesExpression(t) => expr = &t.expression,
            Expression::TSNonNullExpression(t) => expr = &t.expression,
            Expression::TSTypeAssertion(t) => expr = &t.expression,
            _ => return expr,
        }
    }
}

fn unwrap_math_max_zero<'a>(expr: &'a Expression<'a>) -> &'a Expression<'a> {
    if let Expression::CallExpression(call) = unwrap_expr(expr)
        && let Expression::StaticMemberExpression(sm) = unwrap_expr(&call.callee)
        && ident_name(&sm.object) == Some("Math")
        && sm.property.name == "max"
        && call.arguments.len() == 2
        && let (Some(a0), Some(a1)) = (call.arguments[0].as_expression(), call.arguments[1].as_expression())
    {
        if eval_numeric_literal(a0) == Some(0.0) {
            return unwrap_expr(a1);
        }
        if eval_numeric_literal(a1) == Some(0.0) {
            return unwrap_expr(a0);
        }
    }
    unwrap_expr(expr)
}

fn eval_numeric_literal(expr: &Expression<'_>) -> Option<f64> {
    match unwrap_expr(expr) {
        Expression::NumericLiteral(n) => Some(n.value),
        Expression::UnaryExpression(u) if matches!(u.operator, UnaryOperator::UnaryNegation) => {
            eval_numeric_literal(&u.argument).map(|v| -v)
        }
        Expression::UnaryExpression(u) if matches!(u.operator, UnaryOperator::UnaryPlus) => eval_numeric_literal(&u.argument),
        e if is_pos_infinity_expr(e) => Some(f64::INFINITY),
        e if is_nan_expr(e) => Some(f64::NAN),
        _ => None,
    }
}

fn ident_name<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => Some(id.name.as_str()),
        _ => None,
    }
}

fn binding_ident<'a>(pat: &'a BindingPattern<'a>) -> Option<&'a str> {
    match pat {
        BindingPattern::BindingIdentifier(id) => Some(id.name.as_str()),
        BindingPattern::AssignmentPattern(ap) => binding_ident(&ap.left),
        _ => None,
    }
}

fn collect_binding_idents(pat: &BindingPattern<'_>, out: &mut BTreeSet<String>) {
    match pat {
        BindingPattern::BindingIdentifier(id) => {
            out.insert(id.name.to_string());
        }
        BindingPattern::AssignmentPattern(ap) => collect_binding_idents(&ap.left, out),
        BindingPattern::ObjectPattern(op) => {
            for prop in &op.properties {
                collect_binding_idents(&prop.value, out);
            }
            if let Some(rest) = &op.rest {
                collect_binding_idents(&rest.argument, out);
            }
        }
        BindingPattern::ArrayPattern(ap) => {
            for el in &ap.elements {
                if let Some(bp) = el.as_binding_pattern() {
                    collect_binding_idents(bp, out);
                }
            }
            if let Some(rest) = &ap.rest {
                collect_binding_idents(&rest.argument, out);
            }
        }
    }
}

fn property_key_name<'a>(key: &'a PropertyKey<'a>) -> Option<&'a str> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str()),
        PropertyKey::StringLiteral(s) => s.value.as_str(),
        _ => None,
    }
}

fn callee_method_name<'a>(call: &'a CallExpression<'a>) -> Option<&'a str> {
    match unwrap_expr(&call.callee) {
        Expression::StaticMemberExpression(sm) => Some(sm.property.name.as_str()),
        Expression::ChainExpression(ch) => match &ch.expression {
            ChainElement::StaticMemberExpression(sm) => Some(sm.property.name.as_str()),
            _ => None,
        },
        _ => None,
    }
}

fn callee_object_expr<'a>(call: &'a CallExpression<'a>) -> Option<&'a Expression<'a>> {
    match unwrap_expr(&call.callee) {
        Expression::StaticMemberExpression(sm) => Some(&sm.object),
        _ => None,
    }
}

fn callee_object_ident<'a>(call: &'a CallExpression<'a>) -> Option<&'a str> {
    callee_object_expr(call).and_then(ident_name)
}

fn callee_chain_key(call: &CallExpression<'_>) -> Option<String> {
    let obj = callee_object_expr(call)?;
    expr_chain_key(unwrap_expr(obj))
}

fn expr_chain_key(expr: &Expression<'_>) -> Option<String> {
    match expr {
        Expression::Identifier(id) => Some(id.name.to_string()),
        Expression::StaticMemberExpression(sm) => {
            let base = expr_chain_key(unwrap_expr(&sm.object))?;
            Some(format!("{base}.{}", sm.property.name))
        }
        Expression::ThisExpression(_) => Some("this".to_string()),
        _ => None,
    }
}

fn is_length_access(expr: &Expression<'_>) -> bool {
    matches!(expr, Expression::StaticMemberExpression(sm) if sm.property.name == "length")
}

fn length_access_base(expr: &Expression<'_>) -> Option<String> {
    if let Expression::StaticMemberExpression(sm) = expr
        && sm.property.name == "length"
    {
        return expr_chain_key(unwrap_expr(&sm.object));
    }
    None
}

fn is_len_expr(expr: &Expression<'_>, len_aliases: &BTreeSet<String>) -> bool {
    let u = unwrap_expr(expr);
    is_length_access(u) || ident_name(u).is_some_and(|n| len_aliases.contains(n))
}

fn is_len_plus_one(expr: &Expression<'_>, len_aliases: &BTreeSet<String>) -> bool {
    let Expression::BinaryExpression(bin) = unwrap_expr(expr) else { return false };
    matches!(bin.operator, BinaryOperator::Addition)
        && ((is_len_expr(&bin.left, len_aliases) && eval_numeric_literal(&bin.right) == Some(1.0))
            || (is_len_expr(&bin.right, len_aliases) && eval_numeric_literal(&bin.left) == Some(1.0)))
}

fn is_fixed_width_typed_array(name: &str) -> bool {
    matches!(
        name,
        "Uint8Array"
            | "Uint16Array"
            | "Uint32Array"
            | "Int8Array"
            | "Int16Array"
            | "Int32Array"
            | "Uint8ClampedArray"
            | "BigInt64Array"
            | "BigUint64Array"
    )
}

fn is_counter_wrap_rhs(expr: &Expression<'_>) -> bool {
    match eval_numeric_literal(expr) {
        Some(n) if n == 0.0 || n >= 255.0 => true,
        _ => {
            matches!(unwrap_expr(expr), Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::ShiftLeft | BinaryOperator::Exponential))
        }
    }
}

fn is_add_one(expr: &Expression<'_>) -> bool {
    let Expression::BinaryExpression(bin) = unwrap_expr(expr) else { return false };
    matches!(bin.operator, BinaryOperator::Addition)
        && (eval_numeric_literal(&bin.right) == Some(1.0) || eval_numeric_literal(&bin.left) == Some(1.0))
}

fn contains_computed_index(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::ComputedMemberExpression(_) => true,
        Expression::BinaryExpression(b) => contains_computed_index(&b.left) || contains_computed_index(&b.right),
        _ => false,
    }
}

fn is_last_bucket_count_access(expr: &Expression<'_>) -> bool {
    // Matches `buckets[buckets.length - 1][1]` or `buckets[size - 1][1]` or `buckets.at(-1)[1]`
    let Expression::ComputedMemberExpression(outer) = unwrap_expr(expr) else { return false };
    if eval_numeric_literal(&outer.expression) != Some(1.0) {
        return false;
    }
    match unwrap_expr(&outer.object) {
        Expression::ComputedMemberExpression(inner) => {
            matches!(unwrap_expr(&inner.expression), Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::Subtraction) && eval_numeric_literal(&b.right) == Some(1.0))
        }
        Expression::CallExpression(call) => {
            callee_method_name(call) == Some("at")
                && call.arguments.first().and_then(|a| a.as_expression()).and_then(eval_numeric_literal) == Some(-1.0)
        }
        _ => false,
    }
}

fn extract_member_prop_name(expr: &Expression<'_>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(sm) => Some(sm.property.name.to_string()),
        Expression::Identifier(id) => Some(id.name.to_string()),
        _ => None,
    }
}

fn extract_total_prop_name(expr: &Expression<'_>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(sm) => Some(sm.property.name.to_string()),
        _ => None,
    }
}

fn find_total_prop_in_stmts(stmts: &[Statement<'_>]) -> Option<String> {
    let mut found = None;
    walk_stmts_exprs(stmts, &mut |expr| {
        if found.is_none()
            && let Expression::StaticMemberExpression(sm) = unwrap_expr(expr)
        {
            let name = sm.property.name.as_str();
            let lower = name.to_ascii_lowercase();
            if lower == "count" || lower == "total" || lower == "observations" || lower == "samples" {
                found = Some(name.to_string());
            }
        }
    });
    found
}

fn extract_for_of_left(left: &ForStatementLeft<'_>) -> (Option<String>, Option<String>, Option<String>) {
    match left {
        ForStatementLeft::VariableDeclaration(decl) => {
            if let Some(d) = decl.declarations.first() {
                match &d.id {
                    BindingPattern::ArrayPattern(ap) if ap.elements.len() >= 2 => (
                        ap.elements[0].as_binding_pattern().and_then(binding_ident).map(str::to_string),
                        ap.elements[1].as_binding_pattern().and_then(binding_ident).map(str::to_string),
                        None,
                    ),
                    BindingPattern::BindingIdentifier(id) => (None, None, Some(id.name.to_string())),
                    _ => (None, None, None),
                }
            } else {
                (None, None, None)
            }
        }
        _ => (None, None, None),
    }
}

fn extract_for_init_ident(init: &ForStatementInit<'_>) -> Option<String> {
    match init {
        ForStatementInit::VariableDeclaration(decl) => decl.declarations.first().and_then(|d| binding_ident(&d.id)).map(str::to_string),
        _ => None,
    }
}

fn find_indexed_buckets_in_for<'a>(
    test: Option<&'a Expression<'a>>,
    body_stmts: &'a [Statement<'a>],
    len_aliases: &BTreeMap<String, String>,
) -> Option<(&'a Expression<'a>, Option<String>)> {
    // Check `test` for `i < state.buckets.length` or `i < size`
    if let Some(Expression::BinaryExpression(bin)) = test.map(unwrap_expr) {
        let rhs = match unwrap_expr(&bin.right) {
            Expression::BinaryExpression(sub) if matches!(sub.operator, BinaryOperator::Subtraction) => unwrap_expr(&sub.left),
            other => other,
        };
        if let Expression::StaticMemberExpression(sm) = rhs
            && sm.property.name == "length"
        {
            return Some((&sm.object, extract_member_prop_name(&sm.object)));
        }
        if let Some(alias) = ident_name(rhs)
            && let Some(base) = len_aliases.get(alias)
        {
            let prop = base.rsplit('.').next().map(str::to_string);
            // Return `rhs` as a proxy expression; `prop` carries the exact property name.
            return Some((rhs, prop));
        }
    }
    // Otherwise check first `const [b, c] = arr[i]` inside body.
    for stmt in body_stmts {
        if let Statement::VariableDeclaration(decl) = stmt {
            for d in &decl.declarations {
                if let BindingPattern::ArrayPattern(ap) = &d.id
                    && ap.elements.len() >= 2
                    && let Some(init) = &d.init
                    && let Expression::ComputedMemberExpression(cm) = unwrap_expr(init)
                {
                    return Some((&cm.object, extract_member_prop_name(&cm.object)));
                }
            }
        }
    }
    None
}

struct CallbackLoopParts<'a> {
    bound_var: Option<String>,
    count_var: Option<String>,
    tuple_var: Option<String>,
    index_var: Option<String>,
    body_stmts: &'a [Statement<'a>],
}

fn extract_callback_loop<'a>(cb: &'a Expression<'a>) -> Option<CallbackLoopParts<'a>> {
    match unwrap_expr(cb) {
        Expression::ArrowFunctionExpression(a) => {
            let body_stmts = arrow_body_stmts(&a.body)?;
            let (bound_var, count_var, tuple_var) = extract_param_pair(a.params.items.first().map(|p| &p.pattern));
            let index_var = a.params.items.get(1).and_then(|p| binding_ident(&p.pattern)).map(str::to_string);
            Some(CallbackLoopParts { bound_var, count_var, tuple_var, index_var, body_stmts })
        }
        Expression::FunctionExpression(f) => {
            let body = f.body.as_ref()?;
            let (bound_var, count_var, tuple_var) = extract_param_pair(f.params.items.first().map(|p| &p.pattern));
            let index_var = f.params.items.get(1).and_then(|p| binding_ident(&p.pattern)).map(str::to_string);
            Some(CallbackLoopParts { bound_var, count_var, tuple_var, index_var, body_stmts: &body.statements })
        }
        _ => None,
    }
}

fn extract_param_pair(pat: Option<&BindingPattern<'_>>) -> (Option<String>, Option<String>, Option<String>) {
    match pat {
        Some(BindingPattern::ArrayPattern(ap)) if ap.elements.len() >= 2 => (
            ap.elements[0].as_binding_pattern().and_then(binding_ident).map(str::to_string),
            ap.elements[1].as_binding_pattern().and_then(binding_ident).map(str::to_string),
            None,
        ),
        Some(BindingPattern::BindingIdentifier(id)) => (None, None, Some(id.name.to_string())),
        _ => (None, None, None),
    }
}

fn stmt_as_slice<'a>(stmt: &'a Statement<'a>) -> &'a [Statement<'a>] {
    match stmt {
        Statement::BlockStatement(b) => &b.body,
        other => std::slice::from_ref(other),
    }
}

fn stmt_is_continue_or_break(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ContinueStatement(_) | Statement::BreakStatement(_) | Statement::ReturnStatement(_) => true,
        Statement::BlockStatement(b) => b.body.last().is_some_and(stmt_is_continue_or_break),
        _ => false,
    }
}

fn stmts_have_push_zero(stmts: &[Statement<'_>]) -> bool {
    let mut found = false;
    walk_stmts_exprs(stmts, &mut |expr| {
        if let Expression::CallExpression(call) = unwrap_expr(expr)
            && callee_method_name(call) == Some("push")
            && call.arguments.len() == 1
            && call.arguments[0].as_expression().and_then(eval_numeric_literal) == Some(0.0)
        {
            found = true;
        }
    });
    found
}

fn stmts_increment_ident(stmts: &[Statement<'_>], target: &str) -> bool {
    let mut found = false;
    walk_stmts_exprs(stmts, &mut |expr| {
        let u = unwrap_expr(expr);
        if let Expression::UpdateExpression(upd) = u
            && matches!(upd.operator, UpdateOperator::Increment)
            && let SimpleAssignmentTarget::AssignmentTargetIdentifier(id) = &upd.argument
            && id.name == target
        {
            found = true;
        }
        if let Expression::AssignmentExpression(a) = u
            && matches!(a.operator, AssignmentOperator::Addition)
            && let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
            && id.name == target
        {
            found = true;
        }
    });
    found
}

fn stmts_contain_break_or_return_in_loop(stmts: &[Statement<'_>]) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::ForStatement(f) => {
                if block_contains_break_or_return(&f.body) {
                    return true;
                }
            }
            Statement::WhileStatement(_) => return true,
            Statement::BlockStatement(b) if stmts_contain_break_or_return_in_loop(&b.body) => return true,
            _ => {}
        }
    }
    false
}

fn block_contains_break_or_return(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::BreakStatement(_) | Statement::ReturnStatement(_) => true,
        Statement::BlockStatement(b) => b.body.iter().any(block_contains_break_or_return),
        Statement::IfStatement(ifs) => {
            block_contains_break_or_return(&ifs.consequent) || ifs.alternate.as_ref().is_some_and(block_contains_break_or_return)
        }
        _ => false,
    }
}

fn type_looks_like_number_collection(text: &str, span: Span) -> bool {
    let raw = slice_raw(text, span);
    raw.contains("number") && (raw.contains("Array") || raw.contains("Iterable") || raw.contains("[]"))
}

// ---------------------------------------------------------------------------
// Function & Expression Walkers
// ---------------------------------------------------------------------------

fn arrow_body_stmts<'a>(body: &'a ArrowFunctionBody<'a>) -> Option<&'a [Statement<'a>]> {
    match body {
        ArrowFunctionBody::FunctionBody(fb) => Some(&fb.statements),
        _ => None,
    }
}

fn visit_top_functions<'a>(stmts: &'a [Statement<'a>], f: &mut impl FnMut(&'a str, &'a FormalParameters<'a>, &'a [Statement<'a>], Span)) {
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(fd) => {
                if let Some(body) = &fd.body {
                    let name = fd.id.as_ref().map_or("<anon>", |id| id.name.as_str());
                    f(name, &fd.params, &body.statements, fd.span);
                }
            }
            Statement::VariableDeclaration(decl) => {
                for d in &decl.declarations {
                    let name = binding_ident(&d.id).unwrap_or("<anon>");
                    if let Some(init) = &d.init {
                        match unwrap_expr(init) {
                            Expression::ArrowFunctionExpression(a) => {
                                if let Some(s) = arrow_body_stmts(&a.body) {
                                    f(name, &a.params, s, a.span);
                                }
                            }
                            Expression::FunctionExpression(fe) => {
                                if let Some(body) = &fe.body {
                                    f(name, &fe.params, &body.statements, fe.span);
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(fd) => {
                    if let Some(body) = &fd.body {
                        let name = fd.id.as_ref().map_or("<anon>", |id| id.name.as_str());
                        f(name, &fd.params, &body.statements, fd.span);
                    }
                }
                Declaration::VariableDeclaration(vd) => {
                    for d in &vd.declarations {
                        let name = binding_ident(&d.id).unwrap_or("<anon>");
                        if let Some(init) = &d.init {
                            match unwrap_expr(init) {
                                Expression::ArrowFunctionExpression(a) => {
                                    if let Some(s) = arrow_body_stmts(&a.body) {
                                        f(name, &a.params, s, a.span);
                                    }
                                }
                                Expression::FunctionExpression(fe) => {
                                    if let Some(body) = &fe.body {
                                        f(name, &fe.params, &body.statements, fe.span);
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
                _ => {}
            },
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(fd) => {
                    if let Some(body) = &fd.body {
                        let name = fd.id.as_ref().map_or("default", |id| id.name.as_str());
                        f(name, &fd.params, &body.statements, fd.span);
                    }
                }
                ExportDefaultDeclarationKind::ArrowFunctionExpression(a) => {
                    if let Some(s) = arrow_body_stmts(&a.body) {
                        f("default", &a.params, s, a.span);
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
}

fn visit_all_functions<'a>(stmts: &'a [Statement<'a>], f: &mut impl FnMut(&'a str, &'a FormalParameters<'a>, &'a [Statement<'a>], Span)) {
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(fd) => {
                if let Some(body) = &fd.body {
                    let name = fd.id.as_ref().map_or("<anon>", |id| id.name.as_str());
                    f(name, &fd.params, &body.statements, fd.span);
                    visit_all_functions(&body.statements, f);
                }
            }
            Statement::VariableDeclaration(decl) => {
                for d in &decl.declarations {
                    let name = binding_ident(&d.id).unwrap_or("<anon>");
                    if let Some(init) = &d.init {
                        visit_expr_functions(name, init, f);
                    }
                }
            }
            Statement::ClassDeclaration(cls) => visit_class_functions(cls, f),
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(fd) => {
                    if let Some(body) = &fd.body {
                        let name = fd.id.as_ref().map_or("<anon>", |id| id.name.as_str());
                        f(name, &fd.params, &body.statements, fd.span);
                        visit_all_functions(&body.statements, f);
                    }
                }
                Declaration::VariableDeclaration(vd) => {
                    for d in &vd.declarations {
                        let name = binding_ident(&d.id).unwrap_or("<anon>");
                        if let Some(init) = &d.init {
                            visit_expr_functions(name, init, f);
                        }
                    }
                }
                Declaration::ClassDeclaration(cls) => visit_class_functions(cls, f),
                _ => {}
            },
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(fd) => {
                    if let Some(body) = &fd.body {
                        let name = fd.id.as_ref().map_or("default", |id| id.name.as_str());
                        f(name, &fd.params, &body.statements, fd.span);
                        visit_all_functions(&body.statements, f);
                    }
                }
                ExportDefaultDeclarationKind::ClassDeclaration(cls) => visit_class_functions(cls, f),
                ExportDefaultDeclarationKind::ArrowFunctionExpression(a) => {
                    if let Some(s) = arrow_body_stmts(&a.body) {
                        f("default", &a.params, s, a.span);
                        visit_all_functions(s, f);
                    }
                }
                _ => {}
            },
            Statement::BlockStatement(b) => visit_all_functions(&b.body, f),
            _ => {}
        }
    }
}

fn visit_class_functions<'a>(cls: &'a Class<'a>, f: &mut impl FnMut(&'a str, &'a FormalParameters<'a>, &'a [Statement<'a>], Span)) {
    for elem in &cls.body.body {
        if let ClassElement::MethodDefinition(m) = elem
            && let Some(body) = &m.value.body
        {
            let name = property_key_name(&m.key).unwrap_or("<method>");
            f(name, &m.value.params, &body.statements, m.span);
            visit_all_functions(&body.statements, f);
        }
    }
}

fn visit_expr_functions<'a>(
    name: &'a str,
    expr: &'a Expression<'a>,
    f: &mut impl FnMut(&'a str, &'a FormalParameters<'a>, &'a [Statement<'a>], Span),
) {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => {
            if let Some(s) = arrow_body_stmts(&a.body) {
                f(name, &a.params, s, a.span);
                visit_all_functions(s, f);
            }
        }
        Expression::FunctionExpression(fe) => {
            if let Some(body) = &fe.body {
                f(name, &fe.params, &body.statements, fe.span);
                visit_all_functions(&body.statements, f);
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                match prop {
                    ObjectPropertyKind::ObjectProperty(p) => {
                        let pname = property_key_name(&p.key).unwrap_or(name);
                        visit_expr_functions(pname, &p.value, f);
                    }
                    ObjectPropertyKind::MethodProperty(mp) => {
                        let pname = property_key_name(&mp.key).unwrap_or(name);
                        if let Some(body) = &mp.value.body {
                            f(pname, &mp.value.params, &body.statements, mp.span);
                            visit_all_functions(&body.statements, f);
                        }
                    }
                    ObjectPropertyKind::SpreadProperty(_) => {}
                }
            }
        }
        _ => {}
    }
}

fn walk_nested_fn_bodies<'a>(stmts: &'a [Statement<'a>], f: &mut impl FnMut(&'a [Statement<'a>])) {
    walk_stmts_exprs(stmts, &mut |expr| match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => {
            if let Some(s) = arrow_body_stmts(&a.body) {
                f(s);
            }
        }
        Expression::FunctionExpression(fe) => {
            if let Some(body) = &fe.body {
                f(&body.statements);
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::MethodProperty(mp) = prop
                    && let Some(body) = &mp.value.body
                {
                    f(&body.statements);
                }
            }
        }
        _ => {}
    });
    for stmt in stmts {
        if let Statement::FunctionDeclaration(fd) = stmt
            && let Some(body) = &fd.body
        {
            f(&body.statements);
        }
    }
}

fn walk_stmts_exprs<'a>(stmts: &'a [Statement<'a>], visit: &mut impl FnMut(&'a Expression<'a>)) {
    for stmt in stmts {
        walk_stmt_exprs(stmt, visit);
    }
}

fn walk_stmt_exprs<'a>(stmt: &'a Statement<'a>, visit: &mut impl FnMut(&'a Expression<'a>)) {
    match stmt {
        Statement::ExpressionStatement(e) => walk_expr(&e.expression, visit),
        Statement::VariableDeclaration(decl) => {
            for d in &decl.declarations {
                if let Some(init) = &d.init {
                    walk_expr(init, visit);
                }
            }
        }
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                walk_expr(arg, visit);
            }
        }
        Statement::IfStatement(ifs) => {
            walk_expr(&ifs.test, visit);
            walk_stmt_exprs(&ifs.consequent, visit);
            if let Some(alt) = &ifs.alternate {
                walk_stmt_exprs(alt, visit);
            }
        }
        Statement::BlockStatement(b) => walk_stmts_exprs(&b.body, visit),
        Statement::ForStatement(f) => {
            if let Some(init) = &f.init {
                match init {
                    ForStatementInit::VariableDeclaration(d) => {
                        for decl in &d.declarations {
                            if let Some(i) = &decl.init {
                                walk_expr(i, visit);
                            }
                        }
                    }
                    other => {
                        if let Some(e) = other.as_expression() {
                            walk_expr(e, visit);
                        }
                    }
                }
            }
            if let Some(t) = &f.test {
                walk_expr(t, visit);
            }
            if let Some(u) = &f.update {
                walk_expr(u, visit);
            }
            walk_stmt_exprs(&f.body, visit);
        }
        Statement::ForOfStatement(f) => {
            walk_expr(&f.right, visit);
            walk_stmt_exprs(&f.body, visit);
        }
        Statement::ForInStatement(f) => {
            walk_expr(&f.right, visit);
            walk_stmt_exprs(&f.body, visit);
        }
        Statement::WhileStatement(w) => {
            walk_expr(&w.test, visit);
            walk_stmt_exprs(&w.body, visit);
        }
        Statement::DoWhileStatement(w) => {
            walk_stmt_exprs(&w.body, visit);
            walk_expr(&w.test, visit);
        }
        Statement::SwitchStatement(s) => {
            walk_expr(&s.discriminant, visit);
            for case in &s.cases {
                if let Some(t) = &case.test {
                    walk_expr(t, visit);
                }
                walk_stmts_exprs(&case.consequent, visit);
            }
        }
        Statement::TryStatement(t) => {
            walk_stmts_exprs(&t.block.body, visit);
            if let Some(h) = &t.handler {
                walk_stmts_exprs(&h.body.body, visit);
            }
            if let Some(fin) = &t.finalizer {
                walk_stmts_exprs(&fin.body, visit);
            }
        }
        Statement::ThrowStatement(t) => walk_expr(&t.argument, visit),
        Statement::LabeledStatement(l) => walk_stmt_exprs(&l.body, visit),
        _ => {}
    }
}

fn walk_expr<'a>(expr: &'a Expression<'a>, visit: &mut impl FnMut(&'a Expression<'a>)) {
    visit(expr);
    match expr {
        Expression::ParenthesizedExpression(p) => walk_expr(&p.expression, visit),
        Expression::TSAsExpression(t) => walk_expr(&t.expression, visit),
        Expression::TSSatisfiesExpression(t) => walk_expr(&t.expression, visit),
        Expression::TSNonNullExpression(t) => walk_expr(&t.expression, visit),
        Expression::TSTypeAssertion(t) => walk_expr(&t.expression, visit),
        Expression::BinaryExpression(b) => {
            walk_expr(&b.left, visit);
            walk_expr(&b.right, visit);
        }
        Expression::LogicalExpression(l) => {
            walk_expr(&l.left, visit);
            walk_expr(&l.right, visit);
        }
        Expression::UnaryExpression(u) => walk_expr(&u.argument, visit),
        Expression::ConditionalExpression(c) => {
            walk_expr(&c.test, visit);
            walk_expr(&c.consequent, visit);
            walk_expr(&c.alternate, visit);
        }
        Expression::AssignmentExpression(a) => walk_expr(&a.right, visit),
        Expression::SequenceExpression(s) => {
            for e in &s.expressions {
                walk_expr(e, visit);
            }
        }
        Expression::CallExpression(c) => {
            walk_expr(&c.callee, visit);
            for arg in &c.arguments {
                if let Some(e) = arg.as_expression() {
                    walk_expr(e, visit);
                }
            }
        }
        Expression::NewExpression(n) => {
            walk_expr(&n.callee, visit);
            for arg in &n.arguments {
                if let Some(e) = arg.as_expression() {
                    walk_expr(e, visit);
                }
            }
        }
        Expression::StaticMemberExpression(s) => walk_expr(&s.object, visit),
        Expression::ComputedMemberExpression(c) => {
            walk_expr(&c.object, visit);
            walk_expr(&c.expression, visit);
        }
        Expression::ArrayExpression(a) => {
            for el in &a.elements {
                match el {
                    ArrayExpressionElement::SpreadElement(sp) => walk_expr(&sp.argument, visit),
                    ArrayExpressionElement::Elision(_) => {}
                    other => {
                        if let Some(e) = other.as_expression() {
                            walk_expr(e, visit);
                        }
                    }
                }
            }
        }
        Expression::ObjectExpression(o) => {
            for prop in &o.properties {
                match prop {
                    ObjectPropertyKind::ObjectProperty(p) => walk_expr(&p.value, visit),
                    ObjectPropertyKind::MethodProperty(mp) => {
                        if let Some(body) = &mp.value.body {
                            walk_fn_body(body, visit);
                        }
                    }
                    ObjectPropertyKind::SpreadProperty(sp) => walk_expr(&sp.argument, visit),
                }
            }
        }
        Expression::TemplateLiteral(t) => {
            for e in &t.expressions {
                walk_expr(e, visit);
            }
        }
        Expression::ArrowFunctionExpression(a) => walk_arrow_body(&a.body, visit),
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                walk_fn_body(body, visit);
            }
        }
        Expression::AwaitExpression(a) => walk_expr(&a.argument, visit),
        _ => {}
    }
}

fn walk_arrow_body<'a>(body: &'a ArrowFunctionBody<'a>, visit: &mut impl FnMut(&'a Expression<'a>)) {
    match body {
        ArrowFunctionBody::FunctionBody(fb) => walk_stmts_exprs(&fb.statements, visit),
        other => {
            if let Some(expr) = other.as_expression() {
                walk_expr(expr, visit);
            }
        }
    }
}

fn walk_fn_body<'a>(body: &'a FunctionBody<'a>, visit: &mut impl FnMut(&'a Expression<'a>)) {
    walk_stmts_exprs(&body.statements, visit);
}

fn slice_raw(text: &str, span: Span) -> &str {
    let start = (span.start as usize).min(text.len());
    let end = (span.end as usize).min(text.len());
    if start <= end && text.is_char_boundary(start) && text.is_char_boundary(end) { &text[start..end] } else { "" }
}

fn slice_excerpt(text: &str, span: Span) -> String {
    let raw = slice_raw(text, span);
    let first_line = raw.lines().next().unwrap_or("").trim();
    let mut chars = first_line.chars();
    let prefix: String = chars.by_ref().take(120).collect();
    if chars.next().is_some() { format!("{prefix}…") } else { prefix }
}

fn digest_text(text: &str) -> String {
    let mut hash: u64 = 0xcbf29ce484222325;
    for byte in text.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x100000001b3);
    }
    format!("{hash:016x}")
}
