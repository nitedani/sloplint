//! Front-end Oxc AST extractor for `--study route-match` (Route vs Active-State
//! Hook Pathname Parity Prover).
//!
//! Resolves cross-file imports/re-exports, lowers pathname preprocessing helpers
//! (`split("/")`, `decodeURIComponent`, `decodeURI`, `%2F` delimiter protection,
//! capture restoration, malformed-escape handlers), discovers regex-backed pattern
//! matchers and route-tree matcher wrappers, and pairs simultaneous pathname readers
//! sharing a location source and resolved matcher. All Oxc inspection stays here;
//! `src/study/route_match.rs` consumes only the parser-free IR below.

use crate::front::local::LineIndex;
use crate::model::{FileId, FileKind, Program, Resolution};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, Declaration,
    ExportDefaultDeclarationKind, Expression, FormalParameters, FunctionBody, ImportDeclarationSpecifier, LogicalOperator,
    ObjectPropertyKind, PropertyKey, RegExpFlags, SimpleAssignmentTarget, Statement, UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_LITERAL_SEGMENTS: usize = 4;
pub const MAX_PARAMS: usize = 1;
pub const MAX_PATH_BYTES: usize = 256;
pub const MAX_GENERATED_PATHS: usize = 4_096;

const MAX_RESOLVE_DEPTH: usize = 8;
const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

// ---------------------------------------------------------------------------
// Public Parser-Free IR (consumed by `src/study/route_match.rs`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct RouteMatchSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum SegmentOp {
    DecodeUriComponent,
    DecodeUri,
    /// Replaces decoded `/` with a placeholder (e.g. `"%2F"`) to protect segment boundaries.
    ProtectSlash {
        replacement: String,
    },
    /// Restores encoded slash back to `"/"`.
    RestoreSlash {
        target: String,
        case_insensitive: bool,
    },
    ToLowerCase,
    ToUpperCase,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PathOp {
    /// `s.split("/").map(v => <segment_ops>).join("/")`
    SplitMapJoin {
        segment_ops: Vec<SegmentOp>,
    },
    /// Whole-string `decodeURIComponent(s)` without segment splitting first.
    WholeDecodeUriComponent,
    /// Whole-string `decodeURI(s)` without segment splitting first.
    WholeDecodeUri,
    /// Whole-string `.replace(/\//g, replacement)`.
    WholeProtectSlash {
        replacement: String,
    },
    /// Whole-string `.replace(/%2F/g, "/")`.
    WholeRestoreSlash {
        target: String,
        case_insensitive: bool,
    },
    WholeToLowerCase,
    WholeToUpperCase,
    TrimTrailingSlashes,
    /// Unmodeled or custom decoder/transformation that yields `Unknown`.
    Opaque {
        name: String,
        reason: String,
    },
}

impl PathOp {
    pub fn label(&self) -> String {
        match self {
            Self::SplitMapJoin { segment_ops } => {
                let inner: Vec<String> = segment_ops
                    .iter()
                    .map(|op| match op {
                        SegmentOp::DecodeUriComponent => "decodeURIComponent".to_string(),
                        SegmentOp::DecodeUri => "decodeURI".to_string(),
                        SegmentOp::ProtectSlash { replacement } => format!("protect('/' -> '{replacement}')"),
                        SegmentOp::RestoreSlash { target, case_insensitive } => {
                            if *case_insensitive {
                                format!("restore('{target}'/i -> '/')")
                            } else {
                                format!("restore('{target}' -> '/')")
                            }
                        }
                        SegmentOp::ToLowerCase => "toLowerCase".to_string(),
                        SegmentOp::ToUpperCase => "toUpperCase".to_string(),
                    })
                    .collect();
                format!("split('/') -> [{}] -> join('/')", inner.join(" -> "))
            }
            Self::WholeDecodeUriComponent => "decodeURIComponent(path)".to_string(),
            Self::WholeDecodeUri => "decodeURI(path)".to_string(),
            Self::WholeProtectSlash { replacement } => format!("protect('/' -> '{replacement}')"),
            Self::WholeRestoreSlash { target, case_insensitive } => {
                if *case_insensitive {
                    format!("restore('{target}'/i -> '/')")
                } else {
                    format!("restore('{target}' -> '/')")
                }
            }
            Self::WholeToLowerCase => "toLowerCase".to_string(),
            Self::WholeToUpperCase => "toUpperCase".to_string(),
            Self::TrimTrailingSlashes => "trimTrailingSlashes".to_string(),
            Self::Opaque { name, .. } => format!("opaque({name})"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum MalformedHandler {
    None,
    /// `try { ... } catch { return value; }` — identity fallback on URIError.
    FallbackIdentity,
    /// Unguarded decode or `catch { throw e }` — throws on malformed escapes.
    Throws,
    /// Custom non-identity malformed-escape recovery (`catch { return "/" }`, helper, etc.).
    Custom {
        reason: String,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum TrailingSlashMode {
    /// `\/*$` — ignores 0 or more trailing slashes.
    Any,
    /// `\/?$` — allows at most 1 trailing slash.
    AtMostOne,
    /// `$` — requires exact trailing slash match.
    Exact,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum CaptureRestore {
    Identity,
    /// `.replace(/%2F/g, "/")` or `.replaceAll("%2F", "/")` (uppercase `%2F` only).
    ReplaceUpperPercent2F,
    /// `.replace(/%2F/gi, "/")` (both `%2F` and `%2f`).
    ReplaceAnyCasePercent2F,
    /// `.replace(/%2f/g, "/")` (lowercase `%2f` only).
    ReplaceLowerPercent2f,
    /// `decodeURIComponent(capture)`
    DecodeUriComponent,
    /// Unmodeled capture transformation.
    Opaque {
        reason: String,
    },
}

impl CaptureRestore {
    pub fn label(&self) -> String {
        match self {
            Self::Identity => "identity".to_string(),
            Self::ReplaceUpperPercent2F => "replace(/%2F/g, '/')".to_string(),
            Self::ReplaceAnyCasePercent2F => "replace(/%2F/gi, '/')".to_string(),
            Self::ReplaceLowerPercent2f => "replace(/%2f/g, '/')".to_string(),
            Self::DecodeUriComponent => "decodeURIComponent(capture)".to_string(),
            Self::Opaque { reason } => format!("opaque ({reason})"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MatcherSpec {
    pub file: String,
    pub fn_name: String,
    pub case_sensitive: bool,
    pub end: bool,
    pub trailing_slash: TrailingSlashMode,
    pub capture_restore: CaptureRestore,
    pub unsupported_case_rule: Option<String>,
    pub site: RouteMatchSite,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum LocationSourceId {
    LocalFn { file: String, name: String },
    ExternalFn { specifier: String, name: String },
    ContextVar { file: String, name: String },
    WindowLocation,
    UnresolvedLocal { file: String, name: String },
}

impl LocationSourceId {
    pub fn label(&self) -> String {
        match self {
            Self::LocalFn { name, .. } | Self::ExternalFn { name, .. } | Self::UnresolvedLocal { name, .. } => format!("{name}()"),
            Self::ContextVar { name, .. } => format!("useContext({name})"),
            Self::WindowLocation => "window.location".to_string(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ReaderRole {
    /// Route-tree matcher (calls a multi-route wrapper such as `matchRoutes`).
    RouteSelection,
    /// Direct pattern hook/reader (calls the underlying pattern matcher directly).
    DirectHook,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PathnameReaderIr {
    pub package: String,
    pub file: String,
    pub fn_name: String,
    pub role: ReaderRole,
    pub location_source: LocationSourceId,
    pub matcher: MatcherSpec,
    /// Combined preprocessing ops applied to pathname before the regex match
    /// (caller-side ops followed by callee-side ops).
    pub ops: Vec<PathOp>,
    pub malformed: MalformedHandler,
    /// Optional concrete route pattern literal if passed directly at the call site.
    pub literal_pattern: Option<String>,
    /// Non-empty when a non-root basename or unconditional prefix/location override applies.
    pub nested_override: Option<String>,
    /// Non-empty when the route-tree matcher sorts branches ambiguously.
    pub ambiguous_branch_ranking: Option<String>,
    pub unknown_reasons: Vec<String>,
    pub reader_site: RouteMatchSite,
    pub extra_sites: Vec<RouteMatchSite>,
    pub source_digests: Vec<(String, String)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReaderPairIr {
    pub package: String,
    pub location_source: LocationSourceId,
    pub route_reader: PathnameReaderIr,
    pub hook_reader: PathnameReaderIr,
    pub source_digests: Vec<(String, String)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnpairedReaderIr {
    pub package: String,
    pub primary: PathnameReaderIr,
    pub sibling: PathnameReaderIr,
    pub reason: String,
    pub source_digests: Vec<(String, String)>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RouteMatchProgramIr {
    pub pairs: Vec<ReaderPairIr>,
    pub unpaired: Vec<UnpairedReaderIr>,
}

// ---------------------------------------------------------------------------
// Internal Module / AST Indexes
// ---------------------------------------------------------------------------

type FnKey = (FileId, String);

#[derive(Debug, Clone)]
enum ImportTarget {
    File { target: FileId, exported_name: String },
    External { specifier: String, exported_name: String },
}

#[derive(Debug, Clone)]
enum ExportTarget {
    Local { local_name: String, site: RouteMatchSite },
    ReExport { target: FileId, exported_name: String, site: RouteMatchSite },
}

#[derive(Debug, Clone, Default)]
struct FileMeta {
    file_id: FileId,
    path: String,
    package: String,
    digest: String,
    /// local_name -> ImportTarget
    imports: BTreeMap<String, ImportTarget>,
    /// local_name -> namespace target FileId
    ns_imports: BTreeMap<String, FileId>,
    /// exported_name -> ExportTarget
    exports: BTreeMap<String, ExportTarget>,
    /// `export * from "..."` targets
    star_exports: Vec<(FileId, RouteMatchSite)>,
    /// Defined top-level function names in this file
    defined_fns: BTreeSet<String>,
}

#[derive(Debug, Clone)]
struct ResolvedSymbol {
    key: FnKey,
    reexport_sites: Vec<RouteMatchSite>,
    extra_digests: Vec<(String, String)>,
}

#[derive(Debug, Clone)]
struct PathPipelineSummary {
    ops: Vec<PathOp>,
    malformed: MalformedHandler,
    def_site: RouteMatchSite,
    extra_sites: Vec<RouteMatchSite>,
    extra_digests: Vec<(String, String)>,
}

#[derive(Debug, Clone)]
struct CompileHelperSummary {
    case_sensitive_default: bool,
    end_default: bool,
    trailing_slash: TrailingSlashMode,
    unsupported_case_rule: Option<String>,
    site: RouteMatchSite,
    digest: (String, String),
}

#[derive(Debug, Clone)]
struct MatcherFnSummary {
    key: FnKey,
    pattern_param_idx: usize,
    pathname_param_idx: usize,
    spec: MatcherSpec,
    internal_ops: Vec<PathOp>,
    internal_malformed: MalformedHandler,
    extra_sites: Vec<RouteMatchSite>,
    extra_digests: Vec<(String, String)>,
}

#[derive(Debug, Clone)]
struct RouteMatcherSummary {
    target_matcher: FnKey,
    location_param_idx: usize,
    basename_param_idx: Option<usize>,
    basename_default: Option<String>,
    ops: Vec<PathOp>,
    malformed: MalformedHandler,
    ambiguous_branch_ranking: Option<String>,
    nested_override: Option<String>,
    unknown_reasons: Vec<String>,
    sites: Vec<RouteMatchSite>,
    digests: Vec<(String, String)>,
}

#[derive(Debug, Clone)]
struct LocationAccessorSummary {
    source: LocationSourceId,
    returns_pathname: bool,
    ops: Vec<PathOp>,
    malformed: MalformedHandler,
    extra_sites: Vec<RouteMatchSite>,
    extra_digests: Vec<(String, String)>,
}

// ---------------------------------------------------------------------------
// Entry Point
// ---------------------------------------------------------------------------

/// Extracts paired pathname readers and unpaired sibling readers from `program`.
pub fn extract_program(program: &Program) -> RouteMatchProgramIr {
    let mut path_to_id: BTreeMap<&str, FileId> = BTreeMap::new();
    let mut candidate_files: Vec<FileId> = Vec::new();

    for (id, file) in program.files.iter().enumerate() {
        path_to_id.insert(file.path.as_str(), id);
        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        if looks_like_route_candidate(text) {
            candidate_files.push(id);
        }
    }

    if candidate_files.is_empty() {
        return RouteMatchProgramIr::default();
    }

    // Build module/import/export index over all parsed source files so re-exports
    // through thin barrel files (which may only contain `export { ... } from`) resolve cleanly.
    let module_index = build_module_index(program, &path_to_id);

    // Phase 1: Collect helper properties per file (root-identity basename strippers,
    // branch rankers, regex compiler helpers, pathname pipelines).
    let mut root_identity_helpers: BTreeSet<FnKey> = BTreeSet::new();
    let mut branch_ranker_ambiguous: BTreeMap<FnKey, Option<String>> = BTreeMap::new();
    let mut compile_helpers: BTreeMap<FnKey, CompileHelperSummary> = BTreeMap::new();
    let mut raw_pipelines: BTreeMap<FnKey, PathPipelineSummary> = BTreeMap::new();

    for (file_id, meta) in module_index.iter().enumerate() {
        if meta.path.is_empty() {
            continue;
        }
        let Some(text) = program.snapshot.text(&program.files[file_id].path) else { continue };
        if !looks_like_route_or_helper_file(text) {
            continue;
        }
        let allocator = Allocator::default();
        let source_type = SourceType::from_path(meta.path.as_str()).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let lines = LineIndex::new(text);
        for (name, params, body, span) in collect_top_level_functions(&parsed.program.body) {
            let key = (file_id, name.clone());
            if is_root_identity_stripper(params, body) {
                root_identity_helpers.insert(key.clone());
            }
            if let Some(amb) = analyze_branch_ranker(body) {
                branch_ranker_ambiguous.insert(key.clone(), amb);
            }
            if let Some(ch) = extract_compile_helper(meta, text, &lines, params, body, span) {
                compile_helpers.insert(key.clone(), ch);
            }
            if let Some(pipe) = extract_direct_pipeline(meta, text, &lines, &name, params, body, span) {
                raw_pipelines.insert(key, pipe);
            }
        }
    }

    // Propagate pipeline helpers that delegate to another resolved pipeline helper (up to depth 8).
    let pipelines = propagate_pipelines(program, &module_index, raw_pipelines);

    // Phase 2: Discover base pattern-matcher functions (`MatcherFnSummary`).
    let mut matchers: BTreeMap<FnKey, MatcherFnSummary> = BTreeMap::new();
    for (file_id, meta) in module_index.iter().enumerate() {
        if meta.path.is_empty() {
            continue;
        }
        let Some(text) = program.snapshot.text(&program.files[file_id].path) else { continue };
        if !text.contains(".match(") && !text.contains(".exec(") && !text.contains(".test(") {
            continue;
        }
        let allocator = Allocator::default();
        let source_type = SourceType::from_path(meta.path.as_str()).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let lines = LineIndex::new(text);
        for (name, params, body, span) in collect_top_level_functions(&parsed.program.body) {
            if let Some(m) =
                extract_matcher_fn(file_id, &name, params, body, span, meta, text, &lines, &module_index, &compile_helpers, &pipelines)
            {
                matchers.insert((file_id, name), m);
            }
        }
    }

    if matchers.is_empty() {
        return RouteMatchProgramIr::default();
    }

    // Phase 3: Collect location-accessor wrapper hooks (`function usePathname() { return useLocation().pathname }`).
    let location_accessors = extract_location_accessors(program, &module_index, &pipelines);

    // Phase 4: Propagate pure route-tree wrapper matchers bottom-up (e.g. matchRouteBranch -> matchRoutesImpl -> matchRoutes).
    // Functions that read an ambient location source (e.g. `useRoutesImpl`) are readers, not pure wrappers.
    let route_matchers = propagate_route_matchers(
        program,
        &module_index,
        &matchers,
        &pipelines,
        &location_accessors,
        &root_identity_helpers,
        &branch_ranker_ambiguous,
    );

    // Phase 5: Extract all simultaneous pathname readers across production files.
    let mut readers: Vec<PathnameReaderIr> = Vec::new();
    for (file_id, meta) in module_index.iter().enumerate() {
        if meta.path.is_empty() {
            continue;
        }
        let Some(text) = program.snapshot.text(&program.files[file_id].path) else { continue };
        let allocator = Allocator::default();
        let source_type = SourceType::from_path(meta.path.as_str()).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let lines = LineIndex::new(text);
        for (name, params, body, span) in collect_top_level_functions(&parsed.program.body) {
            let fn_key = (file_id, name.clone());
            // Skip internal matcher/route-matcher implementations themselves; readers are their callers.
            if matchers.contains_key(&fn_key) || route_matchers.contains_key(&fn_key) {
                continue;
            }
            let found = extract_readers_in_fn(
                file_id,
                &name,
                params,
                body,
                span,
                meta,
                text,
                &lines,
                &module_index,
                &matchers,
                &route_matchers,
                &pipelines,
                &location_accessors,
                &root_identity_helpers,
            );
            readers.extend(found);
        }
    }

    readers.sort_by(|a, b| {
        a.file
            .cmp(&b.file)
            .then_with(|| a.reader_site.line.cmp(&b.reader_site.line))
            .then_with(|| a.reader_site.column.cmp(&b.reader_site.column))
            .then_with(|| a.fn_name.cmp(&b.fn_name))
    });
    // Deduplicate identical reader extractions from the same function/matcher.
    readers.dedup_by(|a, b| {
        a.file == b.file && a.fn_name == b.fn_name && a.matcher.file == b.matcher.file && a.matcher.fn_name == b.matcher.fn_name
    });

    pair_readers(readers)
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn looks_like_route_candidate(text: &str) -> bool {
    text.contains("decodeURIComponent")
        || text.contains("decodeURI(")
        || text.contains("new RegExp")
        || text.contains(".match(")
        || text.contains(".exec(")
        || text.contains("pathname")
        || text.contains("%2F")
        || text.contains("%2f")
}

fn looks_like_route_or_helper_file(text: &str) -> bool {
    looks_like_route_candidate(text) || text.contains(".sort(") || text.contains("split(\"/\")") || text.contains("split('/')")
}

fn digest_text(text: &str) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    format!("fnv1a:{hash:016x}")
}

fn make_site(path: &str, text: &str, lines: &LineIndex, span: Span, label: impl Into<String>) -> RouteMatchSite {
    let loc = lines.span(span.start, span.end);
    let raw = text.get(span.start as usize..span.end as usize).unwrap_or("");
    let excerpt = raw.lines().next().unwrap_or("").trim().chars().take(120).collect();
    RouteMatchSite { path: path.to_string(), line: loc.line, column: loc.column, label: label.into(), excerpt }
}

fn push_unique_digest(list: &mut Vec<(String, String)>, path: &str, digest: &str) {
    if !list.iter().any(|(p, _)| p == path) {
        list.push((path.to_string(), digest.to_string()));
    }
}

fn push_unique_site(list: &mut Vec<RouteMatchSite>, site: RouteMatchSite) {
    if !list.iter().any(|s| s.path == site.path && s.line == site.line && s.column == site.column && s.label == site.label) {
        list.push(site);
    }
}

// ---------------------------------------------------------------------------
// Module, Import & Re-export Resolution
// ---------------------------------------------------------------------------

fn build_module_index(program: &Program, path_to_id: &BTreeMap<&str, FileId>) -> Vec<FileMeta> {
    let mut metas = vec![FileMeta::default(); program.files.len()];

    for (file_id, file) in program.files.iter().enumerate() {
        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        let allocator = Allocator::default();
        let source_type = SourceType::from_path(file.path.as_str()).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let lines = LineIndex::new(text);
        let package = program.workspace.package_of(&file.path).map(|w| w.dir.as_str().to_string()).unwrap_or_default();
        let meta = &mut metas[file_id];
        meta.file_id = file_id;
        meta.path = file.path.as_str().to_string();
        meta.package = package;
        meta.digest = digest_text(text);

        // Build specifier -> resolved FileId map from Program::resolutions.
        let mut spec_to_target: BTreeMap<&str, Option<FileId>> = BTreeMap::new();
        for (imp, res) in file.imports.iter().zip(program.resolutions[file_id].iter()) {
            if imp.type_only {
                continue;
            }
            let target = match res {
                Resolution::File(p) => path_to_id.get(p.as_str()).copied(),
                _ => None,
            };
            spec_to_target.insert(imp.specifier.as_str(), target);
        }

        for stmt in &parsed.program.body {
            match stmt {
                Statement::ImportDeclaration(imp) => {
                    if imp.import_kind.is_type() {
                        continue;
                    }
                    let Some(spec) = imp.source.value.as_str() else { continue };
                    let target = spec_to_target.get(spec).copied().flatten();
                    if let Some(specifiers) = &imp.specifiers {
                        for item in specifiers {
                            match item {
                                ImportDeclarationSpecifier::ImportSpecifier(s) => {
                                    if s.import_kind.is_type() {
                                        continue;
                                    }
                                    let local = s.local.name.as_str().to_string();
                                    let imported = s.imported.name().as_str().to_string();
                                    let entry = match target {
                                        Some(t) => ImportTarget::File { target: t, exported_name: imported },
                                        None => ImportTarget::External { specifier: spec.to_string(), exported_name: imported },
                                    };
                                    meta.imports.insert(local, entry);
                                }
                                ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                                    let local = s.local.name.as_str().to_string();
                                    let entry = match target {
                                        Some(t) => ImportTarget::File { target: t, exported_name: "default".to_string() },
                                        None => {
                                            ImportTarget::External { specifier: spec.to_string(), exported_name: "default".to_string() }
                                        }
                                    };
                                    meta.imports.insert(local, entry);
                                }
                                ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => {
                                    if let Some(t) = target {
                                        meta.ns_imports.insert(s.local.name.as_str().to_string(), t);
                                    }
                                }
                            }
                        }
                    }
                }
                Statement::ExportDeclaration(exp) => {
                    for name in declaration_fn_names(&exp.declaration) {
                        let site = make_site(&meta.path, text, &lines, exp.span, format!("export `{name}`"));
                        meta.defined_fns.insert(name.clone());
                        meta.exports.insert(name.clone(), ExportTarget::Local { local_name: name, site });
                    }
                }
                Statement::ExportFromDeclaration(exp) => {
                    if exp.export_kind.is_type() {
                        continue;
                    }
                    let Some(spec) = exp.source.value.as_str() else { continue };
                    if let Some(target) = spec_to_target.get(spec).copied().flatten() {
                        for s in &exp.specifiers {
                            if s.export_kind.is_type() {
                                continue;
                            }
                            let exported = s.exported.name().as_str().to_string();
                            let imported = s.local.name().as_str().to_string();
                            let site = make_site(&meta.path, text, &lines, s.span, format!("re-export `{imported}` as `{exported}`"));
                            meta.exports.insert(exported, ExportTarget::ReExport { target, exported_name: imported, site });
                        }
                    }
                }
                Statement::ExportNamedDeclaration(exp) => {
                    if exp.export_kind.is_type() {
                        continue;
                    }
                    for s in &exp.specifiers {
                        if s.export_kind.is_type() {
                            continue;
                        }
                        let local = s.local.name().as_str().to_string();
                        let exported = s.exported.name().as_str().to_string();
                        let site = make_site(&meta.path, text, &lines, s.span, format!("export `{local}` as `{exported}`"));
                        meta.exports.insert(exported, ExportTarget::Local { local_name: local, site });
                    }
                }
                Statement::ExportAllDeclaration(exp) => {
                    if exp.export_kind.is_type() {
                        continue;
                    }
                    if let Some(spec) = exp.source.value.as_str()
                        && let Some(target) = spec_to_target.get(spec).copied().flatten()
                    {
                        let site = make_site(&meta.path, text, &lines, exp.span, format!("export * from `{spec}`"));
                        meta.star_exports.push((target, site));
                    }
                }
                Statement::ExportDefaultDeclaration(exp) => {
                    let local_name = match &exp.declaration {
                        ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                            f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.as_str().to_string())
                        }
                        ExportDefaultDeclarationKind::Identifier(id) => id.name.as_str().to_string(),
                        _ => "default".to_string(),
                    };
                    meta.defined_fns.insert(local_name.clone());
                    let site = make_site(&meta.path, text, &lines, exp.span, "export default");
                    meta.exports.insert("default".to_string(), ExportTarget::Local { local_name, site });
                }
                Statement::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id {
                        meta.defined_fns.insert(id.name.as_str().to_string());
                    }
                }
                Statement::VariableDeclaration(v) => {
                    for decl in &v.declarations {
                        if let BindingPattern::BindingIdentifier(id) = &decl.id
                            && decl.init.as_ref().is_some_and(|e| {
                                matches!(unwrap_expr(e), Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
                            })
                        {
                            meta.defined_fns.insert(id.name.as_str().to_string());
                        }
                    }
                }
                _ => {}
            }
        }
    }

    // Second pass: link unresolved workspace/slice bare package specifiers (when no `package.json`
    // is present in a partial multi-file slice) ONLY when a unique in-repo module exports all
    // imported value names (or all candidates resolve to the exact same canonical definitions).
    link_slice_bare_imports(&mut metas);
    metas
}

type ExternalImportGroup = (FileId, String, Vec<(String, String)>);
type LocalParamEntry = (usize, Vec<PathOp>, MalformedHandler, Vec<RouteMatchSite>, Vec<(String, String)>);
type InternalMatchOps = (Vec<PathOp>, MalformedHandler, Vec<RouteMatchSite>, Vec<(String, String)>);

fn link_slice_bare_imports(metas: &mut [FileMeta]) {
    // Group external imports per (file_id, specifier) -> list of (local_name, exported_name).
    let mut external_groups: Vec<ExternalImportGroup> = Vec::new();
    for (file_id, meta) in metas.iter().enumerate() {
        let mut by_spec: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
        for (local, target) in &meta.imports {
            if let ImportTarget::External { specifier, exported_name } = target {
                if specifier.starts_with("node:") || specifier == "react" || specifier == "react-dom" {
                    continue;
                }
                by_spec.entry(specifier.clone()).or_default().push((local.clone(), exported_name.clone()));
            }
        }
        for (spec, items) in by_spec {
            external_groups.push((file_id, spec, items));
        }
    }

    let snapshot = metas.to_vec();
    for (file_id, spec, items) in external_groups {
        let exported_names: Vec<&str> = items.iter().map(|(_, e)| e.as_str()).collect();
        // Score each candidate file by how many imported names it exports (including re-exports).
        let mut scored: Vec<(usize, FileId)> = Vec::new();
        for (cand_id, cand) in snapshot.iter().enumerate() {
            if cand_id == file_id || cand.path.is_empty() {
                continue;
            }
            let hits = exported_names.iter().filter(|name| resolve_export(&snapshot, cand_id, name, 0).is_some()).count();
            if hits > 0 {
                scored.push((hits, cand_id));
            }
        }
        if scored.is_empty() {
            continue;
        }
        let max_hits = scored.iter().map(|(h, _)| *h).max().unwrap_or(0);
        let candidates: Vec<FileId> = scored.into_iter().filter(|(h, _)| *h == max_hits).map(|(_, id)| id).collect();
        let chosen = if candidates.len() == 1 {
            Some(candidates[0])
        } else {
            let unscoped = spec.rsplit('/').next().unwrap_or(spec.as_str());
            let barrel_match = candidates.iter().copied().find(|&cid| {
                let p = snapshot[cid].path.as_str();
                is_index_file(p) && p.split('/').any(|seg| seg == unscoped)
            });
            let first_keys: Vec<Option<FnKey>> =
                exported_names.iter().map(|name| resolve_export(&snapshot, candidates[0], name, 0).map(|r| r.key)).collect();
            let all_same_defs = candidates.iter().skip(1).all(|&cid| {
                let keys: Vec<Option<FnKey>> =
                    exported_names.iter().map(|name| resolve_export(&snapshot, cid, name, 0).map(|r| r.key)).collect();
                keys == first_keys
            });
            if let Some(bm) = barrel_match {
                Some(bm)
            } else if all_same_defs {
                candidates.iter().copied().find(|&cid| is_index_file(snapshot[cid].path.as_str())).or(Some(candidates[0]))
            } else {
                None
            }
        };
        if let Some(target_id) = chosen {
            for (local, exported_name) in items {
                if resolve_export(&snapshot, target_id, &exported_name, 0).is_some() {
                    metas[file_id].imports.insert(local, ImportTarget::File { target: target_id, exported_name });
                }
            }
        }
    }
}

fn is_index_file(path: &str) -> bool {
    let fname = path.rsplit('/').next().unwrap_or(path);
    matches!(fname, "index.ts" | "index.tsx" | "index.js" | "index.jsx" | "index.mts" | "index.mjs")
}

fn resolve_export(metas: &[FileMeta], file_id: FileId, exported_name: &str, depth: usize) -> Option<ResolvedSymbol> {
    if depth > MAX_RESOLVE_DEPTH {
        return None;
    }
    let meta = metas.get(file_id)?;
    if let Some(exp) = meta.exports.get(exported_name) {
        match exp {
            ExportTarget::Local { local_name, site } => {
                if meta.defined_fns.contains(local_name) {
                    let mut digests = Vec::new();
                    push_unique_digest(&mut digests, &meta.path, &meta.digest);
                    return Some(ResolvedSymbol { key: (file_id, local_name.clone()), reexport_sites: Vec::new(), extra_digests: digests });
                }
                if let Some(ImportTarget::File { target, exported_name: next_exp }) = meta.imports.get(local_name) {
                    let mut res = resolve_export(metas, *target, next_exp, depth + 1)?;
                    push_unique_site(&mut res.reexport_sites, site.clone());
                    push_unique_digest(&mut res.extra_digests, &meta.path, &meta.digest);
                    return Some(res);
                }
            }
            ExportTarget::ReExport { target, exported_name: next_exp, site } => {
                let mut res = resolve_export(metas, *target, next_exp, depth + 1)?;
                push_unique_site(&mut res.reexport_sites, site.clone());
                push_unique_digest(&mut res.extra_digests, &meta.path, &meta.digest);
                return Some(res);
            }
        }
    }
    for (star_target, site) in &meta.star_exports {
        if let Some(mut res) = resolve_export(metas, *star_target, exported_name, depth + 1) {
            push_unique_site(&mut res.reexport_sites, site.clone());
            push_unique_digest(&mut res.extra_digests, &meta.path, &meta.digest);
            return Some(res);
        }
    }
    None
}

fn resolve_callee_symbol(metas: &[FileMeta], file_id: FileId, callee: &Expression<'_>) -> Option<ResolvedSymbol> {
    let meta = metas.get(file_id)?;
    match unwrap_expr(callee) {
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            if meta.defined_fns.contains(name) {
                let mut digests = Vec::new();
                push_unique_digest(&mut digests, &meta.path, &meta.digest);
                return Some(ResolvedSymbol { key: (file_id, name.to_string()), reexport_sites: Vec::new(), extra_digests: digests });
            }
            if let Some(ImportTarget::File { target, exported_name }) = meta.imports.get(name) {
                return resolve_export(metas, *target, exported_name, 0);
            }
            None
        }
        Expression::StaticMemberExpression(mem) => {
            if let Expression::Identifier(obj) = unwrap_expr(&mem.object)
                && let Some(&target) = meta.ns_imports.get(obj.name.as_str())
            {
                return resolve_export(metas, target, mem.property.name.as_str(), 0);
            }
            None
        }
        _ => None,
    }
}

fn declaration_fn_names(decl: &Declaration<'_>) -> Vec<String> {
    let mut out = Vec::new();
    match decl {
        Declaration::FunctionDeclaration(f) => {
            if let Some(id) = &f.id {
                out.push(id.name.as_str().to_string());
            }
        }
        Declaration::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && d.init.as_ref().is_some_and(|e| {
                        matches!(unwrap_expr(e), Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
                    })
                {
                    out.push(id.name.as_str().to_string());
                }
            }
        }
        _ => {}
    }
    out
}

fn collect_top_level_functions<'a>(stmts: &'a [Statement<'a>]) -> Vec<(String, &'a FormalParameters<'a>, &'a FunctionBody<'a>, Span)> {
    let mut out: Vec<(String, &'a FormalParameters<'a>, &'a FunctionBody<'a>, Span)> = Vec::new();
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let (Some(id), Some(body)) = (&f.id, &f.body) {
                    out.push((id.name.as_str().to_string(), f.params.as_ref(), body.as_ref(), f.span));
                }
            }
            Statement::VariableDeclaration(v) => collect_var_functions(v.as_ref(), &mut out),
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let (Some(id), Some(body)) = (&f.id, &f.body) {
                        out.push((id.name.as_str().to_string(), f.params.as_ref(), body.as_ref(), f.span));
                    }
                }
                Declaration::VariableDeclaration(v) => collect_var_functions(v.as_ref(), &mut out),
                _ => {}
            },
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some(body) = &f.body {
                        let name = f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.as_str().to_string());
                        out.push((name, f.params.as_ref(), body.as_ref(), f.span));
                    }
                }
                ExportDefaultDeclarationKind::FunctionExpression(f) => {
                    if let Some(body) = &f.body {
                        let name = f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.as_str().to_string());
                        out.push((name, f.params.as_ref(), body.as_ref(), f.span));
                    }
                }
                ExportDefaultDeclarationKind::ArrowFunctionExpression(a) => {
                    if let ArrowFunctionBody::FunctionBody(body) = &a.body {
                        out.push(("default".to_string(), a.params.as_ref(), body.as_ref(), a.span));
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
    out
}

fn collect_var_functions<'a>(
    v: &'a VariableDeclaration<'a>,
    out: &mut Vec<(String, &'a FormalParameters<'a>, &'a FunctionBody<'a>, Span)>,
) {
    for d in &v.declarations {
        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
        let Some(init) = &d.init else { continue };
        match unwrap_expr(init) {
            Expression::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    out.push((id.name.as_str().to_string(), f.params.as_ref(), body.as_ref(), d.span));
                }
            }
            Expression::ArrowFunctionExpression(a) => {
                if let ArrowFunctionBody::FunctionBody(body) = &a.body {
                    out.push((id.name.as_str().to_string(), a.params.as_ref(), body.as_ref(), d.span));
                }
            }
            _ => {}
        }
    }
}

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(t) => expr = &t.expression,
            Expression::TSSatisfiesExpression(t) => expr = &t.expression,
            Expression::TSNonNullExpression(t) => expr = &t.expression,
            Expression::TSTypeAssertion(t) => expr = &t.expression,
            Expression::TSInstantiationExpression(t) => expr = &t.expression,
            _ => return expr,
        }
    }
}

fn string_lit<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => s.value.as_str(),
        Expression::TemplateLiteral(t) if t.expressions.is_empty() && t.quasis.len() == 1 => {
            t.quasis[0].value.cooked.as_ref().and_then(|c| c.as_str())
        }
        _ => None,
    }
}

fn bool_lit(expr: &Expression<'_>) -> Option<bool> {
    match unwrap_expr(expr) {
        Expression::BooleanLiteral(b) => Some(b.value),
        _ => None,
    }
}

fn param_name_and_default<'a>(params: &'a FormalParameters<'a>, idx: usize) -> Option<(String, Option<&'a Expression<'a>>)> {
    let item = params.items.get(idx)?;
    let init = item.initializer.as_deref();
    match &item.pattern {
        BindingPattern::BindingIdentifier(id) => Some((id.name.as_str().to_string(), init)),
        BindingPattern::AssignmentPattern(ap) => {
            if let BindingPattern::BindingIdentifier(id) = &ap.left {
                Some((id.name.as_str().to_string(), Some(&ap.right)))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn prop_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(String::from),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Phase 1 Helpers: Root-Identity Stripper, Branch Ranker, Compile Helper, Pipelines
// ---------------------------------------------------------------------------

/// Recognizes a 2-parameter helper `f(path, base)` whose leading guard returns `path`
/// unchanged when `base === "/"` (e.g. `stripBasename`).
fn is_root_identity_stripper(params: &FormalParameters<'_>, body: &FunctionBody<'_>) -> bool {
    let Some((p0, _)) = param_name_and_default(params, 0) else { return false };
    let Some((p1, _)) = param_name_and_default(params, 1) else { return false };
    let Some(first) = body.statements.first() else { return false };
    let Statement::IfStatement(if_stmt) = first else { return false };
    if !tests_ident_eq_slash(&if_stmt.test, &p1) {
        return false;
    }
    stmt_returns_ident(&if_stmt.consequent, &p0)
}

fn tests_ident_eq_slash(expr: &Expression<'_>, ident: &str) -> bool {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            (is_ident(&b.left, ident) && string_lit(&b.right) == Some("/"))
                || (is_ident(&b.right, ident) && string_lit(&b.left) == Some("/"))
        }
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::Or => {
            tests_ident_eq_slash(&l.left, ident) || tests_ident_eq_slash(&l.right, ident)
        }
        _ => false,
    }
}

fn stmt_returns_ident(stmt: &Statement<'_>, ident: &str) -> bool {
    match stmt {
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|e| is_ident(e, ident)),
        Statement::BlockStatement(b) => b.body.len() == 1 && stmt_returns_ident(&b.body[0], ident),
        _ => false,
    }
}

fn is_ident(expr: &Expression<'_>, name: &str) -> bool {
    matches!(unwrap_expr(expr), Expression::Identifier(id) if id.name.as_str() == name)
}

/// Checks whether a function ranks route branches with `.sort(...)`.
/// Returns `Some(None)` if deterministic (has a tie-breaker), `Some(Some(reason))` if ambiguous,
/// or `None` if the function does not sort route branches.
fn analyze_branch_ranker(body: &FunctionBody<'_>) -> Option<Option<String>> {
    let mut found_sort = false;
    let mut ambiguous: Option<String> = None;
    for stmt in &body.statements {
        walk_stmt_calls(stmt, &mut |call| {
            let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { return };
            if mem.property.name.as_str() != "sort" {
                return;
            }
            found_sort = true;
            let Some(arg0) = call.arguments.first().and_then(|a| a.as_expression()) else {
                ambiguous = Some("branch ranking calls `.sort()` without a deterministic comparator".to_string());
                return;
            };
            if expr_uses_math_random(arg0) {
                ambiguous = Some("branch ranking uses `Math.random()` inside `.sort()` comparator".to_string());
                return;
            }
            if comparator_lacks_tie_breaker(arg0) {
                ambiguous = Some("branch ranking comparator compares score without a deterministic tie-breaker".to_string());
            }
        });
    }
    found_sort.then_some(ambiguous)
}

fn expr_uses_math_random(expr: &Expression<'_>) -> bool {
    let mut found = false;
    walk_expr_calls(expr, &mut |call| {
        if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
            && is_ident(&mem.object, "Math")
            && mem.property.name.as_str() == "random"
        {
            found = true;
        }
    });
    found
}

/// Returns `true` when a `.sort((a, b) => ...)` comparator returns a bare subtraction
/// like `b.score - a.score` without any tie-breaking branch (`?:`, `||`, or `if`).
fn comparator_lacks_tie_breaker(expr: &Expression<'_>) -> bool {
    let ret_expr = match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(body) => {
                if body.statements.len() != 1 {
                    return false;
                }
                match &body.statements[0] {
                    Statement::ReturnStatement(r) => r.argument.as_ref(),
                    _ => None,
                }
            }
            other => other.as_expression(),
        },
        Expression::FunctionExpression(f) => {
            let Some(body) = &f.body else { return false };
            if body.statements.len() != 1 {
                return false;
            }
            match &body.statements[0] {
                Statement::ReturnStatement(r) => r.argument.as_ref(),
                _ => None,
            }
        }
        _ => return false,
    };
    let Some(ret) = ret_expr else { return false };
    matches!(unwrap_expr(ret), Expression::BinaryExpression(b) if b.operator == BinaryOperator::Subtraction)
}

/// Extracts regex-compiler helper metadata (`compilePath`-style functions building `new RegExp`).
fn extract_compile_helper(
    meta: &FileMeta,
    text: &str,
    lines: &LineIndex,
    params: &FormalParameters<'_>,
    body: &FunctionBody<'_>,
    span: Span,
) -> Option<CompileHelperSummary> {
    let mut has_new_regexp = false;
    let mut case_sensitive_default = false;
    let mut has_case_flag_evidence = false;
    let mut trailing_slash = TrailingSlashMode::Exact;
    let mut unsupported_case_rule: Option<String> = None;

    let mut bool_defaults: BTreeMap<String, bool> = BTreeMap::new();
    for i in 0..params.items.len() {
        if let Some((pname, Some(def))) = param_name_and_default(params, i)
            && let Some(b) = bool_lit(def)
        {
            bool_defaults.insert(pname, b);
        }
    }
    let end_default = bool_defaults.values().copied().find(|&v| v).unwrap_or(true);

    for stmt in &body.statements {
        walk_stmt_exprs(stmt, &mut |e| match unwrap_expr(e) {
            Expression::NewExpression(ne) if is_ident(&ne.callee, "RegExp") => {
                has_new_regexp = true;
                if let Some(flags_arg) = ne.arguments.get(1).and_then(|a| a.as_expression()) {
                    if let Some(cs) = infer_regexp_case_sensitive(flags_arg, &bool_defaults) {
                        case_sensitive_default = cs;
                        has_case_flag_evidence = true;
                    }
                } else if !has_case_flag_evidence {
                    case_sensitive_default = true;
                }
            }
            Expression::CallExpression(call) => {
                if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
                    && matches!(mem.property.name.as_str(), "toLocaleLowerCase" | "toLocaleUpperCase")
                {
                    unsupported_case_rule = Some(format!("locale-dependent `{}` case folding", mem.property.name));
                }
            }
            Expression::StringLiteral(s) => {
                if let Some(val) = s.value.as_str() {
                    if val.contains("\\/*$") || val.contains("/*$") {
                        trailing_slash = TrailingSlashMode::Any;
                    } else if (val.contains("\\/?$") || val.contains("/?$")) && trailing_slash == TrailingSlashMode::Exact {
                        trailing_slash = TrailingSlashMode::AtMostOne;
                    }
                }
            }
            _ => {}
        });
    }

    if !has_new_regexp {
        return None;
    }

    Some(CompileHelperSummary {
        case_sensitive_default,
        end_default,
        trailing_slash,
        unsupported_case_rule,
        site: make_site(&meta.path, text, lines, span, "pattern compiler"),
        digest: (meta.path.clone(), meta.digest.clone()),
    })
}

fn infer_regexp_case_sensitive(flags_expr: &Expression<'_>, bool_defaults: &BTreeMap<String, bool>) -> Option<bool> {
    match unwrap_expr(flags_expr) {
        Expression::StringLiteral(s) => s.value.as_str().map(|v| !v.contains('i')),
        Expression::ConditionalExpression(c) => {
            let cons_insensitive = string_lit(&c.consequent).is_some_and(|v| v.contains('i'));
            let alt_insensitive = string_lit(&c.alternate).is_some_and(|v| v.contains('i'));
            let test_default = match unwrap_expr(&c.test) {
                Expression::Identifier(id) => bool_defaults.get(id.name.as_str()).copied().unwrap_or(false),
                Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
                    if let Expression::Identifier(id) = unwrap_expr(&u.argument) {
                        !bool_defaults.get(id.name.as_str()).copied().unwrap_or(false)
                    } else {
                        true
                    }
                }
                _ => false,
            };
            if alt_insensitive && !cons_insensitive {
                Some(test_default)
            } else if cons_insensitive && !alt_insensitive {
                Some(!test_default)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Lowers a pathname preprocessor function (e.g. `decodePath(value)`) into `PathPipelineSummary`.
fn extract_direct_pipeline(
    meta: &FileMeta,
    text: &str,
    lines: &LineIndex,
    fn_name: &str,
    params: &FormalParameters<'_>,
    body: &FunctionBody<'_>,
    span: Span,
) -> Option<PathPipelineSummary> {
    if params.items.is_empty() || params.items.len() > 2 {
        return None;
    }
    let (param_name, _) = param_name_and_default(params, 0)?;

    // Case 1: `try { return <expr>; } catch (...) { ... return <fallback>; }`
    if let Some(try_stmt) = body.statements.iter().find_map(|s| match s {
        Statement::TryStatement(t) => Some(t),
        _ => None,
    }) {
        let ret_expr = find_return_expr(&try_stmt.block.body)?;
        let ops = lower_path_expr(ret_expr, &param_name)?;
        if ops.is_empty() {
            return None;
        }
        let malformed = match &try_stmt.handler {
            Some(handler) => classify_catch_handler(&handler.body.body, &param_name),
            None => MalformedHandler::Throws,
        };
        return Some(PathPipelineSummary {
            ops,
            malformed,
            def_site: make_site(&meta.path, text, lines, span, format!("decoder `{fn_name}`")),
            extra_sites: Vec::new(),
            extra_digests: vec![(meta.path.clone(), meta.digest.clone())],
        });
    }

    // Case 2: direct `return <expr>;` (or single-statement arrow body)
    let ret_expr = find_return_expr(&body.statements)?;
    let ops = lower_path_expr(ret_expr, &param_name)?;
    if ops.is_empty() {
        return None;
    }
    let has_decode = ops.iter().any(op_decodes_uri);
    let malformed = if has_decode { MalformedHandler::Throws } else { MalformedHandler::None };
    Some(PathPipelineSummary {
        ops,
        malformed,
        def_site: make_site(&meta.path, text, lines, span, format!("decoder `{fn_name}`")),
        extra_sites: Vec::new(),
        extra_digests: vec![(meta.path.clone(), meta.digest.clone())],
    })
}

fn op_decodes_uri(op: &PathOp) -> bool {
    match op {
        PathOp::WholeDecodeUriComponent | PathOp::WholeDecodeUri => true,
        PathOp::SplitMapJoin { segment_ops } => {
            segment_ops.iter().any(|s| matches!(s, SegmentOp::DecodeUriComponent | SegmentOp::DecodeUri))
        }
        _ => false,
    }
}

fn find_return_expr<'a>(stmts: &'a [Statement<'a>]) -> Option<&'a Expression<'a>> {
    if stmts.len() == 1
        && let Statement::ExpressionStatement(es) = &stmts[0]
    {
        return Some(&es.expression);
    }
    stmts.iter().find_map(|s| match s {
        Statement::ReturnStatement(r) => r.argument.as_ref(),
        _ => None,
    })
}

fn classify_catch_handler(stmts: &[Statement<'_>], param_name: &str) -> MalformedHandler {
    let mut has_throw = false;
    let mut ret_expr: Option<&Expression<'_>> = None;
    for s in stmts {
        match s {
            Statement::ThrowStatement(_) => has_throw = true,
            Statement::ReturnStatement(r) => ret_expr = r.argument.as_ref(),
            _ => {}
        }
    }
    if has_throw {
        return MalformedHandler::Throws;
    }
    match ret_expr {
        Some(e) if is_ident(e, param_name) => MalformedHandler::FallbackIdentity,
        Some(e) => {
            if let Some(lit) = string_lit(e) {
                MalformedHandler::Custom { reason: format!("malformed-URI catch handler returns literal `\"{lit}\"` instead of input") }
            } else {
                MalformedHandler::Custom { reason: "malformed-URI catch handler returns custom non-identity fallback".to_string() }
            }
        }
        None => MalformedHandler::Custom { reason: "malformed-URI catch handler falls through without returning input".to_string() },
    }
}

/// Lowers an expression transforming `param_name` into a sequence of `PathOp`s.
/// Returns `Some(ops)` when the expression is a chain rooted at `param_name`.
fn lower_path_expr(expr: &Expression<'_>, param_name: &str) -> Option<Vec<PathOp>> {
    let e = unwrap_expr(expr);
    if is_ident(e, param_name) {
        return Some(Vec::new());
    }
    let Expression::CallExpression(call) = e else { return None };

    // Built-in whole-string calls: `decodeURIComponent(inner)` / `decodeURI(inner)`
    if let Expression::Identifier(id) = unwrap_expr(&call.callee)
        && call.arguments.len() == 1
        && let Some(arg0) = call.arguments[0].as_expression()
    {
        match id.name.as_str() {
            "decodeURIComponent" => {
                let mut ops = lower_path_expr(arg0, param_name)?;
                ops.push(PathOp::WholeDecodeUriComponent);
                return Some(ops);
            }
            "decodeURI" => {
                let mut ops = lower_path_expr(arg0, param_name)?;
                ops.push(PathOp::WholeDecodeUri);
                return Some(ops);
            }
            _ => return None,
        }
    }

    // Method chains on `inner`:
    let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { return None };
    let method = mem.property.name.as_str();

    // `inner.split("/").map(v => ...).join("/")`
    if method == "join"
        && call.arguments.len() == 1
        && call.arguments[0].as_expression().and_then(string_lit) == Some("/")
        && let Expression::CallExpression(map_call) = unwrap_expr(&mem.object)
        && let Expression::StaticMemberExpression(map_mem) = unwrap_expr(&map_call.callee)
        && map_mem.property.name.as_str() == "map"
        && let Expression::CallExpression(split_call) = unwrap_expr(&map_mem.object)
        && let Expression::StaticMemberExpression(split_mem) = unwrap_expr(&split_call.callee)
        && split_mem.property.name.as_str() == "split"
        && split_call.arguments.first().and_then(|a| a.as_expression()).and_then(string_lit) == Some("/")
    {
        let mut ops = lower_path_expr(&split_mem.object, param_name)?;
        let mapper = map_call.arguments.first().and_then(|a| a.as_expression())?;
        match lower_segment_mapper(mapper) {
            Ok(segment_ops) => ops.push(PathOp::SplitMapJoin { segment_ops }),
            Err(reason) => ops.push(PathOp::Opaque { name: "map".to_string(), reason }),
        }
        return Some(ops);
    }

    let mut ops = lower_path_expr(&mem.object, param_name)?;
    match method {
        "replace" | "replaceAll" => {
            if let Some(op) = classify_whole_replace(call, method == "replaceAll") {
                ops.push(op);
                return Some(ops);
            }
            ops.push(PathOp::Opaque { name: method.to_string(), reason: format!("unmodeled `.{method}()` on pathname") });
            Some(ops)
        }
        "toLowerCase" => {
            ops.push(PathOp::WholeToLowerCase);
            Some(ops)
        }
        "toUpperCase" => {
            ops.push(PathOp::WholeToUpperCase);
            Some(ops)
        }
        _ => None,
    }
}

fn lower_segment_mapper(expr: &Expression<'_>) -> Result<Vec<SegmentOp>, String> {
    let e = unwrap_expr(expr);
    if is_ident(e, "decodeURIComponent") {
        return Ok(vec![SegmentOp::DecodeUriComponent]);
    }
    if is_ident(e, "decodeURI") {
        return Ok(vec![SegmentOp::DecodeUri]);
    }
    let (seg_param, body_expr) = match e {
        Expression::ArrowFunctionExpression(a) => {
            let Some((p, _)) = param_name_and_default(&a.params, 0) else {
                return Err("segment mapper callback has no binding parameter".to_string());
            };
            let ret = match &a.body {
                ArrowFunctionBody::FunctionBody(body) => find_return_expr(&body.statements),
                other => other.as_expression(),
            };
            let Some(ret) = ret else {
                return Err("segment mapper callback has non-trivial body".to_string());
            };
            (p, ret)
        }
        Expression::FunctionExpression(f) => {
            let Some((p, _)) = param_name_and_default(&f.params, 0) else {
                return Err("segment mapper function has no binding parameter".to_string());
            };
            let Some(body) = &f.body else { return Err("empty mapper".to_string()) };
            let Some(ret) = find_return_expr(&body.statements) else {
                return Err("segment mapper function has non-trivial body".to_string());
            };
            (p, ret)
        }
        _ => return Err("opaque segment mapper callback".to_string()),
    };
    lower_segment_expr(body_expr, &seg_param)
}

fn lower_segment_expr(expr: &Expression<'_>, param: &str) -> Result<Vec<SegmentOp>, String> {
    let e = unwrap_expr(expr);
    if is_ident(e, param) {
        return Ok(Vec::new());
    }
    let Expression::CallExpression(call) = e else {
        return Err("opaque segment transformation expression".to_string());
    };
    if let Expression::Identifier(id) = unwrap_expr(&call.callee)
        && call.arguments.len() == 1
        && let Some(arg0) = call.arguments[0].as_expression()
    {
        let mut ops = lower_segment_expr(arg0, param)?;
        match id.name.as_str() {
            "decodeURIComponent" => {
                ops.push(SegmentOp::DecodeUriComponent);
                return Ok(ops);
            }
            "decodeURI" => {
                ops.push(SegmentOp::DecodeUri);
                return Ok(ops);
            }
            other => return Err(format!("custom segment helper `{other}`")),
        }
    }
    let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else {
        return Err("opaque call inside segment mapper".to_string());
    };
    let mut ops = lower_segment_expr(&mem.object, param)?;
    let method = mem.property.name.as_str();
    match method {
        "replace" | "replaceAll" => {
            if let Some(seg_op) = classify_segment_replace(call, method == "replaceAll") {
                ops.push(seg_op);
                Ok(ops)
            } else {
                Err(format!("unmodeled `.{method}()` inside segment mapper"))
            }
        }
        "toLowerCase" => {
            ops.push(SegmentOp::ToLowerCase);
            Ok(ops)
        }
        "toUpperCase" => {
            ops.push(SegmentOp::ToUpperCase);
            Ok(ops)
        }
        other => Err(format!("unmodeled segment method `.{other}()`")),
    }
}

fn classify_segment_replace(call: &CallExpression<'_>, is_replace_all: bool) -> Option<SegmentOp> {
    let arg0 = call.arguments.first()?.as_expression()?;
    let arg1 = call.arguments.get(1)?.as_expression()?;
    let repl = string_lit(arg1)?;
    match unwrap_expr(arg0) {
        Expression::RegExpLiteral(re) => {
            let pat = re.regex.pattern.text.as_str();
            let flags = re.regex.flags;
            if (pat == "\\/" || pat == "/") && flags.contains(RegExpFlags::G) {
                return Some(SegmentOp::ProtectSlash { replacement: repl.to_string() });
            }
            if (pat.eq_ignore_ascii_case("%2F")) && repl == "/" && flags.contains(RegExpFlags::G) {
                return Some(SegmentOp::RestoreSlash { target: pat.to_string(), case_insensitive: flags.contains(RegExpFlags::I) });
            }
            None
        }
        Expression::StringLiteral(s) if is_replace_all => match s.value.as_str()? {
            "/" => Some(SegmentOp::ProtectSlash { replacement: repl.to_string() }),
            "%2F" | "%2f" if repl == "/" => {
                Some(SegmentOp::RestoreSlash { target: s.value.as_str()?.to_string(), case_insensitive: false })
            }
            _ => None,
        },
        _ => None,
    }
}

fn classify_whole_replace(call: &CallExpression<'_>, is_replace_all: bool) -> Option<PathOp> {
    let arg0 = call.arguments.first()?.as_expression()?;
    let arg1 = call.arguments.get(1)?.as_expression()?;
    let repl = string_lit(arg1)?;
    match unwrap_expr(arg0) {
        Expression::RegExpLiteral(re) => {
            let pat = re.regex.pattern.text.as_str();
            let flags = re.regex.flags;
            if (pat == "\\/" || pat == "/") && flags.contains(RegExpFlags::G) {
                return Some(PathOp::WholeProtectSlash { replacement: repl.to_string() });
            }
            if pat.eq_ignore_ascii_case("%2F") && repl == "/" && flags.contains(RegExpFlags::G) {
                return Some(PathOp::WholeRestoreSlash { target: pat.to_string(), case_insensitive: flags.contains(RegExpFlags::I) });
            }
            if matches!(pat, "\\/+$" | "/+$") && repl.is_empty() {
                return Some(PathOp::TrimTrailingSlashes);
            }
            None
        }
        Expression::StringLiteral(s) if is_replace_all => match s.value.as_str()? {
            "/" => Some(PathOp::WholeProtectSlash { replacement: repl.to_string() }),
            "%2F" | "%2f" if repl == "/" => {
                Some(PathOp::WholeRestoreSlash { target: s.value.as_str()?.to_string(), case_insensitive: false })
            }
            _ => None,
        },
        _ => None,
    }
}

fn propagate_pipelines(
    program: &Program,
    metas: &[FileMeta],
    mut pipelines: BTreeMap<FnKey, PathPipelineSummary>,
) -> BTreeMap<FnKey, PathPipelineSummary> {
    for _ in 0..MAX_RESOLVE_DEPTH {
        let mut changed = false;
        for (file_id, meta) in metas.iter().enumerate() {
            if meta.path.is_empty() {
                continue;
            }
            let Some(text) = program.snapshot.text(&program.files[file_id].path) else { continue };
            let allocator = Allocator::default();
            let source_type = SourceType::from_path(meta.path.as_str()).unwrap_or_default();
            let parsed = Parser::new(&allocator, text, source_type).parse();
            if !parsed.diagnostics.is_empty() {
                continue;
            }
            let lines = LineIndex::new(text);
            for (name, params, body, span) in collect_top_level_functions(&parsed.program.body) {
                let key = (file_id, name.clone());
                if pipelines.contains_key(&key) || params.items.is_empty() || params.items.len() > 2 {
                    continue;
                }
                let Some((p0, _)) = param_name_and_default(params, 0) else { continue };
                let Some(ret_expr) = find_return_expr(&body.statements) else { continue };
                if let Expression::CallExpression(call) = unwrap_expr(ret_expr)
                    && call.arguments.len() == 1
                    && call.arguments[0].as_expression().is_some_and(|a| is_ident(a, &p0))
                    && let Some(sym) = resolve_callee_symbol(metas, file_id, &call.callee)
                    && let Some(target_pipe) = pipelines.get(&sym.key).cloned()
                {
                    let mut extra_sites = target_pipe.extra_sites.clone();
                    push_unique_site(&mut extra_sites, target_pipe.def_site.clone());
                    for s in sym.reexport_sites {
                        push_unique_site(&mut extra_sites, s);
                    }
                    let mut extra_digests = target_pipe.extra_digests.clone();
                    push_unique_digest(&mut extra_digests, &meta.path, &meta.digest);
                    for (dp, dd) in sym.extra_digests {
                        push_unique_digest(&mut extra_digests, &dp, &dd);
                    }
                    pipelines.insert(
                        key,
                        PathPipelineSummary {
                            ops: target_pipe.ops,
                            malformed: target_pipe.malformed,
                            def_site: make_site(&meta.path, text, &lines, span, format!("decoder wrapper `{name}`")),
                            extra_sites,
                            extra_digests,
                        },
                    );
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    pipelines
}

// ---------------------------------------------------------------------------
// Phase 2: Base Pattern Matcher Detection (`matchPath`-style)
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn extract_matcher_fn(
    file_id: FileId,
    fn_name: &str,
    params: &FormalParameters<'_>,
    body: &FunctionBody<'_>,
    span: Span,
    meta: &FileMeta,
    text: &str,
    lines: &LineIndex,
    metas: &[FileMeta],
    compile_helpers: &BTreeMap<FnKey, CompileHelperSummary>,
    pipelines: &BTreeMap<FnKey, PathPipelineSummary>,
) -> Option<MatcherFnSummary> {
    if params.items.len() < 2 {
        return None;
    }
    let param_names: Vec<String> = (0..params.items.len()).filter_map(|i| param_name_and_default(params, i).map(|(n, _)| n)).collect();
    if param_names.len() < 2 {
        return None;
    }

    let mut compiler_info: Option<CompileHelperSummary> = None;
    let mut inline_regexp = false;
    let mut inline_case_sensitive = true;
    let mut inline_trailing_slash = TrailingSlashMode::Exact;
    let mut inline_unsupported_case: Option<String> = None;

    let mut matcher_vars: BTreeSet<String> = BTreeSet::new();
    let mut match_result_vars: BTreeSet<String> = BTreeSet::new();
    let mut pathname_param_idx: Option<usize> = None;
    let mut pattern_param_idx: Option<usize> = None;
    let mut pattern_default_case_sensitive: Option<bool> = None;
    let mut pattern_default_end: Option<bool> = None;

    // Track local aliases / preprocessing of each parameter inside the matcher itself.
    let mut local_param_ops: BTreeMap<String, LocalParamEntry> = BTreeMap::new();
    for (idx, pname) in param_names.iter().enumerate() {
        local_param_ops.insert(pname.clone(), (idx, Vec::new(), MalformedHandler::None, Vec::new(), Vec::new()));
    }

    // Track calls to compile helpers and inline `new RegExp`.
    for stmt in &body.statements {
        // Check `if (typeof pattern === "string") { pattern = { path: pattern, caseSensitive: false, end: true }; }`
        if let Statement::IfStatement(if_stmt) = stmt {
            extract_pattern_defaults_from_if(if_stmt, &mut pattern_default_case_sensitive, &mut pattern_default_end);
        }

        // Track variable bindings (`let [matcher, compiledParams] = compilePath(...)`, `let match = pathname.match(matcher)`, etc.)
        walk_stmt_decls_and_calls(stmt, &mut |bound_names, expr| {
            let e = unwrap_expr(expr);
            if let Expression::CallExpression(call) = e {
                // Check if calling a compile helper
                if let Some(sym) = resolve_callee_symbol(metas, file_id, &call.callee) {
                    if let Some(ch) = compile_helpers.get(&sym.key) {
                        compiler_info = Some(ch.clone());
                        for bn in bound_names {
                            matcher_vars.insert(bn.clone());
                        }
                        if let Some(a0) = call.arguments.first().and_then(|a| a.as_expression())
                            && let Some(pidx) = expr_param_index(a0, &param_names)
                        {
                            pattern_param_idx = Some(pidx);
                        }
                    } else if let Some(pipe) = pipelines.get(&sym.key)
                        && call.arguments.len() == 1
                        && let Some(a0) = call.arguments[0].as_expression()
                        && let Some((pidx, base_ops, base_mf, mut es, mut ed)) = resolve_local_param_expr(a0, &local_param_ops)
                    {
                        let mut ops = base_ops;
                        ops.extend(pipe.ops.clone());
                        let mf = merge_malformed(base_mf, pipe.malformed.clone());
                        push_unique_site(&mut es, pipe.def_site.clone());
                        for s in &sym.reexport_sites {
                            push_unique_site(&mut es, s.clone());
                        }
                        for (dp, dd) in &pipe.extra_digests {
                            push_unique_digest(&mut ed, dp, dd);
                        }
                        for bn in bound_names {
                            local_param_ops.insert(bn.clone(), (pidx, ops.clone(), mf.clone(), es.clone(), ed.clone()));
                        }
                    }
                }

                // Check `pathname.match(matcher)` or `matcher.exec(pathname)` or `matcher.test(pathname)`
                if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) {
                    let m = mem.property.name.as_str();
                    if m == "match"
                        && let Some(arg0) = call.arguments.first().and_then(|a| a.as_expression())
                        && (expr_references_any(arg0, &matcher_vars) || matches!(unwrap_expr(arg0), Expression::NewExpression(_)))
                        && let Some((pidx, _, _, _, _)) = resolve_local_param_expr(&mem.object, &local_param_ops)
                    {
                        pathname_param_idx = Some(pidx);
                        for bn in bound_names {
                            match_result_vars.insert(bn.clone());
                        }
                    } else if matches!(m, "exec" | "test")
                        && expr_references_any(&mem.object, &matcher_vars)
                        && let Some(arg0) = call.arguments.first().and_then(|a| a.as_expression())
                        && let Some((pidx, _, _, _, _)) = resolve_local_param_expr(arg0, &local_param_ops)
                    {
                        pathname_param_idx = Some(pidx);
                        for bn in bound_names {
                            match_result_vars.insert(bn.clone());
                        }
                    } else if matches!(m, "toLocaleLowerCase" | "toLocaleUpperCase") {
                        inline_unsupported_case = Some(format!("locale-dependent `{m}` case folding"));
                    }
                }
            } else if let Expression::NewExpression(ne) = e
                && is_ident(&ne.callee, "RegExp")
            {
                inline_regexp = true;
                for bn in bound_names {
                    matcher_vars.insert(bn.clone());
                }
                if let Some(flags_arg) = ne.arguments.get(1).and_then(|a| a.as_expression())
                    && let Some(cs) = infer_regexp_case_sensitive(flags_arg, &BTreeMap::new())
                {
                    inline_case_sensitive = cs;
                }
                if let Some(a0) = ne.arguments.first().and_then(|a| a.as_expression())
                    && let Some(pidx) = expr_param_index(a0, &param_names)
                {
                    pattern_param_idx = Some(pidx);
                }
            } else if let Some((pidx, ops, mf, es, ed)) = resolve_local_param_expr(e, &local_param_ops) {
                for bn in bound_names {
                    local_param_ops.insert(bn.clone(), (pidx, ops.clone(), mf.clone(), es.clone(), ed.clone()));
                }
            }
        });

        // Scan inline trailing slash hints
        walk_stmt_exprs(stmt, &mut |e| {
            if let Some(val) = string_lit(e) {
                if val.contains("\\/*$") || val.contains("/*$") {
                    inline_trailing_slash = TrailingSlashMode::Any;
                } else if (val.contains("\\/?$") || val.contains("/?$")) && inline_trailing_slash == TrailingSlashMode::Exact {
                    inline_trailing_slash = TrailingSlashMode::AtMostOne;
                }
            }
        });
    }

    let pathname_idx = pathname_param_idx?;
    if compiler_info.is_none() && !inline_regexp {
        return None;
    }
    let pattern_idx = pattern_param_idx.unwrap_or(usize::from(pathname_idx == 0));

    // Check if the `.match()` receiver itself had internal preprocessing ops (e.g. `decodePath(pathname).match(matcher)`).
    let (internal_ops, internal_malformed, mut extra_sites, mut extra_digests) =
        extract_internal_match_ops(body, &matcher_vars, &local_param_ops, metas, file_id, pipelines);

    let capture_restore = extract_capture_restore(body, &match_result_vars);

    let (case_sensitive, end, trailing_slash, unsupported_case_rule) = if let Some(ch) = &compiler_info {
        push_unique_site(&mut extra_sites, ch.site.clone());
        push_unique_digest(&mut extra_digests, &ch.digest.0, &ch.digest.1);
        (
            pattern_default_case_sensitive.unwrap_or(ch.case_sensitive_default),
            pattern_default_end.unwrap_or(ch.end_default),
            ch.trailing_slash,
            ch.unsupported_case_rule.clone().or(inline_unsupported_case),
        )
    } else {
        (
            pattern_default_case_sensitive.unwrap_or(inline_case_sensitive),
            pattern_default_end.unwrap_or(true),
            inline_trailing_slash,
            inline_unsupported_case,
        )
    };

    push_unique_digest(&mut extra_digests, &meta.path, &meta.digest);
    let site = make_site(&meta.path, text, lines, span, format!("pattern matcher `{fn_name}`"));

    Some(MatcherFnSummary {
        key: (file_id, fn_name.to_string()),
        pattern_param_idx: pattern_idx,
        pathname_param_idx: pathname_idx,
        spec: MatcherSpec {
            file: meta.path.clone(),
            fn_name: fn_name.to_string(),
            case_sensitive,
            end,
            trailing_slash,
            capture_restore,
            unsupported_case_rule,
            site,
        },
        internal_ops,
        internal_malformed,
        extra_sites,
        extra_digests,
    })
}

fn extract_pattern_defaults_from_if(if_stmt: &oxc_ast::ast::IfStatement<'_>, case_sensitive: &mut Option<bool>, end: &mut Option<bool>) {
    walk_stmt_exprs(&if_stmt.consequent, &mut |e| {
        if let Expression::ObjectExpression(obj) = unwrap_expr(e) {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop
                    && let Some(k) = prop_key_name(&p.key)
                    && let Some(b) = bool_lit(&p.value)
                {
                    if k == "caseSensitive" {
                        *case_sensitive = Some(b);
                    } else if k == "end" {
                        *end = Some(b);
                    }
                }
            }
        }
    });
}

fn extract_internal_match_ops(
    body: &FunctionBody<'_>,
    matcher_vars: &BTreeSet<String>,
    local_param_ops: &BTreeMap<String, LocalParamEntry>,
    metas: &[FileMeta],
    file_id: FileId,
    pipelines: &BTreeMap<FnKey, PathPipelineSummary>,
) -> InternalMatchOps {
    let mut out = (Vec::new(), MalformedHandler::None, Vec::new(), Vec::new());
    for stmt in &body.statements {
        walk_stmt_calls(stmt, &mut |call| {
            let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { return };
            let target_expr = if mem.property.name.as_str() == "match"
                && call.arguments.first().and_then(|a| a.as_expression()).is_some_and(|a| expr_references_any(a, matcher_vars))
            {
                &mem.object
            } else if matches!(mem.property.name.as_str(), "exec" | "test") && expr_references_any(&mem.object, matcher_vars) {
                let Some(a0) = call.arguments.first().and_then(|a| a.as_expression()) else { return };
                a0
            } else {
                return;
            };
            if let Some((_, ops, mf, es, ed)) = resolve_local_param_expr(target_expr, local_param_ops)
                && !ops.is_empty()
            {
                out = (ops, mf, es, ed);
            } else if let Expression::CallExpression(inner_call) = unwrap_expr(target_expr)
                && let Some(sym) = resolve_callee_symbol(metas, file_id, &inner_call.callee)
                && let Some(pipe) = pipelines.get(&sym.key)
            {
                let mut es = pipe.extra_sites.clone();
                push_unique_site(&mut es, pipe.def_site.clone());
                out = (pipe.ops.clone(), pipe.malformed.clone(), es, pipe.extra_digests.clone());
            }
        });
    }
    out
}

fn extract_capture_restore(body: &FunctionBody<'_>, match_result_vars: &BTreeSet<String>) -> CaptureRestore {
    let mut found: Option<CaptureRestore> = None;
    let mut capture_vars: BTreeSet<String> = match_result_vars.clone();

    // Propagate capture variables across statements and nested callbacks such as `.reduce(...)`
    // (`let captureGroups = match.slice(1)`, `const value = captureGroups[index]`).
    fn collect_capture_vars_stmts(stmts: &[Statement<'_>], capture_vars: &mut BTreeSet<String>) {
        for stmt in stmts {
            walk_stmt_decls_and_calls(stmt, &mut |bound_names, expr| {
                if expr_references_any(expr, capture_vars) {
                    for bn in bound_names {
                        capture_vars.insert(bn.clone());
                    }
                }
            });
            walk_stmt_calls(stmt, &mut |call| {
                for arg in &call.arguments {
                    if let Some(ae) = arg.as_expression() {
                        match unwrap_expr(ae) {
                            Expression::ArrowFunctionExpression(a) => {
                                if let ArrowFunctionBody::FunctionBody(fb) = &a.body {
                                    collect_capture_vars_stmts(&fb.statements, capture_vars);
                                }
                            }
                            Expression::FunctionExpression(f) => {
                                if let Some(fb) = &f.body {
                                    collect_capture_vars_stmts(&fb.statements, capture_vars);
                                }
                            }
                            _ => {}
                        }
                    }
                }
            });
        }
    }
    collect_capture_vars_stmts(&body.statements, &mut capture_vars);
    collect_capture_vars_stmts(&body.statements, &mut capture_vars);

    for stmt in &body.statements {
        walk_stmt_calls(stmt, &mut |call| {
            if found.is_some() {
                return;
            }
            if let Expression::Identifier(id) = unwrap_expr(&call.callee)
                && id.name.as_str() == "decodeURIComponent"
                && call.arguments.first().and_then(|a| a.as_expression()).is_some_and(|a| expr_references_any(a, &capture_vars))
            {
                found = Some(CaptureRestore::DecodeUriComponent);
                return;
            }
            let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { return };
            let method = mem.property.name.as_str();
            if !matches!(method, "replace" | "replaceAll") {
                return;
            }
            if !expr_references_any(&mem.object, &capture_vars) {
                return;
            }
            let Some(arg0) = call.arguments.first().and_then(|a| a.as_expression()) else { return };
            let Some(arg1) = call.arguments.get(1).and_then(|a| a.as_expression()) else { return };
            if string_lit(arg1) != Some("/") {
                return;
            }
            match unwrap_expr(arg0) {
                Expression::RegExpLiteral(re) => {
                    let pat = re.regex.pattern.text.as_str();
                    let flags = re.regex.flags;
                    if pat.eq_ignore_ascii_case("%2F") && flags.contains(RegExpFlags::I) {
                        found = Some(CaptureRestore::ReplaceAnyCasePercent2F);
                    } else if pat == "%2F" {
                        found = Some(CaptureRestore::ReplaceUpperPercent2F);
                    } else if pat == "%2f" {
                        found = Some(CaptureRestore::ReplaceLowerPercent2f);
                    }
                }
                Expression::StringLiteral(s) if method == "replaceAll" => match s.value.as_str() {
                    Some("%2F") => found = Some(CaptureRestore::ReplaceUpperPercent2F),
                    Some("%2f") => found = Some(CaptureRestore::ReplaceLowerPercent2f),
                    _ => {}
                },
                _ => {}
            }
        });
    }

    found.unwrap_or(CaptureRestore::Identity)
}

fn resolve_local_param_expr(expr: &Expression<'_>, env: &BTreeMap<String, LocalParamEntry>) -> Option<LocalParamEntry> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => env.get(id.name.as_str()).cloned(),
        Expression::LogicalExpression(l) if matches!(l.operator, LogicalOperator::Or | LogicalOperator::Coalesce) => {
            resolve_local_param_expr(&l.left, env)
        }
        _ => None,
    }
}

fn expr_param_index(expr: &Expression<'_>, params: &[String]) -> Option<usize> {
    let mut found = None;
    walk_expr_idents(expr, &mut |name| {
        if found.is_none()
            && let Some(idx) = params.iter().position(|p| p == name)
        {
            found = Some(idx);
        }
    });
    found
}

fn expr_references_any(expr: &Expression<'_>, vars: &BTreeSet<String>) -> bool {
    let mut found = false;
    walk_expr_idents(expr, &mut |name| {
        if vars.contains(name) {
            found = true;
        }
    });
    found
}

fn merge_malformed(a: MalformedHandler, b: MalformedHandler) -> MalformedHandler {
    match (a, b) {
        (MalformedHandler::Custom { reason }, _) | (_, MalformedHandler::Custom { reason }) => MalformedHandler::Custom { reason },
        (MalformedHandler::None, other) | (other, MalformedHandler::None) => other,
        (MalformedHandler::FallbackIdentity, MalformedHandler::FallbackIdentity) => MalformedHandler::FallbackIdentity,
        (MalformedHandler::Throws, MalformedHandler::Throws) => MalformedHandler::Throws,
        (MalformedHandler::FallbackIdentity, MalformedHandler::Throws) | (MalformedHandler::Throws, MalformedHandler::FallbackIdentity) => {
            MalformedHandler::Throws
        }
    }
}

// ---------------------------------------------------------------------------
// Phase 3: Bottom-Up Route-Matcher Wrapper Propagation
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct ParamFlowVal {
    param_idx: usize,
    ops: Vec<PathOp>,
    malformed: MalformedHandler,
    sites: Vec<RouteMatchSite>,
    digests: Vec<(String, String)>,
    basename_param_idx: Option<usize>,
    nested_override: Option<String>,
}

fn propagate_route_matchers(
    program: &Program,
    metas: &[FileMeta],
    matchers: &BTreeMap<FnKey, MatcherFnSummary>,
    pipelines: &BTreeMap<FnKey, PathPipelineSummary>,
    location_accessors: &BTreeMap<FnKey, LocationAccessorSummary>,
    root_identity_helpers: &BTreeSet<FnKey>,
    branch_ranker_ambiguous: &BTreeMap<FnKey, Option<String>>,
) -> BTreeMap<FnKey, RouteMatcherSummary> {
    let mut route_matchers: BTreeMap<FnKey, RouteMatcherSummary> = BTreeMap::new();

    for _ in 0..MAX_RESOLVE_DEPTH {
        let mut changed = false;
        for (file_id, meta) in metas.iter().enumerate() {
            if meta.path.is_empty() {
                continue;
            }
            let Some(text) = program.snapshot.text(&program.files[file_id].path) else { continue };
            let allocator = Allocator::default();
            let source_type = SourceType::from_path(meta.path.as_str()).unwrap_or_default();
            let parsed = Parser::new(&allocator, text, source_type).parse();
            if !parsed.diagnostics.is_empty() {
                continue;
            }
            let lines = LineIndex::new(text);

            for (name, params, body, span) in collect_top_level_functions(&parsed.program.body) {
                let fn_key = (file_id, name.clone());
                if matchers.contains_key(&fn_key) || route_matchers.contains_key(&fn_key) {
                    continue;
                }
                if fn_reads_ambient_location(file_id, body, meta, metas, location_accessors) {
                    continue;
                }
                if let Some(rm) = analyze_route_matcher_wrapper(
                    file_id,
                    &name,
                    params,
                    body,
                    span,
                    meta,
                    text,
                    &lines,
                    metas,
                    matchers,
                    &route_matchers,
                    pipelines,
                    root_identity_helpers,
                    branch_ranker_ambiguous,
                ) {
                    route_matchers.insert(fn_key, rm);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    route_matchers
}

/// Returns `true` when `body` reads an ambient location source (such as `useLocation()`,
/// `useContext(LocationContext)`, `window.location`, or a location-accessor hook) whose
/// `.pathname` is consumed, marking the function as a pathname reader rather than a pure
/// parameter-forwarding route matcher wrapper.
fn fn_reads_ambient_location(
    file_id: FileId,
    body: &FunctionBody<'_>,
    meta: &FileMeta,
    metas: &[FileMeta],
    location_accessors: &BTreeMap<FnKey, LocationAccessorSummary>,
) -> bool {
    let mut loc_vars: BTreeSet<String> = BTreeSet::new();
    let mut found_pathname_read = false;

    for stmt in &body.statements {
        walk_stmt_decls_and_calls(stmt, &mut |bound_names, expr| {
            let e = unwrap_expr(expr);
            if let Expression::CallExpression(call) = e
                && call.arguments.is_empty()
                && let Some(sym) = resolve_callee_symbol(metas, file_id, &call.callee)
                && location_accessors.contains_key(&sym.key)
            {
                found_pathname_read = true;
                return;
            }
            if classify_location_source_expr(e, file_id, meta, metas).is_some() {
                for bn in bound_names {
                    if bn == "pathname" {
                        found_pathname_read = true;
                    }
                    loc_vars.insert(bn.clone());
                }
            } else if let Expression::Identifier(id) = e
                && loc_vars.contains(id.name.as_str())
            {
                for bn in bound_names {
                    loc_vars.insert(bn.clone());
                }
            }
        });
        walk_stmt_exprs(stmt, &mut |e| {
            if let Expression::StaticMemberExpression(mem) = unwrap_expr(e)
                && mem.property.name.as_str() == "pathname"
                && (classify_location_source_expr(&mem.object, file_id, meta, metas).is_some()
                    || expr_references_any(&mem.object, &loc_vars))
            {
                found_pathname_read = true;
            }
        });
    }
    found_pathname_read
}

#[allow(clippy::too_many_arguments)]
fn analyze_route_matcher_wrapper(
    file_id: FileId,
    fn_name: &str,
    params: &FormalParameters<'_>,
    body: &FunctionBody<'_>,
    span: Span,
    meta: &FileMeta,
    text: &str,
    lines: &LineIndex,
    metas: &[FileMeta],
    matchers: &BTreeMap<FnKey, MatcherFnSummary>,
    route_matchers: &BTreeMap<FnKey, RouteMatcherSummary>,
    pipelines: &BTreeMap<FnKey, PathPipelineSummary>,
    root_identity_helpers: &BTreeSet<FnKey>,
    branch_ranker_ambiguous: &BTreeMap<FnKey, Option<String>>,
) -> Option<RouteMatcherSummary> {
    if params.items.is_empty() {
        return None;
    }

    let mut env: BTreeMap<String, ParamFlowVal> = BTreeMap::new();
    let mut param_defaults: BTreeMap<usize, String> = BTreeMap::new();
    let mut param_names: BTreeMap<String, usize> = BTreeMap::new();
    for i in 0..params.items.len() {
        if let Some((pname, def)) = param_name_and_default(params, i) {
            param_names.insert(pname.clone(), i);
            if let Some(lit) = def.and_then(string_lit) {
                param_defaults.insert(i, lit.to_string());
            }
            env.insert(
                pname,
                ParamFlowVal {
                    param_idx: i,
                    ops: Vec::new(),
                    malformed: MalformedHandler::None,
                    sites: Vec::new(),
                    digests: Vec::new(),
                    basename_param_idx: None,
                    nested_override: None,
                },
            );
        }
    }

    let mut local_ambiguous: Option<String> = None;
    // Check direct inline `.sort(...)` or calls to a known branch ranker.
    if let Some(Some(reason)) = analyze_branch_ranker(body) {
        local_ambiguous = Some(reason);
    }

    let mut best_summary: Option<RouteMatcherSummary> = None;
    eval_wrapper_stmts(
        &body.statements,
        file_id,
        fn_name,
        span,
        meta,
        text,
        lines,
        metas,
        matchers,
        route_matchers,
        pipelines,
        root_identity_helpers,
        branch_ranker_ambiguous,
        &param_names,
        &param_defaults,
        &mut env,
        &mut local_ambiguous,
        &mut best_summary,
    );
    best_summary
}

#[allow(clippy::too_many_arguments)]
fn eval_wrapper_stmts(
    stmts: &[Statement<'_>],
    file_id: FileId,
    fn_name: &str,
    fn_span: Span,
    meta: &FileMeta,
    text: &str,
    lines: &LineIndex,
    metas: &[FileMeta],
    matchers: &BTreeMap<FnKey, MatcherFnSummary>,
    route_matchers: &BTreeMap<FnKey, RouteMatcherSummary>,
    pipelines: &BTreeMap<FnKey, PathPipelineSummary>,
    root_identity_helpers: &BTreeSet<FnKey>,
    branch_ranker_ambiguous: &BTreeMap<FnKey, Option<String>>,
    param_names: &BTreeMap<String, usize>,
    param_defaults: &BTreeMap<usize, String>,
    env: &mut BTreeMap<String, ParamFlowVal>,
    local_ambiguous: &mut Option<String>,
    best_summary: &mut Option<RouteMatcherSummary>,
) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(init) = &d.init {
                        inspect_wrapper_expr(
                            init,
                            file_id,
                            fn_name,
                            fn_span,
                            meta,
                            text,
                            lines,
                            metas,
                            matchers,
                            route_matchers,
                            pipelines,
                            root_identity_helpers,
                            branch_ranker_ambiguous,
                            param_names,
                            param_defaults,
                            env,
                            local_ambiguous,
                            best_summary,
                        );
                        if let Some(val) = eval_param_flow_expr(
                            init,
                            file_id,
                            meta,
                            text,
                            lines,
                            metas,
                            pipelines,
                            root_identity_helpers,
                            param_names,
                            env,
                        ) {
                            bind_pattern_flow(&d.id, val, env);
                        }
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                inspect_wrapper_expr(
                    &es.expression,
                    file_id,
                    fn_name,
                    fn_span,
                    meta,
                    text,
                    lines,
                    metas,
                    matchers,
                    route_matchers,
                    pipelines,
                    root_identity_helpers,
                    branch_ranker_ambiguous,
                    param_names,
                    param_defaults,
                    env,
                    local_ambiguous,
                    best_summary,
                );
                if let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
                    && let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
                    && let Some(val) = eval_param_flow_expr(
                        &a.right,
                        file_id,
                        meta,
                        text,
                        lines,
                        metas,
                        pipelines,
                        root_identity_helpers,
                        param_names,
                        env,
                    )
                {
                    env.insert(id.name.as_str().to_string(), val);
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    inspect_wrapper_expr(
                        arg,
                        file_id,
                        fn_name,
                        fn_span,
                        meta,
                        text,
                        lines,
                        metas,
                        matchers,
                        route_matchers,
                        pipelines,
                        root_identity_helpers,
                        branch_ranker_ambiguous,
                        param_names,
                        param_defaults,
                        env,
                        local_ambiguous,
                        best_summary,
                    );
                }
            }
            Statement::ForStatement(f) => {
                eval_wrapper_stmts(
                    std::slice::from_ref(&f.body),
                    file_id,
                    fn_name,
                    fn_span,
                    meta,
                    text,
                    lines,
                    metas,
                    matchers,
                    route_matchers,
                    pipelines,
                    root_identity_helpers,
                    branch_ranker_ambiguous,
                    param_names,
                    param_defaults,
                    env,
                    local_ambiguous,
                    best_summary,
                );
            }
            Statement::ForOfStatement(f) => {
                eval_wrapper_stmts(
                    std::slice::from_ref(&f.body),
                    file_id,
                    fn_name,
                    fn_span,
                    meta,
                    text,
                    lines,
                    metas,
                    matchers,
                    route_matchers,
                    pipelines,
                    root_identity_helpers,
                    branch_ranker_ambiguous,
                    param_names,
                    param_defaults,
                    env,
                    local_ambiguous,
                    best_summary,
                );
            }
            Statement::WhileStatement(w) => {
                eval_wrapper_stmts(
                    std::slice::from_ref(&w.body),
                    file_id,
                    fn_name,
                    fn_span,
                    meta,
                    text,
                    lines,
                    metas,
                    matchers,
                    route_matchers,
                    pipelines,
                    root_identity_helpers,
                    branch_ranker_ambiguous,
                    param_names,
                    param_defaults,
                    env,
                    local_ambiguous,
                    best_summary,
                );
            }
            Statement::BlockStatement(b) => {
                eval_wrapper_stmts(
                    &b.body,
                    file_id,
                    fn_name,
                    fn_span,
                    meta,
                    text,
                    lines,
                    metas,
                    matchers,
                    route_matchers,
                    pipelines,
                    root_identity_helpers,
                    branch_ranker_ambiguous,
                    param_names,
                    param_defaults,
                    env,
                    local_ambiguous,
                    best_summary,
                );
            }
            Statement::IfStatement(i) => {
                eval_wrapper_stmts(
                    std::slice::from_ref(&i.consequent),
                    file_id,
                    fn_name,
                    fn_span,
                    meta,
                    text,
                    lines,
                    metas,
                    matchers,
                    route_matchers,
                    pipelines,
                    root_identity_helpers,
                    branch_ranker_ambiguous,
                    param_names,
                    param_defaults,
                    env,
                    local_ambiguous,
                    best_summary,
                );
                if let Some(alt) = &i.alternate {
                    eval_wrapper_stmts(
                        std::slice::from_ref(alt),
                        file_id,
                        fn_name,
                        fn_span,
                        meta,
                        text,
                        lines,
                        metas,
                        matchers,
                        route_matchers,
                        pipelines,
                        root_identity_helpers,
                        branch_ranker_ambiguous,
                        param_names,
                        param_defaults,
                        env,
                        local_ambiguous,
                        best_summary,
                    );
                }
            }
            Statement::TryStatement(t) => {
                eval_wrapper_stmts(
                    &t.block.body,
                    file_id,
                    fn_name,
                    fn_span,
                    meta,
                    text,
                    lines,
                    metas,
                    matchers,
                    route_matchers,
                    pipelines,
                    root_identity_helpers,
                    branch_ranker_ambiguous,
                    param_names,
                    param_defaults,
                    env,
                    local_ambiguous,
                    best_summary,
                );
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn inspect_wrapper_expr(
    expr: &Expression<'_>,
    file_id: FileId,
    fn_name: &str,
    fn_span: Span,
    meta: &FileMeta,
    text: &str,
    lines: &LineIndex,
    metas: &[FileMeta],
    matchers: &BTreeMap<FnKey, MatcherFnSummary>,
    route_matchers: &BTreeMap<FnKey, RouteMatcherSummary>,
    pipelines: &BTreeMap<FnKey, PathPipelineSummary>,
    root_identity_helpers: &BTreeSet<FnKey>,
    branch_ranker_ambiguous: &BTreeMap<FnKey, Option<String>>,
    param_names: &BTreeMap<String, usize>,
    param_defaults: &BTreeMap<usize, String>,
    env: &BTreeMap<String, ParamFlowVal>,
    local_ambiguous: &mut Option<String>,
    best_summary: &mut Option<RouteMatcherSummary>,
) {
    walk_expr_calls(expr, &mut |call| {
        let Some(sym) = resolve_callee_symbol(metas, file_id, &call.callee) else { return };
        if let Some(Some(reason)) = branch_ranker_ambiguous.get(&sym.key) {
            *local_ambiguous = Some(reason.clone());
        }
        if best_summary.is_some() {
            return;
        }
        // Direct call to a base MatcherFnSummary
        if let Some(m) = matchers.get(&sym.key) {
            let Some(path_arg) = call.arguments.get(m.pathname_param_idx).and_then(|a| a.as_expression()) else { return };
            let Some(flow) =
                eval_param_flow_expr(path_arg, file_id, meta, text, lines, metas, pipelines, root_identity_helpers, param_names, env)
            else {
                return;
            };
            let mut ops = flow.ops;
            ops.extend(m.internal_ops.clone());
            let malformed = merge_malformed(flow.malformed, m.internal_malformed.clone());
            let mut sites = flow.sites;
            push_unique_site(&mut sites, make_site(&meta.path, text, lines, call.span, format!("calls `{}`", m.spec.fn_name)));
            push_unique_site(&mut sites, make_site(&meta.path, text, lines, fn_span, format!("route matcher `{fn_name}`")));
            for s in &sym.reexport_sites {
                push_unique_site(&mut sites, s.clone());
            }
            let mut digests = flow.digests;
            push_unique_digest(&mut digests, &meta.path, &meta.digest);
            for (dp, dd) in &m.extra_digests {
                push_unique_digest(&mut digests, dp, dd);
            }
            for (dp, dd) in &sym.extra_digests {
                push_unique_digest(&mut digests, dp, dd);
            }
            let basename_default = flow.basename_param_idx.and_then(|idx| param_defaults.get(&idx).cloned());
            *best_summary = Some(RouteMatcherSummary {
                target_matcher: m.key.clone(),
                location_param_idx: flow.param_idx,
                basename_param_idx: flow.basename_param_idx,
                basename_default,
                ops,
                malformed,
                ambiguous_branch_ranking: local_ambiguous.clone(),
                nested_override: flow.nested_override,
                unknown_reasons: Vec::new(),
                sites,
                digests,
            });
        } else if let Some(rm) = route_matchers.get(&sym.key) {
            let Some(loc_arg) = call.arguments.get(rm.location_param_idx).and_then(|a| a.as_expression()) else { return };
            let Some(flow) =
                eval_param_flow_expr(loc_arg, file_id, meta, text, lines, metas, pipelines, root_identity_helpers, param_names, env)
            else {
                return;
            };
            let mut ops = flow.ops;
            ops.extend(rm.ops.clone());
            let malformed = merge_malformed(flow.malformed, rm.malformed.clone());
            let mut sites = flow.sites;
            for s in &rm.sites {
                push_unique_site(&mut sites, s.clone());
            }
            push_unique_site(&mut sites, make_site(&meta.path, text, lines, call.span, format!("calls `{}`", sym.key.1)));
            for s in &sym.reexport_sites {
                push_unique_site(&mut sites, s.clone());
            }
            let mut digests = flow.digests;
            push_unique_digest(&mut digests, &meta.path, &meta.digest);
            for (dp, dd) in &rm.digests {
                push_unique_digest(&mut digests, dp, dd);
            }
            for (dp, dd) in &sym.extra_digests {
                push_unique_digest(&mut digests, dp, dd);
            }
            let mut basename_param_idx = flow.basename_param_idx;
            let mut nested_override = flow.nested_override.or_else(|| rm.nested_override.clone());
            if let Some(callee_base_idx) = rm.basename_param_idx
                && let Some(base_arg) = call.arguments.get(callee_base_idx).and_then(|a| a.as_expression())
            {
                if let Expression::Identifier(id) = unwrap_expr(base_arg)
                    && let Some(&pidx) = param_names.get(id.name.as_str())
                {
                    basename_param_idx = Some(pidx);
                } else if let Some(lit) = string_lit(base_arg)
                    && lit != "/"
                {
                    nested_override = Some(format!("hardcoded non-root basename `\"{lit}\"`"));
                }
            }
            let basename_default =
                basename_param_idx.and_then(|idx| param_defaults.get(&idx).cloned()).or_else(|| rm.basename_default.clone());
            *best_summary = Some(RouteMatcherSummary {
                target_matcher: rm.target_matcher.clone(),
                location_param_idx: flow.param_idx,
                basename_param_idx,
                basename_default,
                ops,
                malformed,
                ambiguous_branch_ranking: local_ambiguous.clone().or_else(|| rm.ambiguous_branch_ranking.clone()),
                nested_override,
                unknown_reasons: rm.unknown_reasons.clone(),
                sites,
                digests,
            });
        }
    });
}

#[allow(clippy::too_many_arguments)]
fn eval_param_flow_expr(
    expr: &Expression<'_>,
    file_id: FileId,
    meta: &FileMeta,
    text: &str,
    lines: &LineIndex,
    metas: &[FileMeta],
    pipelines: &BTreeMap<FnKey, PathPipelineSummary>,
    root_identity_helpers: &BTreeSet<FnKey>,
    param_names: &BTreeMap<String, usize>,
    env: &BTreeMap<String, ParamFlowVal>,
) -> Option<ParamFlowVal> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => env.get(id.name.as_str()).cloned(),
        Expression::StaticMemberExpression(mem) if mem.property.name.as_str() == "pathname" => {
            eval_param_flow_expr(&mem.object, file_id, meta, text, lines, metas, pipelines, root_identity_helpers, param_names, env)
        }
        Expression::LogicalExpression(l) if matches!(l.operator, LogicalOperator::Or | LogicalOperator::Coalesce) => {
            eval_param_flow_expr(&l.left, file_id, meta, text, lines, metas, pipelines, root_identity_helpers, param_names, env)
        }
        Expression::ConditionalExpression(c) => {
            // `typeof locationArg === "string" ? parsePath(locationArg) : locationArg`
            // or `matchedPathname === "/" ? pathname : pathname.slice(...)`
            // Prefer a branch without opaque calls (especially the object pass-through branch
            // when guarded by `typeof x === "string"`).
            let cons =
                eval_param_flow_expr(&c.consequent, file_id, meta, text, lines, metas, pipelines, root_identity_helpers, param_names, env);
            let alt =
                eval_param_flow_expr(&c.alternate, file_id, meta, text, lines, metas, pipelines, root_identity_helpers, param_names, env);
            let is_clean = |v: &ParamFlowVal| !v.ops.iter().any(|op| matches!(op, PathOp::Opaque { .. }));
            match (cons, alt) {
                (Some(cv), Some(av)) => {
                    if is_typeof_string_test(&c.test) && is_clean(&av) {
                        Some(av)
                    } else if is_clean(&cv) {
                        Some(cv)
                    } else if is_clean(&av) {
                        Some(av)
                    } else {
                        Some(cv)
                    }
                }
                (Some(cv), None) => Some(cv),
                (None, Some(av)) => Some(av),
                (None, None) => None,
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop
                    && prop_key_name(&p.key).as_deref() == Some("pathname")
                {
                    return eval_param_flow_expr(
                        &p.value,
                        file_id,
                        meta,
                        text,
                        lines,
                        metas,
                        pipelines,
                        root_identity_helpers,
                        param_names,
                        env,
                    );
                }
            }
            None
        }
        Expression::CallExpression(call) => {
            // Inline path expression rooted at a tracked variable
            for (var_name, base_val) in env {
                if let Some(ops) = lower_path_expr(expr, var_name)
                    && !ops.is_empty()
                {
                    let mut out = base_val.clone();
                    let has_dec = ops.iter().any(op_decodes_uri);
                    out.ops.extend(ops);
                    if has_dec && out.malformed == MalformedHandler::None {
                        out.malformed = MalformedHandler::Throws;
                    }
                    push_unique_site(&mut out.sites, make_site(&meta.path, text, lines, call.span, "inline pathname transform"));
                    return Some(out);
                }
            }
            if let Some(sym) = resolve_callee_symbol(metas, file_id, &call.callee) {
                if root_identity_helpers.contains(&sym.key) {
                    let a0 = call.arguments.first()?.as_expression()?;
                    let mut val =
                        eval_param_flow_expr(a0, file_id, meta, text, lines, metas, pipelines, root_identity_helpers, param_names, env)?;
                    if let Some(a1) = call.arguments.get(1).and_then(|a| a.as_expression()) {
                        if let Expression::Identifier(id) = unwrap_expr(a1)
                            && let Some(&pidx) = param_names.get(id.name.as_str())
                        {
                            val.basename_param_idx = Some(pidx);
                        } else if let Some(lit) = string_lit(a1)
                            && lit != "/"
                        {
                            val.nested_override = Some(format!("non-root basename `\"{lit}\"`"));
                        }
                    }
                    return Some(val);
                }
                if let Some(pipe) = pipelines.get(&sym.key)
                    && let Some(a0) = call.arguments.first().and_then(|a| a.as_expression())
                {
                    let mut val =
                        eval_param_flow_expr(a0, file_id, meta, text, lines, metas, pipelines, root_identity_helpers, param_names, env)?;
                    val.ops.extend(pipe.ops.clone());
                    val.malformed = merge_malformed(val.malformed, pipe.malformed.clone());
                    push_unique_site(&mut val.sites, make_site(&meta.path, text, lines, call.span, format!("calls `{}`", sym.key.1)));
                    push_unique_site(&mut val.sites, pipe.def_site.clone());
                    for s in &pipe.extra_sites {
                        push_unique_site(&mut val.sites, s.clone());
                    }
                    for s in &sym.reexport_sites {
                        push_unique_site(&mut val.sites, s.clone());
                    }
                    for (dp, dd) in &pipe.extra_digests {
                        push_unique_digest(&mut val.digests, dp, dd);
                    }
                    for (dp, dd) in &sym.extra_digests {
                        push_unique_digest(&mut val.digests, dp, dd);
                    }
                    return Some(val);
                }
                // Unknown custom helper applied directly to a tracked pathname value
                if call.arguments.len() == 1
                    && let Some(a0) = call.arguments[0].as_expression()
                    && let Some(mut val) =
                        eval_param_flow_expr(a0, file_id, meta, text, lines, metas, pipelines, root_identity_helpers, param_names, env)
                {
                    val.ops.push(PathOp::Opaque {
                        name: sym.key.1.clone(),
                        reason: format!("custom decoder `{}` cannot be lowered to standard percent-decoding ops", sym.key.1),
                    });
                    push_unique_site(
                        &mut val.sites,
                        make_site(&meta.path, text, lines, call.span, format!("custom decoder `{}`", sym.key.1)),
                    );
                    return Some(val);
                }
            }
            // Unresolved external custom decoder applied to a tracked pathname value
            if let Expression::Identifier(id) = unwrap_expr(&call.callee)
                && call.arguments.len() == 1
                && let Some(a0) = call.arguments[0].as_expression()
                && !matches!(id.name.as_str(), "String" | "decodeURIComponent" | "decodeURI")
                && let Some(mut val) =
                    eval_param_flow_expr(a0, file_id, meta, text, lines, metas, pipelines, root_identity_helpers, param_names, env)
            {
                let cname = id.name.as_str().to_string();
                val.ops.push(PathOp::Opaque { name: cname.clone(), reason: format!("unresolved custom decoder `{cname}`") });
                push_unique_site(&mut val.sites, make_site(&meta.path, text, lines, call.span, format!("custom decoder `{cname}`")));
                return Some(val);
            }
            None
        }
        _ => None,
    }
}

fn is_typeof_string_test(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            (matches!(unwrap_expr(&b.left), Expression::UnaryExpression(u) if u.operator == UnaryOperator::Typeof)
                && string_lit(&b.right) == Some("string"))
                || (matches!(unwrap_expr(&b.right), Expression::UnaryExpression(u) if u.operator == UnaryOperator::Typeof)
                    && string_lit(&b.left) == Some("string"))
        }
        _ => false,
    }
}

fn bind_pattern_flow(pat: &BindingPattern<'_>, val: ParamFlowVal, env: &mut BTreeMap<String, ParamFlowVal>) {
    match pat {
        BindingPattern::BindingIdentifier(id) => {
            env.insert(id.name.as_str().to_string(), val);
        }
        BindingPattern::ObjectPattern(obj) => {
            for prop in &obj.properties {
                if prop_key_name(&prop.key).as_deref() == Some("pathname") {
                    bind_pattern_flow(&prop.value, val.clone(), env);
                }
            }
        }
        BindingPattern::AssignmentPattern(ap) => bind_pattern_flow(&ap.left, val, env),
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Phase 4: Location-Accessor Helper Summaries (e.g. `usePathname()`)
// ---------------------------------------------------------------------------

fn extract_location_accessors(
    program: &Program,
    metas: &[FileMeta],
    pipelines: &BTreeMap<FnKey, PathPipelineSummary>,
) -> BTreeMap<FnKey, LocationAccessorSummary> {
    let mut out = BTreeMap::new();
    for (file_id, meta) in metas.iter().enumerate() {
        if meta.path.is_empty() {
            continue;
        }
        let Some(text) = program.snapshot.text(&program.files[file_id].path) else { continue };
        if !text.contains("pathname") {
            continue;
        }
        let allocator = Allocator::default();
        let source_type = SourceType::from_path(meta.path.as_str()).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let lines = LineIndex::new(text);
        for (name, params, body, _) in collect_top_level_functions(&parsed.program.body) {
            if !params.items.is_empty() {
                continue;
            }
            if let Some(ret) = find_return_expr(&body.statements)
                && let Some(acc) = classify_location_accessor_return(ret, file_id, meta, text, &lines, metas, pipelines)
            {
                out.insert((file_id, name), acc);
            }
        }
    }
    out
}

fn classify_location_accessor_return(
    expr: &Expression<'_>,
    file_id: FileId,
    meta: &FileMeta,
    text: &str,
    lines: &LineIndex,
    metas: &[FileMeta],
    pipelines: &BTreeMap<FnKey, PathPipelineSummary>,
) -> Option<LocationAccessorSummary> {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(mem) if mem.property.name.as_str() == "pathname" => {
            let src = classify_location_source_expr(&mem.object, file_id, meta, metas)?;
            Some(LocationAccessorSummary {
                source: src,
                returns_pathname: true,
                ops: Vec::new(),
                malformed: MalformedHandler::None,
                extra_sites: vec![make_site(&meta.path, text, lines, expr.span(), "location pathname accessor")],
                extra_digests: vec![(meta.path.clone(), meta.digest.clone())],
            })
        }
        Expression::CallExpression(call) => {
            if let Some(sym) = resolve_callee_symbol(metas, file_id, &call.callee)
                && let Some(pipe) = pipelines.get(&sym.key)
                && let Some(a0) = call.arguments.first().and_then(|a| a.as_expression())
                && let Some(mut inner) = classify_location_accessor_return(a0, file_id, meta, text, lines, metas, pipelines)
            {
                inner.ops.extend(pipe.ops.clone());
                inner.malformed = merge_malformed(inner.malformed, pipe.malformed.clone());
                push_unique_site(&mut inner.extra_sites, pipe.def_site.clone());
                for (dp, dd) in &pipe.extra_digests {
                    push_unique_digest(&mut inner.extra_digests, dp, dd);
                }
                return Some(inner);
            }
            None
        }
        _ => None,
    }
}

fn classify_location_source_expr(expr: &Expression<'_>, file_id: FileId, meta: &FileMeta, metas: &[FileMeta]) -> Option<LocationSourceId> {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(mem) if mem.property.name.as_str() == "location" => {
            if matches!(unwrap_expr(&mem.object), Expression::Identifier(id) if matches!(id.name.as_str(), "window" | "globalThis" | "document" | "self"))
            {
                return Some(LocationSourceId::WindowLocation);
            }
            None
        }
        Expression::CallExpression(call) => {
            // `useContext(LocationContext)`
            if call.arguments.len() == 1
                && let Some(a0) = call.arguments[0].as_expression()
                && let Expression::Identifier(ctx_id) = unwrap_expr(a0)
                && is_use_context_call(&call.callee)
            {
                return Some(LocationSourceId::ContextVar { file: meta.path.clone(), name: ctx_id.name.as_str().to_string() });
            }
            // Zero-arg location provider call (e.g. `useLocation()`, `getLocation()`, `readCurrentUrl()`)
            if call.arguments.is_empty() {
                if let Some(sym) = resolve_callee_symbol(metas, file_id, &call.callee) {
                    return Some(LocationSourceId::LocalFn { file: metas[sym.key.0].path.clone(), name: sym.key.1 });
                }
                if let Expression::Identifier(id) = unwrap_expr(&call.callee) {
                    let name = id.name.as_str();
                    if let Some(ImportTarget::External { specifier, exported_name }) = meta.imports.get(name) {
                        return Some(LocationSourceId::ExternalFn { specifier: specifier.clone(), name: exported_name.clone() });
                    }
                    return Some(LocationSourceId::UnresolvedLocal { file: meta.path.clone(), name: name.to_string() });
                }
            }
            None
        }
        _ => None,
    }
}

fn is_use_context_call(callee: &Expression<'_>) -> bool {
    match unwrap_expr(callee) {
        Expression::Identifier(id) => id.name.as_str() == "useContext",
        Expression::StaticMemberExpression(mem) => mem.property.name.as_str() == "useContext",
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Phase 5: Extracting Pathname Readers Inside Functions / Hooks
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum ReaderVal {
    LocationObj {
        source: LocationSourceId,
        site: RouteMatchSite,
        extra_sites: Vec<RouteMatchSite>,
        extra_digests: Vec<(String, String)>,
    },
    Pathname {
        source: LocationSourceId,
        ops: Vec<PathOp>,
        malformed: MalformedHandler,
        nested_override: Option<String>,
        extra_sites: Vec<RouteMatchSite>,
        extra_digests: Vec<(String, String)>,
    },
    StringLit(String),
}

#[allow(clippy::too_many_arguments)]
fn extract_readers_in_fn(
    file_id: FileId,
    fn_name: &str,
    params: &FormalParameters<'_>,
    body: &FunctionBody<'_>,
    fn_span: Span,
    meta: &FileMeta,
    text: &str,
    lines: &LineIndex,
    metas: &[FileMeta],
    matchers: &BTreeMap<FnKey, MatcherFnSummary>,
    route_matchers: &BTreeMap<FnKey, RouteMatcherSummary>,
    pipelines: &BTreeMap<FnKey, PathPipelineSummary>,
    location_accessors: &BTreeMap<FnKey, LocationAccessorSummary>,
    root_identity_helpers: &BTreeSet<FnKey>,
) -> Vec<PathnameReaderIr> {
    let mut env: BTreeMap<String, ReaderVal> = BTreeMap::new();
    let mut param_names: BTreeSet<String> = BTreeSet::new();
    for i in 0..params.items.len() {
        if let Some((pname, _)) = param_name_and_default(params, i) {
            param_names.insert(pname);
        }
    }
    let mut out = Vec::new();
    eval_reader_stmts(
        &body.statements,
        file_id,
        fn_name,
        fn_span,
        meta,
        text,
        lines,
        metas,
        matchers,
        route_matchers,
        pipelines,
        location_accessors,
        root_identity_helpers,
        &param_names,
        &mut env,
        &mut out,
    );
    out
}

#[allow(clippy::too_many_arguments)]
fn eval_reader_stmts(
    stmts: &[Statement<'_>],
    file_id: FileId,
    fn_name: &str,
    fn_span: Span,
    meta: &FileMeta,
    text: &str,
    lines: &LineIndex,
    metas: &[FileMeta],
    matchers: &BTreeMap<FnKey, MatcherFnSummary>,
    route_matchers: &BTreeMap<FnKey, RouteMatcherSummary>,
    pipelines: &BTreeMap<FnKey, PathPipelineSummary>,
    location_accessors: &BTreeMap<FnKey, LocationAccessorSummary>,
    root_identity_helpers: &BTreeSet<FnKey>,
    param_names: &BTreeSet<String>,
    env: &mut BTreeMap<String, ReaderVal>,
    out: &mut Vec<PathnameReaderIr>,
) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    let Some(init) = &d.init else { continue };
                    inspect_reader_expr(
                        init,
                        file_id,
                        fn_name,
                        fn_span,
                        meta,
                        text,
                        lines,
                        metas,
                        matchers,
                        route_matchers,
                        pipelines,
                        location_accessors,
                        root_identity_helpers,
                        env,
                        out,
                    );
                    if let Some(val) =
                        eval_reader_val(init, file_id, meta, text, lines, metas, pipelines, location_accessors, root_identity_helpers, env)
                    {
                        bind_reader_pattern(&d.id, val, env);
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                inspect_reader_expr(
                    &es.expression,
                    file_id,
                    fn_name,
                    fn_span,
                    meta,
                    text,
                    lines,
                    metas,
                    matchers,
                    route_matchers,
                    pipelines,
                    location_accessors,
                    root_identity_helpers,
                    env,
                    out,
                );
                if let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
                    && let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
                    && let Some(val) = eval_reader_val(
                        &a.right,
                        file_id,
                        meta,
                        text,
                        lines,
                        metas,
                        pipelines,
                        location_accessors,
                        root_identity_helpers,
                        env,
                    )
                {
                    env.insert(id.name.as_str().to_string(), val);
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    inspect_reader_expr(
                        arg,
                        file_id,
                        fn_name,
                        fn_span,
                        meta,
                        text,
                        lines,
                        metas,
                        matchers,
                        route_matchers,
                        pipelines,
                        location_accessors,
                        root_identity_helpers,
                        env,
                        out,
                    );
                }
            }
            Statement::IfStatement(if_stmt) => {
                // Guarded optional-override pattern (`if (locationArg) { location = ... } else { location = locationFromContext }`
                // or `if (parentPathnameBase !== "/") { remainingPathname = ... }`):
                // Preserve root / non-override bindings cleanly!
                let guards_root_slash = tests_not_eq_slash(&if_stmt.test);
                let guards_optional_param = expr_references_any(&if_stmt.test, param_names);

                if guards_root_slash && if_stmt.alternate.is_none() {
                    // For the root route (`base === "/"`), this branch is skipped; still inspect
                    // calls inside in case it invokes a matcher, on a cloned env.
                    let mut branch_env = env.clone();
                    eval_reader_stmts(
                        std::slice::from_ref(&if_stmt.consequent),
                        file_id,
                        fn_name,
                        fn_span,
                        meta,
                        text,
                        lines,
                        metas,
                        matchers,
                        route_matchers,
                        pipelines,
                        location_accessors,
                        root_identity_helpers,
                        param_names,
                        &mut branch_env,
                        out,
                    );
                } else if guards_optional_param && let Some(alt) = &if_stmt.alternate {
                    // Evaluate `else` (non-override) branch into main env so `location = locationFromContext` propagates.
                    eval_reader_stmts(
                        std::slice::from_ref(alt),
                        file_id,
                        fn_name,
                        fn_span,
                        meta,
                        text,
                        lines,
                        metas,
                        matchers,
                        route_matchers,
                        pipelines,
                        location_accessors,
                        root_identity_helpers,
                        param_names,
                        env,
                        out,
                    );
                } else {
                    let mut then_env = env.clone();
                    eval_reader_stmts(
                        std::slice::from_ref(&if_stmt.consequent),
                        file_id,
                        fn_name,
                        fn_span,
                        meta,
                        text,
                        lines,
                        metas,
                        matchers,
                        route_matchers,
                        pipelines,
                        location_accessors,
                        root_identity_helpers,
                        param_names,
                        &mut then_env,
                        out,
                    );
                    if let Some(alt) = &if_stmt.alternate {
                        let mut else_env = env.clone();
                        eval_reader_stmts(
                            std::slice::from_ref(alt),
                            file_id,
                            fn_name,
                            fn_span,
                            meta,
                            text,
                            lines,
                            metas,
                            matchers,
                            route_matchers,
                            pipelines,
                            location_accessors,
                            root_identity_helpers,
                            param_names,
                            &mut else_env,
                            out,
                        );
                        // Prefer any newly bound LocationObj/Pathname from either branch.
                        for (k, v) in else_env.into_iter().chain(then_env) {
                            env.entry(k).or_insert(v);
                        }
                    } else {
                        for (k, v) in then_env {
                            env.entry(k).or_insert(v);
                        }
                    }
                }
            }
            Statement::BlockStatement(b) => {
                eval_reader_stmts(
                    &b.body,
                    file_id,
                    fn_name,
                    fn_span,
                    meta,
                    text,
                    lines,
                    metas,
                    matchers,
                    route_matchers,
                    pipelines,
                    location_accessors,
                    root_identity_helpers,
                    param_names,
                    env,
                    out,
                );
            }
            Statement::TryStatement(t) => {
                eval_reader_stmts(
                    &t.block.body,
                    file_id,
                    fn_name,
                    fn_span,
                    meta,
                    text,
                    lines,
                    metas,
                    matchers,
                    route_matchers,
                    pipelines,
                    location_accessors,
                    root_identity_helpers,
                    param_names,
                    env,
                    out,
                );
            }
            _ => {}
        }
    }
}

fn tests_not_eq_slash(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality) => {
            string_lit(&b.left) == Some("/") || string_lit(&b.right) == Some("/")
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn inspect_reader_expr(
    expr: &Expression<'_>,
    file_id: FileId,
    fn_name: &str,
    fn_span: Span,
    meta: &FileMeta,
    text: &str,
    lines: &LineIndex,
    metas: &[FileMeta],
    matchers: &BTreeMap<FnKey, MatcherFnSummary>,
    route_matchers: &BTreeMap<FnKey, RouteMatcherSummary>,
    pipelines: &BTreeMap<FnKey, PathPipelineSummary>,
    location_accessors: &BTreeMap<FnKey, LocationAccessorSummary>,
    root_identity_helpers: &BTreeSet<FnKey>,
    env: &BTreeMap<String, ReaderVal>,
    out: &mut Vec<PathnameReaderIr>,
) {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            // Recurse into callback arguments such as `useMemo(() => matchPath(...), [...])`
            for arg in &call.arguments {
                if let Some(ae) = arg.as_expression() {
                    match unwrap_expr(ae) {
                        Expression::ArrowFunctionExpression(a) => match &a.body {
                            ArrowFunctionBody::FunctionBody(fb) => {
                                let mut sub_env = env.clone();
                                eval_reader_stmts(
                                    &fb.statements,
                                    file_id,
                                    fn_name,
                                    fn_span,
                                    meta,
                                    text,
                                    lines,
                                    metas,
                                    matchers,
                                    route_matchers,
                                    pipelines,
                                    location_accessors,
                                    root_identity_helpers,
                                    &BTreeSet::new(),
                                    &mut sub_env,
                                    out,
                                );
                            }
                            other => {
                                if let Some(expr_body) = other.as_expression() {
                                    inspect_reader_expr(
                                        expr_body,
                                        file_id,
                                        fn_name,
                                        fn_span,
                                        meta,
                                        text,
                                        lines,
                                        metas,
                                        matchers,
                                        route_matchers,
                                        pipelines,
                                        location_accessors,
                                        root_identity_helpers,
                                        env,
                                        out,
                                    );
                                }
                            }
                        },
                        Expression::FunctionExpression(f) => {
                            if let Some(fb) = &f.body {
                                let mut sub_env = env.clone();
                                eval_reader_stmts(
                                    &fb.statements,
                                    file_id,
                                    fn_name,
                                    fn_span,
                                    meta,
                                    text,
                                    lines,
                                    metas,
                                    matchers,
                                    route_matchers,
                                    pipelines,
                                    location_accessors,
                                    root_identity_helpers,
                                    &BTreeSet::new(),
                                    &mut sub_env,
                                    out,
                                );
                            }
                        }
                        other => inspect_reader_expr(
                            other,
                            file_id,
                            fn_name,
                            fn_span,
                            meta,
                            text,
                            lines,
                            metas,
                            matchers,
                            route_matchers,
                            pipelines,
                            location_accessors,
                            root_identity_helpers,
                            env,
                            out,
                        ),
                    }
                }
            }

            // Check if this call invokes a resolved MatcherFnSummary or RouteMatcherSummary
            let Some(sym) = resolve_callee_symbol(metas, file_id, &call.callee) else { return };
            if let Some(m) = matchers.get(&sym.key) {
                let Some(path_arg) = call.arguments.get(m.pathname_param_idx).and_then(|a| a.as_expression()) else { return };
                let Some(ReaderVal::Pathname { source, ops, malformed, nested_override, mut extra_sites, mut extra_digests }) =
                    eval_reader_val(path_arg, file_id, meta, text, lines, metas, pipelines, location_accessors, root_identity_helpers, env)
                        .and_then(coerce_to_pathname)
                else {
                    return;
                };
                let mut total_ops = ops;
                total_ops.extend(m.internal_ops.clone());
                let total_mf = merge_malformed(malformed, m.internal_malformed.clone());
                let mut spec = m.spec.clone();
                let mut literal_pattern = None;
                if let Some(pat_arg) = call.arguments.get(m.pattern_param_idx).and_then(|a| a.as_expression()) {
                    apply_pattern_call_arg(pat_arg, env, &mut spec, &mut literal_pattern);
                }
                push_unique_site(&mut extra_sites, spec.site.clone());
                for s in &m.extra_sites {
                    push_unique_site(&mut extra_sites, s.clone());
                }
                for s in &sym.reexport_sites {
                    push_unique_site(&mut extra_sites, s.clone());
                }
                push_unique_digest(&mut extra_digests, &meta.path, &meta.digest);
                for (dp, dd) in &m.extra_digests {
                    push_unique_digest(&mut extra_digests, dp, dd);
                }
                for (dp, dd) in &sym.extra_digests {
                    push_unique_digest(&mut extra_digests, dp, dd);
                }
                extra_digests.sort();
                extra_digests.dedup();
                out.push(PathnameReaderIr {
                    package: meta.package.clone(),
                    file: meta.path.clone(),
                    fn_name: fn_name.to_string(),
                    role: ReaderRole::DirectHook,
                    location_source: source,
                    matcher: spec,
                    ops: total_ops,
                    malformed: total_mf,
                    literal_pattern,
                    nested_override,
                    ambiguous_branch_ranking: None,
                    unknown_reasons: Vec::new(),
                    reader_site: make_site(&meta.path, text, lines, call.span, format!("hook reader `{fn_name}`")),
                    extra_sites,
                    source_digests: extra_digests,
                });
            } else if let Some(rm) = route_matchers.get(&sym.key) {
                let Some(loc_arg) = call.arguments.get(rm.location_param_idx).and_then(|a| a.as_expression()) else { return };
                let Some(ReaderVal::Pathname { source, ops, malformed, mut nested_override, mut extra_sites, mut extra_digests }) =
                    eval_reader_val(loc_arg, file_id, meta, text, lines, metas, pipelines, location_accessors, root_identity_helpers, env)
                        .and_then(coerce_to_pathname)
                else {
                    return;
                };
                if let Some(base_idx) = rm.basename_param_idx
                    && let Some(base_arg) = call.arguments.get(base_idx).and_then(|a| a.as_expression())
                    && let Some(lit) = string_lit(base_arg)
                    && lit != "/"
                {
                    nested_override = Some(format!("non-root basename `\"{lit}\"` passed to `{}`", sym.key.1));
                }
                if nested_override.is_none() {
                    nested_override = rm.nested_override.clone();
                }
                let Some(target_m) = matchers.get(&rm.target_matcher) else { return };
                let mut total_ops = ops;
                total_ops.extend(rm.ops.clone());
                let total_mf = merge_malformed(malformed, rm.malformed.clone());
                push_unique_site(&mut extra_sites, target_m.spec.site.clone());
                for s in &rm.sites {
                    push_unique_site(&mut extra_sites, s.clone());
                }
                for s in &target_m.extra_sites {
                    push_unique_site(&mut extra_sites, s.clone());
                }
                for s in &sym.reexport_sites {
                    push_unique_site(&mut extra_sites, s.clone());
                }
                push_unique_digest(&mut extra_digests, &meta.path, &meta.digest);
                for (dp, dd) in &rm.digests {
                    push_unique_digest(&mut extra_digests, dp, dd);
                }
                for (dp, dd) in &target_m.extra_digests {
                    push_unique_digest(&mut extra_digests, dp, dd);
                }
                for (dp, dd) in &sym.extra_digests {
                    push_unique_digest(&mut extra_digests, dp, dd);
                }
                extra_digests.sort();
                extra_digests.dedup();
                out.push(PathnameReaderIr {
                    package: meta.package.clone(),
                    file: meta.path.clone(),
                    fn_name: fn_name.to_string(),
                    role: ReaderRole::RouteSelection,
                    location_source: source,
                    matcher: target_m.spec.clone(),
                    ops: total_ops,
                    malformed: total_mf,
                    literal_pattern: None,
                    nested_override,
                    ambiguous_branch_ranking: rm.ambiguous_branch_ranking.clone(),
                    unknown_reasons: rm.unknown_reasons.clone(),
                    reader_site: make_site(&meta.path, text, lines, call.span, format!("route reader `{fn_name}`")),
                    extra_sites,
                    source_digests: extra_digests,
                });
            }
        }
        Expression::ConditionalExpression(c) => {
            inspect_reader_expr(
                &c.consequent,
                file_id,
                fn_name,
                fn_span,
                meta,
                text,
                lines,
                metas,
                matchers,
                route_matchers,
                pipelines,
                location_accessors,
                root_identity_helpers,
                env,
                out,
            );
            inspect_reader_expr(
                &c.alternate,
                file_id,
                fn_name,
                fn_span,
                meta,
                text,
                lines,
                metas,
                matchers,
                route_matchers,
                pipelines,
                location_accessors,
                root_identity_helpers,
                env,
                out,
            );
        }
        Expression::LogicalExpression(l) => {
            inspect_reader_expr(
                &l.left,
                file_id,
                fn_name,
                fn_span,
                meta,
                text,
                lines,
                metas,
                matchers,
                route_matchers,
                pipelines,
                location_accessors,
                root_identity_helpers,
                env,
                out,
            );
            inspect_reader_expr(
                &l.right,
                file_id,
                fn_name,
                fn_span,
                meta,
                text,
                lines,
                metas,
                matchers,
                route_matchers,
                pipelines,
                location_accessors,
                root_identity_helpers,
                env,
                out,
            );
        }
        Expression::AssignmentExpression(a) => {
            inspect_reader_expr(
                &a.right,
                file_id,
                fn_name,
                fn_span,
                meta,
                text,
                lines,
                metas,
                matchers,
                route_matchers,
                pipelines,
                location_accessors,
                root_identity_helpers,
                env,
                out,
            );
        }
        _ => {}
    }
}

fn coerce_to_pathname(val: ReaderVal) -> Option<ReaderVal> {
    match val {
        ReaderVal::Pathname { .. } => Some(val),
        ReaderVal::LocationObj { source, site, mut extra_sites, extra_digests } => {
            push_unique_site(&mut extra_sites, site);
            Some(ReaderVal::Pathname {
                source,
                ops: Vec::new(),
                malformed: MalformedHandler::None,
                nested_override: None,
                extra_sites,
                extra_digests,
            })
        }
        ReaderVal::StringLit(_) => None,
    }
}

fn apply_pattern_call_arg(
    expr: &Expression<'_>,
    env: &BTreeMap<String, ReaderVal>,
    spec: &mut MatcherSpec,
    literal_pattern: &mut Option<String>,
) {
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => {
            if let Some(v) = s.value.as_str() {
                *literal_pattern = Some(v.to_string());
            }
        }
        Expression::Identifier(id) => {
            if let Some(ReaderVal::StringLit(s)) = env.get(id.name.as_str()) {
                *literal_pattern = Some(s.clone());
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop
                    && let Some(k) = prop_key_name(&p.key)
                {
                    match k.as_str() {
                        "path" => {
                            if let Some(lit) = string_lit(&p.value) {
                                *literal_pattern = Some(lit.to_string());
                            }
                        }
                        "caseSensitive" => {
                            if let Some(b) = bool_lit(&p.value) {
                                spec.case_sensitive = b;
                            }
                        }
                        "end" => {
                            if let Some(b) = bool_lit(&p.value) {
                                spec.end = b;
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_reader_val(
    expr: &Expression<'_>,
    file_id: FileId,
    meta: &FileMeta,
    text: &str,
    lines: &LineIndex,
    metas: &[FileMeta],
    pipelines: &BTreeMap<FnKey, PathPipelineSummary>,
    location_accessors: &BTreeMap<FnKey, LocationAccessorSummary>,
    root_identity_helpers: &BTreeSet<FnKey>,
    env: &BTreeMap<String, ReaderVal>,
) -> Option<ReaderVal> {
    let e = unwrap_expr(expr);
    if let Some(lit) = string_lit(e) {
        return Some(ReaderVal::StringLit(lit.to_string()));
    }
    match e {
        Expression::Identifier(id) => env.get(id.name.as_str()).cloned(),
        Expression::StaticMemberExpression(mem) if mem.property.name.as_str() == "pathname" => {
            if let Some(loc_src) = classify_location_source_expr(&mem.object, file_id, meta, metas) {
                return Some(ReaderVal::Pathname {
                    source: loc_src,
                    ops: Vec::new(),
                    malformed: MalformedHandler::None,
                    nested_override: None,
                    extra_sites: vec![make_site(&meta.path, text, lines, expr.span(), "location pathname read")],
                    extra_digests: vec![(meta.path.clone(), meta.digest.clone())],
                });
            }
            let inner =
                eval_reader_val(&mem.object, file_id, meta, text, lines, metas, pipelines, location_accessors, root_identity_helpers, env)?;
            coerce_to_pathname(inner)
        }
        Expression::LogicalExpression(l) if matches!(l.operator, LogicalOperator::Or | LogicalOperator::Coalesce) => {
            eval_reader_val(&l.left, file_id, meta, text, lines, metas, pipelines, location_accessors, root_identity_helpers, env)
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop
                    && prop_key_name(&p.key).as_deref() == Some("pathname")
                {
                    return eval_reader_val(
                        &p.value,
                        file_id,
                        meta,
                        text,
                        lines,
                        metas,
                        pipelines,
                        location_accessors,
                        root_identity_helpers,
                        env,
                    );
                }
            }
            None
        }
        Expression::CallExpression(call) => {
            // 1. Check location-accessor helper (e.g. `usePathname()`)
            if call.arguments.is_empty()
                && let Some(sym) = resolve_callee_symbol(metas, file_id, &call.callee)
                && let Some(acc) = location_accessors.get(&sym.key)
            {
                let mut es = acc.extra_sites.clone();
                for s in &sym.reexport_sites {
                    push_unique_site(&mut es, s.clone());
                }
                let mut ed = acc.extra_digests.clone();
                for (dp, dd) in &sym.extra_digests {
                    push_unique_digest(&mut ed, dp, dd);
                }
                if acc.returns_pathname {
                    return Some(ReaderVal::Pathname {
                        source: acc.source.clone(),
                        ops: acc.ops.clone(),
                        malformed: acc.malformed.clone(),
                        nested_override: None,
                        extra_sites: es,
                        extra_digests: ed,
                    });
                }
            }

            // 2. Check inline path transform expression rooted at a tracked pathname var
            for (var_name, base_val) in env {
                if let ReaderVal::Pathname { source, ops, malformed, nested_override, mut extra_sites, extra_digests } = base_val.clone()
                    && let Some(added) = lower_path_expr(e, var_name)
                    && !added.is_empty()
                {
                    let mut total_ops = ops;
                    let has_dec = added.iter().any(op_decodes_uri);
                    total_ops.extend(added);
                    let mf = if has_dec && malformed == MalformedHandler::None { MalformedHandler::Throws } else { malformed };
                    push_unique_site(&mut extra_sites, make_site(&meta.path, text, lines, call.span, "inline pathname transform"));
                    return Some(ReaderVal::Pathname {
                        source,
                        ops: total_ops,
                        malformed: mf,
                        nested_override,
                        extra_sites,
                        extra_digests,
                    });
                }
            }

            // 3. Check direct location source call (`useLocation()`, `useContext(LocationContext)`)
            if let Some(src) = classify_location_source_expr(e, file_id, meta, metas) {
                return Some(ReaderVal::LocationObj {
                    source: src,
                    site: make_site(&meta.path, text, lines, call.span, "location source"),
                    extra_sites: Vec::new(),
                    extra_digests: vec![(meta.path.clone(), meta.digest.clone())],
                });
            }

            // 4. Check resolved pipeline / basename helper / custom decoder call on a tracked pathname
            if let Some(sym) = resolve_callee_symbol(metas, file_id, &call.callee) {
                if root_identity_helpers.contains(&sym.key)
                    && let Some(a0) = call.arguments.first().and_then(|a| a.as_expression())
                    && let Some(ReaderVal::Pathname { source, ops, malformed, mut nested_override, extra_sites, extra_digests }) =
                        eval_reader_val(a0, file_id, meta, text, lines, metas, pipelines, location_accessors, root_identity_helpers, env)
                            .and_then(coerce_to_pathname)
                {
                    if let Some(a1) = call.arguments.get(1).and_then(|a| a.as_expression())
                        && let Some(lit) = string_lit(a1)
                        && lit != "/"
                    {
                        nested_override = Some(format!("non-root basename `\"{lit}\"`"));
                    }
                    return Some(ReaderVal::Pathname { source, ops, malformed, nested_override, extra_sites, extra_digests });
                }
                if let Some(pipe) = pipelines.get(&sym.key)
                    && let Some(a0) = call.arguments.first().and_then(|a| a.as_expression())
                    && let Some(ReaderVal::Pathname { source, mut ops, malformed, nested_override, mut extra_sites, mut extra_digests }) =
                        eval_reader_val(a0, file_id, meta, text, lines, metas, pipelines, location_accessors, root_identity_helpers, env)
                            .and_then(coerce_to_pathname)
                {
                    ops.extend(pipe.ops.clone());
                    let mf = merge_malformed(malformed, pipe.malformed.clone());
                    push_unique_site(&mut extra_sites, make_site(&meta.path, text, lines, call.span, format!("calls `{}`", sym.key.1)));
                    push_unique_site(&mut extra_sites, pipe.def_site.clone());
                    for s in &pipe.extra_sites {
                        push_unique_site(&mut extra_sites, s.clone());
                    }
                    for s in &sym.reexport_sites {
                        push_unique_site(&mut extra_sites, s.clone());
                    }
                    for (dp, dd) in &pipe.extra_digests {
                        push_unique_digest(&mut extra_digests, dp, dd);
                    }
                    for (dp, dd) in &sym.extra_digests {
                        push_unique_digest(&mut extra_digests, dp, dd);
                    }
                    return Some(ReaderVal::Pathname { source, ops, malformed: mf, nested_override, extra_sites, extra_digests });
                }
                // Resolved custom function applied to a tracked pathname (not a recognized pipeline)
                if call.arguments.len() == 1
                    && let Some(a0) = call.arguments[0].as_expression()
                    && let Some(ReaderVal::Pathname { source, mut ops, malformed, nested_override, mut extra_sites, mut extra_digests }) =
                        eval_reader_val(a0, file_id, meta, text, lines, metas, pipelines, location_accessors, root_identity_helpers, env)
                            .and_then(coerce_to_pathname)
                {
                    ops.push(PathOp::Opaque {
                        name: sym.key.1.clone(),
                        reason: format!("custom decoder `{}` cannot be lowered to standard percent-decoding ops", sym.key.1),
                    });
                    push_unique_site(
                        &mut extra_sites,
                        make_site(&meta.path, text, lines, call.span, format!("custom decoder `{}`", sym.key.1)),
                    );
                    for (dp, dd) in &sym.extra_digests {
                        push_unique_digest(&mut extra_digests, dp, dd);
                    }
                    return Some(ReaderVal::Pathname { source, ops, malformed, nested_override, extra_sites, extra_digests });
                }
            }

            // 5. Unresolved external custom decoder called on a tracked pathname
            if let Expression::Identifier(id) = unwrap_expr(&call.callee)
                && call.arguments.len() == 1
                && let Some(a0) = call.arguments[0].as_expression()
                && !matches!(id.name.as_str(), "String" | "decodeURIComponent" | "decodeURI")
                && let Some(ReaderVal::Pathname { source, mut ops, malformed, nested_override, mut extra_sites, extra_digests }) =
                    eval_reader_val(a0, file_id, meta, text, lines, metas, pipelines, location_accessors, root_identity_helpers, env)
                        .and_then(coerce_to_pathname)
            {
                let cname = id.name.as_str().to_string();
                ops.push(PathOp::Opaque { name: cname.clone(), reason: format!("unresolved custom decoder `{cname}`") });
                push_unique_site(&mut extra_sites, make_site(&meta.path, text, lines, call.span, format!("custom decoder `{cname}`")));
                return Some(ReaderVal::Pathname { source, ops, malformed, nested_override, extra_sites, extra_digests });
            }

            None
        }
        _ => None,
    }
}

fn bind_reader_pattern(pat: &BindingPattern<'_>, val: ReaderVal, env: &mut BTreeMap<String, ReaderVal>) {
    match pat {
        BindingPattern::BindingIdentifier(id) => {
            env.insert(id.name.as_str().to_string(), val);
        }
        BindingPattern::ObjectPattern(obj) => {
            for prop in &obj.properties {
                if prop_key_name(&prop.key).as_deref() == Some("pathname")
                    && let Some(p_val) = coerce_to_pathname(val.clone())
                {
                    bind_reader_pattern(&prop.value, p_val, env);
                }
            }
        }
        BindingPattern::AssignmentPattern(ap) => bind_reader_pattern(&ap.left, val, env),
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Phase 6: Joining Simultaneous Pathname Readers
// ---------------------------------------------------------------------------

fn pair_readers(readers: Vec<PathnameReaderIr>) -> RouteMatchProgramIr {
    let mut pairs = Vec::new();
    let mut paired_indices: BTreeSet<usize> = BTreeSet::new();

    // Group readers that share BOTH `location_source` AND resolved matcher `(file, fn_name)`.
    let mut groups: BTreeMap<(LocationSourceId, String, String), Vec<usize>> = BTreeMap::new();
    for (idx, r) in readers.iter().enumerate() {
        let key = (r.location_source.clone(), r.matcher.file.clone(), r.matcher.fn_name.clone());
        groups.entry(key).or_default().push(idx);
    }

    for ((loc_src, _, _), idxs) in groups {
        if idxs.len() < 2 {
            continue;
        }
        // Prefer pairing each RouteSelection reader with each DirectHook reader;
        // if all readers have the same role, pair adjacent distinct readers deterministically.
        let route_idxs: Vec<usize> = idxs.iter().copied().filter(|&i| readers[i].role == ReaderRole::RouteSelection).collect();
        let hook_idxs: Vec<usize> = idxs.iter().copied().filter(|&i| readers[i].role == ReaderRole::DirectHook).collect();

        if !route_idxs.is_empty() && !hook_idxs.is_empty() {
            for &ri in &route_idxs {
                for &hi in &hook_idxs {
                    paired_indices.insert(ri);
                    paired_indices.insert(hi);
                    pairs.push(make_reader_pair(loc_src.clone(), readers[ri].clone(), readers[hi].clone()));
                }
            }
        } else {
            let first = idxs[0];
            for &other in &idxs[1..] {
                paired_indices.insert(first);
                paired_indices.insert(other);
                pairs.push(make_reader_pair(loc_src.clone(), readers[first].clone(), readers[other].clone()));
            }
        }
    }

    // Check remaining unpaired readers: emit `UnpairedReaderIr` ONLY when >= 2 pathname-matching
    // readers exist in the same package and share ONE axis (same matcher with differing location
    // sources, OR same location source with differing matchers). A single standalone matcher reader
    // stays completely clean (0 cases).
    let mut unpaired = Vec::new();
    let mut unpaired_emitted: BTreeSet<(usize, usize)> = BTreeSet::new();
    for i in 0..readers.len() {
        if paired_indices.contains(&i) {
            continue;
        }
        for j in (i + 1)..readers.len() {
            if paired_indices.contains(&j) {
                continue;
            }
            if readers[i].package != readers[j].package {
                continue;
            }
            let same_matcher =
                readers[i].matcher.file == readers[j].matcher.file && readers[i].matcher.fn_name == readers[j].matcher.fn_name;
            let same_location = readers[i].location_source == readers[j].location_source;
            if same_matcher == same_location {
                continue;
            }
            if !unpaired_emitted.insert((i, j)) {
                continue;
            }
            let reason = if same_matcher {
                format!(
                    "unpaired readers: `{}` reads `{}` while `{}` reads `{}` before calling `{}`",
                    readers[i].fn_name,
                    readers[i].location_source.label(),
                    readers[j].fn_name,
                    readers[j].location_source.label(),
                    readers[i].matcher.fn_name
                )
            } else {
                format!(
                    "unpaired readers: `{}` calls `{}` while `{}` calls `{}` on shared location `{}`",
                    readers[i].fn_name,
                    readers[i].matcher.fn_name,
                    readers[j].fn_name,
                    readers[j].matcher.fn_name,
                    readers[i].location_source.label()
                )
            };
            let mut digests = readers[i].source_digests.clone();
            for (dp, dd) in &readers[j].source_digests {
                push_unique_digest(&mut digests, dp, dd);
            }
            digests.sort();
            digests.dedup();
            unpaired.push(UnpairedReaderIr {
                package: readers[i].package.clone(),
                primary: readers[i].clone(),
                sibling: readers[j].clone(),
                reason,
                source_digests: digests,
            });
        }
    }

    pairs.sort_by(|a, b| {
        a.route_reader
            .file
            .cmp(&b.route_reader.file)
            .then_with(|| a.route_reader.fn_name.cmp(&b.route_reader.fn_name))
            .then_with(|| a.hook_reader.file.cmp(&b.hook_reader.file))
            .then_with(|| a.hook_reader.fn_name.cmp(&b.hook_reader.fn_name))
    });
    unpaired.sort_by(|a, b| {
        a.primary
            .file
            .cmp(&b.primary.file)
            .then_with(|| a.primary.fn_name.cmp(&b.primary.fn_name))
            .then_with(|| a.sibling.fn_name.cmp(&b.sibling.fn_name))
    });

    RouteMatchProgramIr { pairs, unpaired }
}

fn make_reader_pair(loc_src: LocationSourceId, route_reader: PathnameReaderIr, hook_reader: PathnameReaderIr) -> ReaderPairIr {
    let mut digests = route_reader.source_digests.clone();
    for (dp, dd) in &hook_reader.source_digests {
        push_unique_digest(&mut digests, dp, dd);
    }
    digests.sort();
    digests.dedup();
    ReaderPairIr { package: route_reader.package.clone(), location_source: loc_src, route_reader, hook_reader, source_digests: digests }
}

// ---------------------------------------------------------------------------
// Generic Lightweight AST Walkers
// ---------------------------------------------------------------------------

fn walk_stmt_decls_and_calls<'a>(stmt: &'a Statement<'a>, cb: &mut impl FnMut(&[String], &'a Expression<'a>)) {
    match stmt {
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(init) = &d.init {
                    let mut names = Vec::new();
                    collect_binding_names(&d.id, &mut names);
                    cb(&names, init);
                }
            }
        }
        Statement::ExpressionStatement(es) => {
            if let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression) {
                let names = match &a.left {
                    AssignmentTarget::AssignmentTargetIdentifier(id) => vec![id.name.as_str().to_string()],
                    AssignmentTarget::StaticMemberExpression(_) | AssignmentTarget::ComputedMemberExpression(_) => Vec::new(),
                    _ => Vec::new(),
                };
                cb(&names, &a.right);
            } else {
                cb(&[], &es.expression);
            }
        }
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                cb(&[], arg);
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                walk_stmt_decls_and_calls(s, cb);
            }
        }
        Statement::IfStatement(i) => {
            walk_stmt_decls_and_calls(&i.consequent, cb);
            if let Some(alt) = &i.alternate {
                walk_stmt_decls_and_calls(alt, cb);
            }
        }
        Statement::ForStatement(f) => walk_stmt_decls_and_calls(&f.body, cb),
        Statement::ForOfStatement(f) => walk_stmt_decls_and_calls(&f.body, cb),
        Statement::WhileStatement(w) => walk_stmt_decls_and_calls(&w.body, cb),
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                walk_stmt_decls_and_calls(s, cb);
            }
        }
        _ => {}
    }
}

fn collect_binding_names(pat: &BindingPattern<'_>, out: &mut Vec<String>) {
    match pat {
        BindingPattern::BindingIdentifier(id) => out.push(id.name.as_str().to_string()),
        BindingPattern::ArrayPattern(arr) => {
            for elem in &arr.elements {
                if let Some(pat) = elem.as_binding_pattern() {
                    collect_binding_names(pat, out);
                }
            }
        }
        BindingPattern::ObjectPattern(obj) => {
            for prop in &obj.properties {
                collect_binding_names(&prop.value, out);
            }
        }
        BindingPattern::AssignmentPattern(ap) => collect_binding_names(&ap.left, out),
    }
}

fn walk_stmt_calls<'a>(stmt: &'a Statement<'a>, cb: &mut impl FnMut(&'a CallExpression<'a>)) {
    walk_stmt_exprs(stmt, &mut |e| {
        if let Expression::CallExpression(call) = e {
            cb(call);
        }
    });
}

fn walk_expr_calls<'a>(expr: &'a Expression<'a>, cb: &mut impl FnMut(&'a CallExpression<'a>)) {
    walk_expr(expr, &mut |e| {
        if let Expression::CallExpression(call) = e {
            cb(call);
        }
    });
}

fn walk_expr_idents(expr: &Expression<'_>, cb: &mut impl FnMut(&str)) {
    walk_expr(expr, &mut |e| {
        if let Expression::Identifier(id) = e {
            cb(id.name.as_str());
        }
    });
}

fn walk_stmt_exprs<'a>(stmt: &'a Statement<'a>, cb: &mut impl FnMut(&'a Expression<'a>)) {
    match stmt {
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(init) = &d.init {
                    walk_expr(init, cb);
                }
            }
        }
        Statement::ExpressionStatement(es) => walk_expr(&es.expression, cb),
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                walk_expr(arg, cb);
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                walk_stmt_exprs(s, cb);
            }
        }
        Statement::IfStatement(i) => {
            walk_expr(&i.test, cb);
            walk_stmt_exprs(&i.consequent, cb);
            if let Some(alt) = &i.alternate {
                walk_stmt_exprs(alt, cb);
            }
        }
        Statement::ForStatement(f) => {
            if let Some(test) = &f.test {
                walk_expr(test, cb);
            }
            if let Some(upd) = &f.update {
                walk_expr(upd, cb);
            }
            walk_stmt_exprs(&f.body, cb);
        }
        Statement::ForOfStatement(f) => {
            walk_expr(&f.right, cb);
            walk_stmt_exprs(&f.body, cb);
        }
        Statement::WhileStatement(w) => {
            walk_expr(&w.test, cb);
            walk_stmt_exprs(&w.body, cb);
        }
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                walk_stmt_exprs(s, cb);
            }
            if let Some(h) = &t.handler {
                for s in &h.body.body {
                    walk_stmt_exprs(s, cb);
                }
            }
            if let Some(fin) = &t.finalizer {
                for s in &fin.body {
                    walk_stmt_exprs(s, cb);
                }
            }
        }
        _ => {}
    }
}

fn walk_expr<'a>(expr: &'a Expression<'a>, cb: &mut impl FnMut(&'a Expression<'a>)) {
    cb(expr);
    match expr {
        Expression::ParenthesizedExpression(p) => walk_expr(&p.expression, cb),
        Expression::TSAsExpression(t) => walk_expr(&t.expression, cb),
        Expression::TSSatisfiesExpression(t) => walk_expr(&t.expression, cb),
        Expression::TSNonNullExpression(t) => walk_expr(&t.expression, cb),
        Expression::TSTypeAssertion(t) => walk_expr(&t.expression, cb),
        Expression::TSInstantiationExpression(t) => walk_expr(&t.expression, cb),
        Expression::CallExpression(c) => {
            walk_expr(&c.callee, cb);
            for arg in &c.arguments {
                walk_arg(arg, cb);
            }
        }
        Expression::NewExpression(n) => {
            walk_expr(&n.callee, cb);
            for arg in &n.arguments {
                walk_arg(arg, cb);
            }
        }
        Expression::StaticMemberExpression(m) => walk_expr(&m.object, cb),
        Expression::ComputedMemberExpression(m) => {
            walk_expr(&m.object, cb);
            walk_expr(&m.expression, cb);
        }
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::CallExpression(call) => {
                walk_expr(&call.callee, cb);
                for arg in &call.arguments {
                    walk_arg(arg, cb);
                }
            }
            oxc_ast::ast::ChainElement::StaticMemberExpression(m) => walk_expr(&m.object, cb),
            oxc_ast::ast::ChainElement::ComputedMemberExpression(m) => {
                walk_expr(&m.object, cb);
                walk_expr(&m.expression, cb);
            }
            _ => {}
        },
        Expression::BinaryExpression(b) => {
            walk_expr(&b.left, cb);
            walk_expr(&b.right, cb);
        }
        Expression::LogicalExpression(l) => {
            walk_expr(&l.left, cb);
            walk_expr(&l.right, cb);
        }
        Expression::ConditionalExpression(c) => {
            walk_expr(&c.test, cb);
            walk_expr(&c.consequent, cb);
            walk_expr(&c.alternate, cb);
        }
        Expression::UnaryExpression(u) => walk_expr(&u.argument, cb),
        Expression::AssignmentExpression(a) => {
            if let AssignmentTarget::StaticMemberExpression(m) = &a.left {
                walk_expr(&m.object, cb);
            } else if let AssignmentTarget::ComputedMemberExpression(m) = &a.left {
                walk_expr(&m.object, cb);
                walk_expr(&m.expression, cb);
            } else if let Some(SimpleAssignmentTarget::AssignmentTargetIdentifier(_)) = a.left.as_simple_assignment_target() {
            }
            walk_expr(&a.right, cb);
        }
        Expression::ObjectExpression(o) => {
            for prop in &o.properties {
                match prop {
                    ObjectPropertyKind::ObjectProperty(p) => walk_expr(&p.value, cb),
                    ObjectPropertyKind::SpreadProperty(s) => walk_expr(&s.argument, cb),
                    ObjectPropertyKind::MethodProperty(m) => {
                        if let Some(body) = &m.value.body {
                            for s in &body.statements {
                                walk_stmt_exprs(s, cb);
                            }
                        }
                    }
                }
            }
        }
        Expression::ArrayExpression(a) => {
            for elem in &a.elements {
                match elem {
                    oxc_ast::ast::ArrayExpressionElement::SpreadElement(s) => walk_expr(&s.argument, cb),
                    oxc_ast::ast::ArrayExpressionElement::Elision(_) => {}
                    other => {
                        if let Some(e) = other.as_expression() {
                            walk_expr(e, cb);
                        }
                    }
                }
            }
        }
        Expression::TemplateLiteral(t) => {
            for e in &t.expressions {
                walk_expr(e, cb);
            }
        }
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(body) => {
                for s in &body.statements {
                    walk_stmt_exprs(s, cb);
                }
            }
            other => {
                if let Some(expr_body) = other.as_expression() {
                    walk_expr(expr_body, cb);
                }
            }
        },
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                for s in &body.statements {
                    walk_stmt_exprs(s, cb);
                }
            }
        }
        Expression::SequenceExpression(s) => {
            for e in &s.expressions {
                walk_expr(e, cb);
            }
        }
        _ => {}
    }
}

fn walk_arg<'a>(arg: &'a Argument<'a>, cb: &mut impl FnMut(&'a Expression<'a>)) {
    match arg {
        Argument::SpreadElement(s) => walk_expr(&s.argument, cb),
        other => {
            if let Some(e) = other.as_expression() {
                walk_expr(e, cb);
            }
        }
    }
}
