//! Front-end Oxc AST + cross-file binding extractor for `reentrant-reviver-path-pollution`.
//!
//! Structurally extracts deferred wire-protocol / JSON revivers paired with deferred resolution
//! loops and multi-segment property-path setters using Oxc AST, `SymbolId` bindings, and
//! cross-file ESM/relative module resolution (zero hardcoded repo, file, prefix, or identifier
//! names):
//! - Step A: extract multi-segment path setters (`PathSetterModel`) across all workspace modules
//!   (function declarations, `export { fn }`, arrow/function expressions, re-exports, or inline
//!   loops), classifying key guards (`__proto__`, `constructor`, `prototype`), own-property hop
//!   checks (`Object.hasOwn` / `hasOwnProperty`), non-null object checks, final-write checks, and
//!   expected-placeholder identity checks.
//! - Step B: extract reviver callbacks `(path, value, parser)` (or 2-arg recursive revivers) that
//!   dispatch on a string discriminator on `value`, invoke a nested parse on a derived slice of
//!   `value` (`SharedQueue` vs `Isolated`), capture any `path[0] === '<root>'` guard, and collect
//!   deferred entries capturing `path` into an outer array.
//! - Step C: join each reviver to its deferred resolution loop (same function, sibling function,
//!   or cross-file), extracting `slice_offset`, placeholder-identity verification (`=== entry`),
//!   and the resolved `PathSetterModel` (handling `.js` -> `.ts`/`.tsx` ESM import mapping).
//! - Soundness blockers (`Unknown`, silent in default CLI): inline revivers with no deferred
//!   queue, single-segment flat property writes, external/unresolved setters, `Object.create(null)`
//!   or `Map` targets, and unrecognized custom path transforms.
//!
//! All Oxc AST/semantic inspection stays strictly inside `src/front/`;
//! `src/study/reviver_pollution.rs` consumes only the parser-free IR types below.

use crate::front::local::LineIndex;
use crate::model::{FileId, FileKind, Program, RepoPath, Resolution};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrayExpressionElement, ArrowFunctionBody, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, Class,
    ClassElement, Declaration, ExportDefaultDeclarationKind, Expression, ForStatementInit, ForStatementLeft, FormalParameters,
    ImportDeclarationSpecifier, LogicalOperator, ObjectPropertyKind, PropertyKey, Statement, UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{SourceType, Span};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];
const MAX_CANDIDATE_FILES: usize = 64;
const MAX_TOTAL_PARSED_FILES: usize = 192;
const MAX_IMPORT_DEPTH: usize = 4;
const MAX_RESOLVE_DEPTH: usize = 6;

// ---------------------------------------------------------------------------
// Public Parser-Free IR (consumed by `src/study/reviver_pollution.rs`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReviverPollutionSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct PathSetterModel {
    pub blocks_proto: bool,
    pub blocks_constructor: bool,
    pub blocks_prototype: bool,
    pub blocks_proto_final: bool,
    pub blocks_constructor_final: bool,
    pub blocks_prototype_final: bool,
    pub checks_own_hop: bool,
    pub checks_non_null_object: bool,
    pub checks_own_final: bool,
    pub checks_expected_placeholder: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReentrancyMode {
    SharedQueue,
    Isolated,
}

impl ReentrancyMode {
    pub const fn label(self) -> &'static str {
        match self {
            Self::SharedQueue => "shared-queue",
            Self::Isolated => "isolated",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReviverPollutionIr {
    pub path: String,
    pub name: String,
    pub reviver_name: String,
    pub resolver_name: String,
    pub setter_name: String,
    pub source_digests: Vec<(String, String)>,
    pub root_prefix: Option<String>,
    pub slice_offset: usize,
    pub reentrancy_mode: ReentrancyMode,
    pub checks_placeholder_identity: bool,
    pub setter: PathSetterModel,
    pub sites: Vec<ReviverPollutionSite>,
    pub unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone, Default)]
pub struct ReviverPollutionProgramIr {
    pub pairs: Vec<ReviverPollutionIr>,
}

// ---------------------------------------------------------------------------
// Internal Module & AST Representation
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum ImportTarget {
    Resolved { file_id: FileId, exported_name: String },
    Namespace { file_id: FileId },
    Unresolved,
}

#[derive(Clone, Copy)]
enum FnBodyRef<'a> {
    Stmts(&'a [Statement<'a>]),
    Expr(&'a Expression<'a>),
}

#[derive(Clone)]
struct FnView<'a> {
    name: String,
    fn_span: Span,
    params: &'a FormalParameters<'a>,
    body: FnBodyRef<'a>,
}

#[derive(Debug, Clone, Copy, Default)]
struct KeyGuardBits {
    proto: bool,
    constructor: bool,
    prototype: bool,
}

impl KeyGuardBits {
    fn merge(&mut self, other: Self) {
        self.proto |= other.proto;
        self.constructor |= other.constructor;
        self.prototype |= other.prototype;
    }

    fn record_literal(&mut self, lit: &str) {
        match lit {
            "__proto__" => self.proto = true,
            "constructor" => self.constructor = true,
            "prototype" => self.prototype = true,
            _ => {}
        }
    }
}

struct ParsedModule<'a> {
    file_id: FileId,
    path: String,
    text: &'a str,
    lines: LineIndex<'a>,
    source_digest: String,
    imports: BTreeMap<String, ImportTarget>,
    named_reexports: BTreeMap<String, ImportTarget>,
    star_reexports: Vec<FileId>,
    all_fns: Vec<FnView<'a>>,
    top_fns: BTreeMap<String, FnView<'a>>,
    exported_fns: BTreeMap<String, FnView<'a>>,
    top_string_sets: BTreeMap<String, BTreeSet<String>>,
    null_proto_vars: BTreeSet<String>,
    map_vars: BTreeSet<String>,
}

impl<'a> ParsedModule<'a> {
    fn site(&self, span: Span, label: impl Into<String>) -> ReviverPollutionSite {
        let loc = self.lines.span(span.start, span.end);
        let raw = self.text.get(span.start as usize..span.end as usize).unwrap_or("");
        ReviverPollutionSite {
            path: self.path.clone(),
            line: loc.line,
            column: loc.column,
            label: label.into(),
            excerpt: compact_snippet(raw, 120),
        }
    }
}

#[derive(Debug, Clone)]
enum SetterAnalysis {
    MultiSegment { model: PathSetterModel, site: ReviverPollutionSite, file_id: FileId, name: String },
    SingleSegmentFlat { site: ReviverPollutionSite },
    MapTarget { site: ReviverPollutionSite },
    ExternalOrOpaque { name: String, site: ReviverPollutionSite },
    NotASetter,
}

#[derive(Debug, Clone)]
enum PathField {
    Prop(String),
    TupleIndex(usize),
}

#[derive(Debug, Clone)]
struct ReviverCandidate {
    factory_name: String,
    site: ReviverPollutionSite,
    root_prefix: Option<String>,
    reentrancy_mode: ReentrancyMode,
    queue_name: Option<String>,
    path_field: Option<PathField>,
    is_inline_only: bool,
    unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone)]
struct ResolverCandidate {
    file_id: FileId,
    name: String,
    site: ReviverPollutionSite,
    root_prefix: Option<String>,
    slice_offset: usize,
    checks_placeholder_identity: bool,
    setter: SetterAnalysis,
    target_null_proto_or_map: bool,
    path_field_used: Option<PathField>,
    unknown_reasons: Vec<String>,
}

// ---------------------------------------------------------------------------
// Public Entry Point
// ---------------------------------------------------------------------------

pub fn extract_program(program: &Program) -> ReviverPollutionProgramIr {
    let mut path_to_id: BTreeMap<&str, FileId> = BTreeMap::new();
    for (fid, file) in program.files.iter().enumerate() {
        path_to_id.insert(file.path.as_str(), fid);
    }

    let mut candidate_fids: Vec<FileId> = Vec::new();
    for (fid, file) in program.files.iter().enumerate() {
        if candidate_fids.len() >= MAX_CANDIDATE_FILES {
            break;
        }
        if !is_candidate_source_path(program, &file.path) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        if is_reviver_or_resolver_text(text) {
            candidate_fids.push(fid);
        }
    }

    if candidate_fids.is_empty() {
        return ReviverPollutionProgramIr::default();
    }

    // Build reverse-importer map so split reviver/resolver modules linked by a barrel or caller
    // are discovered alongside outgoing imports.
    let mut importers_of: BTreeMap<FileId, Vec<FileId>> = BTreeMap::new();
    for (fid, file) in program.files.iter().enumerate() {
        if !is_candidate_source_path(program, &file.path) {
            continue;
        }
        for tid in resolved_imports_of(program, &path_to_id, fid) {
            importers_of.entry(tid).or_default().push(fid);
        }
    }

    let mut selected_set: BTreeSet<FileId> = BTreeSet::new();
    let mut queue: VecDeque<(FileId, usize)> = VecDeque::new();
    for &fid in &candidate_fids {
        if selected_set.insert(fid) {
            queue.push_back((fid, 0));
        }
    }
    // Pull in 1-hop importers of candidate files so cross-file callers passing Object.create(null)
    // or pairing split reviver/resolver files are visible.
    for &fid in &candidate_fids {
        if let Some(imps) = importers_of.get(&fid) {
            for &imp_fid in imps {
                if selected_set.len() >= MAX_TOTAL_PARSED_FILES {
                    break;
                }
                if selected_set.insert(imp_fid) {
                    queue.push_back((imp_fid, 1));
                }
            }
        }
    }

    while let Some((fid, depth)) = queue.pop_front() {
        if depth >= MAX_IMPORT_DEPTH || selected_set.len() >= MAX_TOTAL_PARSED_FILES {
            break;
        }
        for tid in resolved_imports_of(program, &path_to_id, fid) {
            if selected_set.len() >= MAX_TOTAL_PARSED_FILES {
                break;
            }
            if is_candidate_source_path(program, &program.files[tid].path) && selected_set.insert(tid) {
                queue.push_back((tid, depth + 1));
            }
        }
    }

    let selected_fids: Vec<FileId> = selected_set.into_iter().collect();
    let allocators: Vec<Allocator> = (0..selected_fids.len()).map(|_| Allocator::default()).collect();
    let mut parsed_modules: BTreeMap<FileId, ParsedModule<'_>> = BTreeMap::new();

    for (idx, &fid) in selected_fids.iter().enumerate() {
        let file = &program.files[fid];
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        let text_ref: &str = text.as_ref();
        let source_type = SourceType::from_path(file.path.as_str()).unwrap_or_default();
        let parsed = Parser::new(&allocators[idx], text_ref, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let ast_prog = allocators[idx].alloc(parsed.program);
        let module = index_module(program, &path_to_id, fid, file.path.as_str(), text_ref, ast_prog);
        parsed_modules.insert(fid, module);
    }

    let mut revivers_by_file: BTreeMap<FileId, Vec<ReviverCandidate>> = BTreeMap::new();
    let mut resolvers_by_file: BTreeMap<FileId, Vec<ResolverCandidate>> = BTreeMap::new();

    for &fid in &selected_fids {
        let Some(module) = parsed_modules.get(&fid) else { continue };
        let mut revs = Vec::new();
        let mut ress = Vec::new();

        for fv in &module.all_fns {
            if let Some(rev) = analyze_reviver_container(module, &parsed_modules, fv) {
                revs.push(rev);
            }
            if let Some(res) = analyze_resolver_fn(module, &parsed_modules, fv) {
                ress.push(res);
            }
        }

        if !revs.is_empty() {
            revivers_by_file.insert(fid, revs);
        }
        if !ress.is_empty() {
            resolvers_by_file.insert(fid, ress);
        }
    }

    let mut pairs = Vec::new();
    for (&rev_fid, revs) in &revivers_by_file {
        let Some(rev_mod) = parsed_modules.get(&rev_fid) else { continue };
        for rev in revs {
            if rev.is_inline_only {
                let mut reasons = rev.unknown_reasons.clone();
                if reasons.is_empty() {
                    reasons.push("inline reviver has no deferred queue or deferred path-setter write".to_string());
                }
                pairs.push(ReviverPollutionIr {
                    path: rev_mod.path.clone(),
                    name: rev.factory_name.clone(),
                    reviver_name: rev.factory_name.clone(),
                    resolver_name: String::new(),
                    setter_name: String::new(),
                    source_digests: vec![(rev_mod.path.clone(), rev_mod.source_digest.clone())],
                    root_prefix: rev.root_prefix.clone(),
                    slice_offset: 0,
                    reentrancy_mode: rev.reentrancy_mode,
                    checks_placeholder_identity: false,
                    setter: PathSetterModel::default(),
                    sites: vec![rev.site.clone()],
                    unknown_reasons: reasons,
                });
                continue;
            }

            let matched = find_matching_resolver(rev, rev_fid, &resolvers_by_file, &parsed_modules, &importers_of);
            let Some(res) = matched else {
                // Only emit an Unknown abstention if the reviver explicitly has a deferred queue push
                // and a nested parse, so unrelated `.push` + string helpers stay quiet.
                if rev.queue_name.is_some() {
                    let mut reasons = rev.unknown_reasons.clone();
                    reasons.push("no paired deferred resolution loop found in workspace".to_string());
                    reasons.sort();
                    reasons.dedup();
                    pairs.push(ReviverPollutionIr {
                        path: rev_mod.path.clone(),
                        name: rev.factory_name.clone(),
                        reviver_name: rev.factory_name.clone(),
                        resolver_name: String::new(),
                        setter_name: String::new(),
                        source_digests: vec![(rev_mod.path.clone(), rev_mod.source_digest.clone())],
                        root_prefix: rev.root_prefix.clone(),
                        slice_offset: 0,
                        reentrancy_mode: rev.reentrancy_mode,
                        checks_placeholder_identity: false,
                        setter: PathSetterModel::default(),
                        sites: vec![rev.site.clone()],
                        unknown_reasons: reasons,
                    });
                }
                continue;
            };

            let res_mod = &parsed_modules[&res.file_id];
            let mut digests = BTreeMap::new();
            digests.insert(rev_mod.path.clone(), rev_mod.source_digest.clone());
            digests.insert(res_mod.path.clone(), res_mod.source_digest.clone());

            let mut unknown_reasons = Vec::new();
            unknown_reasons.extend(rev.unknown_reasons.iter().cloned());
            unknown_reasons.extend(res.unknown_reasons.iter().cloned());

            if res.target_null_proto_or_map || caller_passes_null_proto_or_map(res_mod, &res.name, &parsed_modules, &importers_of) {
                unknown_reasons.push("target root is a null-prototype object (`Object.create(null)`) or `Map`".to_string());
            }

            let mut sites = vec![rev.site.clone()];
            if res.site.path != rev.site.path || res.site.line != rev.site.line {
                sites.push(res.site.clone());
            }

            let (setter_model, setter_name) = match &res.setter {
                SetterAnalysis::MultiSegment { model, site, file_id, name } => {
                    if let Some(smod) = parsed_modules.get(file_id) {
                        digests.insert(smod.path.clone(), smod.source_digest.clone());
                    }
                    if site.path != res.site.path || site.line != res.site.line {
                        sites.push(site.clone());
                    }
                    (*model, name.clone())
                }
                SetterAnalysis::SingleSegmentFlat { site } => {
                    unknown_reasons
                        .push("resolver performs single-segment flat property write rather than multi-segment path traversal".to_string());
                    if site.path != res.site.path || site.line != res.site.line {
                        sites.push(site.clone());
                    }
                    (PathSetterModel::default(), "flat-assign".to_string())
                }
                SetterAnalysis::MapTarget { site } => {
                    unknown_reasons.push("target root is a `Map` rather than a plain JS object/array".to_string());
                    if site.path != res.site.path || site.line != res.site.line {
                        sites.push(site.clone());
                    }
                    (PathSetterModel::default(), "Map.set".to_string())
                }
                SetterAnalysis::ExternalOrOpaque { name, site } => {
                    unknown_reasons.push(format!("imported path setter `{name}` is external or unresolved in workspace"));
                    if site.path != res.site.path || site.line != res.site.line {
                        sites.push(site.clone());
                    }
                    (PathSetterModel::default(), name.clone())
                }
                SetterAnalysis::NotASetter => {
                    unknown_reasons.push("deferred resolver does not invoke a recognizable multi-segment path setter".to_string());
                    (PathSetterModel::default(), String::new())
                }
            };

            unknown_reasons.sort();
            unknown_reasons.dedup();

            let root_prefix = rev.root_prefix.clone().or_else(|| res.root_prefix.clone());
            let checks_placeholder = res.checks_placeholder_identity || setter_model.checks_expected_placeholder;
            let pair_name =
                if rev.factory_name == res.name { rev.factory_name.clone() } else { format!("{}/{}", rev.factory_name, res.name) };

            pairs.push(ReviverPollutionIr {
                path: rev_mod.path.clone(),
                name: pair_name,
                reviver_name: rev.factory_name.clone(),
                resolver_name: res.name.clone(),
                setter_name,
                source_digests: digests.into_iter().collect(),
                root_prefix,
                slice_offset: res.slice_offset,
                reentrancy_mode: rev.reentrancy_mode,
                checks_placeholder_identity: checks_placeholder,
                setter: setter_model,
                sites,
                unknown_reasons,
            });
        }
    }

    pairs.sort_by(|a, b| a.path.cmp(&b.path).then_with(|| a.name.cmp(&b.name)));
    ReviverPollutionProgramIr { pairs }
}

// ---------------------------------------------------------------------------
// File Pre-Filtering & Relative ESM Module Resolution
// ---------------------------------------------------------------------------

fn is_candidate_source_path(program: &Program, path: &RepoPath) -> bool {
    let s = path.as_str();
    if !(s.ends_with(".ts")
        || s.ends_with(".tsx")
        || s.ends_with(".mts")
        || s.ends_with(".cts")
        || s.ends_with(".js")
        || s.ends_with(".jsx")
        || s.ends_with(".mjs")
        || s.ends_with(".cjs"))
    {
        return false;
    }
    if s.ends_with(".d.ts") || s.ends_with(".d.mts") || s.ends_with(".d.cts") {
        return false;
    }
    if s.contains(".test.") || s.contains(".spec.") {
        return false;
    }
    if s.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg)) {
        return false;
    }
    if let Some(file) = program.files.iter().find(|f| f.path == *path)
        && file.kind != FileKind::Source
    {
        return false;
    }
    true
}

fn is_reviver_or_resolver_text(text: &str) -> bool {
    let has_string_disc = text.contains("startsWith")
        || text.contains(".slice(")
        || text.contains(".substring(")
        || text.contains(".substr(")
        || text.contains(".match(")
        || text.contains(".exec(")
        || text.contains(".indexOf(");
    let has_queue_or_parse = text.contains(".push(") || text.contains("JSON.parse") || text.contains("for (") || text.contains("for(");
    let has_disc_and_slice = (text.contains("startsWith") || text.contains(".match(") || text.contains(".exec("))
        && (text.contains(".slice(") || text.contains(".substring(") || text.contains(".substr("));
    has_string_disc && (has_queue_or_parse || has_disc_and_slice)
}

fn resolved_imports_of(program: &Program, path_to_id: &BTreeMap<&str, FileId>, fid: FileId) -> Vec<FileId> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    let file_facts = &program.files[fid];
    if let Some(resolutions) = program.resolutions.get(fid) {
        for (imp, res) in file_facts.imports.iter().zip(resolutions.iter()) {
            if imp.type_only {
                continue;
            }
            if let Resolution::File(target_path) = res
                && let Some(&tid) = path_to_id.get(target_path.as_str())
                && seen.insert(tid)
            {
                out.push(tid);
            } else if let Some(tid) = resolve_relative_spec(file_facts.path.as_str(), imp.specifier.as_str(), path_to_id)
                && seen.insert(tid)
            {
                out.push(tid);
            }
        }
    }
    out
}

fn resolve_relative_spec(from_path: &str, spec: &str, path_to_id: &BTreeMap<&str, FileId>) -> Option<FileId> {
    if !spec.starts_with('.') {
        return None;
    }
    let dir = from_path.rsplit_once('/').map_or("", |(d, _)| d);
    let mut parts: Vec<&str> = if dir.is_empty() { Vec::new() } else { dir.split('/').collect() };
    for seg in spec.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            other => parts.push(other),
        }
    }
    let joined = parts.join("/");
    if let Some(&id) = path_to_id.get(joined.as_str()) {
        return Some(id);
    }
    let stem = joined
        .strip_suffix(".js")
        .or_else(|| joined.strip_suffix(".jsx"))
        .or_else(|| joined.strip_suffix(".mjs"))
        .or_else(|| joined.strip_suffix(".cjs"));
    if let Some(base) = stem {
        for ext in [".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs"] {
            let cand = format!("{base}{ext}");
            if let Some(&id) = path_to_id.get(cand.as_str()) {
                return Some(id);
            }
        }
    } else {
        for ext in [".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs", "/index.ts", "/index.tsx", "/index.js"] {
            let cand = format!("{joined}{ext}");
            if let Some(&id) = path_to_id.get(cand.as_str()) {
                return Some(id);
            }
        }
    }
    None
}

fn compact_snippet(raw: &str, max_chars: usize) -> String {
    let collapsed = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if collapsed.chars().count() <= max_chars {
        return collapsed;
    }
    let mut out: String = collapsed.chars().take(max_chars.saturating_sub(1)).collect();
    out.push('…');
    out
}

// ---------------------------------------------------------------------------
// Module Indexing
// ---------------------------------------------------------------------------

fn index_module<'a>(
    program: &Program,
    path_to_id: &BTreeMap<&str, FileId>,
    file_id: FileId,
    path: &str,
    text: &'a str,
    ast_prog: &'a oxc_ast::ast::Program<'a>,
) -> ParsedModule<'a> {
    let lines = LineIndex::new(text);
    let source_digest = format!("xxh3:{:032x}", xxhash_rust::xxh3::xxh3_128(text.as_bytes()));

    let mut spec_to_target: BTreeMap<&str, FileId> = BTreeMap::new();
    let file_facts = &program.files[file_id];
    if let Some(resolutions) = program.resolutions.get(file_id) {
        for (imp, res) in file_facts.imports.iter().zip(resolutions.iter()) {
            if imp.type_only {
                continue;
            }
            if let Resolution::File(target_path) = res
                && let Some(&tid) = path_to_id.get(target_path.as_str())
            {
                spec_to_target.insert(imp.specifier.as_str(), tid);
            } else if let Some(tid) = resolve_relative_spec(path, imp.specifier.as_str(), path_to_id) {
                spec_to_target.insert(imp.specifier.as_str(), tid);
            }
        }
    }

    let mut imports = BTreeMap::new();
    let mut named_reexports = BTreeMap::new();
    let mut star_reexports = Vec::new();
    let mut all_fns = Vec::new();
    let mut top_fns = BTreeMap::new();
    let mut exported_fns = BTreeMap::new();
    let mut top_string_sets = BTreeMap::new();
    let mut null_proto_vars = BTreeSet::new();
    let mut map_vars = BTreeSet::new();

    for stmt in &ast_prog.body {
        match stmt {
            Statement::ImportDeclaration(imp) => {
                if imp.import_kind.is_type() {
                    continue;
                }
                let Some(spec) = imp.source.value.as_str() else { continue };
                let target_fid = spec_to_target.get(spec).copied().or_else(|| resolve_relative_spec(path, spec, path_to_id));
                if let Some(specifiers) = &imp.specifiers {
                    for s in specifiers {
                        match s {
                            ImportDeclarationSpecifier::ImportSpecifier(named) => {
                                if named.import_kind.is_type() {
                                    continue;
                                }
                                let local = named.local.name.as_str().to_string();
                                let imported = named.imported.name().as_str().to_string();
                                let target = match target_fid {
                                    Some(fid) => ImportTarget::Resolved { file_id: fid, exported_name: imported },
                                    None => ImportTarget::Unresolved,
                                };
                                imports.insert(local, target);
                            }
                            ImportDeclarationSpecifier::ImportDefaultSpecifier(def) => {
                                let local = def.local.name.as_str().to_string();
                                let target = match target_fid {
                                    Some(fid) => ImportTarget::Resolved { file_id: fid, exported_name: "default".to_string() },
                                    None => ImportTarget::Unresolved,
                                };
                                imports.insert(local, target);
                            }
                            ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) => {
                                let local = ns.local.name.as_str().to_string();
                                if let Some(fid) = target_fid {
                                    imports.insert(local, ImportTarget::Namespace { file_id: fid });
                                } else {
                                    imports.insert(local, ImportTarget::Unresolved);
                                }
                            }
                        }
                    }
                }
            }
            Statement::ExportDeclaration(exp) => {
                collect_declaration(
                    &exp.declaration,
                    true,
                    &mut all_fns,
                    &mut top_fns,
                    &mut exported_fns,
                    &mut top_string_sets,
                    &mut null_proto_vars,
                    &mut map_vars,
                );
            }
            Statement::ExportFromDeclaration(exp) => {
                if exp.export_kind.is_type() {
                    continue;
                }
                let Some(spec) = exp.source.value.as_str() else { continue };
                let target_fid = spec_to_target.get(spec).copied().or_else(|| resolve_relative_spec(path, spec, path_to_id));
                for sp in &exp.specifiers {
                    let exported = sp.exported.name().as_str().to_string();
                    let local = sp.local.name().as_str().to_string();
                    let target = match target_fid {
                        Some(fid) => ImportTarget::Resolved { file_id: fid, exported_name: local },
                        None => ImportTarget::Unresolved,
                    };
                    named_reexports.insert(exported, target);
                }
            }
            Statement::ExportNamedDeclaration(exp) => {
                if exp.export_kind.is_type() {
                    continue;
                }
                for sp in &exp.specifiers {
                    let local = sp.local.name().as_str();
                    let exported = sp.exported.name().as_str().to_string();
                    if let Some(fv) = top_fns.get(local).cloned() {
                        exported_fns.insert(exported, fv);
                    }
                }
            }
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some(body) = &f.body {
                        let name = f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.as_str().to_string());
                        let fv =
                            FnView { name: name.clone(), fn_span: f.span, params: &f.params, body: FnBodyRef::Stmts(&body.statements) };
                        all_fns.push(fv.clone());
                        if name != "default" {
                            top_fns.insert(name, fv.clone());
                        }
                        exported_fns.insert("default".to_string(), fv);
                    }
                }
                ExportDefaultDeclarationKind::ArrowFunctionExpression(a) => {
                    let fv = FnView { name: "default".to_string(), fn_span: a.span, params: &a.params, body: arrow_body(&a.body) };
                    all_fns.push(fv.clone());
                    exported_fns.insert("default".to_string(), fv);
                }
                ExportDefaultDeclarationKind::FunctionExpression(f) => {
                    if let Some(body) = &f.body {
                        let fv = FnView {
                            name: f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.as_str().to_string()),
                            fn_span: f.span,
                            params: &f.params,
                            body: FnBodyRef::Stmts(&body.statements),
                        };
                        all_fns.push(fv.clone());
                        exported_fns.insert("default".to_string(), fv);
                    }
                }
                ExportDefaultDeclarationKind::Identifier(id) => {
                    let local = id.name.as_str();
                    if let Some(fv) = top_fns.get(local).cloned() {
                        exported_fns.insert("default".to_string(), fv);
                    }
                }
                _ => {}
            },
            Statement::ExportAllDeclaration(exp) => {
                if exp.export_kind.is_type() {
                    continue;
                }
                let Some(spec) = exp.source.value.as_str() else { continue };
                if let Some(tid) = spec_to_target.get(spec).copied().or_else(|| resolve_relative_spec(path, spec, path_to_id)) {
                    star_reexports.push(tid);
                }
            }
            _ => {
                if let Some(decl) = stmt.as_declaration() {
                    collect_declaration(
                        decl,
                        false,
                        &mut all_fns,
                        &mut top_fns,
                        &mut exported_fns,
                        &mut top_string_sets,
                        &mut null_proto_vars,
                        &mut map_vars,
                    );
                }
            }
        }
    }

    // Second pass for `export { fn }` / `export default fn` placed before declaration (hoisted functions).
    for stmt in &ast_prog.body {
        if let Statement::ExportNamedDeclaration(exp) = stmt
            && !exp.export_kind.is_type()
        {
            for sp in &exp.specifiers {
                let local = sp.local.name().as_str();
                let exported = sp.exported.name().as_str().to_string();
                if let Some(fv) = top_fns.get(local).cloned() {
                    exported_fns.entry(exported).or_insert(fv);
                }
            }
        }
        if let Statement::ExportDefaultDeclaration(exp) = stmt
            && let ExportDefaultDeclarationKind::Identifier(id) = &exp.declaration
            && let Some(fv) = top_fns.get(id.name.as_str()).cloned()
        {
            exported_fns.entry("default".to_string()).or_insert(fv);
        }
    }

    ParsedModule {
        file_id,
        path: path.to_string(),
        text,
        lines,
        source_digest,
        imports,
        named_reexports,
        star_reexports,
        all_fns,
        top_fns,
        exported_fns,
        top_string_sets,
        null_proto_vars,
        map_vars,
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_declaration<'a>(
    decl: &'a Declaration<'a>,
    exported: bool,
    all_fns: &mut Vec<FnView<'a>>,
    top_fns: &mut BTreeMap<String, FnView<'a>>,
    exported_fns: &mut BTreeMap<String, FnView<'a>>,
    top_string_sets: &mut BTreeMap<String, BTreeSet<String>>,
    null_proto_vars: &mut BTreeSet<String>,
    map_vars: &mut BTreeSet<String>,
) {
    match decl {
        Declaration::FunctionDeclaration(f) => {
            if let (Some(id), Some(body)) = (&f.id, &f.body) {
                let name = id.name.as_str().to_string();
                let fv = FnView { name: name.clone(), fn_span: f.span, params: &f.params, body: FnBodyRef::Stmts(&body.statements) };
                all_fns.push(fv.clone());
                top_fns.insert(name.clone(), fv.clone());
                if exported {
                    exported_fns.insert(name, fv);
                }
            }
        }
        Declaration::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
                let Some(init) = &d.init else { continue };
                let name = id.name.as_str().to_string();
                let inner = unwrap_expr(init);
                if is_object_create_null(inner) {
                    null_proto_vars.insert(name.clone());
                }
                if is_new_map(inner) {
                    map_vars.insert(name.clone());
                }
                if let Some(set) = extract_string_collection(inner) {
                    top_string_sets.insert(name.clone(), set);
                }
                match inner {
                    Expression::ArrowFunctionExpression(a) => {
                        let fv = FnView { name: name.clone(), fn_span: a.span, params: &a.params, body: arrow_body(&a.body) };
                        all_fns.push(fv.clone());
                        top_fns.insert(name.clone(), fv.clone());
                        if exported {
                            exported_fns.insert(name, fv);
                        }
                    }
                    Expression::FunctionExpression(f) => {
                        if let Some(body) = &f.body {
                            let fv =
                                FnView { name: name.clone(), fn_span: f.span, params: &f.params, body: FnBodyRef::Stmts(&body.statements) };
                            all_fns.push(fv.clone());
                            top_fns.insert(name.clone(), fv.clone());
                            if exported {
                                exported_fns.insert(name, fv);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        Declaration::ClassDeclaration(c) => {
            collect_class_methods(c, all_fns);
        }
        _ => {}
    }
}

fn collect_class_methods<'a>(c: &'a Class<'a>, all_fns: &mut Vec<FnView<'a>>) {
    let class_name = c.id.as_ref().map(|id| id.name.as_str()).unwrap_or("class");
    for elem in &c.body.body {
        if let ClassElement::MethodDefinition(m) = elem
            && let Some(body) = &m.value.body
            && let Some(method_name) = prop_key_name(&m.key)
        {
            all_fns.push(FnView {
                name: format!("{class_name}.{method_name}"),
                fn_span: m.span,
                params: &m.value.params,
                body: FnBodyRef::Stmts(&body.statements),
            });
        }
    }
}

fn arrow_body<'a>(body: &'a ArrowFunctionBody<'a>) -> FnBodyRef<'a> {
    match body {
        ArrowFunctionBody::FunctionBody(block) => FnBodyRef::Stmts(&block.statements),
        other => other.as_expression().map_or(FnBodyRef::Stmts(&[]), FnBodyRef::Expr),
    }
}

fn resolve_exported_fn<'a>(
    parsed: &'a BTreeMap<FileId, ParsedModule<'a>>,
    fid: FileId,
    export_name: &str,
    depth: usize,
) -> Option<(&'a ParsedModule<'a>, FnView<'a>)> {
    if depth >= MAX_RESOLVE_DEPTH {
        return None;
    }
    let module = parsed.get(&fid)?;
    if let Some(fv) = module.exported_fns.get(export_name) {
        return Some((module, fv.clone()));
    }
    if let Some(ImportTarget::Resolved { file_id, exported_name }) = module.named_reexports.get(export_name)
        && let Some(found) = resolve_exported_fn(parsed, *file_id, exported_name, depth + 1)
    {
        return Some(found);
    }
    for &star_fid in &module.star_reexports {
        if let Some(found) = resolve_exported_fn(parsed, star_fid, export_name, depth + 1) {
            return Some(found);
        }
    }
    None
}

enum ResolvedCallee<'a> {
    Local(&'a ParsedModule<'a>, FnView<'a>),
    External(String),
    Unknown,
}

fn resolve_callee<'a>(
    module: &'a ParsedModule<'a>,
    parsed: &'a BTreeMap<FileId, ParsedModule<'a>>,
    callee: &'a Expression<'a>,
) -> ResolvedCallee<'a> {
    match unwrap_expr(callee) {
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            if let Some(fv) = module.top_fns.get(name) {
                return ResolvedCallee::Local(module, fv.clone());
            }
            match module.imports.get(name) {
                Some(ImportTarget::Resolved { file_id, exported_name }) => {
                    if let Some((target_mod, fv)) = resolve_exported_fn(parsed, *file_id, exported_name, 0) {
                        ResolvedCallee::Local(target_mod, fv)
                    } else {
                        ResolvedCallee::External(name.to_string())
                    }
                }
                Some(ImportTarget::Unresolved) => ResolvedCallee::External(name.to_string()),
                _ => ResolvedCallee::Unknown,
            }
        }
        Expression::StaticMemberExpression(mem) => {
            let prop = mem.property.name.as_str();
            if let Expression::Identifier(obj) = unwrap_expr(&mem.object) {
                match module.imports.get(obj.name.as_str()) {
                    Some(ImportTarget::Namespace { file_id }) => {
                        if let Some((target_mod, fv)) = resolve_exported_fn(parsed, *file_id, prop, 0) {
                            return ResolvedCallee::Local(target_mod, fv);
                        }
                        return ResolvedCallee::External(format!("{}.{prop}", obj.name));
                    }
                    Some(ImportTarget::Unresolved) => {
                        return ResolvedCallee::External(format!("{}.{prop}", obj.name));
                    }
                    _ => {}
                }
            }
            ResolvedCallee::Unknown
        }
        _ => ResolvedCallee::Unknown,
    }
}

// ---------------------------------------------------------------------------
// Step A — Multi-Segment Path Setter Extractor (`PathSetterModel`)
// ---------------------------------------------------------------------------

fn analyze_setter_fn<'a>(module: &'a ParsedModule<'a>, parsed: &'a BTreeMap<FileId, ParsedModule<'a>>, fv: &FnView<'a>) -> SetterAnalysis {
    let params: Vec<Option<String>> = fv
        .params
        .items
        .iter()
        .map(|p| match &p.pattern {
            BindingPattern::BindingIdentifier(id) => Some(id.name.as_str().to_string()),
            _ => None,
        })
        .collect();
    if params.len() < 3 {
        return SetterAnalysis::NotASetter;
    }
    let (Some(root_param), Some(segs_param), Some(val_param)) = (&params[0], &params[1], &params[2]) else {
        return SetterAnalysis::NotASetter;
    };
    let expected_param = params.get(3).and_then(|p| p.as_deref());

    let FnBodyRef::Stmts(stmts) = fv.body else {
        return SetterAnalysis::NotASetter;
    };

    analyze_setter_stmts(module, parsed, stmts, root_param, segs_param, Some(val_param.as_str()), expected_param, fv.fn_span, &fv.name)
}

#[allow(clippy::too_many_arguments)]
fn analyze_setter_stmts<'a>(
    module: &'a ParsedModule<'a>,
    parsed: &'a BTreeMap<FileId, ParsedModule<'a>>,
    stmts: &'a [Statement<'a>],
    root_name: &str,
    segs_name: &str,
    val_name: Option<&str>,
    expected_name: Option<&str>,
    site_span: Span,
    fn_name: &str,
) -> SetterAnalysis {
    // Collect local string collections (e.g., `const BLOCKED = new Set([...])`) and cursor alias
    // (`let cur = root`).
    let mut local_sets = module.top_string_sets.clone();
    let mut cur_vars: BTreeSet<String> = BTreeSet::new();
    cur_vars.insert(root_name.to_string());

    for stmt in stmts {
        if let Statement::VariableDeclaration(vd) = stmt {
            for d in &vd.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(init) = &d.init
                {
                    let inner = unwrap_expr(init);
                    if let Some(set) = extract_string_collection(inner) {
                        local_sets.insert(id.name.as_str().to_string(), set);
                    }
                    if is_ident_named(inner, root_name) {
                        cur_vars.insert(id.name.as_str().to_string());
                    }
                }
            }
        }
    }

    // Check if the body uses Map `.set(...)` on root/cur.
    if stmts_call_map_set(stmts, &cur_vars) && !stmts_have_computed_write(stmts, &cur_vars) {
        return SetterAnalysis::MapTarget { site: module.site(site_span, format!("Map target in `{fn_name}`")) };
    }

    // Track pre-loop segment validation guards (e.g. `for (const s of segs) if (BLOCKED.has(s)) throw`
    // or `if (segs.some(s => ...)) throw`).
    let mut pre_loop_keys = KeyGuardBits::default();
    let mut hop_keys = KeyGuardBits::default();
    let mut final_keys = KeyGuardBits::default();
    let mut checks_own_hop = false;
    let mut checks_non_null_object = false;
    let mut checks_own_final = false;
    let mut checks_expected_placeholder = false;

    let mut found_traversal_loop = false;
    let mut found_final_write = false;
    let mut last_seg_vars: BTreeSet<String> = BTreeSet::new();

    for stmt in stmts {
        // Record `const last = segs[segs.length - 1]` / `segs.at(-1)`.
        if let Statement::VariableDeclaration(vd) = stmt {
            for d in &vd.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(init) = &d.init
                    && expr_is_segment_access(unwrap_expr(init), segs_name)
                {
                    last_seg_vars.insert(id.name.as_str().to_string());
                }
            }
        }

        // Pre-loop validation on `segs`: `if (segs.some(...)) throw` or `for (const s of segs) if (...) throw`.
        if !found_traversal_loop {
            collect_pre_loop_seg_guards(module, parsed, stmt, segs_name, &local_sets, &mut pre_loop_keys);
        }

        // Look for traversal loop advancing `cur = cur[seg]`.
        if let Some(loop_info) = inspect_traversal_loop(module, parsed, stmt, &cur_vars, segs_name, val_name, expected_name, &local_sets) {
            found_traversal_loop = true;
            hop_keys.merge(loop_info.hop_keys);
            final_keys.merge(loop_info.final_keys);
            checks_own_hop |= loop_info.checks_own_hop;
            checks_non_null_object |= loop_info.checks_non_null_object;
            checks_own_final |= loop_info.checks_own_final;
            checks_expected_placeholder |= loop_info.checks_expected_placeholder;
            found_final_write |= loop_info.wrote_final;
            continue;
        }

        // Guards before final write (outside/after traversal loop).
        if found_traversal_loop && !found_final_write {
            let mut f_guards = GuardScan::default();
            scan_guard_stmt(module, parsed, stmt, &cur_vars, segs_name, &last_seg_vars, expected_name, &local_sets, &mut f_guards);
            final_keys.merge(f_guards.keys);
            checks_own_final |= f_guards.checks_own;
            checks_non_null_object |= f_guards.checks_non_null_object;
            checks_expected_placeholder |= f_guards.checks_expected;
        }

        if stmt_has_final_write(stmt, &cur_vars, segs_name, &last_seg_vars, val_name, &mut checks_own_final) {
            // Also check if the final write itself is wrapped inside a positive `if (...) { cur[last] = val }`.
            if let Statement::IfStatement(ifs) = stmt {
                let mut f_guards = GuardScan::default();
                scan_positive_condition(
                    module,
                    parsed,
                    &ifs.test,
                    &cur_vars,
                    segs_name,
                    &last_seg_vars,
                    expected_name,
                    &local_sets,
                    &mut f_guards,
                );
                final_keys.merge(f_guards.keys);
                checks_own_final |= f_guards.checks_own;
                checks_non_null_object |= f_guards.checks_non_null_object;
                checks_expected_placeholder |= f_guards.checks_expected;
            }
            found_final_write = true;
        }
    }

    if found_traversal_loop && found_final_write {
        hop_keys.merge(pre_loop_keys);
        final_keys.merge(pre_loop_keys);
        let model = PathSetterModel {
            blocks_proto: hop_keys.proto,
            blocks_constructor: hop_keys.constructor,
            blocks_prototype: hop_keys.prototype,
            blocks_proto_final: final_keys.proto,
            blocks_constructor_final: final_keys.constructor,
            blocks_prototype_final: final_keys.prototype,
            checks_own_hop,
            checks_non_null_object,
            checks_own_final,
            checks_expected_placeholder,
        };
        return SetterAnalysis::MultiSegment {
            model,
            site: module.site(site_span, format!("multi-segment path setter `{fn_name}`")),
            file_id: module.file_id,
            name: fn_name.to_string(),
        };
    }

    // No traversal loop, but direct single-segment flat property write (`root[key] = val`).
    if !found_traversal_loop && stmts_have_computed_write(stmts, &cur_vars) {
        return SetterAnalysis::SingleSegmentFlat { site: module.site(site_span, format!("single-segment flat write `{fn_name}`")) };
    }

    SetterAnalysis::NotASetter
}

struct LoopTraversalInfo {
    hop_keys: KeyGuardBits,
    final_keys: KeyGuardBits,
    checks_own_hop: bool,
    checks_non_null_object: bool,
    checks_own_final: bool,
    checks_expected_placeholder: bool,
    wrote_final: bool,
}

#[derive(Default)]
struct GuardScan {
    keys: KeyGuardBits,
    checks_own: bool,
    checks_non_null_object: bool,
    checks_expected: bool,
}

#[allow(clippy::too_many_arguments)]
fn inspect_traversal_loop<'a>(
    module: &'a ParsedModule<'a>,
    parsed: &'a BTreeMap<FileId, ParsedModule<'a>>,
    stmt: &'a Statement<'a>,
    cur_vars: &BTreeSet<String>,
    segs_name: &str,
    val_name: Option<&str>,
    expected_name: Option<&str>,
    local_sets: &BTreeMap<String, BTreeSet<String>>,
) -> Option<LoopTraversalInfo> {
    let mut seg_vars: BTreeSet<String> = BTreeSet::new();
    let body_stmts: Vec<&'a Statement<'a>> = match stmt {
        Statement::ForStatement(f) => {
            if let Some(test) = &f.test
                && !expr_mentions_ident(test, segs_name)
            {
                return None;
            }
            stmt_as_slice(&f.body)
        }
        Statement::ForOfStatement(f) => {
            if !expr_mentions_ident(&f.right, segs_name) {
                return None;
            }
            if let ForStatementLeft::VariableDeclaration(vd) = &f.left
                && let Some(d) = vd.declarations.first()
                && let BindingPattern::BindingIdentifier(id) = &d.id
            {
                seg_vars.insert(id.name.as_str().to_string());
            }
            stmt_as_slice(&f.body)
        }
        Statement::WhileStatement(w) => {
            if !expr_mentions_ident(&w.test, segs_name) {
                return None;
            }
            stmt_as_slice(&w.body)
        }
        _ => return None,
    };

    // Collect `const seg = segs[i]` aliases inside the loop.
    for s in &body_stmts {
        if let Statement::VariableDeclaration(vd) = s {
            for d in &vd.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(init) = &d.init
                    && expr_is_segment_access(unwrap_expr(init), segs_name)
                {
                    seg_vars.insert(id.name.as_str().to_string());
                }
            }
        }
    }

    let mut guards = GuardScan::default();
    let mut found_step = false;
    let mut wrote_final = false;
    let mut final_keys = KeyGuardBits::default();
    let mut checks_own_final = false;

    for s in &body_stmts {
        if !found_step {
            scan_guard_stmt(module, parsed, s, cur_vars, segs_name, &seg_vars, expected_name, local_sets, &mut guards);
        }

        // Check for single-loop final-iteration branch: `if (i === segs.length - 1) { cur[seg] = val; return }`.
        if let Statement::IfStatement(ifs) = s {
            let mut branch_own_final = false;
            if stmt_has_final_write(&ifs.consequent, cur_vars, segs_name, &seg_vars, val_name, &mut branch_own_final) {
                wrote_final = true;
                checks_own_final |= branch_own_final;
                final_keys.merge(guards.keys);
                let mut f_scan = GuardScan::default();
                for inner in stmt_as_slice(&ifs.consequent) {
                    scan_guard_stmt(module, parsed, inner, cur_vars, segs_name, &seg_vars, expected_name, local_sets, &mut f_scan);
                }
                final_keys.merge(f_scan.keys);
                checks_own_final |= f_scan.checks_own;
                guards.checks_expected |= f_scan.checks_expected;
            }
        }

        if stmt_steps_cursor(s, cur_vars, segs_name, &seg_vars) {
            if let Statement::IfStatement(ifs) = s {
                scan_positive_condition(module, parsed, &ifs.test, cur_vars, segs_name, &seg_vars, expected_name, local_sets, &mut guards);
            }
            found_step = true;
        }
    }

    if !found_step {
        return None;
    }

    Some(LoopTraversalInfo {
        hop_keys: guards.keys,
        final_keys,
        checks_own_hop: guards.checks_own,
        checks_non_null_object: guards.checks_non_null_object,
        checks_own_final,
        checks_expected_placeholder: guards.checks_expected,
        wrote_final,
    })
}

fn stmt_steps_cursor(stmt: &Statement<'_>, cur_vars: &BTreeSet<String>, segs_name: &str, seg_vars: &BTreeSet<String>) -> bool {
    match stmt {
        Statement::ExpressionStatement(es) => expr_steps_cursor(&es.expression, cur_vars, segs_name, seg_vars),
        Statement::BlockStatement(b) => b.body.iter().any(|s| stmt_steps_cursor(s, cur_vars, segs_name, seg_vars)),
        Statement::IfStatement(ifs) => {
            stmt_steps_cursor(&ifs.consequent, cur_vars, segs_name, seg_vars)
                || ifs.alternate.as_ref().is_some_and(|alt| stmt_steps_cursor(alt, cur_vars, segs_name, seg_vars))
        }
        _ => false,
    }
}

fn expr_steps_cursor(expr: &Expression<'_>, cur_vars: &BTreeSet<String>, segs_name: &str, seg_vars: &BTreeSet<String>) -> bool {
    let Expression::AssignmentExpression(assign) = unwrap_expr(expr) else {
        return false;
    };
    let AssignmentTarget::AssignmentTargetIdentifier(lhs) = &assign.left else {
        return false;
    };
    if !cur_vars.contains(lhs.name.as_str()) {
        return false;
    }
    rhs_indexes_cursor(unwrap_expr(&assign.right), cur_vars, segs_name, seg_vars)
}

fn rhs_indexes_cursor(expr: &Expression<'_>, cur_vars: &BTreeSet<String>, segs_name: &str, seg_vars: &BTreeSet<String>) -> bool {
    match unwrap_expr(expr) {
        Expression::ComputedMemberExpression(mem) => {
            is_ident_in(&mem.object, cur_vars) && is_seg_expr(&mem.expression, segs_name, seg_vars)
        }
        Expression::LogicalExpression(log) => {
            rhs_indexes_cursor(&log.left, cur_vars, segs_name, seg_vars) || rhs_indexes_cursor(&log.right, cur_vars, segs_name, seg_vars)
        }
        Expression::AssignmentExpression(a) => match &a.left {
            AssignmentTarget::ComputedMemberExpression(mem) => {
                is_ident_in(&mem.object, cur_vars) && is_seg_expr(&mem.expression, segs_name, seg_vars)
            }
            _ => false,
        },
        Expression::ChainExpression(ch) => match &ch.expression {
            oxc_ast::ast::ChainElement::ComputedMemberExpression(mem) => {
                is_ident_in(&mem.object, cur_vars) && is_seg_expr(&mem.expression, segs_name, seg_vars)
            }
            _ => false,
        },
        _ => false,
    }
}

fn stmt_has_final_write(
    stmt: &Statement<'_>,
    cur_vars: &BTreeSet<String>,
    segs_name: &str,
    seg_vars: &BTreeSet<String>,
    _val_name: Option<&str>,
    checks_own_final: &mut bool,
) -> bool {
    match stmt {
        Statement::ExpressionStatement(es) => match unwrap_expr(&es.expression) {
            Expression::AssignmentExpression(assign) => {
                if let AssignmentTarget::ComputedMemberExpression(mem) = &assign.left
                    && is_ident_in(&mem.object, cur_vars)
                    && (is_seg_expr(&mem.expression, segs_name, seg_vars) || expr_is_segment_access(&mem.expression, segs_name))
                {
                    return true;
                }
                false
            }
            Expression::CallExpression(call) => {
                if is_object_define_property(call)
                    && call.arguments.len() >= 2
                    && call.arguments[0].as_expression().is_some_and(|e| is_ident_in(e, cur_vars))
                {
                    *checks_own_final = true;
                    return true;
                }
                false
            }
            _ => false,
        },
        Statement::BlockStatement(b) => {
            b.body.iter().any(|s| stmt_has_final_write(s, cur_vars, segs_name, seg_vars, _val_name, checks_own_final))
        }
        Statement::IfStatement(ifs) => {
            stmt_has_final_write(&ifs.consequent, cur_vars, segs_name, seg_vars, _val_name, checks_own_final)
                || ifs
                    .alternate
                    .as_ref()
                    .is_some_and(|alt| stmt_has_final_write(alt, cur_vars, segs_name, seg_vars, _val_name, checks_own_final))
        }
        _ => false,
    }
}

fn stmts_have_computed_write(stmts: &[Statement<'_>], target_vars: &BTreeSet<String>) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(assign) = unwrap_expr(&es.expression)
                    && let AssignmentTarget::ComputedMemberExpression(mem) = &assign.left
                    && is_ident_in(&mem.object, target_vars)
                {
                    return true;
                }
            }
            Statement::BlockStatement(b) => {
                if stmts_have_computed_write(&b.body, target_vars) {
                    return true;
                }
            }
            Statement::IfStatement(ifs)
                if stmts_have_computed_write(std::slice::from_ref(&ifs.consequent), target_vars)
                    || ifs.alternate.as_ref().is_some_and(|a| stmts_have_computed_write(std::slice::from_ref(a), target_vars)) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn stmts_call_map_set(stmts: &[Statement<'_>], target_vars: &BTreeSet<String>) -> bool {
    for stmt in stmts {
        if let Statement::ExpressionStatement(es) = stmt
            && let Expression::CallExpression(call) = unwrap_expr(&es.expression)
            && let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
            && mem.property.name.as_str() == "set"
            && is_ident_in(&mem.object, target_vars)
        {
            return true;
        }
    }
    false
}

// ---------------------------------------------------------------------------
// Guard Scanning (Key Blocklists, `Object.hasOwn`, Non-Null Object, Identity)
// ---------------------------------------------------------------------------

fn collect_pre_loop_seg_guards<'a>(
    module: &'a ParsedModule<'a>,
    parsed: &'a BTreeMap<FileId, ParsedModule<'a>>,
    stmt: &'a Statement<'a>,
    segs_name: &str,
    local_sets: &BTreeMap<String, BTreeSet<String>>,
    out: &mut KeyGuardBits,
) {
    match stmt {
        Statement::ForOfStatement(f) => {
            if !expr_mentions_ident(&f.right, segs_name) {
                return;
            }
            let mut seg_vars = BTreeSet::new();
            if let ForStatementLeft::VariableDeclaration(vd) = &f.left
                && let Some(d) = vd.declarations.first()
                && let BindingPattern::BindingIdentifier(id) = &d.id
            {
                seg_vars.insert(id.name.as_str().to_string());
            }
            let empty_cur = BTreeSet::new();
            let mut scan = GuardScan::default();
            for s in stmt_as_slice(&f.body) {
                scan_guard_stmt(module, parsed, s, &empty_cur, segs_name, &seg_vars, None, local_sets, &mut scan);
            }
            out.merge(scan.keys);
        }
        Statement::IfStatement(ifs) if stmt_always_exits(&ifs.consequent) => {
            // `if (segs.some(k => k === '__proto__' || ...)) throw`
            if let Expression::CallExpression(call) = unwrap_expr(&ifs.test)
                && let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
                && matches!(mem.property.name.as_str(), "some" | "every")
                && is_ident_named(&mem.object, segs_name)
                && let Some(arg) = call.arguments.first().and_then(|a| a.as_expression())
                && let Expression::ArrowFunctionExpression(arrow) = unwrap_expr(arg)
            {
                let mut seg_vars = BTreeSet::new();
                if let Some(p) = arrow.params.items.first()
                    && let BindingPattern::BindingIdentifier(id) = &p.pattern
                {
                    seg_vars.insert(id.name.as_str().to_string());
                }
                let want_positive = mem.property.name.as_str() == "every";
                if let FnBodyRef::Expr(e) = arrow_body(&arrow.body) {
                    let mut scan = GuardScan::default();
                    if want_positive {
                        scan_positive_condition(module, parsed, e, &BTreeSet::new(), segs_name, &seg_vars, None, local_sets, &mut scan);
                    } else {
                        scan_rejection_condition(module, parsed, e, &BTreeSet::new(), segs_name, &seg_vars, None, local_sets, &mut scan);
                    }
                    out.merge(scan.keys);
                }
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_guard_stmt<'a>(
    module: &'a ParsedModule<'a>,
    parsed: &'a BTreeMap<FileId, ParsedModule<'a>>,
    stmt: &'a Statement<'a>,
    cur_vars: &BTreeSet<String>,
    segs_name: &str,
    seg_vars: &BTreeSet<String>,
    expected_name: Option<&str>,
    local_sets: &BTreeMap<String, BTreeSet<String>>,
    out: &mut GuardScan,
) {
    match stmt {
        Statement::IfStatement(ifs) => {
            if stmt_always_exits(&ifs.consequent) {
                scan_rejection_condition(module, parsed, &ifs.test, cur_vars, segs_name, seg_vars, expected_name, local_sets, out);
            } else if ifs.alternate.as_ref().is_some_and(|alt| stmt_always_exits(alt)) {
                scan_positive_condition(module, parsed, &ifs.test, cur_vars, segs_name, seg_vars, expected_name, local_sets, out);
            }
        }
        Statement::SwitchStatement(sw) => {
            if is_seg_expr(&sw.discriminant, segs_name, seg_vars) {
                for case in &sw.cases {
                    if let Some(test) = &case.test
                        && let Some(lit) = string_lit(test)
                        && case.consequent.iter().any(stmt_always_exits)
                    {
                        out.keys.record_literal(lit);
                    }
                }
            }
        }
        Statement::ExpressionStatement(es) => {
            if let Expression::CallExpression(call) = unwrap_expr(&es.expression) {
                // `assert(cond)` / `invariant(cond)` or assertion helper `assertSafeKey(seg)`
                if is_assertion_call(call)
                    && let Some(first) = call.arguments.first().and_then(|a| a.as_expression())
                {
                    scan_positive_condition(module, parsed, first, cur_vars, segs_name, seg_vars, expected_name, local_sets, out);
                } else if let Some(first) = call.arguments.first().and_then(|a| a.as_expression())
                    && is_seg_expr(first, segs_name, seg_vars)
                    && let ResolvedCallee::Local(hmod, hfv) = resolve_callee(module, parsed, &call.callee)
                {
                    scan_helper_assertion(hmod, parsed, &hfv, out, 0);
                }
            }
        }
        _ => {}
    }
}

/// Scans a condition whose truthiness triggers an early `throw` / `return` / `continue` / `break`.
#[allow(clippy::too_many_arguments)]
fn scan_rejection_condition<'a>(
    module: &'a ParsedModule<'a>,
    parsed: &'a BTreeMap<FileId, ParsedModule<'a>>,
    expr: &'a Expression<'a>,
    cur_vars: &BTreeSet<String>,
    segs_name: &str,
    seg_vars: &BTreeSet<String>,
    expected_name: Option<&str>,
    local_sets: &BTreeMap<String, BTreeSet<String>>,
    out: &mut GuardScan,
) {
    match unwrap_expr(expr) {
        Expression::LogicalExpression(log) if log.operator == LogicalOperator::Or => {
            scan_rejection_condition(module, parsed, &log.left, cur_vars, segs_name, seg_vars, expected_name, local_sets, out);
            scan_rejection_condition(module, parsed, &log.right, cur_vars, segs_name, seg_vars, expected_name, local_sets, out);
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            scan_positive_condition(module, parsed, &u.argument, cur_vars, segs_name, seg_vars, expected_name, local_sets, out);
        }
        Expression::BinaryExpression(bin) => match bin.operator {
            BinaryOperator::StrictEquality | BinaryOperator::Equality => {
                // `seg === '__proto__'`
                if let Some(lit) = seg_compared_to_string(&bin.left, &bin.right, segs_name, seg_vars) {
                    out.keys.record_literal(lit);
                }
                // `cur === null` / `cur == null`
                if is_null_check(&bin.left, &bin.right, cur_vars) {
                    out.checks_non_null_object = true;
                }
            }
            BinaryOperator::StrictInequality | BinaryOperator::Inequality => {
                // `typeof cur !== 'object'`
                if is_typeof_object_check(&bin.left, &bin.right, cur_vars) {
                    out.checks_non_null_object = true;
                }
                // `cur[last] !== expected`
                if let Some(exp) = expected_name
                    && is_slot_compared_to_expected(&bin.left, &bin.right, cur_vars, exp)
                {
                    out.checks_expected = true;
                }
            }
            BinaryOperator::In => {
                // `seg in FORBIDDEN_MAP`
                if is_seg_expr(&bin.left, segs_name, seg_vars)
                    && let Expression::Identifier(id) = unwrap_expr(&bin.right)
                    && let Some(set) = local_sets.get(id.name.as_str())
                {
                    for k in set {
                        out.keys.record_literal(k);
                    }
                }
            }
            _ => {}
        },
        Expression::CallExpression(call) => {
            scan_key_rejection_call(module, parsed, call, segs_name, seg_vars, local_sets, out, 0);
        }
        _ => {}
    }
}

/// Scans a condition whose truthiness is REQUIRED to proceed (e.g. inside `assert(cond)` or
/// `if (!cond) throw` or positive `if (cond) { cur = cur[seg] }`).
#[allow(clippy::too_many_arguments)]
fn scan_positive_condition<'a>(
    module: &'a ParsedModule<'a>,
    parsed: &'a BTreeMap<FileId, ParsedModule<'a>>,
    expr: &'a Expression<'a>,
    cur_vars: &BTreeSet<String>,
    segs_name: &str,
    seg_vars: &BTreeSet<String>,
    expected_name: Option<&str>,
    local_sets: &BTreeMap<String, BTreeSet<String>>,
    out: &mut GuardScan,
) {
    match unwrap_expr(expr) {
        Expression::LogicalExpression(log) if log.operator == LogicalOperator::And => {
            scan_positive_condition(module, parsed, &log.left, cur_vars, segs_name, seg_vars, expected_name, local_sets, out);
            scan_positive_condition(module, parsed, &log.right, cur_vars, segs_name, seg_vars, expected_name, local_sets, out);
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            scan_rejection_condition(module, parsed, &u.argument, cur_vars, segs_name, seg_vars, expected_name, local_sets, out);
        }
        Expression::BinaryExpression(bin) => match bin.operator {
            BinaryOperator::StrictInequality | BinaryOperator::Inequality => {
                if let Some(lit) = seg_compared_to_string(&bin.left, &bin.right, segs_name, seg_vars) {
                    out.keys.record_literal(lit);
                }
                if is_null_check(&bin.left, &bin.right, cur_vars) {
                    out.checks_non_null_object = true;
                }
            }
            BinaryOperator::StrictEquality | BinaryOperator::Equality => {
                if is_typeof_object_check(&bin.left, &bin.right, cur_vars) {
                    out.checks_non_null_object = true;
                }
                if let Some(exp) = expected_name
                    && is_slot_compared_to_expected(&bin.left, &bin.right, cur_vars, exp)
                {
                    out.checks_expected = true;
                }
            }
            _ => {}
        },
        Expression::CallExpression(call) => {
            if is_has_own_call(call, cur_vars, segs_name, seg_vars) {
                out.checks_own = true;
                return;
            }
            if let Some(exp) = expected_name
                && is_object_is_expected(call, cur_vars, exp)
            {
                out.checks_expected = true;
                return;
            }
            // Check helper predicates: `isObject(cur)`, `hasOwnProp(cur, seg)`, `isSafeKey(seg)`.
            if let ResolvedCallee::Local(hmod, hfv) = resolve_callee(module, parsed, &call.callee) {
                if call.arguments.len() == 1
                    && call.arguments[0].as_expression().is_some_and(|a| is_ident_in(a, cur_vars))
                    && helper_checks_non_null_object(&hfv)
                {
                    out.checks_non_null_object = true;
                }
                if call.arguments.len() >= 2
                    && call.arguments[0].as_expression().is_some_and(|a| is_ident_in(a, cur_vars))
                    && helper_checks_own_prop(&hfv)
                {
                    out.checks_own = true;
                }
                if call.arguments.len() == 1 && call.arguments[0].as_expression().is_some_and(|a| is_seg_expr(a, segs_name, seg_vars)) {
                    let keys = helper_positive_safe_keys(hmod, parsed, &hfv, 0);
                    out.keys.merge(keys);
                }
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_key_rejection_call<'a>(
    module: &'a ParsedModule<'a>,
    parsed: &'a BTreeMap<FileId, ParsedModule<'a>>,
    call: &'a CallExpression<'a>,
    segs_name: &str,
    seg_vars: &BTreeSet<String>,
    local_sets: &BTreeMap<String, BTreeSet<String>>,
    out: &mut GuardScan,
    depth: usize,
) {
    if depth >= 3 {
        return;
    }
    match unwrap_expr(&call.callee) {
        Expression::StaticMemberExpression(mem) => {
            let prop = mem.property.name.as_str();
            if matches!(prop, "has" | "includes")
                && call.arguments.first().and_then(|a| a.as_expression()).is_some_and(|a| is_seg_expr(a, segs_name, seg_vars))
            {
                if let Some(set) = extract_string_collection(unwrap_expr(&mem.object)) {
                    for k in set {
                        out.keys.record_literal(&k);
                    }
                } else if let Expression::Identifier(id) = unwrap_expr(&mem.object)
                    && let Some(set) = local_sets.get(id.name.as_str())
                {
                    for k in set {
                        out.keys.record_literal(k);
                    }
                }
            } else if prop == "test"
                && call.arguments.first().and_then(|a| a.as_expression()).is_some_and(|a| is_seg_expr(a, segs_name, seg_vars))
                && let Expression::RegExpLiteral(re) = unwrap_expr(&mem.object)
            {
                let pat = re.regex.pattern.text.as_str();
                for k in ["__proto__", "constructor", "prototype"] {
                    if pat.contains(k) {
                        out.keys.record_literal(k);
                    }
                }
            }
        }
        Expression::Identifier(_) => {
            if call.arguments.len() == 1
                && call.arguments[0].as_expression().is_some_and(|a| is_seg_expr(a, segs_name, seg_vars))
                && let ResolvedCallee::Local(hmod, hfv) = resolve_callee(module, parsed, &call.callee)
            {
                let keys = helper_forbidden_keys(hmod, parsed, &hfv, depth + 1);
                out.keys.merge(keys);
            }
        }
        _ => {}
    }
}

fn scan_helper_assertion<'a>(
    module: &'a ParsedModule<'a>,
    parsed: &'a BTreeMap<FileId, ParsedModule<'a>>,
    fv: &FnView<'a>,
    out: &mut GuardScan,
    depth: usize,
) {
    if depth >= 3 {
        return;
    }
    let Some(param) = fv.params.items.first().and_then(|p| match &p.pattern {
        BindingPattern::BindingIdentifier(id) => Some(id.name.as_str().to_string()),
        _ => None,
    }) else {
        return;
    };
    let FnBodyRef::Stmts(stmts) = fv.body else { return };
    let seg_vars = BTreeSet::from([param.clone()]);
    let empty = BTreeSet::new();
    for s in stmts {
        scan_guard_stmt(module, parsed, s, &empty, &param, &seg_vars, None, &module.top_string_sets, out);
    }
}

fn helper_forbidden_keys<'a>(
    module: &'a ParsedModule<'a>,
    parsed: &'a BTreeMap<FileId, ParsedModule<'a>>,
    fv: &FnView<'a>,
    depth: usize,
) -> KeyGuardBits {
    if depth >= 3 {
        return KeyGuardBits::default();
    }
    let Some(param) = fv.params.items.first().and_then(|p| match &p.pattern {
        BindingPattern::BindingIdentifier(id) => Some(id.name.as_str().to_string()),
        _ => None,
    }) else {
        return KeyGuardBits::default();
    };
    let seg_vars = BTreeSet::from([param.clone()]);
    let empty = BTreeSet::new();
    let mut scan = GuardScan::default();
    match fv.body {
        FnBodyRef::Expr(e) => {
            scan_rejection_condition(module, parsed, e, &empty, &param, &seg_vars, None, &module.top_string_sets, &mut scan);
        }
        FnBodyRef::Stmts(stmts) => {
            for s in stmts {
                if let Statement::ReturnStatement(ret) = s
                    && let Some(arg) = &ret.argument
                {
                    scan_rejection_condition(module, parsed, arg, &empty, &param, &seg_vars, None, &module.top_string_sets, &mut scan);
                }
            }
        }
    }
    scan.keys
}

fn helper_positive_safe_keys<'a>(
    module: &'a ParsedModule<'a>,
    parsed: &'a BTreeMap<FileId, ParsedModule<'a>>,
    fv: &FnView<'a>,
    depth: usize,
) -> KeyGuardBits {
    if depth >= 3 {
        return KeyGuardBits::default();
    }
    let Some(param) = fv.params.items.first().and_then(|p| match &p.pattern {
        BindingPattern::BindingIdentifier(id) => Some(id.name.as_str().to_string()),
        _ => None,
    }) else {
        return KeyGuardBits::default();
    };
    let seg_vars = BTreeSet::from([param.clone()]);
    let empty = BTreeSet::new();
    let mut scan = GuardScan::default();
    match fv.body {
        FnBodyRef::Expr(e) => {
            scan_positive_condition(module, parsed, e, &empty, &param, &seg_vars, None, &module.top_string_sets, &mut scan);
        }
        FnBodyRef::Stmts(stmts) => {
            for s in stmts {
                if let Statement::ReturnStatement(ret) = s
                    && let Some(arg) = &ret.argument
                {
                    scan_positive_condition(module, parsed, arg, &empty, &param, &seg_vars, None, &module.top_string_sets, &mut scan);
                }
            }
        }
    }
    scan.keys
}

fn helper_checks_non_null_object(fv: &FnView<'_>) -> bool {
    let Some(param) = fv.params.items.first().and_then(|p| match &p.pattern {
        BindingPattern::BindingIdentifier(id) => Some(id.name.as_str().to_string()),
        _ => None,
    }) else {
        return false;
    };
    let cur = BTreeSet::from([param]);
    let check_expr = |e: &Expression<'_>| -> bool { expr_mentions_typeof_object(e, &cur) && expr_mentions_null_check(e, &cur) };
    match fv.body {
        FnBodyRef::Expr(e) => check_expr(e),
        FnBodyRef::Stmts(stmts) => stmts.iter().any(|s| {
            if let Statement::ReturnStatement(r) = s
                && let Some(arg) = &r.argument
            {
                check_expr(arg)
            } else {
                false
            }
        }),
    }
}

fn helper_checks_own_prop(fv: &FnView<'_>) -> bool {
    if fv.params.items.len() < 2 {
        return false;
    }
    let (BindingPattern::BindingIdentifier(p0), BindingPattern::BindingIdentifier(p1)) =
        (&fv.params.items[0].pattern, &fv.params.items[1].pattern)
    else {
        return false;
    };
    let cur = BTreeSet::from([p0.name.as_str().to_string()]);
    let segs = BTreeSet::from([p1.name.as_str().to_string()]);
    let check_expr = |e: &Expression<'_>| -> bool {
        if let Expression::CallExpression(call) = unwrap_expr(e) { is_has_own_call(call, &cur, p1.name.as_str(), &segs) } else { false }
    };
    match fv.body {
        FnBodyRef::Expr(e) => check_expr(e),
        FnBodyRef::Stmts(stmts) => stmts.iter().any(|s| {
            if let Statement::ReturnStatement(r) = s
                && let Some(arg) = &r.argument
            {
                check_expr(arg)
            } else {
                false
            }
        }),
    }
}

fn is_has_own_call(call: &CallExpression<'_>, cur_vars: &BTreeSet<String>, segs_name: &str, seg_vars: &BTreeSet<String>) -> bool {
    let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else {
        return false;
    };
    let prop = mem.property.name.as_str();
    match prop {
        // `Object.hasOwn(cur, seg)`
        "hasOwn" if is_ident_named(&mem.object, "Object") => {
            call.arguments.len() >= 2
                && call.arguments[0].as_expression().is_some_and(|e| is_ident_in(e, cur_vars))
                && call.arguments[1].as_expression().is_some_and(|e| is_seg_expr(e, segs_name, seg_vars))
        }
        // `Object.prototype.hasOwnProperty.call(cur, seg)` / `hasOwnProperty.call(cur, seg)` / `hasOwn.call(cur, seg)`
        "call" => {
            let is_hop = match unwrap_expr(&mem.object) {
                Expression::StaticMemberExpression(inner) => inner.property.name.as_str() == "hasOwnProperty",
                Expression::Identifier(id) => matches!(id.name.as_str(), "hasOwnProperty" | "hasOwn"),
                _ => false,
            };
            is_hop
                && call.arguments.len() >= 2
                && call.arguments[0].as_expression().is_some_and(|e| is_ident_in(e, cur_vars))
                && call.arguments[1].as_expression().is_some_and(|e| is_seg_expr(e, segs_name, seg_vars))
        }
        // `cur.hasOwnProperty(seg)`
        "hasOwnProperty" => {
            is_ident_in(&mem.object, cur_vars)
                && call.arguments.first().and_then(|a| a.as_expression()).is_some_and(|e| is_seg_expr(e, segs_name, seg_vars))
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Step B — Reviver / Deferred-Queue Collector Extractor (`ReviverCandidate`)
// ---------------------------------------------------------------------------

fn analyze_reviver_container<'a>(
    module: &'a ParsedModule<'a>,
    parsed: &'a BTreeMap<FileId, ParsedModule<'a>>,
    fv: &FnView<'a>,
) -> Option<ReviverCandidate> {
    let FnBodyRef::Stmts(stmts) = fv.body else {
        return None;
    };

    // Case 1: `fv` itself IS a reviver callback `(path, value, parser)` (top-level or exported).
    if let Some(cb_info) = analyze_reviver_callback(module, parsed, fv.params, fv.body, fv.fn_span, &BTreeSet::new(), &BTreeSet::new()) {
        return Some(ReviverCandidate {
            factory_name: fv.name.clone(),
            site: module.site(fv.fn_span, format!("reviver callback `{}`", fv.name)),
            root_prefix: cb_info.root_prefix,
            reentrancy_mode: cb_info.reentrancy_mode,
            queue_name: cb_info.queue_name,
            path_field: cb_info.path_field,
            is_inline_only: cb_info.is_inline_only,
            unknown_reasons: cb_info.unknown_reasons,
        });
    }

    // Case 2: `fv` is a factory function declaring an outer deferred
    // array (`const deferreds = []`), optional reentrancy flag/depth (`let depth = 0` / `let active = false`),
    // and an inner reviver callback `(path, value, parser) => ...`.
    let mut outer_arrays: BTreeSet<String> = BTreeSet::new();
    let mut outer_flags: BTreeSet<String> = BTreeSet::new();
    for p in &fv.params.items {
        if let BindingPattern::BindingIdentifier(id) = &p.pattern {
            outer_arrays.insert(id.name.as_str().to_string());
        }
    }
    collect_outer_state_vars(stmts, &mut outer_arrays, &mut outer_flags);

    let mut inner_callbacks: Vec<(Span, &'a FormalParameters<'a>, FnBodyRef<'a>)> = Vec::new();
    collect_inner_callbacks_in_stmts(stmts, &mut inner_callbacks);

    for (cb_span, cb_params, cb_body) in inner_callbacks {
        if let Some(cb_info) = analyze_reviver_callback(module, parsed, cb_params, cb_body, cb_span, &outer_arrays, &outer_flags) {
            return Some(ReviverCandidate {
                factory_name: fv.name.clone(),
                site: module.site(cb_span, format!("deferred reviver callback in `{}`", fv.name)),
                root_prefix: cb_info.root_prefix,
                reentrancy_mode: cb_info.reentrancy_mode,
                queue_name: cb_info.queue_name,
                path_field: cb_info.path_field,
                is_inline_only: cb_info.is_inline_only,
                unknown_reasons: cb_info.unknown_reasons,
            });
        }
    }

    None
}

fn collect_outer_state_vars(stmts: &[Statement<'_>], arrays: &mut BTreeSet<String>, flags: &mut BTreeSet<String>) {
    for stmt in stmts {
        if let Statement::VariableDeclaration(vd) = stmt {
            for d in &vd.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(init) = &d.init
                {
                    match unwrap_expr(init) {
                        Expression::ArrayExpression(_) => {
                            arrays.insert(id.name.as_str().to_string());
                        }
                        Expression::BooleanLiteral(_) | Expression::NumericLiteral(_) => {
                            flags.insert(id.name.as_str().to_string());
                        }
                        _ => {}
                    }
                }
            }
        }
    }
}

fn collect_inner_callbacks_in_stmts<'a>(stmts: &'a [Statement<'a>], out: &mut Vec<(Span, &'a FormalParameters<'a>, FnBodyRef<'a>)>) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let Some(init) = &d.init {
                        collect_inner_callbacks_in_expr(init, out);
                    }
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    out.push((f.span, &f.params, FnBodyRef::Stmts(&body.statements)));
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    collect_inner_callbacks_in_expr(arg, out);
                }
            }
            Statement::ExpressionStatement(es) => {
                collect_inner_callbacks_in_expr(&es.expression, out);
            }
            _ => {}
        }
    }
}

fn collect_inner_callbacks_in_expr<'a>(expr: &'a Expression<'a>, out: &mut Vec<(Span, &'a FormalParameters<'a>, FnBodyRef<'a>)>) {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => {
            out.push((a.span, &a.params, arrow_body(&a.body)));
        }
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                out.push((f.span, &f.params, FnBodyRef::Stmts(&body.statements)));
            }
        }
        Expression::CallExpression(call) => {
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_inner_callbacks_in_expr(e, out);
                }
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop {
                    collect_inner_callbacks_in_expr(&p.value, out);
                }
            }
        }
        Expression::ArrayExpression(arr) => {
            for el in &arr.elements {
                if let Some(e) = el.as_expression() {
                    collect_inner_callbacks_in_expr(e, out);
                }
            }
        }
        _ => {}
    }
}

struct ReviverCallbackInfo {
    root_prefix: Option<String>,
    reentrancy_mode: ReentrancyMode,
    queue_name: Option<String>,
    path_field: Option<PathField>,
    is_inline_only: bool,
    unknown_reasons: Vec<String>,
}

fn analyze_reviver_callback<'a>(
    module: &'a ParsedModule<'a>,
    parsed: &'a BTreeMap<FileId, ParsedModule<'a>>,
    params: &'a FormalParameters<'a>,
    body: FnBodyRef<'a>,
    _span: Span,
    outer_arrays: &BTreeSet<String>,
    outer_flags: &BTreeSet<String>,
) -> Option<ReviverCallbackInfo> {
    let param_names: Vec<String> = params
        .items
        .iter()
        .filter_map(|p| match &p.pattern {
            BindingPattern::BindingIdentifier(id) => Some(id.name.as_str().to_string()),
            _ => None,
        })
        .collect();
    if param_names.len() < 2 || param_names.len() > 4 {
        return None;
    }

    let FnBodyRef::Stmts(stmts) = body else {
        return None;
    };

    // Identify `value` param structurally: the param tested with a string discriminator
    // (`startsWith`, `slice`, `substring`, `substr`, `match`, `indexOf`, regex `.test`/`.exec`).
    let value_param = param_names.iter().find(|p| stmts_use_string_discriminator(stmts, p))?.clone();

    // Identify `parser` param structurally (if present): another param called as a function on
    // an argument derived from `value_param`.
    let parser_param = param_names.iter().find(|p| *p != &value_param && stmts_call_ident_on_derived(stmts, p, &value_param)).cloned();

    // Identify `path` param structurally: prefer the remaining param captured by `deferreds.push`
    // or indexed at `[0]`, falling back to the first remaining param.
    let remaining: Vec<&String> =
        param_names.iter().filter(|p| *p != &value_param && parser_param.as_deref() != Some(p.as_str())).collect();
    let path_param = remaining
        .iter()
        .find(|p| inspect_deferred_push(stmts, p, outer_arrays).is_some() || extract_path_zero_literal(stmts, p).is_some())
        .or_else(|| remaining.first())
        .cloned()?
        .clone();

    // Check for nested parse call on a derived slice of `value_param`:
    // - `parser_param(derived)` -> SharedQueue unless guarded by reentrancy flag or non-reviving 2nd arg
    // - `JSON.parse(derived)` (1-arg or non-reviving) -> Isolated
    // - local/imported helper calling plain `JSON.parse` -> Isolated
    // - recursive call to another function passing the same reviver -> SharedQueue
    let parse_analysis = inspect_nested_parse(module, parsed, stmts, &value_param, parser_param.as_deref(), outer_flags);

    // Check if an entry capturing `path_param` is pushed into an outer array (`deferreds.push(entry)`).
    let push_info = inspect_deferred_push(stmts, &path_param, outer_arrays);

    // Must have EITHER a deferred push capturing `path_param` OR a 3-arg `(path, value, parser)`
    // inline reviver calling `parser_param(derived)` (which we emit as Unknown abstention).
    let parse_kind = parse_analysis?;

    let root_prefix = extract_path_zero_literal(stmts, &path_param);

    match push_info {
        Some((queue_name, path_field)) => {
            let (mode, unknown_reasons) = match parse_kind {
                NestedParseKind::SharedQueue => (ReentrancyMode::SharedQueue, Vec::new()),
                NestedParseKind::Isolated => (ReentrancyMode::Isolated, Vec::new()),
                NestedParseKind::Opaque(reason) => (ReentrancyMode::SharedQueue, vec![reason]),
            };
            Some(ReviverCallbackInfo {
                root_prefix,
                reentrancy_mode: mode,
                queue_name: Some(queue_name),
                path_field: Some(path_field),
                is_inline_only: false,
                unknown_reasons,
            })
        }
        None => {
            // Inline reviver with no deferred queue: only record as an abstention control when
            // it explicitly takes the 3-arg `(path, value, parser)` signature and calls `parser(...)`
            // on a slice of `value`.
            if parser_param.is_some() && param_names.len() == 3 {
                Some(ReviverCallbackInfo {
                    root_prefix,
                    reentrancy_mode: match parse_kind {
                        NestedParseKind::Isolated => ReentrancyMode::Isolated,
                        _ => ReentrancyMode::SharedQueue,
                    },
                    queue_name: None,
                    path_field: None,
                    is_inline_only: true,
                    unknown_reasons: vec!["inline reviver has no deferred queue or deferred path-setter write".to_string()],
                })
            } else {
                None
            }
        }
    }
}

enum NestedParseKind {
    SharedQueue,
    Isolated,
    Opaque(String),
}

fn inspect_nested_parse<'a>(
    module: &'a ParsedModule<'a>,
    parsed: &'a BTreeMap<FileId, ParsedModule<'a>>,
    stmts: &'a [Statement<'a>],
    value_param: &str,
    parser_param: Option<&str>,
    outer_flags: &BTreeSet<String>,
) -> Option<NestedParseKind> {
    // Track local variables derived from `value_param` (e.g. `const raw = value.slice(...)`).
    let mut derived_vars = BTreeSet::from([value_param.to_string()]);
    collect_derived_string_vars(stmts, &mut derived_vars);

    // Check if an outer reentrancy flag/depth variable guards the reviver (e.g. `if (inReviver) return`
    // or `if (depth > 0) return`).
    let has_reentrancy_guard = !outer_flags.is_empty() && stmts_guard_reentrancy_flag(stmts, outer_flags);

    let mut saw_shared = false;
    let mut saw_isolated = false;
    let mut opaque_reason: Option<String> = None;

    visit_calls_in_stmts(stmts, &mut |call| {
        let Some(first_arg) = call.arguments.first().and_then(|a| a.as_expression()) else {
            return;
        };
        if !expr_derived_from_any(first_arg, &derived_vars) {
            return;
        }
        // Ignore pure string methods like `value.slice(...)` / `value.startsWith(...)` themselves.
        if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
            && is_ident_in(&mem.object, &derived_vars)
        {
            return;
        }

        // 1. Plain `JSON.parse(derived)` (with no reviver arg, or undefined/null 2nd arg).
        if is_json_parse_call(call) {
            if call.arguments.len() == 1
                || call.arguments.get(1).and_then(|a| a.as_expression()).is_some_and(|e| {
                    matches!(unwrap_expr(e), Expression::NullLiteral(_))
                        || matches!(unwrap_expr(e), Expression::Identifier(id) if id.name.as_str() == "undefined")
                })
            {
                saw_isolated = true;
            } else {
                saw_shared = true;
            }
            return;
        }

        // 2. Call to the `parser` parameter: `parser(value.slice(...))`.
        if let Some(pp) = parser_param
            && is_ident_named(&call.callee, pp)
        {
            // Check if a 2nd argument explicitly disables revival (e.g. `parser(raw, undefined)` or
            // `parser(raw, { reviver: undefined })` or `parser(raw, false)`), or a reentrancy guard isolates it.
            if (call.arguments.len() >= 2 && second_arg_disables_reviver(call.arguments[1].as_expression())) || has_reentrancy_guard {
                saw_isolated = true;
            } else {
                saw_shared = true;
            }
            return;
        }

        // 3. Call to a local or imported parser helper.
        if let ResolvedCallee::Local(_hmod, hfv) = resolve_callee(module, parsed, &call.callee) {
            if fn_is_plain_json_parse(&hfv) || has_reentrancy_guard {
                saw_isolated = true;
            } else if fn_invokes_reviver(&hfv) || call.arguments.len() >= 2 {
                saw_shared = true;
            } else {
                opaque_reason.get_or_insert_with(|| format!("unclassified nested parser helper `{}`", hfv.name));
            }
        }
    });

    if saw_shared {
        Some(NestedParseKind::SharedQueue)
    } else if saw_isolated {
        Some(NestedParseKind::Isolated)
    } else {
        opaque_reason.map(NestedParseKind::Opaque)
    }
}

fn second_arg_disables_reviver(arg: Option<&Expression<'_>>) -> bool {
    let Some(expr) = arg else { return false };
    match unwrap_expr(expr) {
        Expression::NullLiteral(_) => true,
        Expression::BooleanLiteral(b) => !b.value,
        Expression::Identifier(id) => id.name.as_str() == "undefined",
        Expression::ObjectExpression(obj) => obj.properties.iter().any(|p| {
            if let ObjectPropertyKind::ObjectProperty(prop) = p {
                matches!(unwrap_expr(&prop.value), Expression::NullLiteral(_) | Expression::BooleanLiteral(_))
                    || matches!(unwrap_expr(&prop.value), Expression::Identifier(id) if id.name.as_str() == "undefined")
            } else {
                false
            }
        }),
        _ => false,
    }
}

fn fn_is_plain_json_parse(fv: &FnView<'_>) -> bool {
    let mut has_plain = false;
    let check_call = |call: &CallExpression<'_>| -> bool { is_json_parse_call(call) && call.arguments.len() == 1 };
    match fv.body {
        FnBodyRef::Expr(e) => {
            if let Expression::CallExpression(c) = unwrap_expr(e) {
                has_plain = check_call(c);
            }
        }
        FnBodyRef::Stmts(stmts) => {
            visit_calls_in_stmts(stmts, &mut |call| {
                if check_call(call) {
                    has_plain = true;
                }
            });
        }
    }
    has_plain
}

fn fn_invokes_reviver(fv: &FnView<'_>) -> bool {
    let FnBodyRef::Stmts(stmts) = fv.body else { return false };
    let param_names: BTreeSet<String> = fv
        .params
        .items
        .iter()
        .filter_map(|p| match &p.pattern {
            BindingPattern::BindingIdentifier(id) => Some(id.name.as_str().to_string()),
            _ => None,
        })
        .collect();
    let mut invokes = false;
    visit_calls_in_stmts(stmts, &mut |call| {
        if let Expression::Identifier(id) = unwrap_expr(&call.callee)
            && param_names.contains(id.name.as_str())
        {
            invokes = true;
        }
    });
    invokes
}

fn stmts_guard_reentrancy_flag(stmts: &[Statement<'_>], outer_flags: &BTreeSet<String>) -> bool {
    stmts_have_nested_flag_guard(stmts, outer_flags) && stmts_mutate_any_ident(stmts, outer_flags)
}

fn stmts_have_nested_flag_guard(stmts: &[Statement<'_>], outer_flags: &BTreeSet<String>) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::IfStatement(ifs) => {
                if stmt_always_exits(&ifs.consequent) && expr_mentions_any_ident(&ifs.test, outer_flags) {
                    return true;
                }
                if stmts_have_nested_flag_guard(std::slice::from_ref(&ifs.consequent), outer_flags) {
                    return true;
                }
                if let Some(alt) = &ifs.alternate
                    && stmts_have_nested_flag_guard(std::slice::from_ref(alt), outer_flags)
                {
                    return true;
                }
            }
            Statement::BlockStatement(b) => {
                if stmts_have_nested_flag_guard(&b.body, outer_flags) {
                    return true;
                }
            }
            Statement::ForOfStatement(f) => {
                if stmts_have_nested_flag_guard(std::slice::from_ref(&f.body), outer_flags) {
                    return true;
                }
            }
            Statement::ForStatement(f) => {
                if stmts_have_nested_flag_guard(std::slice::from_ref(&f.body), outer_flags) {
                    return true;
                }
            }
            Statement::TryStatement(t) if stmts_have_nested_flag_guard(&t.block.body, outer_flags) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn stmts_mutate_any_ident(stmts: &[Statement<'_>], vars: &BTreeSet<String>) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => match unwrap_expr(&es.expression) {
                Expression::AssignmentExpression(a) => {
                    if let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
                        && vars.contains(id.name.as_str())
                    {
                        return true;
                    }
                }
                Expression::UpdateExpression(u) => {
                    if let oxc_ast::ast::SimpleAssignmentTarget::AssignmentTargetIdentifier(id) = &u.argument
                        && vars.contains(id.name.as_str())
                    {
                        return true;
                    }
                }
                _ => {}
            },
            Statement::BlockStatement(b) => {
                if stmts_mutate_any_ident(&b.body, vars) {
                    return true;
                }
            }
            Statement::IfStatement(ifs) => {
                if stmts_mutate_any_ident(std::slice::from_ref(&ifs.consequent), vars)
                    || ifs.alternate.as_ref().is_some_and(|a| stmts_mutate_any_ident(std::slice::from_ref(a), vars))
                {
                    return true;
                }
            }
            Statement::ForOfStatement(f) => {
                if stmts_mutate_any_ident(std::slice::from_ref(&f.body), vars) {
                    return true;
                }
            }
            Statement::ForStatement(f) => {
                if stmts_mutate_any_ident(std::slice::from_ref(&f.body), vars) {
                    return true;
                }
            }
            Statement::TryStatement(t)
                if stmts_mutate_any_ident(&t.block.body, vars)
                    || t.finalizer.as_ref().is_some_and(|f| stmts_mutate_any_ident(&f.body, vars)) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn inspect_deferred_push(stmts: &[Statement<'_>], path_param: &str, outer_arrays: &BTreeSet<String>) -> Option<(String, PathField)> {
    // Collect local entry objects/tuples that capture `path_param`: e.g. `const entry = { type, metadata, path }`.
    let mut entry_vars: BTreeMap<String, PathField> = BTreeMap::new();
    collect_entry_vars_in_stmts(stmts, path_param, &mut entry_vars);

    let mut found: Option<(String, PathField)> = None;
    visit_calls_in_stmts(stmts, &mut |call| {
        if found.is_some() {
            return;
        }
        let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else {
            return;
        };
        if mem.property.name.as_str() != "push" {
            return;
        }
        let queue_name = match unwrap_expr(&mem.object) {
            Expression::Identifier(id) => {
                let n = id.name.as_str();
                // Must be an outer array (or any non-local array if callback is standalone).
                if !outer_arrays.is_empty() && !outer_arrays.contains(n) {
                    return;
                }
                n.to_string()
            }
            Expression::StaticMemberExpression(m) => m.property.name.as_str().to_string(),
            _ => return,
        };
        let Some(arg) = call.arguments.first().and_then(|a| a.as_expression()) else {
            return;
        };
        if let Some(pf) = expr_path_field_capture(unwrap_expr(arg), path_param, &entry_vars) {
            found = Some((queue_name, pf));
        }
    });
    found
}

fn collect_entry_vars_in_stmts(stmts: &[Statement<'_>], path_param: &str, out: &mut BTreeMap<String, PathField>) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let BindingPattern::BindingIdentifier(id) = &d.id
                        && let Some(init) = &d.init
                        && let Some(pf) = expr_path_field_capture(unwrap_expr(init), path_param, out)
                    {
                        out.insert(id.name.as_str().to_string(), pf);
                    }
                }
            }
            Statement::BlockStatement(b) => collect_entry_vars_in_stmts(&b.body, path_param, out),
            Statement::IfStatement(ifs) => {
                collect_entry_vars_in_stmts(std::slice::from_ref(&ifs.consequent), path_param, out);
                if let Some(alt) = &ifs.alternate {
                    collect_entry_vars_in_stmts(std::slice::from_ref(alt), path_param, out);
                }
            }
            Statement::ForOfStatement(f) => collect_entry_vars_in_stmts(std::slice::from_ref(&f.body), path_param, out),
            Statement::ForStatement(f) => collect_entry_vars_in_stmts(std::slice::from_ref(&f.body), path_param, out),
            Statement::TryStatement(t) => collect_entry_vars_in_stmts(&t.block.body, path_param, out),
            _ => {}
        }
    }
}

fn expr_path_field_capture(expr: &Expression<'_>, path_param: &str, entry_vars: &BTreeMap<String, PathField>) -> Option<PathField> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => entry_vars.get(id.name.as_str()).cloned(),
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop
                    && let Some(k) = prop_key_name(&p.key)
                    && expr_captures_path(&p.value, path_param)
                {
                    return Some(PathField::Prop(k));
                }
            }
            None
        }
        Expression::ArrayExpression(arr) => {
            for (idx, el) in arr.elements.iter().enumerate() {
                if let Some(e) = el.as_expression()
                    && expr_captures_path(e, path_param)
                {
                    return Some(PathField::TupleIndex(idx));
                }
            }
            None
        }
        _ => None,
    }
}

fn expr_captures_path(expr: &Expression<'_>, path_param: &str) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => id.name.as_str() == path_param,
        Expression::ArrayExpression(arr) => arr.elements.iter().any(|el| match el {
            ArrayExpressionElement::SpreadElement(sp) => is_ident_named(&sp.argument, path_param),
            _ => false,
        }),
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
                && is_ident_named(&mem.object, path_param)
                && matches!(mem.property.name.as_str(), "slice" | "concat")
            {
                return true;
            }
            false
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Step C — Deferred Resolver Extractor & Cross-File Joining
// ---------------------------------------------------------------------------

fn analyze_resolver_fn<'a>(
    module: &'a ParsedModule<'a>,
    parsed: &'a BTreeMap<FileId, ParsedModule<'a>>,
    fv: &FnView<'a>,
) -> Option<ResolverCandidate> {
    let FnBodyRef::Stmts(stmts) = fv.body else {
        return None;
    };

    // Detect local `Object.create(null)` or `new Map(...)` variables inside this function.
    let mut null_proto_locals = module.null_proto_vars.clone();
    let mut map_locals = module.map_vars.clone();
    for stmt in stmts {
        if let Statement::VariableDeclaration(vd) = stmt {
            for d in &vd.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(init) = &d.init
                {
                    if is_object_create_null(unwrap_expr(init)) {
                        null_proto_locals.insert(id.name.as_str().to_string());
                    }
                    if is_new_map(unwrap_expr(init)) {
                        map_locals.insert(id.name.as_str().to_string());
                    }
                }
            }
        }
    }

    // Look for a loop iterating deferred entries: `for (const entry of deferreds)`,
    // `for (let i = 0; i < deferreds.length; i++)`, or `deferreds.forEach(entry => ...)`.
    let loops = find_deferred_loops(stmts);
    for (loop_span, entry_var, destructured_paths, body_stmts) in loops {
        if let Some(res) = analyze_resolver_loop_body(
            module,
            parsed,
            fv,
            loop_span,
            entry_var.as_deref(),
            &destructured_paths,
            body_stmts,
            &null_proto_locals,
            &map_locals,
        ) {
            return Some(res);
        }
    }

    None
}

type DeferredLoop<'a> = (Span, Option<String>, Vec<(String, PathField)>, Vec<&'a Statement<'a>>);

fn find_deferred_loops<'a>(stmts: &'a [Statement<'a>]) -> Vec<DeferredLoop<'a>> {
    let mut out = Vec::new();
    for stmt in stmts {
        match stmt {
            Statement::ForOfStatement(f) => {
                let mut entry_var = None;
                let mut destructured = Vec::new();
                if let ForStatementLeft::VariableDeclaration(vd) = &f.left
                    && let Some(d) = vd.declarations.first()
                {
                    match &d.id {
                        BindingPattern::BindingIdentifier(id) => {
                            entry_var = Some(id.name.as_str().to_string());
                        }
                        BindingPattern::ObjectPattern(obj) => {
                            for prop in &obj.properties {
                                if let Some(k) = prop_key_name(&prop.key)
                                    && let BindingPattern::BindingIdentifier(id) = &prop.value
                                {
                                    destructured.push((id.name.as_str().to_string(), PathField::Prop(k)));
                                }
                            }
                        }
                        _ => {}
                    }
                }
                out.push((f.span, entry_var, destructured, stmt_as_slice(&f.body)));
            }
            Statement::ForStatement(f) => {
                let body = stmt_as_slice(&f.body);
                let mut entry_var = None;
                for s in &body {
                    if let Statement::VariableDeclaration(vd) = s
                        && let Some(d) = vd.declarations.first()
                        && let BindingPattern::BindingIdentifier(id) = &d.id
                        && let Some(init) = &d.init
                        && matches!(unwrap_expr(init), Expression::ComputedMemberExpression(_))
                    {
                        entry_var = Some(id.name.as_str().to_string());
                        break;
                    }
                }
                if entry_var.is_some() {
                    out.push((f.span, entry_var, Vec::new(), body));
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::CallExpression(call) = unwrap_expr(&es.expression)
                    && let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
                    && mem.property.name.as_str() == "forEach"
                    && let Some(arg) = call.arguments.first().and_then(|a| a.as_expression())
                    && let Expression::ArrowFunctionExpression(arrow) = unwrap_expr(arg)
                    && let FnBodyRef::Stmts(body_stmts) = arrow_body(&arrow.body)
                    && let Some(p) = arrow.params.items.first()
                    && let BindingPattern::BindingIdentifier(id) = &p.pattern
                {
                    out.push((call.span, Some(id.name.as_str().to_string()), Vec::new(), body_stmts.iter().collect()));
                }
            }
            _ => {}
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn analyze_resolver_loop_body<'a>(
    module: &'a ParsedModule<'a>,
    parsed: &'a BTreeMap<FileId, ParsedModule<'a>>,
    fv: &FnView<'a>,
    loop_span: Span,
    entry_var: Option<&str>,
    destructured_paths: &[(String, PathField)],
    body_stmts: Vec<&'a Statement<'a>>,
    null_proto_locals: &BTreeSet<String>,
    map_locals: &BTreeSet<String>,
) -> Option<ResolverCandidate> {
    let mut path_vars: BTreeMap<String, (usize, Option<PathField>, Option<String>)> = BTreeMap::new();
    let mut root_prefix: Option<String> = None;
    let mut unknown_reasons: Vec<String> = Vec::new();

    for (var_name, pf) in destructured_paths {
        path_vars.insert(var_name.clone(), (0, Some(pf.clone()), None));
    }

    // Track `entry.<field>` reads, `.slice(k)` derivations, and `entry.<field>[0] === '<root>'`.
    for s in &body_stmts {
        if let Some(entry) = entry_var
            && root_prefix.is_none()
        {
            root_prefix = extract_entry_path_zero_literal(s, entry);
        }
        for (var_name, _) in destructured_paths {
            if root_prefix.is_none() {
                root_prefix = extract_path_zero_literal(std::slice::from_ref(*s), var_name);
            }
        }

        if let Statement::VariableDeclaration(vd) = s {
            for d in &vd.declarations {
                if let Some(init) = &d.init {
                    let inner = unwrap_expr(init);
                    match &d.id {
                        BindingPattern::BindingIdentifier(id) => {
                            if let Some((offset, pf, custom_err)) = classify_path_derivation(inner, entry_var, &path_vars) {
                                path_vars.insert(id.name.as_str().to_string(), (offset, pf, custom_err));
                            }
                        }
                        BindingPattern::ObjectPattern(obj) if entry_var.is_some_and(|ev| is_ident_named(inner, ev)) => {
                            for prop in &obj.properties {
                                if let Some(k) = prop_key_name(&prop.key)
                                    && let BindingPattern::BindingIdentifier(id) = &prop.value
                                {
                                    path_vars.insert(id.name.as_str().to_string(), (0, Some(PathField::Prop(k)), None));
                                }
                            }
                        }
                        // `const [, ...subPath] = entry.path`
                        BindingPattern::ArrayPattern(arr) => {
                            if let Some((base_off, pf, _)) = classify_path_derivation(inner, entry_var, &path_vars)
                                && let Some(rest) = &arr.rest
                                && let BindingPattern::BindingIdentifier(id) = &rest.argument
                            {
                                let skipped = arr.elements.len();
                                let err = if base_off + skipped > 1 {
                                    Some(format!("unsupported path slice offset {}", base_off + skipped))
                                } else {
                                    None
                                };
                                path_vars.insert(id.name.as_str().to_string(), (base_off + skipped, pf, err));
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    struct ChosenSetter {
        setter: SetterAnalysis,
        root_var: String,
        slice_offset: usize,
        path_field_used: Option<PathField>,
        custom_err: Option<String>,
        passes_expected: bool,
    }
    let mut chosen_setter: Option<ChosenSetter> = None;

    for s in &body_stmts {
        visit_calls_in_stmt(s, &mut |call| {
            if chosen_setter.is_some() {
                return;
            }
            if call.arguments.len() < 3 {
                return;
            }
            let (Some(a0), Some(a1)) = (call.arguments[0].as_expression(), call.arguments[1].as_expression()) else {
                return;
            };
            let Some((offset, pf, custom_err)) = classify_path_derivation(unwrap_expr(a1), entry_var, &path_vars) else {
                return;
            };
            let root_name = expr_ident_name(unwrap_expr(a0)).unwrap_or_default();
            let passes_expected =
                entry_var.is_some_and(|ev| call.arguments.get(3).and_then(|a| a.as_expression()).is_some_and(|e| is_ident_named(e, ev)));

            let setter_res = match resolve_callee(module, parsed, &call.callee) {
                ResolvedCallee::Local(smod, sfv) => analyze_setter_fn(smod, parsed, &sfv),
                ResolvedCallee::External(name) => {
                    SetterAnalysis::ExternalOrOpaque { name, site: module.site(call.span, "external path setter call") }
                }
                ResolvedCallee::Unknown => {
                    // Could be a method call like `root.set(...)` — handled separately; ignore unknown non-imported calls
                    // unless callee is a simple identifier not defined in scope.
                    if let Expression::Identifier(id) = unwrap_expr(&call.callee) {
                        SetterAnalysis::ExternalOrOpaque {
                            name: id.name.as_str().to_string(),
                            site: module.site(call.span, format!("unresolved setter `{}`", id.name)),
                        }
                    } else {
                        SetterAnalysis::NotASetter
                    }
                }
            };

            if !matches!(setter_res, SetterAnalysis::NotASetter) {
                chosen_setter = Some(ChosenSetter {
                    setter: setter_res,
                    root_var: root_name,
                    slice_offset: offset,
                    path_field_used: pf,
                    custom_err,
                    passes_expected,
                });
            }
        });
    }

    // Check for inline multi-segment setter loop inside the resolver body itself (or inline flat write).
    if chosen_setter.is_none() {
        let param_names: Vec<String> = fv
            .params
            .items
            .iter()
            .filter_map(|p| match &p.pattern {
                BindingPattern::BindingIdentifier(id) => Some(id.name.as_str().to_string()),
                _ => None,
            })
            .collect();
        let owned_stmts: Vec<&Statement<'a>> = body_stmts.clone();
        'outer: for (pvar, (offset, pf, custom_err)) in &path_vars {
            for rvar in &param_names {
                let analysis = analyze_inline_resolver_setter(module, parsed, &owned_stmts, rvar, pvar, entry_var, loop_span, &fv.name);
                if !matches!(analysis, SetterAnalysis::NotASetter) {
                    chosen_setter = Some(ChosenSetter {
                        setter: analysis,
                        root_var: rvar.clone(),
                        slice_offset: *offset,
                        path_field_used: pf.clone(),
                        custom_err: custom_err.clone(),
                        passes_expected: true,
                    });
                    break 'outer;
                }
            }
        }
    }

    let ChosenSetter { mut setter, root_var, slice_offset, path_field_used, custom_err, passes_expected } = chosen_setter?;
    if let Some(err) = custom_err {
        unknown_reasons.push(err);
    }

    // If the setter checks an expected placeholder parameter, only count it as active when the
    // resolver actually passes `entry` (or checks placeholder identity itself).
    if let SetterAnalysis::MultiSegment { ref mut model, .. } = setter
        && model.checks_expected_placeholder
        && !passes_expected
    {
        model.checks_expected_placeholder = false;
    }

    let checks_placeholder_identity =
        entry_var.is_some_and(|ev| resolver_checks_placeholder_identity(module, parsed, &body_stmts, &root_var, &path_vars, ev));

    let target_null_proto_or_map = null_proto_locals.contains(&root_var) || map_locals.contains(&root_var);

    Some(ResolverCandidate {
        file_id: module.file_id,
        name: fv.name.clone(),
        site: module.site(loop_span, format!("deferred resolver loop in `{}`", fv.name)),
        root_prefix,
        slice_offset,
        checks_placeholder_identity,
        setter,
        target_null_proto_or_map,
        path_field_used,
        unknown_reasons,
    })
}

#[allow(clippy::too_many_arguments)]
fn analyze_inline_resolver_setter<'a>(
    module: &'a ParsedModule<'a>,
    parsed: &'a BTreeMap<FileId, ParsedModule<'a>>,
    stmts: &[&'a Statement<'a>],
    root_name: &str,
    segs_name: &str,
    expected_name: Option<&str>,
    site_span: Span,
    fn_name: &str,
) -> SetterAnalysis {
    let mut local_sets = module.top_string_sets.clone();
    let mut cur_vars: BTreeSet<String> = BTreeSet::from([root_name.to_string()]);
    for s in stmts {
        if let Statement::VariableDeclaration(vd) = s {
            for d in &vd.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(init) = &d.init
                {
                    let inner = unwrap_expr(init);
                    if let Some(set) = extract_string_collection(inner) {
                        local_sets.insert(id.name.as_str().to_string(), set);
                    }
                    if is_ident_named(inner, root_name) {
                        cur_vars.insert(id.name.as_str().to_string());
                    }
                }
            }
        }
    }

    let mut hop_keys = KeyGuardBits::default();
    let mut final_keys = KeyGuardBits::default();
    let mut checks_own_hop = false;
    let mut checks_non_null_object = false;
    let mut checks_own_final = false;
    let mut checks_expected_placeholder = false;
    let mut found_loop = false;
    let mut found_final = false;
    let mut last_seg_vars = BTreeSet::new();

    for s in stmts {
        if let Statement::VariableDeclaration(vd) = s {
            for d in &vd.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(init) = &d.init
                    && expr_is_segment_access(unwrap_expr(init), segs_name)
                {
                    last_seg_vars.insert(id.name.as_str().to_string());
                }
            }
        }
        if let Some(info) = inspect_traversal_loop(module, parsed, s, &cur_vars, segs_name, None, expected_name, &local_sets) {
            found_loop = true;
            hop_keys.merge(info.hop_keys);
            final_keys.merge(info.final_keys);
            checks_own_hop |= info.checks_own_hop;
            checks_non_null_object |= info.checks_non_null_object;
            checks_own_final |= info.checks_own_final;
            checks_expected_placeholder |= info.checks_expected_placeholder;
            found_final |= info.wrote_final;
            continue;
        }
        if found_loop && !found_final {
            let mut f_guards = GuardScan::default();
            scan_guard_stmt(module, parsed, s, &cur_vars, segs_name, &last_seg_vars, expected_name, &local_sets, &mut f_guards);
            final_keys.merge(f_guards.keys);
            checks_own_final |= f_guards.checks_own;
            checks_non_null_object |= f_guards.checks_non_null_object;
            checks_expected_placeholder |= f_guards.checks_expected;
        }
        if stmt_has_final_write(s, &cur_vars, segs_name, &last_seg_vars, None, &mut checks_own_final) {
            found_final = true;
        }
    }

    if found_loop && found_final {
        return SetterAnalysis::MultiSegment {
            model: PathSetterModel {
                blocks_proto: hop_keys.proto,
                blocks_constructor: hop_keys.constructor,
                blocks_prototype: hop_keys.prototype,
                blocks_proto_final: final_keys.proto,
                blocks_constructor_final: final_keys.constructor,
                blocks_prototype_final: final_keys.prototype,
                checks_own_hop,
                checks_non_null_object,
                checks_own_final,
                checks_expected_placeholder,
            },
            site: module.site(site_span, format!("inline path setter in `{fn_name}`")),
            file_id: module.file_id,
            name: format!("{fn_name} (inline)"),
        };
    }

    // Inline single-segment flat write: `args[subPath[0]] = val` or `args[key] = val` (no loop).
    if !found_loop {
        for s in stmts {
            if let Statement::ExpressionStatement(es) = s
                && let Expression::AssignmentExpression(assign) = unwrap_expr(&es.expression)
                && let AssignmentTarget::ComputedMemberExpression(mem) = &assign.left
                && is_ident_in(&mem.object, &cur_vars)
            {
                return SetterAnalysis::SingleSegmentFlat { site: module.site(assign.span, format!("inline flat write in `{fn_name}`")) };
            }
            if let Statement::ExpressionStatement(es) = s
                && let Expression::CallExpression(call) = unwrap_expr(&es.expression)
                && let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
                && mem.property.name.as_str() == "set"
                && is_ident_in(&mem.object, &cur_vars)
            {
                return SetterAnalysis::MapTarget { site: module.site(call.span, format!("Map.set in `{fn_name}`")) };
            }
        }
    }

    SetterAnalysis::NotASetter
}

/// Checks whether the resolver loop walks own properties from `root` along `subPath` (inline or via
/// a resolved helper) and verifies identity `=== entry` / `!== entry` before writing.
fn resolver_checks_placeholder_identity<'a>(
    module: &'a ParsedModule<'a>,
    parsed: &'a BTreeMap<FileId, ParsedModule<'a>>,
    body_stmts: &[&'a Statement<'a>],
    root_var: &str,
    path_vars: &BTreeMap<String, (usize, Option<PathField>, Option<String>)>,
    entry_var: &str,
) -> bool {
    let mut own_walk_vars: BTreeSet<String> = BTreeSet::new();
    let mut cur_vars: BTreeSet<String> = BTreeSet::from([root_var.to_string()]);
    let mut saw_own_walk_loop = false;
    let mut saw_identity_check = false;

    for s in body_stmts {
        // Check `const slot = getOwnAtPath(root, subPath)` helper call or inline cursor `let slot = root`.
        if let Statement::VariableDeclaration(vd) = s {
            for d in &vd.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(init) = &d.init
                {
                    let inner = unwrap_expr(init);
                    if is_ident_named(inner, root_var) {
                        cur_vars.insert(id.name.as_str().to_string());
                    }
                    if let Expression::CallExpression(call) = inner
                        && call.arguments.len() >= 2
                        && call.arguments[0].as_expression().is_some_and(|e| is_ident_named(e, root_var))
                        && call.arguments[1]
                            .as_expression()
                            .is_some_and(|e| expr_ident_name(unwrap_expr(e)).is_some_and(|n| path_vars.contains_key(&n)))
                        && let ResolvedCallee::Local(_hmod, hfv) = resolve_callee(module, parsed, &call.callee)
                        && helper_walks_own_properties(&hfv)
                    {
                        own_walk_vars.insert(id.name.as_str().to_string());
                    }
                }
            }
        }

        // Check direct helper call `assertPlaceholderAtPath(root, subPath, entry)` / `verifyPlaceholder(...)`.
        visit_calls_in_stmt(s, &mut |call| {
            if call.arguments.len() >= 3
                && call.arguments[0].as_expression().is_some_and(|e| is_ident_named(e, root_var))
                && call.arguments[2].as_expression().is_some_and(|e| is_ident_named(e, entry_var))
                && let ResolvedCallee::Local(_hmod, hfv) = resolve_callee(module, parsed, &call.callee)
                && helper_verifies_own_placeholder(&hfv)
            {
                saw_own_walk_loop = true;
                saw_identity_check = true;
            }
        });

        // Inline own-property walk loop: `for (const seg of subPath) { if (!Object.hasOwn(slot, seg)) ...; slot = slot[seg] }`.
        for pvar in path_vars.keys() {
            if let Some(info) = inspect_traversal_loop(module, parsed, s, &cur_vars, pvar, None, Some(entry_var), &module.top_string_sets)
                && info.checks_own_hop
            {
                saw_own_walk_loop = true;
                own_walk_vars.extend(cur_vars.iter().cloned());
            }
        }

        // Identity check against `entry`: `if (slot !== entry) throw/continue`, `assert(slot === entry)`,
        // `if (cur[last] !== entry) throw`, or `if (getOwn(root, subPath) !== entry) throw`.
        if stmt_checks_identity_against_entry(module, parsed, s, &own_walk_vars, &cur_vars, root_var, path_vars, entry_var) {
            saw_identity_check = true;
        }
    }

    saw_identity_check && (saw_own_walk_loop || !own_walk_vars.is_empty())
}

#[allow(clippy::too_many_arguments)]
fn stmt_checks_identity_against_entry<'a>(
    module: &'a ParsedModule<'a>,
    parsed: &'a BTreeMap<FileId, ParsedModule<'a>>,
    stmt: &'a Statement<'a>,
    own_walk_vars: &BTreeSet<String>,
    cur_vars: &BTreeSet<String>,
    root_var: &str,
    path_vars: &BTreeMap<String, (usize, Option<PathField>, Option<String>)>,
    entry_var: &str,
) -> bool {
    let check_cond = |cond: &'a Expression<'a>| -> bool {
        expr_compares_slot_with_entry(module, parsed, cond, own_walk_vars, cur_vars, root_var, path_vars, entry_var)
    };
    match stmt {
        Statement::IfStatement(ifs) if stmt_always_exits(&ifs.consequent) => check_cond(&ifs.test),
        Statement::IfStatement(ifs) if ifs.alternate.as_ref().is_some_and(|a| stmt_always_exits(a)) => check_cond(&ifs.test),
        Statement::ExpressionStatement(es) => {
            if let Expression::CallExpression(call) = unwrap_expr(&es.expression)
                && is_assertion_call(call)
                && let Some(arg) = call.arguments.first().and_then(|a| a.as_expression())
            {
                return check_cond(arg);
            }
            false
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn expr_compares_slot_with_entry<'a>(
    module: &'a ParsedModule<'a>,
    parsed: &'a BTreeMap<FileId, ParsedModule<'a>>,
    expr: &'a Expression<'a>,
    own_walk_vars: &BTreeSet<String>,
    cur_vars: &BTreeSet<String>,
    root_var: &str,
    path_vars: &BTreeMap<String, (usize, Option<PathField>, Option<String>)>,
    entry_var: &str,
) -> bool {
    match unwrap_expr(expr) {
        Expression::LogicalExpression(log) => {
            expr_compares_slot_with_entry(module, parsed, &log.left, own_walk_vars, cur_vars, root_var, path_vars, entry_var)
                || expr_compares_slot_with_entry(module, parsed, &log.right, own_walk_vars, cur_vars, root_var, path_vars, entry_var)
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            expr_compares_slot_with_entry(module, parsed, &u.argument, own_walk_vars, cur_vars, root_var, path_vars, entry_var)
        }
        Expression::BinaryExpression(bin)
            if matches!(
                bin.operator,
                BinaryOperator::StrictEquality | BinaryOperator::StrictInequality | BinaryOperator::Equality | BinaryOperator::Inequality
            ) =>
        {
            let side_matches = |slot_expr: &'a Expression<'a>, other: &'a Expression<'a>| -> bool {
                if !is_ident_named(other, entry_var) {
                    return false;
                }
                let s = unwrap_expr(slot_expr);
                if is_ident_in(s, own_walk_vars) {
                    return true;
                }
                if let Expression::ComputedMemberExpression(mem) = s
                    && is_ident_in(&mem.object, cur_vars)
                {
                    return true;
                }
                if let Expression::CallExpression(call) = s
                    && call.arguments.len() >= 2
                    && call.arguments[0].as_expression().is_some_and(|e| is_ident_named(e, root_var))
                    && call.arguments[1]
                        .as_expression()
                        .is_some_and(|e| expr_ident_name(unwrap_expr(e)).is_some_and(|n| path_vars.contains_key(&n)))
                    && let ResolvedCallee::Local(_hmod, hfv) = resolve_callee(module, parsed, &call.callee)
                    && helper_walks_own_properties(&hfv)
                {
                    return true;
                }
                false
            };
            side_matches(&bin.left, &bin.right) || side_matches(&bin.right, &bin.left)
        }
        Expression::CallExpression(call) => {
            if is_object_is_call(call) && call.arguments.len() == 2 {
                let (Some(a0), Some(a1)) = (call.arguments[0].as_expression(), call.arguments[1].as_expression()) else {
                    return false;
                };
                return (is_ident_named(a0, entry_var) && is_ident_in(a1, own_walk_vars))
                    || (is_ident_named(a1, entry_var) && is_ident_in(a0, own_walk_vars));
            }
            false
        }
        _ => false,
    }
}

fn helper_walks_own_properties(fv: &FnView<'_>) -> bool {
    let FnBodyRef::Stmts(stmts) = fv.body else { return false };
    let mut has_own = false;
    visit_calls_in_stmts(stmts, &mut |call| {
        if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
            && matches!(mem.property.name.as_str(), "hasOwn" | "hasOwnProperty" | "call")
        {
            if mem.property.name.as_str() == "call" {
                if matches!(unwrap_expr(&mem.object), Expression::StaticMemberExpression(m) if m.property.name.as_str() == "hasOwnProperty")
                    || matches!(unwrap_expr(&mem.object), Expression::Identifier(id) if matches!(id.name.as_str(), "hasOwnProperty" | "hasOwn"))
                {
                    has_own = true;
                }
            } else {
                has_own = true;
            }
        }
    });
    has_own
}

fn helper_verifies_own_placeholder(fv: &FnView<'_>) -> bool {
    if fv.params.items.len() < 3 {
        return false;
    }
    let BindingPattern::BindingIdentifier(expected_id) = &fv.params.items[2].pattern else {
        return false;
    };
    let FnBodyRef::Stmts(stmts) = fv.body else { return false };
    helper_walks_own_properties(fv) && stmts_mention_ident(stmts, expected_id.name.as_str())
}

fn classify_path_derivation(
    expr: &Expression<'_>,
    entry_var: Option<&str>,
    path_vars: &BTreeMap<String, (usize, Option<PathField>, Option<String>)>,
) -> Option<(usize, Option<PathField>, Option<String>)> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => path_vars.get(id.name.as_str()).cloned(),
        Expression::StaticMemberExpression(mem) => {
            if entry_var.is_some_and(|ev| is_ident_named(&mem.object, ev)) {
                return Some((0, Some(PathField::Prop(mem.property.name.as_str().to_string())), None));
            }
            None
        }
        Expression::ComputedMemberExpression(mem) => {
            if entry_var.is_some_and(|ev| is_ident_named(&mem.object, ev))
                && let Expression::NumericLiteral(n) = unwrap_expr(&mem.expression)
            {
                return Some((0, Some(PathField::TupleIndex(n.value as usize)), None));
            }
            None
        }
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) {
                let method = mem.property.name.as_str();
                if let Some((base_off, pf, prev_err)) = classify_path_derivation(&mem.object, entry_var, path_vars) {
                    if method == "slice" {
                        if let Some(arg) = call.arguments.first().and_then(|a| a.as_expression()) {
                            if let Expression::NumericLiteral(n) = unwrap_expr(arg)
                                && n.value.fract() == 0.0
                                && n.value >= 0.0
                            {
                                let k = n.value as usize;
                                let total = base_off + k;
                                let err = prev_err
                                    .or_else(|| if total > 1 { Some(format!("unsupported path slice offset `{total}`")) } else { None });
                                return Some((total, pf, err));
                            }
                            return Some((base_off, pf, Some("non-constant path slice offset".to_string())));
                        }
                        return Some((base_off, pf, prev_err));
                    }
                    // Unrecognized custom path transform (`entry.path.map(...)`, `.filter(...)`, etc.)
                    return Some((base_off, pf, Some(format!("unrecognized custom path transform `.{method}(...)`"))));
                }
            }
            // Custom transform call `normalizePath(entry.path)`
            if let Some(arg) = call.arguments.first().and_then(|a| a.as_expression())
                && let Some((base_off, pf, _)) = classify_path_derivation(arg, entry_var, path_vars)
            {
                return Some((base_off, pf, Some("unrecognized custom path transform helper".to_string())));
            }
            None
        }
        _ => None,
    }
}

fn find_matching_resolver<'a>(
    rev: &ReviverCandidate,
    rev_fid: FileId,
    resolvers_by_file: &'a BTreeMap<FileId, Vec<ResolverCandidate>>,
    parsed: &BTreeMap<FileId, ParsedModule<'_>>,
    importers_of: &BTreeMap<FileId, Vec<FileId>>,
) -> Option<&'a ResolverCandidate> {
    let matches_field = |res: &ResolverCandidate| -> bool {
        match (&rev.path_field, &res.path_field_used) {
            (Some(PathField::Prop(a)), Some(PathField::Prop(b))) => a == b,
            (Some(PathField::TupleIndex(a)), Some(PathField::TupleIndex(b))) => a == b,
            _ => true,
        }
    };

    // 1. Same function or same file (most common).
    if let Some(list) = resolvers_by_file.get(&rev_fid) {
        if let Some(exact) = list.iter().find(|r| r.name == rev.factory_name && matches_field(r)) {
            return Some(exact);
        }
        if let Some(by_field) = list.iter().find(|r| matches_field(r)) {
            return Some(by_field);
        }
    }

    // 2. Files importing `rev_fid` or imported by `rev_fid`.
    let mut candidate_files: Vec<FileId> = Vec::new();
    if let Some(imps) = importers_of.get(&rev_fid) {
        candidate_files.extend(imps.iter().copied());
    }
    if let Some(rmod) = parsed.get(&rev_fid) {
        for target in rmod.imports.values() {
            match target {
                ImportTarget::Resolved { file_id, .. } | ImportTarget::Namespace { file_id } => {
                    candidate_files.push(*file_id);
                }
                ImportTarget::Unresolved => {}
            }
        }
    }
    for fid in candidate_files {
        if let Some(list) = resolvers_by_file.get(&fid)
            && let Some(r) = list.iter().find(|r| matches_field(r))
        {
            return Some(r);
        }
    }
    None
}

/// Checks if a caller in the same file or importing files passes an `Object.create(null)` or
/// `new Map()` variable as the first argument to `resolver_name`.
fn caller_passes_null_proto_or_map(
    res_mod: &ParsedModule<'_>,
    resolver_name: &str,
    parsed: &BTreeMap<FileId, ParsedModule<'_>>,
    importers_of: &BTreeMap<FileId, Vec<FileId>>,
) -> bool {
    let mut check_fids = vec![res_mod.file_id];
    if let Some(imps) = importers_of.get(&res_mod.file_id) {
        check_fids.extend(imps.iter().copied());
    }
    for fid in check_fids {
        let Some(m) = parsed.get(&fid) else { continue };
        for fv in &m.all_fns {
            let FnBodyRef::Stmts(stmts) = fv.body else { continue };
            let mut null_vars = m.null_proto_vars.clone();
            let mut map_vars = m.map_vars.clone();
            for s in stmts {
                if let Statement::VariableDeclaration(vd) = s {
                    for d in &vd.declarations {
                        if let BindingPattern::BindingIdentifier(id) = &d.id
                            && let Some(init) = &d.init
                        {
                            if is_object_create_null(unwrap_expr(init)) {
                                null_vars.insert(id.name.as_str().to_string());
                            }
                            if is_new_map(unwrap_expr(init)) {
                                map_vars.insert(id.name.as_str().to_string());
                            }
                        }
                    }
                }
            }
            let mut matched = false;
            visit_calls_in_stmts(stmts, &mut |call| {
                if is_ident_named(&call.callee, resolver_name)
                    && let Some(a0) = call.arguments.first().and_then(|a| a.as_expression())
                {
                    let inner = unwrap_expr(a0);
                    if is_object_create_null(inner) || is_new_map(inner) || is_ident_in(inner, &null_vars) || is_ident_in(inner, &map_vars)
                    {
                        matched = true;
                    }
                }
            });
            if matched {
                return true;
            }
        }
    }
    false
}

// ---------------------------------------------------------------------------
// Low-Level Oxc AST Helpers
// ---------------------------------------------------------------------------

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(a) => expr = &a.expression,
            Expression::TSSatisfiesExpression(s) => expr = &s.expression,
            Expression::TSTypeAssertion(t) => expr = &t.expression,
            Expression::TSNonNullExpression(n) => expr = &n.expression,
            Expression::TSInstantiationExpression(i) => expr = &i.expression,
            _ => return expr,
        }
    }
}

fn stmt_as_slice<'a>(stmt: &'a Statement<'a>) -> Vec<&'a Statement<'a>> {
    match stmt {
        Statement::BlockStatement(b) => b.body.iter().collect(),
        other => vec![other],
    }
}

fn prop_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(ToString::to_string),
        _ => None,
    }
}

fn string_lit<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => s.value.as_str(),
        Expression::TemplateLiteral(t) if t.expressions.is_empty() => {
            t.quasis.first().and_then(|q| q.value.cooked.as_ref()).and_then(|c| c.as_str())
        }
        _ => None,
    }
}

fn expr_ident_name(expr: &Expression<'_>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => Some(id.name.as_str().to_string()),
        _ => None,
    }
}

fn is_ident_named(expr: &Expression<'_>, name: &str) -> bool {
    matches!(unwrap_expr(expr), Expression::Identifier(id) if id.name.as_str() == name)
}

fn is_ident_in(expr: &Expression<'_>, set: &BTreeSet<String>) -> bool {
    matches!(unwrap_expr(expr), Expression::Identifier(id) if set.contains(id.name.as_str()))
}

fn is_seg_expr(expr: &Expression<'_>, segs_name: &str, seg_vars: &BTreeSet<String>) -> bool {
    let inner = unwrap_expr(expr);
    if is_ident_in(inner, seg_vars) {
        return true;
    }
    expr_is_segment_access(inner, segs_name)
}

fn expr_is_segment_access(expr: &Expression<'_>, segs_name: &str) -> bool {
    match unwrap_expr(expr) {
        Expression::ComputedMemberExpression(mem) => is_ident_named(&mem.object, segs_name),
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
                && is_ident_named(&mem.object, segs_name)
                && mem.property.name.as_str() == "at"
            {
                return true;
            }
            false
        }
        _ => false,
    }
}

fn seg_compared_to_string<'a>(
    left: &'a Expression<'a>,
    right: &'a Expression<'a>,
    segs_name: &str,
    seg_vars: &BTreeSet<String>,
) -> Option<&'a str> {
    if is_seg_expr(left, segs_name, seg_vars)
        && let Some(lit) = string_lit(right)
    {
        return Some(lit);
    }
    if is_seg_expr(right, segs_name, seg_vars)
        && let Some(lit) = string_lit(left)
    {
        return Some(lit);
    }
    None
}

fn is_null_check(left: &Expression<'_>, right: &Expression<'_>, cur_vars: &BTreeSet<String>) -> bool {
    let is_nullish = |e: &Expression<'_>| -> bool {
        matches!(unwrap_expr(e), Expression::NullLiteral(_))
            || matches!(unwrap_expr(e), Expression::Identifier(id) if id.name.as_str() == "undefined")
    };
    (is_ident_in(left, cur_vars) && is_nullish(right)) || (is_ident_in(right, cur_vars) && is_nullish(left))
}

fn is_typeof_object_check(left: &Expression<'_>, right: &Expression<'_>, cur_vars: &BTreeSet<String>) -> bool {
    let is_typeof_cur = |e: &Expression<'_>| -> bool {
        matches!(unwrap_expr(e), Expression::UnaryExpression(u) if u.operator == UnaryOperator::Typeof && is_ident_in(&u.argument, cur_vars))
    };
    (is_typeof_cur(left) && string_lit(right) == Some("object")) || (is_typeof_cur(right) && string_lit(left) == Some("object"))
}

fn expr_mentions_typeof_object(expr: &Expression<'_>, cur_vars: &BTreeSet<String>) -> bool {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) => is_typeof_object_check(&b.left, &b.right, cur_vars),
        Expression::LogicalExpression(l) => {
            expr_mentions_typeof_object(&l.left, cur_vars) || expr_mentions_typeof_object(&l.right, cur_vars)
        }
        _ => false,
    }
}

fn expr_mentions_null_check(expr: &Expression<'_>, cur_vars: &BTreeSet<String>) -> bool {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) => is_null_check(&b.left, &b.right, cur_vars),
        Expression::LogicalExpression(l) => expr_mentions_null_check(&l.left, cur_vars) || expr_mentions_null_check(&l.right, cur_vars),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => is_ident_in(&u.argument, cur_vars),
        Expression::Identifier(id) => cur_vars.contains(id.name.as_str()),
        _ => false,
    }
}

fn is_slot_compared_to_expected(left: &Expression<'_>, right: &Expression<'_>, cur_vars: &BTreeSet<String>, expected: &str) -> bool {
    let is_cur_slot = |e: &Expression<'_>| -> bool {
        matches!(unwrap_expr(e), Expression::ComputedMemberExpression(m) if is_ident_in(&m.object, cur_vars))
    };
    (is_cur_slot(left) && is_ident_named(right, expected)) || (is_cur_slot(right) && is_ident_named(left, expected))
}

fn is_object_is_expected(call: &CallExpression<'_>, cur_vars: &BTreeSet<String>, expected: &str) -> bool {
    if !is_object_is_call(call) || call.arguments.len() != 2 {
        return false;
    }
    let (Some(a0), Some(a1)) = (call.arguments[0].as_expression(), call.arguments[1].as_expression()) else {
        return false;
    };
    is_slot_compared_to_expected(a0, a1, cur_vars, expected)
}

fn is_object_is_call(call: &CallExpression<'_>) -> bool {
    matches!(
        unwrap_expr(&call.callee),
        Expression::StaticMemberExpression(m) if is_ident_named(&m.object, "Object") && m.property.name.as_str() == "is"
    )
}

fn is_object_define_property(call: &CallExpression<'_>) -> bool {
    matches!(
        unwrap_expr(&call.callee),
        Expression::StaticMemberExpression(m) if is_ident_named(&m.object, "Object") && m.property.name.as_str() == "defineProperty"
    )
}

fn is_object_create_null(expr: &Expression<'_>) -> bool {
    let Expression::CallExpression(call) = unwrap_expr(expr) else {
        return false;
    };
    matches!(
        unwrap_expr(&call.callee),
        Expression::StaticMemberExpression(m) if is_ident_named(&m.object, "Object") && m.property.name.as_str() == "create"
    ) && call.arguments.first().and_then(|a| a.as_expression()).is_some_and(|e| matches!(unwrap_expr(e), Expression::NullLiteral(_)))
}

fn is_new_map(expr: &Expression<'_>) -> bool {
    matches!(unwrap_expr(expr), Expression::NewExpression(n) if is_ident_named(&n.callee, "Map"))
}

fn is_json_parse_call(call: &CallExpression<'_>) -> bool {
    matches!(
        unwrap_expr(&call.callee),
        Expression::StaticMemberExpression(m) if is_ident_named(&m.object, "JSON") && m.property.name.as_str() == "parse"
    )
}

fn is_assertion_call(call: &CallExpression<'_>) -> bool {
    match unwrap_expr(&call.callee) {
        Expression::Identifier(id) => {
            let n = id.name.as_str().to_ascii_lowercase();
            n.starts_with("assert") || n.starts_with("invariant") || n.starts_with("ensure")
        }
        Expression::StaticMemberExpression(m) => {
            let n = m.property.name.as_str().to_ascii_lowercase();
            n.starts_with("assert") || n == "ok"
        }
        _ => false,
    }
}

fn stmt_always_exits(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ThrowStatement(_) | Statement::ReturnStatement(_) | Statement::ContinueStatement(_) | Statement::BreakStatement(_) => {
            true
        }
        Statement::BlockStatement(b) => b.body.iter().any(stmt_always_exits),
        _ => false,
    }
}

fn extract_string_collection(expr: &Expression<'_>) -> Option<BTreeSet<String>> {
    match unwrap_expr(expr) {
        Expression::ArrayExpression(arr) => {
            let mut out = BTreeSet::new();
            for el in &arr.elements {
                if let Some(e) = el.as_expression()
                    && let Some(s) = string_lit(e)
                {
                    out.insert(s.to_string());
                }
            }
            if out.is_empty() { None } else { Some(out) }
        }
        Expression::NewExpression(n) if is_ident_named(&n.callee, "Set") => {
            n.arguments.first().and_then(|a| a.as_expression()).and_then(extract_string_collection)
        }
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && is_ident_named(&m.object, "Object")
                && m.property.name.as_str() == "freeze"
            {
                return call.arguments.first().and_then(|a| a.as_expression()).and_then(extract_string_collection);
            }
            None
        }
        Expression::ObjectExpression(obj) => {
            let mut out = BTreeSet::new();
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop
                    && let Some(k) = prop_key_name(&p.key)
                {
                    out.insert(k);
                }
            }
            if out.is_empty() { None } else { Some(out) }
        }
        _ => None,
    }
}

fn stmts_use_string_discriminator(stmts: &[Statement<'_>], param: &str) -> bool {
    let mut found = false;
    visit_calls_in_stmts(stmts, &mut |call| {
        if found {
            return;
        }
        if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) {
            let method = mem.property.name.as_str();
            let direct_str = is_ident_named(&mem.object, param)
                && matches!(method, "startsWith" | "slice" | "substring" | "substr" | "match" | "indexOf" | "endsWith");
            let regex_test = matches!(method, "test" | "exec")
                && call.arguments.first().and_then(|a| a.as_expression()).is_some_and(|e| is_ident_named(e, param));
            if direct_str || regex_test {
                found = true;
            }
        }
    });
    found
}

fn stmts_call_ident_on_derived(stmts: &[Statement<'_>], callee_name: &str, source_var: &str) -> bool {
    let mut derived = BTreeSet::from([source_var.to_string()]);
    collect_derived_string_vars(stmts, &mut derived);
    let mut found = false;
    visit_calls_in_stmts(stmts, &mut |call| {
        if is_ident_named(&call.callee, callee_name)
            && call.arguments.first().and_then(|a| a.as_expression()).is_some_and(|e| expr_derived_from_any(e, &derived))
        {
            found = true;
        }
    });
    found
}

fn collect_derived_string_vars(stmts: &[Statement<'_>], derived: &mut BTreeSet<String>) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let BindingPattern::BindingIdentifier(id) = &d.id
                        && let Some(init) = &d.init
                        && expr_derived_from_any(init, derived)
                    {
                        derived.insert(id.name.as_str().to_string());
                    }
                }
            }
            Statement::BlockStatement(b) => collect_derived_string_vars(&b.body, derived),
            Statement::ForOfStatement(f) => collect_derived_string_vars(std::slice::from_ref(&f.body), derived),
            Statement::ForStatement(f) => collect_derived_string_vars(std::slice::from_ref(&f.body), derived),
            Statement::IfStatement(ifs) => {
                collect_derived_string_vars(std::slice::from_ref(&ifs.consequent), derived);
                if let Some(alt) = &ifs.alternate {
                    collect_derived_string_vars(std::slice::from_ref(alt), derived);
                }
            }
            Statement::TryStatement(t) => collect_derived_string_vars(&t.block.body, derived),
            _ => {}
        }
    }
}

fn expr_derived_from_any(expr: &Expression<'_>, vars: &BTreeSet<String>) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => vars.contains(id.name.as_str()),
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
                && expr_derived_from_any(&mem.object, vars)
            {
                return true;
            }
            call.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_derived_from_any(e, vars)))
        }
        Expression::ComputedMemberExpression(mem) => expr_derived_from_any(&mem.object, vars),
        Expression::TemplateLiteral(t) => t.expressions.iter().any(|e| expr_derived_from_any(e, vars)),
        Expression::BinaryExpression(b) => expr_derived_from_any(&b.left, vars) || expr_derived_from_any(&b.right, vars),
        _ => false,
    }
}

fn extract_path_zero_literal(stmts: &[Statement<'_>], path_var: &str) -> Option<String> {
    let mut found: Option<String> = None;
    for stmt in stmts {
        if found.is_some() {
            break;
        }
        match stmt {
            Statement::IfStatement(ifs) => {
                found = extract_index_zero_cmp(&ifs.test, path_var);
                if found.is_none() {
                    found = extract_path_zero_literal(std::slice::from_ref(&ifs.consequent), path_var);
                }
                if found.is_none()
                    && let Some(alt) = &ifs.alternate
                {
                    found = extract_path_zero_literal(std::slice::from_ref(alt), path_var);
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::CallExpression(call) = unwrap_expr(&es.expression)
                    && let Some(first) = call.arguments.first().and_then(|a| a.as_expression())
                {
                    found = extract_index_zero_cmp(first, path_var);
                }
            }
            Statement::BlockStatement(b) => found = extract_path_zero_literal(&b.body, path_var),
            Statement::ForOfStatement(f) => found = extract_path_zero_literal(std::slice::from_ref(&f.body), path_var),
            Statement::ForStatement(f) => found = extract_path_zero_literal(std::slice::from_ref(&f.body), path_var),
            Statement::TryStatement(t) => found = extract_path_zero_literal(&t.block.body, path_var),
            _ => {}
        }
    }
    found
}

fn extract_index_zero_cmp(expr: &Expression<'_>, path_var: &str) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(bin)
            if matches!(
                bin.operator,
                BinaryOperator::StrictEquality | BinaryOperator::Equality | BinaryOperator::StrictInequality | BinaryOperator::Inequality
            ) =>
        {
            if is_ident_index_zero(&bin.left, path_var)
                && let Some(lit) = string_lit(&bin.right)
            {
                return Some(lit.to_string());
            }
            if is_ident_index_zero(&bin.right, path_var)
                && let Some(lit) = string_lit(&bin.left)
            {
                return Some(lit.to_string());
            }
            None
        }
        Expression::LogicalExpression(l) => {
            extract_index_zero_cmp(&l.left, path_var).or_else(|| extract_index_zero_cmp(&l.right, path_var))
        }
        _ => None,
    }
}

fn is_ident_index_zero(expr: &Expression<'_>, var_name: &str) -> bool {
    matches!(
        unwrap_expr(expr),
        Expression::ComputedMemberExpression(m)
            if is_ident_named(&m.object, var_name)
                && matches!(unwrap_expr(&m.expression), Expression::NumericLiteral(n) if n.value == 0.0)
    )
}

fn extract_entry_path_zero_literal(stmt: &Statement<'_>, entry_var: &str) -> Option<String> {
    let check_bin = |expr: &Expression<'_>| -> Option<String> {
        let Expression::BinaryExpression(bin) = unwrap_expr(expr) else {
            return None;
        };
        let is_entry_prop_zero = |e: &Expression<'_>| -> bool {
            matches!(
                unwrap_expr(e),
                Expression::ComputedMemberExpression(m)
                    if matches!(unwrap_expr(&m.expression), Expression::NumericLiteral(n) if n.value == 0.0)
                        && matches!(unwrap_expr(&m.object), Expression::StaticMemberExpression(sm) if is_ident_named(&sm.object, entry_var))
            )
        };
        if is_entry_prop_zero(&bin.left)
            && let Some(lit) = string_lit(&bin.right)
        {
            return Some(lit.to_string());
        }
        if is_entry_prop_zero(&bin.right)
            && let Some(lit) = string_lit(&bin.left)
        {
            return Some(lit.to_string());
        }
        None
    };

    match stmt {
        Statement::IfStatement(ifs) => check_bin(&ifs.test),
        Statement::ExpressionStatement(es) => {
            if let Expression::CallExpression(call) = unwrap_expr(&es.expression)
                && let Some(first) = call.arguments.first().and_then(|a| a.as_expression())
            {
                return check_bin(first);
            }
            None
        }
        _ => None,
    }
}

fn expr_mentions_ident(expr: &Expression<'_>, name: &str) -> bool {
    let set = BTreeSet::from([name.to_string()]);
    expr_mentions_any_ident(expr, &set)
}

fn expr_mentions_any_ident(expr: &Expression<'_>, names: &BTreeSet<String>) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => names.contains(id.name.as_str()),
        Expression::BinaryExpression(b) => expr_mentions_any_ident(&b.left, names) || expr_mentions_any_ident(&b.right, names),
        Expression::LogicalExpression(l) => expr_mentions_any_ident(&l.left, names) || expr_mentions_any_ident(&l.right, names),
        Expression::UnaryExpression(u) => expr_mentions_any_ident(&u.argument, names),
        Expression::StaticMemberExpression(m) => expr_mentions_any_ident(&m.object, names),
        Expression::ComputedMemberExpression(m) => {
            expr_mentions_any_ident(&m.object, names) || expr_mentions_any_ident(&m.expression, names)
        }
        Expression::CallExpression(c) => {
            expr_mentions_any_ident(&c.callee, names)
                || c.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_mentions_any_ident(e, names)))
        }
        Expression::ConditionalExpression(c) => {
            expr_mentions_any_ident(&c.test, names)
                || expr_mentions_any_ident(&c.consequent, names)
                || expr_mentions_any_ident(&c.alternate, names)
        }
        _ => false,
    }
}

fn stmts_mention_ident(stmts: &[Statement<'_>], name: &str) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) if expr_mentions_ident(&es.expression, name) => return true,
            Statement::ReturnStatement(r) if r.argument.as_ref().is_some_and(|a| expr_mentions_ident(a, name)) => return true,
            Statement::IfStatement(ifs) => {
                if expr_mentions_ident(&ifs.test, name)
                    || stmts_mention_ident(std::slice::from_ref(&ifs.consequent), name)
                    || ifs.alternate.as_ref().is_some_and(|a| stmts_mention_ident(std::slice::from_ref(a), name))
                {
                    return true;
                }
            }
            Statement::BlockStatement(b) if stmts_mention_ident(&b.body, name) => return true,
            Statement::VariableDeclaration(vd)
                if vd.declarations.iter().any(|d| d.init.as_ref().is_some_and(|i| expr_mentions_ident(i, name))) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn visit_calls_in_stmts<'a>(stmts: &'a [Statement<'a>], f: &mut impl FnMut(&'a CallExpression<'a>)) {
    for stmt in stmts {
        visit_calls_in_stmt(stmt, f);
    }
}

fn visit_calls_in_stmt<'a>(stmt: &'a Statement<'a>, f: &mut impl FnMut(&'a CallExpression<'a>)) {
    match stmt {
        Statement::ExpressionStatement(es) => visit_calls_in_expr(&es.expression, f),
        Statement::VariableDeclaration(vd) => visit_calls_in_var_decl(vd, f),
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                visit_calls_in_expr(arg, f);
            }
        }
        Statement::ThrowStatement(t) => visit_calls_in_expr(&t.argument, f),
        Statement::BlockStatement(b) => visit_calls_in_stmts(&b.body, f),
        Statement::IfStatement(ifs) => {
            visit_calls_in_expr(&ifs.test, f);
            visit_calls_in_stmt(&ifs.consequent, f);
            if let Some(alt) = &ifs.alternate {
                visit_calls_in_stmt(alt, f);
            }
        }
        Statement::ForOfStatement(fl) => {
            visit_calls_in_expr(&fl.right, f);
            visit_calls_in_stmt(&fl.body, f);
        }
        Statement::ForStatement(fl) => {
            if let Some(ForStatementInit::VariableDeclaration(vd)) = &fl.init {
                visit_calls_in_var_decl(vd, f);
            }
            if let Some(test) = &fl.test {
                visit_calls_in_expr(test, f);
            }
            visit_calls_in_stmt(&fl.body, f);
        }
        Statement::WhileStatement(w) => {
            visit_calls_in_expr(&w.test, f);
            visit_calls_in_stmt(&w.body, f);
        }
        Statement::TryStatement(t) => {
            visit_calls_in_stmts(&t.block.body, f);
            if let Some(h) = &t.handler {
                visit_calls_in_stmts(&h.body.body, f);
            }
            if let Some(fin) = &t.finalizer {
                visit_calls_in_stmts(&fin.body, f);
            }
        }
        Statement::SwitchStatement(sw) => {
            visit_calls_in_expr(&sw.discriminant, f);
            for case in &sw.cases {
                visit_calls_in_stmts(&case.consequent, f);
            }
        }
        _ => {}
    }
}

fn visit_calls_in_var_decl<'a>(vd: &'a VariableDeclaration<'a>, f: &mut impl FnMut(&'a CallExpression<'a>)) {
    for d in &vd.declarations {
        if let Some(init) = &d.init {
            visit_calls_in_expr(init, f);
        }
    }
}

fn visit_calls_in_expr<'a>(expr: &'a Expression<'a>, f: &mut impl FnMut(&'a CallExpression<'a>)) {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            f(call);
            visit_calls_in_expr(&call.callee, f);
            for arg in &call.arguments {
                match arg {
                    Argument::SpreadElement(sp) => visit_calls_in_expr(&sp.argument, f),
                    _ => {
                        if let Some(e) = arg.as_expression() {
                            visit_calls_in_expr(e, f);
                        }
                    }
                }
            }
        }
        Expression::NewExpression(n) => {
            for arg in &n.arguments {
                if let Some(e) = arg.as_expression() {
                    visit_calls_in_expr(e, f);
                }
            }
        }
        Expression::BinaryExpression(b) => {
            visit_calls_in_expr(&b.left, f);
            visit_calls_in_expr(&b.right, f);
        }
        Expression::LogicalExpression(l) => {
            visit_calls_in_expr(&l.left, f);
            visit_calls_in_expr(&l.right, f);
        }
        Expression::UnaryExpression(u) => visit_calls_in_expr(&u.argument, f),
        Expression::ConditionalExpression(c) => {
            visit_calls_in_expr(&c.test, f);
            visit_calls_in_expr(&c.consequent, f);
            visit_calls_in_expr(&c.alternate, f);
        }
        Expression::AssignmentExpression(a) => visit_calls_in_expr(&a.right, f),
        Expression::StaticMemberExpression(m) => visit_calls_in_expr(&m.object, f),
        Expression::ComputedMemberExpression(m) => {
            visit_calls_in_expr(&m.object, f);
            visit_calls_in_expr(&m.expression, f);
        }
        Expression::ArrayExpression(arr) => {
            for el in &arr.elements {
                if let Some(e) = el.as_expression() {
                    visit_calls_in_expr(e, f);
                }
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop {
                    visit_calls_in_expr(&p.value, f);
                }
            }
        }
        Expression::TemplateLiteral(t) => {
            for e in &t.expressions {
                visit_calls_in_expr(e, f);
            }
        }
        Expression::AwaitExpression(a) => visit_calls_in_expr(&a.argument, f),
        Expression::SequenceExpression(seq) => {
            for e in &seq.expressions {
                visit_calls_in_expr(e, f);
            }
        }
        Expression::ChainExpression(ch) => match &ch.expression {
            oxc_ast::ast::ChainElement::CallExpression(call) => {
                f(call);
                visit_calls_in_expr(&call.callee, f);
                for arg in &call.arguments {
                    if let Some(e) = arg.as_expression() {
                        visit_calls_in_expr(e, f);
                    }
                }
            }
            oxc_ast::ast::ChainElement::StaticMemberExpression(m) => visit_calls_in_expr(&m.object, f),
            oxc_ast::ast::ChainElement::ComputedMemberExpression(m) => {
                visit_calls_in_expr(&m.object, f);
                visit_calls_in_expr(&m.expression, f);
            }
            _ => {}
        },
        _ => {}
    }
}
