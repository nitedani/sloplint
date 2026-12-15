//! Front-end Oxc AST extractor for `json-pointer-resolution-bug`:
//!
//! Structurally locates local JSON Pointer (`#/...`) resolvers using Oxc AST + resolved local and
//! imported bindings (zero hardcoded repository, file-path, or identifier names), extracts prefix
//! stripping, token splitting, empty-token filtering, RFC 6901 `~1`/`~0` unescaping order,
//! property-walk traversal vs fixed single-hop lookup, Boolean/falsy leaf handling, terminal
//! schema checks, caller `$ref` conversion/caching evidence, and soundness blockers (`Unknown`).
//!
//! All Oxc AST inspection stays inside `src/front/`; `src/study/pointer.rs` consumes only the
//! parser-free IR types defined here.

use crate::front::local::LineIndex;
use crate::model::{FileId, FileKind, Program, Resolution};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrayPatternElement, ArrowFunctionBody, AssignmentExpression, AssignmentOperator, AssignmentTarget, BinaryOperator,
    BindingPattern, CallExpression, ClassElement, Declaration, ExportDefaultDeclarationKind, Expression, FormalParameters, FunctionBody,
    ImportDeclarationSpecifier, LogicalOperator, MethodDefinitionKind, ObjectPropertyKind, PropertyKey, Statement, UnaryOperator,
    VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_TOKENS: usize = 8;
pub const MAX_TREE_NODES: usize = 64;
pub const MAX_QUERIES: usize = 4_096;

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];
const MAX_CANDIDATE_FILES: usize = 128;
const MAX_RESOLVE_DEPTH: usize = 4;

// ---------------------------------------------------------------------------
// Public Parser-Free IR (consumed by `src/study/pointer.rs`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PointerSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PrefixHandling {
    /// Strips leading `#` (`ref.slice(1)` / `ref.replace(/^#/, "")`), then validates `""` or `"/..."`.
    StripHash,
    /// Strips leading `#/` (`ref.slice(2)` / `ref.replace(/^#\//, "")`), handling `"#"` separately.
    StripHashSlash,
    /// Accepts raw pointer with optional `#` prefix.
    StripHashOptional,
}

impl PrefixHandling {
    pub const fn label(self) -> &'static str {
        match self {
            Self::StripHash => "strip-hash",
            Self::StripHashSlash => "strip-hash-slash",
            Self::StripHashOptional => "strip-hash-optional",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EmptyTokenMode {
    /// Filters out empty tokens (`.filter(Boolean)`, `.filter(s => s.length > 0)`, `if (!seg) continue`).
    FilterEmpty,
    /// Preserves interior and trailing empty tokens per RFC 6901.
    PreserveEmpty,
}

impl EmptyTokenMode {
    pub const fn label(self) -> &'static str {
        match self {
            Self::FilterEmpty => "filter-empty",
            Self::PreserveEmpty => "preserve-empty",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EscapeDecodeMode {
    /// RFC 6901 order: global `~1` -> `/` before global `~0` -> `~` (or single-pass regex/scanner).
    Rfc6901,
    /// Reversed order: `~0` -> `~` before `~1` -> `/`, turning `~01` into `/` instead of `~1`.
    ReversedOrder,
    /// Decodes `~1`/`~0` on the pointer string before splitting on `/`.
    DecodeBeforeSplit,
    /// Performs no RFC 6901 `~1`/`~0` unescaping on segments.
    Missing,
    /// Decodes only `~1` -> `/` and omits `~0` -> `~`.
    OnlySlash,
    /// Decodes only `~0` -> `~` and omits `~1` -> `/`.
    OnlyTilde,
    /// Uses non-global `.replace("~1", "/")` or `.replace(/~1/, "/")` (only replaces first escape).
    NonGlobal,
}

impl EscapeDecodeMode {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Rfc6901 => "rfc6901 (~1 then ~0, global)",
            Self::ReversedOrder => "reversed (~0 before ~1)",
            Self::DecodeBeforeSplit => "decode-before-split",
            Self::Missing => "missing-decode",
            Self::OnlySlash => "only-slash (~1 only)",
            Self::OnlyTilde => "only-tilde (~0 only)",
            Self::NonGlobal => "non-global-replace",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TraversalMode {
    /// Loops over every reference token from root.
    FullLoop {
        /// False when a truthiness check (`if (!cur)` / `if (!next)`) rejects `false` Boolean leaves.
        accepts_falsy_leaf: bool,
        /// True when own-property lookup (`Object.hasOwn`, `hasOwnProperty.call`, `in`) guards each step.
        checks_own_property: bool,
    },
    /// Fixed single-hop lookup (`segments[0]`, `segments[1]`), ignoring remaining tokens.
    FixedDefLookup {
        /// True when truthiness (`if (!defs[name])`) rejects `false` Boolean leaves.
        rejects_falsy_leaf: bool,
        /// True when `segments[0]` is restricted to `"$defs"` / `"definitions"`.
        restricts_to_defs_key: bool,
    },
}

impl TraversalMode {
    pub const fn label(self) -> &'static str {
        match self {
            Self::FullLoop { accepts_falsy_leaf: true, checks_own_property: true } => "full-loop-own-property",
            Self::FullLoop { accepts_falsy_leaf: true, checks_own_property: false } => "full-loop-indexed",
            Self::FullLoop { accepts_falsy_leaf: false, .. } => "full-loop-falsy-reject",
            Self::FixedDefLookup { rejects_falsy_leaf: true, .. } => "fixed-def-lookup-falsy-reject",
            Self::FixedDefLookup { rejects_falsy_leaf: false, .. } => "fixed-def-lookup",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TerminalContract {
    /// JSON Schema `$ref` resolver: valid targets are non-array objects or booleans.
    JsonSchema { validates_schema_terminal: bool, rejects_boolean_terminal: bool },
    /// Generic RFC 6901 JSON Pointer resolver: any JSON value (including scalars) is valid.
    AnyJsonValue,
}

impl TerminalContract {
    pub const fn label(self) -> &'static str {
        match self {
            Self::JsonSchema { validates_schema_terminal: true, rejects_boolean_terminal: false } => "json-schema-validated",
            Self::JsonSchema { rejects_boolean_terminal: true, .. } => "json-schema-rejects-boolean",
            Self::JsonSchema { validates_schema_terminal: false, .. } => "json-schema-unvalidated",
            Self::AnyJsonValue => "any-json-value",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallerEvidence {
    pub path: String,
    pub fn_name: String,
    pub reads_dollar_ref: bool,
    pub converts_result: bool,
    pub caches_by_ref: bool,
    pub site: PointerSite,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PointerResolverIr {
    pub path: String,
    pub source_digest: String,
    pub fn_name: String,
    pub site: PointerSite,
    pub decode_site: Option<PointerSite>,
    pub traversal_site: Option<PointerSite>,
    pub terminal_site: Option<PointerSite>,
    pub caller: Option<CallerEvidence>,
    pub prefix: PrefixHandling,
    pub empty_tokens: EmptyTokenMode,
    pub decode: EscapeDecodeMode,
    pub traversal: TraversalMode,
    pub terminal: TerminalContract,
    /// True when the resolver explicitly documents an RFC 6901 empty-key contract so filtering out
    /// empty tokens is an in-contract failure.
    pub explicit_empty_key_contract: bool,
    /// Non-empty when a soundness blocker prevents an exact proof (`StudyStatus::Unknown`).
    pub unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PointerProgramIr {
    pub resolvers: Vec<PointerResolverIr>,
}

// ---------------------------------------------------------------------------
// Internal Module Index & AST Views
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum ImportTarget {
    Resolved { file_id: FileId, exported_name: String },
    Namespace { file_id: FileId },
    Unresolved { specifier: String, imported_name: String },
}

#[derive(Clone, Copy)]
enum FnBodyRef<'a> {
    Block(&'a FunctionBody<'a>),
    Expr(&'a Expression<'a>),
}

#[derive(Clone)]
struct FnView<'a> {
    name: String,
    decl_span: Span,
    fn_span: Span,
    params: &'a FormalParameters<'a>,
    body: FnBodyRef<'a>,
}

struct ParsedModule<'a> {
    file_id: FileId,
    path: String,
    text: &'a str,
    digest: String,
    lines: LineIndex<'a>,
    comments: Vec<(Span, &'a str)>,
    imports: BTreeMap<String, ImportTarget>,
    named_reexports: BTreeMap<String, ImportTarget>,
    star_reexports: Vec<FileId>,
    all_fns: Vec<FnView<'a>>,
    top_fns: BTreeMap<String, FnView<'a>>,
    exported_fns: BTreeMap<String, FnView<'a>>,
}

impl<'a> ParsedModule<'a> {
    fn site(&self, span: Span, label: impl Into<String>) -> PointerSite {
        let loc = self.lines.span(span.start, span.end);
        let raw = self.text.get(span.start as usize..span.end as usize).unwrap_or("");
        PointerSite { path: self.path.clone(), line: loc.line, column: loc.column, label: label.into(), excerpt: trim_excerpt(raw, 180) }
    }

    fn leading_comment(&self, span: Span) -> Option<String> {
        let mut idx = self.comments.partition_point(|(cs, _)| cs.end <= span.start);
        if idx == 0 {
            return None;
        }
        let mut cursor = span.start as usize;
        let mut collected: Vec<&str> = Vec::new();
        while idx > 0 {
            idx -= 1;
            let (cs, body) = self.comments[idx];
            let between = self.text.get(cs.end as usize..cursor).unwrap_or("");
            if between.chars().all(char::is_whitespace) && between.matches('\n').count() <= 2 {
                collected.push(body);
                cursor = cs.start as usize;
            } else {
                break;
            }
        }
        if collected.is_empty() {
            return None;
        }
        collected.reverse();
        Some(collected.join("\n"))
    }
}

// ---------------------------------------------------------------------------
// Top-Level Entry Point
// ---------------------------------------------------------------------------

pub fn extract_program(program: &Program) -> PointerProgramIr {
    let mut path_to_id: BTreeMap<&str, FileId> = BTreeMap::new();
    let mut seed_ids: BTreeSet<FileId> = BTreeSet::new();

    for (idx, file) in program.files.iter().enumerate() {
        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        path_to_id.insert(file.path.as_str(), idx);
        if looks_like_json_pointer_candidate(text) {
            seed_ids.insert(idx);
        }
    }

    // Also seed files with `#` prefix + `.split(` that directly import a file containing `~1` / `~0`.
    for (idx, file) in program.files.iter().enumerate() {
        if seed_ids.contains(&idx) || file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        if !has_hash_and_split(text) {
            continue;
        }
        if let Some(resolutions) = program.resolutions.get(idx) {
            for res in resolutions {
                if let Resolution::File(target_path) = res
                    && let Some(target_text) = program.snapshot.text(target_path)
                    && (target_text.contains("~1") || target_text.contains("~0"))
                {
                    seed_ids.insert(idx);
                    break;
                }
            }
        }
    }

    if seed_ids.is_empty() {
        return PointerProgramIr::default();
    }

    // Include directly imported helper files (up to 2 hops) and direct importers (for caller evidence).
    let mut relevant_ids: BTreeSet<FileId> = seed_ids.clone();
    let mut frontier: Vec<FileId> = seed_ids.iter().copied().collect();
    for _ in 0..2 {
        let mut next = Vec::new();
        for fid in frontier {
            if let Some(resolutions) = program.resolutions.get(fid) {
                for res in resolutions {
                    if let Resolution::File(target_path) = res
                        && let Some(&tid) = path_to_id.get(target_path.as_str())
                        && relevant_ids.insert(tid)
                    {
                        next.push(tid);
                    }
                }
            }
        }
        frontier = next;
    }

    for (&path, &fid) in &path_to_id {
        if relevant_ids.contains(&fid) {
            continue;
        }
        let _ = path;
        if let Some(resolutions) = program.resolutions.get(fid) {
            for res in resolutions {
                if let Resolution::File(target_path) = res
                    && let Some(&tid) = path_to_id.get(target_path.as_str())
                    && seed_ids.contains(&tid)
                {
                    relevant_ids.insert(fid);
                    break;
                }
            }
        }
    }

    let mut source_files: Vec<(FileId, &str, &str)> = relevant_ids
        .into_iter()
        .filter_map(|fid| {
            let file = program.files.get(fid)?;
            let text = program.snapshot.text(&file.path)?;
            Some((fid, file.path.as_str(), text.as_ref()))
        })
        .collect();
    source_files.sort_by(|a, b| a.1.cmp(b.1));
    source_files.truncate(MAX_CANDIDATE_FILES);

    let allocator = Allocator::default();
    let mut parsed_programs: Vec<(FileId, &str, &str, oxc_ast::ast::Program<'_>)> = Vec::new();
    for &(file_id, path, text) in &source_files {
        let source_type = SourceType::from_path(path).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        if parsed.diagnostics.is_empty() {
            parsed_programs.push((file_id, path, text, parsed.program));
        }
    }

    let mut modules: BTreeMap<FileId, ParsedModule<'_>> = BTreeMap::new();
    for (file_id, path, text, ast_prog) in &parsed_programs {
        let m = index_module(program, &path_to_id, *file_id, path, text, ast_prog);
        modules.insert(*file_id, m);
    }

    let mut resolvers = Vec::new();
    for (&file_id, module) in &modules {
        if !seed_ids.contains(&file_id) {
            continue;
        }
        extract_module_resolvers(module, &modules, &mut resolvers);
    }

    resolvers.sort_by(|a, b| {
        a.path
            .cmp(&b.path)
            .then_with(|| a.site.line.cmp(&b.site.line))
            .then_with(|| a.site.column.cmp(&b.site.column))
            .then_with(|| a.fn_name.cmp(&b.fn_name))
    });
    PointerProgramIr { resolvers }
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn has_hash_and_split(text: &str) -> bool {
    let has_hash_prefix = text.contains("\"#") || text.contains("'#") || text.contains("`#") || text.contains("/^#");
    has_hash_prefix && text.contains(".split(")
}

fn looks_like_json_pointer_candidate(text: &str) -> bool {
    if !has_hash_and_split(text) {
        return false;
    }
    let has_escape = text.contains("~1") || text.contains("~0");
    let has_schema_ref = text.contains("$defs") || text.contains("definitions") || text.contains("$ref");
    let has_own_walk = text.contains("hasOwn") || text.contains("hasOwnProperty");
    let has_pointer_doc = {
        let lower = text.to_ascii_lowercase();
        lower.contains("json pointer") || lower.contains("rfc 6901") || lower.contains("rfc6901")
    };
    has_escape || has_schema_ref || has_own_walk || has_pointer_doc
}

fn digest_text(text: &str) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    format!("fnv1a:{hash:016x}")
}

fn trim_excerpt(raw: &str, max_chars: usize) -> String {
    let collapsed = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if collapsed.chars().count() <= max_chars {
        return collapsed;
    }
    let mut out: String = collapsed.chars().take(max_chars.saturating_sub(1)).collect();
    out.push('…');
    out
}

// ---------------------------------------------------------------------------
// Module Indexing & Cross-File Resolution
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
    let comments: Vec<(Span, &'a str)> =
        ast_prog.comments.iter().map(|c| (c.span, text.get(c.span.start as usize..c.span.end as usize).unwrap_or(""))).collect();

    let mut imports = BTreeMap::new();
    let mut named_reexports = BTreeMap::new();
    let mut star_reexports = Vec::new();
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
            }
        }
    }

    let mut all_fns = Vec::new();
    let mut top_fns = BTreeMap::new();
    let mut exported_fns = BTreeMap::new();

    for stmt in &ast_prog.body {
        match stmt {
            Statement::ImportDeclaration(imp) => {
                if imp.import_kind.is_type() {
                    continue;
                }
                let Some(spec) = imp.source.value.as_str() else { continue };
                let target_fid = spec_to_target.get(spec).copied();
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
                                    None => ImportTarget::Unresolved { specifier: spec.to_string(), imported_name: imported },
                                };
                                imports.insert(local, target);
                            }
                            ImportDeclarationSpecifier::ImportDefaultSpecifier(def) => {
                                let local = def.local.name.as_str().to_string();
                                let target = match target_fid {
                                    Some(fid) => ImportTarget::Resolved { file_id: fid, exported_name: "default".to_string() },
                                    None => ImportTarget::Unresolved { specifier: spec.to_string(), imported_name: "default".to_string() },
                                };
                                imports.insert(local, target);
                            }
                            ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) => {
                                let local = ns.local.name.as_str().to_string();
                                if let Some(fid) = target_fid {
                                    imports.insert(local, ImportTarget::Namespace { file_id: fid });
                                }
                            }
                        }
                    }
                }
            }
            Statement::ExportDeclaration(exp) => {
                collect_declaration_fns(&exp.declaration, exp.span, true, &mut all_fns, &mut top_fns, &mut exported_fns);
            }
            Statement::ExportFromDeclaration(exp) => {
                if exp.export_kind.is_type() {
                    continue;
                }
                let Some(spec) = exp.source.value.as_str() else { continue };
                let target_fid = spec_to_target.get(spec).copied();
                for sp in &exp.specifiers {
                    let exported = sp.exported.name().as_str().to_string();
                    let local = sp.local.name().as_str().to_string();
                    let target = match target_fid {
                        Some(fid) => ImportTarget::Resolved { file_id: fid, exported_name: local },
                        None => ImportTarget::Unresolved { specifier: spec.to_string(), imported_name: local },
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
                        let fv = FnView {
                            name: name.clone(),
                            decl_span: exp.span,
                            fn_span: f.span,
                            params: &f.params,
                            body: FnBodyRef::Block(body),
                        };
                        all_fns.push(fv.clone());
                        if name != "default" {
                            top_fns.insert(name, fv.clone());
                        }
                        exported_fns.insert("default".to_string(), fv);
                    }
                }
                ExportDefaultDeclarationKind::ArrowFunctionExpression(a) => {
                    if let Some(body) = arrow_body_ref(&a.body) {
                        let fv = FnView { name: "default".to_string(), decl_span: exp.span, fn_span: a.span, params: &a.params, body };
                        all_fns.push(fv.clone());
                        exported_fns.insert("default".to_string(), fv);
                    }
                }
                ExportDefaultDeclarationKind::FunctionExpression(f) => {
                    if let Some(body) = &f.body {
                        let name = f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.as_str().to_string());
                        let fv = FnView {
                            name: name.clone(),
                            decl_span: exp.span,
                            fn_span: f.span,
                            params: &f.params,
                            body: FnBodyRef::Block(body),
                        };
                        all_fns.push(fv.clone());
                        if name != "default" {
                            top_fns.insert(name, fv.clone());
                        }
                        exported_fns.insert("default".to_string(), fv);
                    }
                }
                _ => {}
            },
            Statement::ExportAllDeclaration(exp) => {
                if let Some(spec) = exp.source.value.as_str()
                    && let Some(&tid) = spec_to_target.get(spec)
                {
                    star_reexports.push(tid);
                }
            }
            _ => {
                if let Some(decl) = stmt.as_declaration() {
                    collect_declaration_fns(decl, stmt.span(), false, &mut all_fns, &mut top_fns, &mut exported_fns);
                }
            }
        }
    }

    // Second pass: resolve local `export { foo as bar }` references declared later in the file.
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
    }

    ParsedModule {
        file_id,
        path: path.to_string(),
        text,
        digest: digest_text(text),
        lines,
        comments,
        imports,
        named_reexports,
        star_reexports,
        all_fns,
        top_fns,
        exported_fns,
    }
}

fn collect_declaration_fns<'a>(
    decl: &'a Declaration<'a>,
    decl_span: Span,
    is_exported: bool,
    all_fns: &mut Vec<FnView<'a>>,
    top_fns: &mut BTreeMap<String, FnView<'a>>,
    exported_fns: &mut BTreeMap<String, FnView<'a>>,
) {
    match decl {
        Declaration::FunctionDeclaration(f) => {
            if let (Some(id), Some(body)) = (&f.id, &f.body) {
                let name = id.name.as_str().to_string();
                let fv = FnView { name: name.clone(), decl_span, fn_span: f.span, params: &f.params, body: FnBodyRef::Block(body) };
                all_fns.push(fv.clone());
                top_fns.insert(name.clone(), fv.clone());
                if is_exported {
                    exported_fns.insert(name, fv);
                }
            }
        }
        Declaration::VariableDeclaration(var_decl) => {
            collect_var_decl_fns(var_decl, decl_span, is_exported, all_fns, top_fns, exported_fns);
        }
        Declaration::ClassDeclaration(cls) => {
            let cls_name = cls.id.as_ref().map_or("class", |id| id.name.as_str());
            for elem in &cls.body.body {
                if let ClassElement::MethodDefinition(m) = elem
                    && !matches!(m.kind, MethodDefinitionKind::Constructor)
                    && let Some(mname) = property_key_name(&m.key)
                    && let Some(body) = &m.value.body
                {
                    let full_name = format!("{cls_name}.{mname}");
                    let fv = FnView {
                        name: full_name.clone(),
                        decl_span: m.span,
                        fn_span: m.value.span,
                        params: &m.value.params,
                        body: FnBodyRef::Block(body),
                    };
                    all_fns.push(fv.clone());
                    top_fns.insert(mname.clone(), fv.clone());
                    if is_exported {
                        exported_fns.insert(full_name, fv);
                    }
                }
            }
        }
        _ => {}
    }
}

fn collect_var_decl_fns<'a>(
    var_decl: &'a VariableDeclaration<'a>,
    decl_span: Span,
    is_exported: bool,
    all_fns: &mut Vec<FnView<'a>>,
    top_fns: &mut BTreeMap<String, FnView<'a>>,
    exported_fns: &mut BTreeMap<String, FnView<'a>>,
) {
    for d in &var_decl.declarations {
        let Some(name) = binding_ident(&d.id) else { continue };
        let Some(init) = &d.init else { continue };
        match unwrap_expr(init) {
            Expression::ArrowFunctionExpression(a) => {
                if let Some(body) = arrow_body_ref(&a.body) {
                    let fv = FnView { name: name.clone(), decl_span, fn_span: a.span, params: &a.params, body };
                    all_fns.push(fv.clone());
                    top_fns.insert(name.clone(), fv.clone());
                    if is_exported {
                        exported_fns.insert(name, fv);
                    }
                }
            }
            Expression::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    let fv = FnView { name: name.clone(), decl_span, fn_span: f.span, params: &f.params, body: FnBodyRef::Block(body) };
                    all_fns.push(fv.clone());
                    top_fns.insert(name.clone(), fv.clone());
                    if is_exported {
                        exported_fns.insert(name, fv);
                    }
                }
            }
            Expression::ObjectExpression(obj) => {
                for prop in &obj.properties {
                    if let ObjectPropertyKind::ObjectProperty(p) = prop
                        && let Some(key) = property_key_name(&p.key)
                    {
                        let full = format!("{name}.{key}");
                        match unwrap_expr(&p.value) {
                            Expression::ArrowFunctionExpression(a) => {
                                if let Some(body) = arrow_body_ref(&a.body) {
                                    let fv = FnView { name: full.clone(), decl_span: p.span, fn_span: a.span, params: &a.params, body };
                                    all_fns.push(fv.clone());
                                    top_fns.insert(key, fv.clone());
                                    if is_exported {
                                        exported_fns.insert(full, fv);
                                    }
                                }
                            }
                            Expression::FunctionExpression(f) => {
                                if let Some(body) = &f.body {
                                    let fv = FnView {
                                        name: full.clone(),
                                        decl_span: p.span,
                                        fn_span: f.span,
                                        params: &f.params,
                                        body: FnBodyRef::Block(body),
                                    };
                                    all_fns.push(fv.clone());
                                    top_fns.insert(key, fv.clone());
                                    if is_exported {
                                        exported_fns.insert(full, fv);
                                    }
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
}

fn arrow_body_ref<'a>(body: &'a ArrowFunctionBody<'a>) -> Option<FnBodyRef<'a>> {
    match body {
        ArrowFunctionBody::FunctionBody(fb) => Some(FnBodyRef::Block(fb)),
        other => other.as_expression().map(FnBodyRef::Expr),
    }
}

fn resolve_callee<'a>(
    module: &'a ParsedModule<'a>,
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    callee: &Expression<'a>,
    local_fns: &BTreeMap<String, FnView<'a>>,
) -> Option<(&'a ParsedModule<'a>, FnView<'a>)> {
    match unwrap_expr(callee) {
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            if let Some(fv) = local_fns.get(name) {
                return Some((module, fv.clone()));
            }
            if let Some(fv) = module.top_fns.get(name) {
                return Some((module, fv.clone()));
            }
            resolve_imported_name(module, modules, name, 0)
        }
        Expression::StaticMemberExpression(mem) => {
            if let Expression::Identifier(obj) = unwrap_expr(&mem.object)
                && let Some(ImportTarget::Namespace { file_id }) = module.imports.get(obj.name.as_str())
                && let Some(target_mod) = modules.get(file_id)
            {
                return resolve_exported_name(target_mod, modules, mem.property.name.as_str(), 0);
            }
            if matches!(unwrap_expr(&mem.object), Expression::ThisExpression(_)) {
                let method = mem.property.name.as_str();
                if let Some(fv) = module.top_fns.get(method) {
                    return Some((module, fv.clone()));
                }
            }
            None
        }
        _ => None,
    }
}

fn resolve_imported_name<'a>(
    module: &'a ParsedModule<'a>,
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    local_name: &str,
    depth: usize,
) -> Option<(&'a ParsedModule<'a>, FnView<'a>)> {
    if depth >= MAX_RESOLVE_DEPTH {
        return None;
    }
    match module.imports.get(local_name)? {
        ImportTarget::Resolved { file_id, exported_name } => {
            let target_mod = modules.get(file_id)?;
            resolve_exported_name(target_mod, modules, exported_name, depth + 1)
        }
        _ => None,
    }
}

fn resolve_exported_name<'a>(
    module: &'a ParsedModule<'a>,
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    exported_name: &str,
    depth: usize,
) -> Option<(&'a ParsedModule<'a>, FnView<'a>)> {
    if depth >= MAX_RESOLVE_DEPTH {
        return None;
    }
    if let Some(fv) = module.exported_fns.get(exported_name) {
        return Some((module, fv.clone()));
    }
    if let Some(ImportTarget::Resolved { file_id, exported_name: inner }) = module.named_reexports.get(exported_name)
        && let Some(target_mod) = modules.get(file_id)
        && let Some(found) = resolve_exported_name(target_mod, modules, inner, depth + 1)
    {
        return Some(found);
    }
    for &star_fid in &module.star_reexports {
        if let Some(target_mod) = modules.get(&star_fid)
            && let Some(found) = resolve_exported_name(target_mod, modules, exported_name, depth + 1)
        {
            return Some(found);
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Resolver Extraction
// ---------------------------------------------------------------------------

fn extract_module_resolvers<'a>(
    module: &'a ParsedModule<'a>,
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    out: &mut Vec<PointerResolverIr>,
) {
    for fv in &module.all_fns {
        if let Some(ir) = analyze_resolver_fn(module, modules, fv) {
            out.push(ir);
        }
    }
}

/// Extracted local function definitions inside a resolver body (e.g., nested `const decode = ...`).
fn collect_nested_fns<'a>(body: FnBodyRef<'a>) -> BTreeMap<String, FnView<'a>> {
    let mut nested = BTreeMap::new();
    let FnBodyRef::Block(block) = body else { return nested };
    for stmt in &block.statements {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let (Some(id), Some(b)) = (&f.id, &f.body) {
                    nested.insert(
                        id.name.as_str().to_string(),
                        FnView {
                            name: id.name.as_str().to_string(),
                            decl_span: f.span,
                            fn_span: f.span,
                            params: &f.params,
                            body: FnBodyRef::Block(b),
                        },
                    );
                }
            }
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    let Some(name) = binding_ident(&d.id) else { continue };
                    let Some(init) = &d.init else { continue };
                    match unwrap_expr(init) {
                        Expression::ArrowFunctionExpression(a) => {
                            if let Some(body) = arrow_body_ref(&a.body) {
                                nested.insert(name.clone(), FnView { name, decl_span: vd.span, fn_span: a.span, params: &a.params, body });
                            }
                        }
                        Expression::FunctionExpression(f) => {
                            if let Some(b) = &f.body {
                                nested.insert(
                                    name.clone(),
                                    FnView { name, decl_span: vd.span, fn_span: f.span, params: &f.params, body: FnBodyRef::Block(b) },
                                );
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
    nested
}

#[derive(Debug, Default)]
struct FunctionScan {
    /// Names of variables that hold the stripped pointer string (after `#` or `#/`).
    stripped_vars: BTreeSet<String>,
    /// Names of variables that hold the split segment array.
    split_vars: BTreeSet<String>,
    /// Names of variables that hold the dialect's defs key (`"$defs"` / `"definitions"`).
    defs_key_vars: BTreeSet<String>,
    /// Names of variables that hold an unescaped segment key inside a loop or fixed lookup.
    decoded_key_vars: BTreeSet<String>,
    /// Names of variables that hold a fixed-lookup definition result (`const def = ctx.defs[defName]`).
    looked_up_def_vars: BTreeSet<String>,
    /// Names of variables that hold the traversal cursor (initialized from a root/context param).
    cursor_vars: BTreeSet<String>,

    has_hash_prefix_check: bool,
    prefix: Option<PrefixHandling>,
    has_split_slash: bool,
    split_span: Option<Span>,
    filters_empty: bool,
    strips_leading_empty_on_split: bool,
    decode_before_split: bool,

    /// Decode operations observed on segments (or resolved helper).
    decode_ops: Vec<ReplaceStep>,
    decode_span: Option<Span>,
    decode_single_pass_rfc6901: bool,
    decode_opaque_helper: Option<String>,

    /// Traversal details.
    has_segment_loop: bool,
    loop_span: Option<Span>,
    loop_steps_cursor: bool,
    loop_checks_own_property: bool,
    loop_rejects_falsy_leaf: bool,
    loop_handles_array_index: bool,

    fixed_index_0: bool,
    fixed_index_1: bool,
    fixed_checks_defs_key: bool,
    fixed_rejects_falsy_leaf: bool,
    fixed_span: Option<Span>,

    /// Terminal validation details.
    validates_schema_terminal: bool,
    rejects_boolean_terminal: bool,
    rejects_falsy_terminal: bool,
    terminal_span: Option<Span>,

    /// Schema / JSON Pointer domain indicators.
    mentions_defs_or_definitions: bool,
    mentions_pointer_error_or_doc: bool,

    /// Soundness blockers.
    unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum EscapeKind {
    Slash, // ~1 -> /
    Tilde, // ~0 -> ~
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ReplaceStep {
    kind: EscapeKind,
    global: bool,
}

fn analyze_resolver_fn<'a>(
    module: &'a ParsedModule<'a>,
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    fv: &FnView<'a>,
) -> Option<PointerResolverIr> {
    let param_names: Vec<String> = fv.params.items.iter().filter_map(|p| binding_ident(&p.pattern)).collect();
    if param_names.is_empty() {
        return None;
    }

    let local_fns = collect_nested_fns(fv.body);
    let mut scan = FunctionScan::default();
    let leading_doc = module.leading_comment(fv.decl_span);
    if let Some(ref doc) = leading_doc {
        let lower = doc.to_ascii_lowercase();
        if lower.contains("json pointer") || lower.contains("rfc 6901") || lower.contains("rfc6901") || lower.contains("$ref") {
            scan.mentions_pointer_error_or_doc = true;
        }
    }

    let FnBodyRef::Block(block) = fv.body else {
        return None;
    };

    // Pass 1: find which parameter is the pointer/ref string (used with `#` check or `.slice(1/2)`).
    let mut ref_param: Option<String> = None;
    for stmt in &block.statements {
        if ref_param.is_none() {
            ref_param = find_hash_checked_param_in_stmt(stmt, &param_names);
        }
    }
    let ref_param = ref_param?;
    scan.has_hash_prefix_check = true;

    // Pass 2: walk all statements in the resolver body.
    let ctx = ScanCtx { module, modules, local_fns: &local_fns, self_fn_name: &fv.name, ref_param: &ref_param, other_params: &param_names };
    scan_statements(&ctx, &block.statements, false, &mut scan);

    // Must split on "/" to be a JSON Pointer traversal resolver.
    if !scan.has_split_slash {
        return None;
    }

    // Find caller evidence (same module or importing modules) for `$ref` + conversion + caching.
    let caller = find_caller_evidence(module, modules, &fv.name);

    // Structural confirmation gate (prevents false positives on URL hash routers).
    let has_decode_evidence =
        !scan.decode_ops.is_empty() || scan.decode_single_pass_rfc6901 || scan.decode_before_split || scan.decode_opaque_helper.is_some();
    let has_schema_evidence =
        scan.mentions_defs_or_definitions || scan.validates_schema_terminal || caller.as_ref().is_some_and(|c| c.reads_dollar_ref);

    if !has_decode_evidence && !has_schema_evidence && !scan.mentions_pointer_error_or_doc {
        return None;
    }

    // Must actually traverse or index a document/defs structure (not just parse tokens into an array).
    let has_traversal = (scan.has_segment_loop && scan.loop_steps_cursor) || (scan.fixed_index_0 && scan.fixed_index_1);
    if !has_traversal && scan.unknown_reasons.is_empty() {
        return None;
    }

    // Check caller for `$dynamicRef` / `$dynamicAnchor` soundness blockers too.
    if let Some(ref c) = caller
        && caller_uses_dynamic_ref(module, modules, c)
    {
        push_unique(&mut scan.unknown_reasons, "dynamic $dynamicRef/$dynamicAnchor resolution is outside static local JSON Pointer scope");
    }

    if let Some(ref opaque) = scan.decode_opaque_helper {
        push_unique(&mut scan.unknown_reasons, &format!("opaque segment decoder `{opaque}` cannot be modeled statically"));
    }

    let prefix = scan.prefix.unwrap_or(PrefixHandling::StripHash);
    let empty_tokens = if scan.filters_empty { EmptyTokenMode::FilterEmpty } else { EmptyTokenMode::PreserveEmpty };

    let decode = classify_decode(&scan);

    let traversal = if scan.has_segment_loop && scan.loop_steps_cursor {
        TraversalMode::FullLoop {
            accepts_falsy_leaf: !scan.loop_rejects_falsy_leaf && !scan.rejects_falsy_terminal,
            checks_own_property: scan.loop_checks_own_property,
        }
    } else {
        TraversalMode::FixedDefLookup {
            rejects_falsy_leaf: scan.fixed_rejects_falsy_leaf || scan.rejects_falsy_terminal,
            restricts_to_defs_key: scan.fixed_checks_defs_key,
        }
    };

    let terminal = if has_schema_evidence {
        TerminalContract::JsonSchema {
            validates_schema_terminal: scan.validates_schema_terminal,
            rejects_boolean_terminal: scan.rejects_boolean_terminal,
        }
    } else {
        TerminalContract::AnyJsonValue
    };

    let explicit_empty_key_contract = leading_doc.as_deref().is_some_and(has_explicit_empty_key_contract);

    let site = module.site(fv.decl_span, format!("local JSON Pointer resolver `{}`", fv.name));
    let decode_site = scan.decode_span.map(|sp| module.site(sp, format!("RFC 6901 segment decode ({})", decode.label())));
    let traversal_site = scan
        .loop_span
        .or(scan.fixed_span)
        .or(scan.split_span)
        .map(|sp| module.site(sp, format!("pointer traversal ({})", traversal.label())));
    let terminal_site = scan.terminal_span.map(|sp| module.site(sp, format!("terminal validation ({})", terminal.label())));

    Some(PointerResolverIr {
        path: module.path.clone(),
        source_digest: module.digest.clone(),
        fn_name: fv.name.clone(),
        site,
        decode_site,
        traversal_site,
        terminal_site,
        caller,
        prefix,
        empty_tokens,
        decode,
        traversal,
        terminal,
        explicit_empty_key_contract,
        unknown_reasons: scan.unknown_reasons,
    })
}

fn has_explicit_empty_key_contract(doc: &str) -> bool {
    let lower = doc.to_ascii_lowercase();
    lower.contains("empty key")
        || lower.contains("empty token")
        || lower.contains("empty-string key")
        || lower.contains("empty segment")
        || ((lower.contains("rfc 6901") || lower.contains("rfc6901"))
            && (lower.contains("strict") || lower.contains("full") || lower.contains("empty")))
}

fn classify_decode(scan: &FunctionScan) -> EscapeDecodeMode {
    if scan.decode_before_split {
        return EscapeDecodeMode::DecodeBeforeSplit;
    }
    if scan.decode_single_pass_rfc6901 {
        return EscapeDecodeMode::Rfc6901;
    }
    let slash_idx = scan.decode_ops.iter().position(|s| s.kind == EscapeKind::Slash);
    let tilde_idx = scan.decode_ops.iter().position(|s| s.kind == EscapeKind::Tilde);
    match (slash_idx, tilde_idx) {
        (Some(si), Some(ti)) => {
            if ti < si {
                EscapeDecodeMode::ReversedOrder
            } else if !scan.decode_ops[si].global || !scan.decode_ops[ti].global {
                EscapeDecodeMode::NonGlobal
            } else {
                EscapeDecodeMode::Rfc6901
            }
        }
        (Some(_), None) => EscapeDecodeMode::OnlySlash,
        (None, Some(_)) => EscapeDecodeMode::OnlyTilde,
        (None, None) => EscapeDecodeMode::Missing,
    }
}

fn push_unique(list: &mut Vec<String>, msg: &str) {
    if !list.iter().any(|existing| existing == msg) {
        list.push(msg.to_string());
    }
}

// ---------------------------------------------------------------------------
// AST Parameter & Statement Scanner
// ---------------------------------------------------------------------------

struct ScanCtx<'a> {
    module: &'a ParsedModule<'a>,
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    local_fns: &'a BTreeMap<String, FnView<'a>>,
    self_fn_name: &'a str,
    ref_param: &'a str,
    other_params: &'a [String],
}

fn find_hash_checked_param_in_stmt(stmt: &Statement<'_>, params: &[String]) -> Option<String> {
    match stmt {
        Statement::IfStatement(ifs) => {
            if let Some(p) = find_hash_checked_param_in_expr(&ifs.test, params) {
                return Some(p);
            }
            if let Some(p) = find_hash_checked_param_in_stmt(&ifs.consequent, params) {
                return Some(p);
            }
            ifs.alternate.as_ref().and_then(|alt| find_hash_checked_param_in_stmt(alt, params))
        }
        Statement::BlockStatement(b) => b.body.iter().find_map(|s| find_hash_checked_param_in_stmt(s, params)),
        Statement::VariableDeclaration(vd) => {
            vd.declarations.iter().filter_map(|d| d.init.as_ref()).find_map(|init| find_hash_checked_param_in_expr(init, params))
        }
        Statement::ReturnStatement(ret) => ret.argument.as_ref().and_then(|a| find_hash_checked_param_in_expr(a, params)),
        Statement::ExpressionStatement(es) => find_hash_checked_param_in_expr(&es.expression, params),
        Statement::TryStatement(t) => t.block.body.iter().find_map(|s| find_hash_checked_param_in_stmt(s, params)),
        _ => None,
    }
}

fn find_hash_checked_param_in_expr(expr: &Expression<'_>, params: &[String]) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::UnaryExpression(u) => find_hash_checked_param_in_expr(&u.argument, params),
        Expression::LogicalExpression(l) => {
            find_hash_checked_param_in_expr(&l.left, params).or_else(|| find_hash_checked_param_in_expr(&l.right, params))
        }
        Expression::ConditionalExpression(c) => find_hash_checked_param_in_expr(&c.test, params)
            .or_else(|| find_hash_checked_param_in_expr(&c.consequent, params))
            .or_else(|| find_hash_checked_param_in_expr(&c.alternate, params)),
        Expression::BinaryExpression(b) => {
            // `ref === "#"` or `ref[0] === "#"` or `ref.charCodeAt(0) === 35`
            if matches!(
                b.operator,
                BinaryOperator::StrictEquality | BinaryOperator::Equality | BinaryOperator::StrictInequality | BinaryOperator::Inequality
            ) {
                if let Some(p) = matches_hash_eq(&b.left, &b.right, params) {
                    return Some(p);
                }
                if let Some(p) = matches_hash_eq(&b.right, &b.left, params) {
                    return Some(p);
                }
            }
            find_hash_checked_param_in_expr(&b.left, params).or_else(|| find_hash_checked_param_in_expr(&b.right, params))
        }
        Expression::CallExpression(call) => {
            if let Some((obj, method)) = call_member_parts(call) {
                // `ref.startsWith("#")` or `ref.startsWith("#/")`
                if method == "startsWith"
                    && let Some(arg0) = call.arguments.first().and_then(arg_as_expr).and_then(string_literal)
                    && arg0.starts_with('#')
                    && let Some(p) = root_ident_in(obj, params)
                {
                    return Some(p);
                }
                // `ref.replace(/^#\//, "")` / `ref.replace(/^#/, "")`
                if (method == "replace" || method == "replaceAll")
                    && let Some(arg0) = call.arguments.first().and_then(arg_as_expr)
                    && is_hash_prefix_regex(arg0)
                    && let Some(p) = root_ident_in(obj, params)
                {
                    return Some(p);
                }
                // `/^#/.test(ref)`
                if method == "test"
                    && is_hash_prefix_regex(obj)
                    && let Some(arg0) = call.arguments.first().and_then(arg_as_expr)
                    && let Some(p) = root_ident_in(arg0, params)
                {
                    return Some(p);
                }
                // Chained expression like `ref.slice(1).split("/")` where `ref` is tested elsewhere or directly sliced:
                if let Some(p) = find_hash_checked_param_in_expr(obj, params) {
                    return Some(p);
                }
            }
            None
        }
        _ => None,
    }
}

fn matches_hash_eq(lhs: &Expression<'_>, rhs: &Expression<'_>, params: &[String]) -> Option<String> {
    if let Some(s) = string_literal(rhs)
        && s.starts_with('#')
    {
        if let Some(p) = root_ident_in(lhs, params) {
            return Some(p);
        }
        if let Expression::ComputedMemberExpression(cm) = unwrap_expr(lhs)
            && number_literal(&cm.expression) == Some(0.0)
            && let Some(p) = root_ident_in(&cm.object, params)
        {
            return Some(p);
        }
    }
    if number_literal(rhs) == Some(35.0)
        && let Expression::CallExpression(call) = unwrap_expr(lhs)
        && let Some((obj, method)) = call_member_parts(call)
        && method == "charCodeAt"
        && call.arguments.first().and_then(arg_as_expr).and_then(number_literal) == Some(0.0)
    {
        return root_ident_in(obj, params);
    }
    None
}

fn is_hash_prefix_regex(expr: &Expression<'_>) -> bool {
    if let Expression::RegExpLiteral(re) = unwrap_expr(expr) {
        let pat = re.regex.pattern.text.as_str();
        return pat == "^#" || pat == "^#\\/" || pat == "^#/" || pat.starts_with("^#");
    }
    false
}

fn root_ident_in(expr: &Expression<'_>, names: &[String]) -> Option<String> {
    if let Expression::Identifier(id) = unwrap_expr(expr) {
        let s = id.name.as_str();
        if names.iter().any(|n| n == s) {
            return Some(s.to_string());
        }
    }
    None
}

fn scan_statements<'a>(ctx: &ScanCtx<'a>, stmts: &'a [Statement<'a>], in_loop: bool, scan: &mut FunctionScan) {
    let mut cursor_stepped_in_this_block = false;
    for stmt in stmts {
        scan_statement(ctx, stmt, in_loop, &mut cursor_stepped_in_this_block, scan);
    }
}

fn scan_statement<'a>(ctx: &ScanCtx<'a>, stmt: &'a Statement<'a>, in_loop: bool, cursor_stepped: &mut bool, scan: &mut FunctionScan) {
    match stmt {
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                let var_name = binding_ident(&d.id);
                // Check destructuring `const [section, name] = segments`.
                if let BindingPattern::ArrayPattern(arr) = &d.id
                    && let Some(init) = &d.init
                    && expr_is_split_segments(init, scan)
                {
                    if arr.elements.first().is_some_and(|e| !matches!(e, ArrayPatternElement::Elision(_))) {
                        scan.fixed_index_0 = true;
                        scan.fixed_span.get_or_insert(vd.span);
                    }
                    if arr.elements.get(1).is_some_and(|e| !matches!(e, ArrayPatternElement::Elision(_))) {
                        scan.fixed_index_1 = true;
                        scan.fixed_span.get_or_insert(vd.span);
                    }
                }
                let Some(init) = &d.init else { continue };
                scan_expr(ctx, init, in_loop, scan);

                if let Some(name) = var_name {
                    classify_var_init(ctx, &name, init, in_loop, cursor_stepped, scan);
                }
            }
        }
        Statement::ExpressionStatement(es) => {
            scan_expr(ctx, &es.expression, in_loop, scan);
            if let Expression::AssignmentExpression(assign) = unwrap_expr(&es.expression) {
                check_assignment(ctx, assign, in_loop, cursor_stepped, scan);
            }
        }
        Statement::IfStatement(ifs) => {
            scan_expr(ctx, &ifs.test, in_loop, scan);
            check_if_condition(ctx, &ifs.test, &ifs.consequent, in_loop, *cursor_stepped, ifs.span, scan);
            scan_statement(ctx, &ifs.consequent, in_loop, &mut false, scan);
            if let Some(alt) = &ifs.alternate {
                scan_statement(ctx, alt, in_loop, &mut false, scan);
            }
        }
        Statement::ForOfStatement(fo) => {
            scan_expr(ctx, &fo.right, in_loop, scan);
            let is_seg_loop = expr_is_split_segments(&fo.right, scan);
            if is_seg_loop {
                scan.has_segment_loop = true;
                scan.loop_span.get_or_insert(fo.span);
                if let Some(seg_var) = for_statement_left_ident(&fo.left) {
                    // Check if the iterable already decoded segments (`.map(decode)`).
                    if expr_has_decode_map(&fo.right) {
                        scan.decoded_key_vars.insert(seg_var.clone());
                    }
                    // Also treat raw segment variable as potential key if no separate decode var.
                    scan.decoded_key_vars.insert(seg_var);
                }
            }
            let mut inner_stepped = false;
            scan_statement(ctx, &fo.body, in_loop || is_seg_loop, &mut inner_stepped, scan);
        }
        Statement::ForStatement(f) => {
            if let Some(init) = &f.init {
                match init {
                    oxc_ast::ast::ForStatementInit::VariableDeclaration(vd) => {
                        for d in &vd.declarations {
                            if let Some(e) = &d.init {
                                scan_expr(ctx, e, in_loop, scan);
                            }
                        }
                        // Check `for (let i = 1; i < segments.length; i++)` (skips leading empty token).
                        if let Some(d) = vd.declarations.first()
                            && d.init.as_ref().and_then(number_literal) == Some(1.0)
                        {
                            scan.strips_leading_empty_on_split = true;
                        }
                    }
                    _ => {
                        if let Some(e) = init.as_expression() {
                            scan_expr(ctx, e, in_loop, scan);
                        }
                    }
                }
            }
            let is_seg_loop = f.test.as_ref().is_some_and(|t| expr_mentions_any_ident(t, &scan.split_vars));
            if let Some(t) = &f.test {
                scan_expr(ctx, t, in_loop, scan);
            }
            if let Some(u) = &f.update {
                scan_expr(ctx, u, in_loop, scan);
            }
            if is_seg_loop {
                scan.has_segment_loop = true;
                scan.loop_span.get_or_insert(f.span);
            }
            let mut inner_stepped = false;
            scan_statement(ctx, &f.body, in_loop || is_seg_loop, &mut inner_stepped, scan);
        }
        Statement::WhileStatement(w) => {
            scan_expr(ctx, &w.test, in_loop, scan);
            let mut inner_stepped = false;
            scan_statement(ctx, &w.body, in_loop, &mut inner_stepped, scan);
        }
        Statement::BlockStatement(b) => {
            scan_statements(ctx, &b.body, in_loop, scan);
        }
        Statement::ReturnStatement(ret) => {
            if let Some(arg) = &ret.argument {
                scan_expr(ctx, arg, in_loop, scan);
            }
        }
        Statement::ThrowStatement(th) => {
            scan_expr(ctx, &th.argument, in_loop, scan);
        }
        Statement::TryStatement(tr) => {
            scan_statements(ctx, &tr.block.body, in_loop, scan);
            if let Some(h) = &tr.handler {
                scan_statements(ctx, &h.body.body, in_loop, scan);
            }
            if let Some(f) = &tr.finalizer {
                scan_statements(ctx, &f.body, in_loop, scan);
            }
        }
        Statement::SwitchStatement(sw) => {
            scan_expr(ctx, &sw.discriminant, in_loop, scan);
            for case in &sw.cases {
                if let Some(t) = &case.test {
                    scan_expr(ctx, t, in_loop, scan);
                }
                scan_statements(ctx, &case.consequent, in_loop, scan);
            }
        }
        _ => {}
    }
}

fn classify_var_init<'a>(
    ctx: &ScanCtx<'a>,
    var_name: &str,
    init: &'a Expression<'a>,
    in_loop: bool,
    cursor_stepped: &mut bool,
    scan: &mut FunctionScan,
) {
    let unwrapped = unwrap_expr(init);

    // 1. Track stripped pointer string (`const refPath = ref.slice(1)` / `ref.slice(2)` / `ref.replace(/^#\//, "")`).
    if let Some(prefix_kind) = detect_prefix_strip(unwrapped, ctx.ref_param, &scan.stripped_vars) {
        scan.stripped_vars.insert(var_name.to_string());
        if scan.prefix.is_none() || matches!(prefix_kind, PrefixHandling::StripHashSlash) {
            scan.prefix = Some(prefix_kind);
        }
    }

    // 2. Track split segment array (`const path = ref.slice(1).split("/").filter(Boolean)`).
    if expr_is_split_segments(unwrapped, scan) {
        scan.split_vars.insert(var_name.to_string());
    }

    // 3. Track dialect defs key (`const defsKey = ctx.version === ... ? "$defs" : "definitions"`).
    if expr_selects_defs_key(unwrapped) {
        scan.defs_key_vars.insert(var_name.to_string());
        scan.mentions_defs_or_definitions = true;
    }

    // 4. Track decoded segment variable (`const key = decode(segment)`, `const seg = path[1]`, or `segment.replace(...)`).
    if expr_decodes_segment(unwrapped, scan)
        || matches!(unwrap_expr(unwrapped), Expression::ComputedMemberExpression(cm) if expr_is_split_segments(&cm.object, scan))
    {
        scan.decoded_key_vars.insert(var_name.to_string());
    }

    // 4b. Track fixed-lookup result variable (`const def = ctx.defs[defName]`).
    if !in_loop
        && matches!(unwrap_expr(unwrapped), Expression::ComputedMemberExpression(cm) if expr_mentions_any_ident(&cm.expression, &scan.decoded_key_vars))
    {
        scan.looked_up_def_vars.insert(var_name.to_string());
    }

    // 5. Track cursor variable initialized from root/ctx param (`let target = ctx.rootSchema` or `let cur = doc`).
    if !in_loop && is_root_cursor_init(unwrapped, ctx.ref_param, ctx.other_params) {
        scan.cursor_vars.insert(var_name.to_string());
    }

    // 6. Track cursor step into local variable inside a loop (`const next = cur[key]`).
    if in_loop && is_cursor_index_read(unwrapped, &scan.cursor_vars) {
        scan.loop_steps_cursor = true;
        scan.cursor_vars.insert(var_name.to_string());
        *cursor_stepped = true;
    }
}

fn check_assignment<'a>(
    ctx: &ScanCtx<'a>,
    assign: &'a AssignmentExpression<'a>,
    in_loop: bool,
    cursor_stepped: &mut bool,
    scan: &mut FunctionScan,
) {
    if assign.operator != AssignmentOperator::Assign {
        return;
    }
    let AssignmentTarget::AssignmentTargetIdentifier(id) = &assign.left else { return };
    let target_name = id.name.as_str();
    let rhs = unwrap_expr(&assign.right);

    if in_loop {
        if scan.cursor_vars.contains(target_name) && is_cursor_index_read(rhs, &scan.cursor_vars) {
            scan.loop_steps_cursor = true;
            *cursor_stepped = true;
        } else if scan.decoded_key_vars.contains(target_name) {
            // Sequential reassignment on decoded key: `k = k.replace(...)`
            extract_decode_steps_from_expr(ctx, rhs, scan);
        }
    }
}

fn check_if_condition<'a>(
    ctx: &ScanCtx<'a>,
    test: &'a Expression<'a>,
    consequent: &'a Statement<'a>,
    in_loop: bool,
    cursor_stepped: bool,
    span: Span,
    scan: &mut FunctionScan,
) {
    // 1. Detect remote `$ref` base URL resolution on `!ref.startsWith("#")` branch.
    if is_negated_hash_prefix_check(test, ctx.ref_param) && stmt_performs_remote_resolution(consequent) {
        push_unique(&mut scan.unknown_reasons, "unresolved remote $ref base URL resolution is outside local JSON Pointer scope");
    }

    // 2. Detect `if (!seg) continue` / `if (seg === "") continue` inside loop -> empty-token filtering.
    if in_loop && is_empty_segment_check(test, &scan.decoded_key_vars) && stmt_exits_iteration(consequent) {
        scan.filters_empty = true;
    }

    // 3. Detect `Array.isArray(target)` array-indexing branch inside traversal loop -> Unknown blocker.
    if in_loop && expr_checks_is_array(test, &scan.cursor_vars) && stmt_does_array_indexing(consequent) {
        scan.loop_handles_array_index = true;
        push_unique(
            &mut scan.unknown_reasons,
            "JSON Pointer array indexing (`-` or numeric array index) is outside object-traversal proof scope",
        );
    }

    // 4. Detect own-property check inside loop (`Object.prototype.hasOwnProperty.call`, `Object.hasOwn`, `in`).
    if in_loop && expr_checks_own_property(test) {
        scan.loop_checks_own_property = true;
    }

    // 5. Detect truthiness rejection of falsy leaf (`false`) AFTER stepping cursor inside loop.
    if in_loop && cursor_stepped && expr_is_bare_falsy_check(test, &scan.cursor_vars) && stmt_throws_or_returns_empty(consequent) {
        scan.loop_rejects_falsy_leaf = true;
    }

    // 6. Detect fixed-def-lookup dialect check (`if (path[0] === defsKey)` or `if (path[0] === "$defs")`).
    if !in_loop && expr_checks_fixed_defs_section(test, &scan.split_vars, &scan.defs_key_vars) {
        scan.fixed_checks_defs_key = true;
        scan.fixed_index_0 = true;
        scan.fixed_span.get_or_insert(span);
    }

    // 7. Detect fixed-def-lookup truthiness rejection (`if (!defName || !ctx.defs[defName]) throw ...` or `const d = ctx.defs[k]; if (!d) throw ...`).
    if !in_loop
        && !scan.has_segment_loop
        && (expr_has_falsy_lookup_rejection(test, &scan.decoded_key_vars) || expr_is_bare_falsy_check(test, &scan.looked_up_def_vars))
        && stmt_throws_or_returns_empty(consequent)
    {
        scan.fixed_rejects_falsy_leaf = true;
    }

    // 8. Detect terminal validation after traversal loop.
    if !in_loop && scan.has_segment_loop {
        if expr_validates_schema_object_or_boolean(test, &scan.cursor_vars) {
            scan.validates_schema_terminal = true;
            scan.terminal_span.get_or_insert(span);
        } else if expr_rejects_boolean_terminal(test, &scan.cursor_vars) && stmt_throws_or_returns_empty(consequent) {
            scan.validates_schema_terminal = true;
            scan.rejects_boolean_terminal = true;
            scan.terminal_span.get_or_insert(span);
        } else if expr_is_bare_falsy_check(test, &scan.cursor_vars) && stmt_throws_or_returns_empty(consequent) {
            scan.rejects_falsy_terminal = true;
            scan.terminal_span.get_or_insert(span);
        }
    }
}

fn scan_expr<'a>(ctx: &ScanCtx<'a>, expr: &'a Expression<'a>, in_loop: bool, scan: &mut FunctionScan) {
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => {
            let Some(v) = s.value.as_str() else { return };
            if v == "$defs" || v == "definitions" {
                scan.mentions_defs_or_definitions = true;
            }
            if v == "$dynamicRef" || v == "$dynamicAnchor" || v == "$recursiveRef" || v == "$recursiveAnchor" {
                push_unique(
                    &mut scan.unknown_reasons,
                    "dynamic $dynamicRef/$dynamicAnchor resolution is outside static local JSON Pointer scope",
                );
            }
            let lower = v.to_ascii_lowercase();
            if lower.contains("json pointer") || lower.contains("rfc 6901") || lower.contains("rfc6901") || lower.contains("$ref") {
                scan.mentions_pointer_error_or_doc = true;
            }
        }
        Expression::TemplateLiteral(t) => {
            for q in &t.quasis {
                let lower = q.value.raw.as_str().to_ascii_lowercase();
                if lower.contains("json pointer") || lower.contains("rfc 6901") || lower.contains("$ref") {
                    scan.mentions_pointer_error_or_doc = true;
                }
            }
            for e in &t.expressions {
                scan_expr(ctx, e, in_loop, scan);
            }
        }
        Expression::StaticMemberExpression(mem) => {
            let prop = mem.property.name.as_str();
            if prop == "$defs" || prop == "definitions" {
                scan.mentions_defs_or_definitions = true;
            }
            if prop == "$dynamicRef" || prop == "$dynamicAnchor" || prop == "$recursiveRef" || prop == "$recursiveAnchor" {
                push_unique(
                    &mut scan.unknown_reasons,
                    "dynamic $dynamicRef/$dynamicAnchor resolution is outside static local JSON Pointer scope",
                );
            }
            // Recursive `$ref` dereference inside the pointer resolver loop.
            if in_loop && prop == "$ref" && expr_mentions_any_ident(&mem.object, &scan.cursor_vars) {
                push_unique(
                    &mut scan.unknown_reasons,
                    "cyclic nested $ref dereferencing inside resolver loop is outside single-pointer scope",
                );
            }
            scan_expr(ctx, &mem.object, in_loop, scan);
        }
        Expression::ComputedMemberExpression(cm) => {
            // Detect fixed index `segments[0]` and `segments[1]` outside a loop.
            if !in_loop && expr_is_split_segments(&cm.object, scan) {
                if number_literal(&cm.expression) == Some(0.0) {
                    scan.fixed_index_0 = true;
                    scan.fixed_span.get_or_insert(cm.span);
                } else if number_literal(&cm.expression) == Some(1.0) {
                    scan.fixed_index_1 = true;
                    scan.fixed_span.get_or_insert(cm.span);
                }
            }
            scan_expr(ctx, &cm.object, in_loop, scan);
            scan_expr(ctx, &cm.expression, in_loop, scan);
        }
        Expression::CallExpression(call) => {
            scan_call_expr(ctx, call, in_loop, scan);
        }
        Expression::NewExpression(ne) => {
            if let Expression::Identifier(id) = unwrap_expr(&ne.callee)
                && id.name.as_str() == "URL"
            {
                push_unique(&mut scan.unknown_reasons, "unresolved remote $ref base URL (`new URL`) is outside local JSON Pointer scope");
            }
            for a in &ne.arguments {
                if let Some(e) = arg_as_expr(a) {
                    scan_expr(ctx, e, in_loop, scan);
                }
            }
        }
        Expression::BinaryExpression(b) => {
            scan_expr(ctx, &b.left, in_loop, scan);
            scan_expr(ctx, &b.right, in_loop, scan);
        }
        Expression::LogicalExpression(l) => {
            scan_expr(ctx, &l.left, in_loop, scan);
            scan_expr(ctx, &l.right, in_loop, scan);
        }
        Expression::ConditionalExpression(c) => {
            scan_expr(ctx, &c.test, in_loop, scan);
            scan_expr(ctx, &c.consequent, in_loop, scan);
            scan_expr(ctx, &c.alternate, in_loop, scan);
        }
        Expression::UnaryExpression(u) => {
            scan_expr(ctx, &u.argument, in_loop, scan);
        }
        Expression::AssignmentExpression(a) => {
            scan_expr(ctx, &a.right, in_loop, scan);
        }
        Expression::SequenceExpression(s) => {
            for e in &s.expressions {
                scan_expr(ctx, e, in_loop, scan);
            }
        }
        Expression::ArrayExpression(arr) => {
            for el in &arr.elements {
                if let Some(e) = el.as_expression() {
                    scan_expr(ctx, e, in_loop, scan);
                }
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop {
                    scan_expr(ctx, &p.value, in_loop, scan);
                }
            }
        }
        Expression::ChainExpression(ch) => match &ch.expression {
            oxc_ast::ast::ChainElement::CallExpression(call) => scan_call_expr(ctx, call, in_loop, scan),
            oxc_ast::ast::ChainElement::ComputedMemberExpression(cm) => {
                scan_expr(ctx, &cm.object, in_loop, scan);
                scan_expr(ctx, &cm.expression, in_loop, scan);
            }
            oxc_ast::ast::ChainElement::StaticMemberExpression(sm) => {
                scan_expr(ctx, &sm.object, in_loop, scan);
            }
            _ => {}
        },
        _ => {}
    }
}

fn scan_call_expr<'a>(ctx: &ScanCtx<'a>, call: &'a CallExpression<'a>, in_loop: bool, scan: &mut FunctionScan) {
    // 1. Check direct self-recursion (`resolveRef(...)` inside `resolveRef`).
    if let Expression::Identifier(id) = unwrap_expr(&call.callee) {
        let name = id.name.as_str();
        if name == ctx.self_fn_name {
            push_unique(&mut scan.unknown_reasons, "cyclic recursive JSON Pointer resolver is outside acyclic proof scope");
        }
        // Check URI percent-decoding (`decodeURIComponent` / `decodeURI`).
        if name == "decodeURIComponent" || name == "decodeURI" {
            push_unique(
                &mut scan.unknown_reasons,
                "URI percent-decoding (`decodeURIComponent`/`decodeURI`) requires RFC 6901 §6 URI fragment semantics",
            );
        }
        if name == "fetch" {
            push_unique(&mut scan.unknown_reasons, "remote $ref fetch is outside offline local JSON Pointer scope");
        }
    }

    // 2. Check method calls: `.split("/")`, `.filter(Boolean)`, `.slice(1)`, `.replace(...)`, `.reduce(...)`, `.map(...)`.
    if let Some((obj, method)) = call_member_parts(call) {
        if method == "split" && call.arguments.first().and_then(arg_as_expr).and_then(string_literal) == Some("/") {
            scan.has_split_slash = true;
            scan.split_span.get_or_insert(call.span);
            // Check if `obj` stripped `#/` right before `.split("/")` (`refPath.slice(1).split("/")` or `ref.slice(2).split("/")`).
            if let Some(p) = detect_prefix_strip(obj, ctx.ref_param, &scan.stripped_vars) {
                if matches!(p, PrefixHandling::StripHashSlash) {
                    scan.prefix = Some(PrefixHandling::StripHashSlash);
                    scan.strips_leading_empty_on_split = true;
                } else if scan.prefix.is_none() {
                    scan.prefix = Some(p);
                }
            }
            // Check if `obj` decoded `~1`/`~0` BEFORE `.split("/")`!
            if expr_contains_pointer_escape_replace(obj) {
                scan.decode_before_split = true;
                scan.decode_span.get_or_insert(obj.span());
            }
        }

        if method == "filter" && expr_is_split_segments(obj, scan) && is_empty_filter_callback(call) {
            scan.filters_empty = true;
        }

        if method == "slice"
            && expr_is_split_segments(obj, scan)
            && call.arguments.first().and_then(arg_as_expr).and_then(number_literal) == Some(1.0)
        {
            scan.strips_leading_empty_on_split = true;
        }

        if method == "shift" && expr_is_split_segments(obj, scan) {
            scan.strips_leading_empty_on_split = true;
        }

        // Handle `.reduce((cur, seg) => ..., root)` functional traversal!
        if method == "reduce" && expr_is_split_segments(obj, scan) {
            scan.has_segment_loop = true;
            scan.loop_span.get_or_insert(call.span);
            if let Some(cb) = call.arguments.first().and_then(arg_as_expr) {
                scan_reduce_callback(ctx, cb, scan);
            }
        }

        // Handle `.map(decodeFn)` on split segments!
        if method == "map"
            && expr_is_split_segments(obj, scan)
            && let Some(cb) = call.arguments.first().and_then(arg_as_expr)
        {
            inspect_decode_callback(ctx, cb, call.span, scan);
        }
    }

    // Direct decode inspection for `.replace` / `.replaceAll` calls or helper calls on segments.
    if is_replace_method_call(call) && !scan.decode_before_split {
        if is_percent_decode_replace(call) {
            push_unique(&mut scan.unknown_reasons, "custom %XX URI percent-decoding is outside local RFC 6901 unescaping scope");
        }
        // Only extract from the outermost call of a `.replace(...).replace(...)` chain.
        if scan.decode_ops.is_empty() && !scan.decode_single_pass_rfc6901 {
            let mut steps = Vec::new();
            let mut single_pass = false;
            collect_replace_chain_from_call(call, &mut steps, &mut single_pass);
            if single_pass {
                scan.decode_single_pass_rfc6901 = true;
                scan.decode_span.get_or_insert(call.span);
            } else if !steps.is_empty() {
                scan.decode_ops = steps;
                scan.decode_span.get_or_insert(call.span);
            }
        }
    } else if call_takes_segment_arg(call, scan) {
        // Call to a helper function on a segment (e.g. `decodeJSONPointerSegment(segment)`).
        inspect_helper_decode_call(ctx, call, scan);
    }

    // Recurse into callee object and arguments.
    if let Some((obj, _)) = call_member_parts(call) {
        scan_expr(ctx, obj, in_loop, scan);
    }
    for arg in &call.arguments {
        if let Some(e) = arg_as_expr(arg) {
            scan_expr(ctx, e, in_loop, scan);
        }
    }
}

// ---------------------------------------------------------------------------
// Decode Extraction Helpers (local & cross-file)
// ---------------------------------------------------------------------------

fn is_replace_method_call(call: &CallExpression<'_>) -> bool {
    matches!(call_member_parts(call), Some((_, "replace" | "replaceAll")))
}

fn is_percent_decode_replace(call: &CallExpression<'_>) -> bool {
    if let Some(arg0) = call.arguments.first().and_then(arg_as_expr)
        && let Expression::RegExpLiteral(re) = unwrap_expr(arg0)
    {
        let pat = re.regex.pattern.text.as_str();
        return pat.contains('%') && (pat.contains("0-9") || pat.contains("a-f") || pat.contains("A-F"));
    }
    false
}

fn expr_contains_pointer_escape_replace(expr: &Expression<'_>) -> bool {
    let mut steps = Vec::new();
    let mut single_pass = false;
    collect_replace_chain(expr, &mut steps, &mut single_pass);
    single_pass || !steps.is_empty()
}

fn collect_replace_chain(expr: &Expression<'_>, steps: &mut Vec<ReplaceStep>, single_pass: &mut bool) {
    if let Expression::CallExpression(call) = unwrap_expr(expr) {
        collect_replace_chain_from_call(call, steps, single_pass);
    }
}

fn collect_replace_chain_from_call(call: &CallExpression<'_>, steps: &mut Vec<ReplaceStep>, single_pass: &mut bool) {
    let Some((obj, method)) = call_member_parts(call) else { return };
    if method != "replace" && method != "replaceAll" {
        return;
    }
    // Recurse into receiver FIRST so `steps` is in left-to-right execution order!
    collect_replace_chain(obj, steps, single_pass);

    let Some(arg0) = call.arguments.first().and_then(arg_as_expr) else { return };
    let Some(arg1) = call.arguments.get(1).and_then(arg_as_expr) else { return };

    // Single-pass regex decoder: `.replace(/~([01])/g, ...)` or `.replace(/~[01]/g, ...)` or `.replace(/~1|~0/g, ...)`
    if let Expression::RegExpLiteral(re) = unwrap_expr(arg0) {
        let pat = re.regex.pattern.text.as_str();
        let is_global = re.regex.flags.contains(oxc_ast::ast::RegExpFlags::G) || method == "replaceAll";
        if is_global
            && (pat == "~([01])" || pat == "~[01]" || pat == "~1|~0" || pat == "~0|~1" || pat == "~(0|1)" || pat == "~(1|0)")
            && matches!(unwrap_expr(arg1), Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
        {
            *single_pass = true;
            return;
        }
        if let Some(repl) = string_literal(arg1) {
            if pat == "~1" && repl == "/" {
                steps.push(ReplaceStep { kind: EscapeKind::Slash, global: is_global });
            } else if pat == "~0" && repl == "~" {
                steps.push(ReplaceStep { kind: EscapeKind::Tilde, global: is_global });
            }
        }
        return;
    }

    if let (Some(pat), Some(repl)) = (string_literal(arg0), string_literal(arg1)) {
        let is_global = method == "replaceAll";
        if pat == "~1" && repl == "/" {
            steps.push(ReplaceStep { kind: EscapeKind::Slash, global: is_global });
        } else if pat == "~0" && repl == "~" {
            steps.push(ReplaceStep { kind: EscapeKind::Tilde, global: is_global });
        }
    }
}

fn extract_decode_steps_from_expr<'a>(ctx: &ScanCtx<'a>, expr: &'a Expression<'a>, scan: &mut FunctionScan) {
    let mut steps = Vec::new();
    let mut single_pass = false;
    collect_replace_chain(expr, &mut steps, &mut single_pass);
    if single_pass {
        scan.decode_single_pass_rfc6901 = true;
        scan.decode_span.get_or_insert(expr.span());
    } else if !steps.is_empty() {
        scan.decode_ops.extend(steps);
        scan.decode_span.get_or_insert(expr.span());
    } else if let Expression::CallExpression(call) = unwrap_expr(expr) {
        inspect_helper_decode_call(ctx, call, scan);
    }
}

fn inspect_decode_callback<'a>(ctx: &ScanCtx<'a>, cb: &'a Expression<'a>, span: Span, scan: &mut FunctionScan) {
    match unwrap_expr(cb) {
        Expression::ArrowFunctionExpression(a) => {
            if let Some(body) = arrow_body_ref(&a.body) {
                inspect_fn_body_for_decode(ctx.module, ctx.modules, body, a.span, scan, 0);
            }
        }
        Expression::FunctionExpression(f) => {
            if let Some(b) = &f.body {
                inspect_fn_body_for_decode(ctx.module, ctx.modules, FnBodyRef::Block(b), f.span, scan, 0);
            }
        }
        Expression::Identifier(id) => {
            if let Some((target_mod, fv)) = resolve_callee(ctx.module, ctx.modules, cb, ctx.local_fns) {
                inspect_fn_body_for_decode(target_mod, ctx.modules, fv.body, fv.fn_span, scan, 0);
            } else if id.name.as_str() == "decodeURIComponent" || id.name.as_str() == "decodeURI" {
                push_unique(
                    &mut scan.unknown_reasons,
                    "URI percent-decoding (`decodeURIComponent`/`decodeURI`) requires RFC 6901 §6 URI fragment semantics",
                );
            } else {
                let _ = span;
                scan.decode_opaque_helper.get_or_insert_with(|| id.name.as_str().to_string());
            }
        }
        _ => {}
    }
}

fn inspect_helper_decode_call<'a>(ctx: &ScanCtx<'a>, call: &'a CallExpression<'a>, scan: &mut FunctionScan) {
    let callee_name = match unwrap_expr(&call.callee) {
        Expression::Identifier(id) => id.name.as_str().to_string(),
        Expression::StaticMemberExpression(m) => {
            // Skip standard built-ins like `Object.hasOwn`, `Array.isArray`, `String`, `Number`.
            if let Expression::Identifier(obj) = unwrap_expr(&m.object)
                && matches!(obj.name.as_str(), "Object" | "Array" | "Reflect" | "Math" | "JSON" | "Number" | "String" | "console")
            {
                return;
            }
            m.property.name.as_str().to_string()
        }
        _ => return,
    };
    if matches!(
        callee_name.as_str(),
        "Boolean" | "String" | "Number" | "Error" | "TypeError" | "RangeError" | "parseInt" | "decodeURIComponent" | "decodeURI"
    ) || callee_name == ctx.self_fn_name
    {
        return;
    }

    if let Some((target_mod, fv)) = resolve_callee(ctx.module, ctx.modules, &call.callee, ctx.local_fns) {
        inspect_fn_body_for_decode(target_mod, ctx.modules, fv.body, fv.fn_span, scan, 0);
        if target_mod.file_id == ctx.module.file_id {
            scan.decode_span.get_or_insert(fv.decl_span);
        } else {
            scan.decode_span.get_or_insert(call.span);
        }
    } else if ctx.module.imports.contains_key(&callee_name) {
        // Imported from an external / unresolved package and called directly on a pointer segment!
        scan.decode_opaque_helper.get_or_insert(callee_name);
    }
}

fn inspect_fn_body_for_decode<'a>(
    module: &'a ParsedModule<'a>,
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    body: FnBodyRef<'a>,
    span: Span,
    scan: &mut FunctionScan,
    depth: usize,
) {
    if depth >= MAX_RESOLVE_DEPTH {
        return;
    }
    match body {
        FnBodyRef::Expr(e) => {
            let mut steps = Vec::new();
            let mut single_pass = false;
            collect_replace_chain(e, &mut steps, &mut single_pass);
            if single_pass {
                scan.decode_single_pass_rfc6901 = true;
                scan.decode_span.get_or_insert(span);
            } else if !steps.is_empty() {
                scan.decode_ops.extend(steps);
                scan.decode_span.get_or_insert(span);
            }
            check_expr_for_percent_decode(e, scan);
        }
        FnBodyRef::Block(b) => {
            for stmt in &b.statements {
                match stmt {
                    Statement::ReturnStatement(ret) => {
                        if let Some(arg) = &ret.argument {
                            let mut steps = Vec::new();
                            let mut single_pass = false;
                            collect_replace_chain(arg, &mut steps, &mut single_pass);
                            if single_pass {
                                scan.decode_single_pass_rfc6901 = true;
                                scan.decode_span.get_or_insert(arg.span());
                            } else if !steps.is_empty() {
                                scan.decode_ops.extend(steps);
                                scan.decode_span.get_or_insert(arg.span());
                            }
                            check_expr_for_percent_decode(arg, scan);
                        }
                    }
                    Statement::VariableDeclaration(vd) => {
                        for d in &vd.declarations {
                            if let Some(init) = &d.init {
                                let mut steps = Vec::new();
                                let mut single_pass = false;
                                collect_replace_chain(init, &mut steps, &mut single_pass);
                                if single_pass {
                                    scan.decode_single_pass_rfc6901 = true;
                                    scan.decode_span.get_or_insert(init.span());
                                } else if !steps.is_empty() {
                                    scan.decode_ops.extend(steps);
                                    scan.decode_span.get_or_insert(init.span());
                                }
                                check_expr_for_percent_decode(init, scan);
                            }
                        }
                    }
                    Statement::ExpressionStatement(es) => {
                        if let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression) {
                            let mut steps = Vec::new();
                            let mut single_pass = false;
                            collect_replace_chain(&a.right, &mut steps, &mut single_pass);
                            if single_pass {
                                scan.decode_single_pass_rfc6901 = true;
                                scan.decode_span.get_or_insert(a.span);
                            } else if !steps.is_empty() {
                                scan.decode_ops.extend(steps);
                                scan.decode_span.get_or_insert(a.span);
                            }
                            check_expr_for_percent_decode(&a.right, scan);
                        }
                    }
                    _ => {}
                }
            }
            let _ = (module, modules);
        }
    }
}

fn check_expr_for_percent_decode(expr: &Expression<'_>, scan: &mut FunctionScan) {
    if let Expression::CallExpression(call) = unwrap_expr(expr) {
        if let Expression::Identifier(id) = unwrap_expr(&call.callee)
            && matches!(id.name.as_str(), "decodeURIComponent" | "decodeURI")
        {
            push_unique(
                &mut scan.unknown_reasons,
                "URI percent-decoding (`decodeURIComponent`/`decodeURI`) requires RFC 6901 §6 URI fragment semantics",
            );
        }
        if is_replace_method_call(call) && is_percent_decode_replace(call) {
            push_unique(&mut scan.unknown_reasons, "custom %XX URI percent-decoding is outside local RFC 6901 unescaping scope");
        }
        if let Some((obj, _)) = call_member_parts(call) {
            check_expr_for_percent_decode(obj, scan);
        }
        for a in &call.arguments {
            if let Some(e) = arg_as_expr(a) {
                check_expr_for_percent_decode(e, scan);
            }
        }
    }
}

fn scan_reduce_callback<'a>(ctx: &ScanCtx<'a>, cb: &'a Expression<'a>, scan: &mut FunctionScan) {
    let (params, body) = match unwrap_expr(cb) {
        Expression::ArrowFunctionExpression(a) => {
            let Some(body) = arrow_body_ref(&a.body) else { return };
            (&a.params, body)
        }
        Expression::FunctionExpression(f) => {
            let Some(b) = &f.body else { return };
            (&f.params, FnBodyRef::Block(b))
        }
        _ => return,
    };
    if let Some(acc) = params.items.first().and_then(|p| binding_ident(&p.pattern)) {
        scan.cursor_vars.insert(acc);
    }
    if let Some(seg) = params.items.get(1).and_then(|p| binding_ident(&p.pattern)) {
        scan.decoded_key_vars.insert(seg);
    }
    match body {
        FnBodyRef::Block(b) => {
            let mut stepped = false;
            for stmt in &b.statements {
                scan_statement(ctx, stmt, true, &mut stepped, scan);
                if let Statement::ReturnStatement(ret) = stmt
                    && let Some(arg) = &ret.argument
                    && is_cursor_index_read(arg, &scan.cursor_vars)
                {
                    scan.loop_steps_cursor = true;
                }
            }
        }
        FnBodyRef::Expr(e) => {
            scan_expr(ctx, e, true, scan);
            if is_cursor_index_read(e, &scan.cursor_vars) || expr_contains_cursor_index(e, &scan.cursor_vars) {
                scan.loop_steps_cursor = true;
            }
        }
    }
}

fn expr_contains_cursor_index(expr: &Expression<'_>, cursors: &BTreeSet<String>) -> bool {
    if is_cursor_index_read(expr, cursors) {
        return true;
    }
    match unwrap_expr(expr) {
        Expression::ConditionalExpression(c) => {
            expr_contains_cursor_index(&c.consequent, cursors) || expr_contains_cursor_index(&c.alternate, cursors)
        }
        Expression::LogicalExpression(l) => expr_contains_cursor_index(&l.left, cursors) || expr_contains_cursor_index(&l.right, cursors),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Structural Pattern Predicates
// ---------------------------------------------------------------------------

fn detect_prefix_strip(expr: &Expression<'_>, ref_param: &str, stripped_vars: &BTreeSet<String>) -> Option<PrefixHandling> {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return None };
    let (obj, method) = call_member_parts(call)?;

    // `ref.slice(1)` / `ref.substring(1)` -> StripHash; `ref.slice(2)` -> StripHashSlash
    // `refPath.slice(1)` (where `refPath` already stripped `#`) -> StripHashSlash!
    if matches!(method, "slice" | "substring" | "substr")
        && let Some(n) = call.arguments.first().and_then(arg_as_expr).and_then(number_literal)
    {
        if is_ident(obj, ref_param) {
            if n == 1.0 {
                return Some(PrefixHandling::StripHash);
            }
            if n == 2.0 {
                return Some(PrefixHandling::StripHashSlash);
            }
        }
        if let Expression::Identifier(id) = unwrap_expr(obj)
            && stripped_vars.contains(id.name.as_str())
            && n == 1.0
        {
            return Some(PrefixHandling::StripHashSlash);
        }
        // Chained: `ref.slice(1).slice(1)`
        if let Some(PrefixHandling::StripHash) = detect_prefix_strip(obj, ref_param, stripped_vars)
            && n == 1.0
        {
            return Some(PrefixHandling::StripHashSlash);
        }
    }

    if matches!(method, "replace" | "replaceAll")
        && is_ident(obj, ref_param)
        && let Some(arg0) = call.arguments.first().and_then(arg_as_expr)
    {
        if let Expression::RegExpLiteral(re) = unwrap_expr(arg0) {
            let pat = re.regex.pattern.text.as_str();
            if pat == "^#\\/" || pat == "^#/" {
                return Some(PrefixHandling::StripHashSlash);
            }
            if pat == "^#" {
                return Some(PrefixHandling::StripHash);
            }
            if pat == "^#\\/?" || pat == "^#/?" {
                return Some(PrefixHandling::StripHashOptional);
            }
        } else if let Some(s) = string_literal(arg0) {
            if s == "#/" {
                return Some(PrefixHandling::StripHashSlash);
            }
            if s == "#" {
                return Some(PrefixHandling::StripHash);
            }
        }
    }

    None
}

fn expr_is_split_segments(expr: &Expression<'_>, scan: &FunctionScan) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => scan.split_vars.contains(id.name.as_str()),
        Expression::CallExpression(call) => {
            if let Some((obj, method)) = call_member_parts(call) {
                if method == "split" && call.arguments.first().and_then(arg_as_expr).and_then(string_literal) == Some("/") {
                    return true;
                }
                if matches!(method, "filter" | "map" | "slice") {
                    return expr_is_split_segments(obj, scan);
                }
            }
            false
        }
        Expression::ConditionalExpression(c) => expr_is_split_segments(&c.consequent, scan) || expr_is_split_segments(&c.alternate, scan),
        _ => false,
    }
}

fn expr_has_decode_map(expr: &Expression<'_>) -> bool {
    if let Expression::CallExpression(call) = unwrap_expr(expr)
        && let Some((obj, method)) = call_member_parts(call)
    {
        return method == "map" || expr_has_decode_map(obj);
    }
    false
}

fn expr_selects_defs_key(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::ConditionalExpression(c) => {
            matches!(string_literal(&c.consequent), Some("$defs" | "definitions"))
                || matches!(string_literal(&c.alternate), Some("$defs" | "definitions"))
        }
        Expression::StringLiteral(s) => matches!(s.value.as_str(), Some("$defs" | "definitions")),
        _ => false,
    }
}

fn expr_decodes_segment(expr: &Expression<'_>, scan: &FunctionScan) -> bool {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => is_replace_method_call(call) || call_takes_segment_arg(call, scan),
        Expression::ConditionalExpression(c) => expr_decodes_segment(&c.consequent, scan) || expr_decodes_segment(&c.alternate, scan),
        _ => false,
    }
}

fn call_takes_segment_arg(call: &CallExpression<'_>, scan: &FunctionScan) -> bool {
    let Some(arg0) = call.arguments.first().and_then(arg_as_expr) else { return false };
    match unwrap_expr(arg0) {
        Expression::Identifier(id) => scan.decoded_key_vars.contains(id.name.as_str()),
        Expression::ComputedMemberExpression(cm) => expr_is_split_segments(&cm.object, scan),
        _ => false,
    }
}

fn is_empty_filter_callback(call: &CallExpression<'_>) -> bool {
    let Some(cb) = call.arguments.first().and_then(arg_as_expr) else { return false };
    match unwrap_expr(cb) {
        Expression::Identifier(id) => id.name.as_str() == "Boolean",
        Expression::ArrowFunctionExpression(a) => {
            let Some(p) = a.params.items.first().and_then(|p| binding_ident(&p.pattern)) else { return false };
            match arrow_body_ref(&a.body) {
                Some(FnBodyRef::Expr(e)) => is_nonempty_predicate_expr(e, &p),
                Some(FnBodyRef::Block(b)) => {
                    if let Some(Statement::ReturnStatement(r)) = b.statements.first()
                        && let Some(e) = &r.argument
                    {
                        is_nonempty_predicate_expr(e, &p)
                    } else {
                        false
                    }
                }
                None => false,
            }
        }
        _ => false,
    }
}

fn is_nonempty_predicate_expr(expr: &Expression<'_>, param: &str) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => id.name.as_str() == param,
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            matches!(unwrap_expr(&u.argument), Expression::UnaryExpression(inner) if inner.operator == UnaryOperator::LogicalNot && is_ident(&inner.argument, param))
        }
        Expression::BinaryExpression(b) => {
            // `s !== ""` or `s.length > 0` or `s.length !== 0`
            let cmp_empty = matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality)
                && ((is_ident(&b.left, param) && string_literal(&b.right) == Some(""))
                    || (is_ident(&b.right, param) && string_literal(&b.left) == Some("")));
            let cmp_len = matches!(b.operator, BinaryOperator::GreaterThan | BinaryOperator::StrictInequality | BinaryOperator::Inequality)
                && is_member_of_ident(&b.left, param, "length")
                && number_literal(&b.right) == Some(0.0);
            cmp_empty || cmp_len
        }
        _ => false,
    }
}

fn is_root_cursor_init(expr: &Expression<'_>, ref_param: &str, all_params: &[String]) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            name != ref_param && all_params.iter().any(|p| p == name)
        }
        Expression::StaticMemberExpression(m) => {
            // e.g. `ctx.rootSchema` or `this.root`
            match unwrap_expr(&m.object) {
                Expression::Identifier(id) => {
                    let name = id.name.as_str();
                    name != ref_param && all_params.iter().any(|p| p == name)
                }
                Expression::ThisExpression(_) => true,
                _ => false,
            }
        }
        _ => false,
    }
}

fn is_cursor_index_read(expr: &Expression<'_>, cursors: &BTreeSet<String>) -> bool {
    match unwrap_expr(expr) {
        Expression::ComputedMemberExpression(cm) => expr_mentions_any_ident(&cm.object, cursors),
        Expression::ChainExpression(ch) => {
            matches!(&ch.expression, oxc_ast::ast::ChainElement::ComputedMemberExpression(cm) if expr_mentions_any_ident(&cm.object, cursors))
        }
        _ => false,
    }
}

fn is_negated_hash_prefix_check(test: &Expression<'_>, ref_param: &str) -> bool {
    if let Expression::UnaryExpression(u) = unwrap_expr(test)
        && u.operator == UnaryOperator::LogicalNot
        && let Expression::CallExpression(call) = unwrap_expr(&u.argument)
        && let Some((obj, "startsWith")) = call_member_parts(call)
        && is_ident(obj, ref_param)
        && call.arguments.first().and_then(arg_as_expr).and_then(string_literal).is_some_and(|s| s.starts_with('#'))
    {
        return true;
    }
    false
}

fn stmt_performs_remote_resolution(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ThrowStatement(_) => false,
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(expr_performs_remote_resolution),
        Statement::BlockStatement(b) => b.body.iter().any(stmt_performs_remote_resolution),
        Statement::VariableDeclaration(vd) => vd.declarations.iter().filter_map(|d| d.init.as_ref()).any(expr_performs_remote_resolution),
        Statement::ExpressionStatement(es) => expr_performs_remote_resolution(&es.expression),
        Statement::IfStatement(ifs) => {
            stmt_performs_remote_resolution(&ifs.consequent) || ifs.alternate.as_ref().is_some_and(|a| stmt_performs_remote_resolution(a))
        }
        _ => false,
    }
}

fn expr_performs_remote_resolution(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::NewExpression(ne) => matches!(unwrap_expr(&ne.callee), Expression::Identifier(id) if id.name.as_str() == "URL"),
        Expression::CallExpression(call) => {
            if let Expression::Identifier(id) = unwrap_expr(&call.callee) {
                let n = id.name.as_str().to_ascii_lowercase();
                if n == "fetch" || n.contains("remote") || n.contains("external") || n.contains("resolveurl") {
                    return true;
                }
            }
            if let Some((obj, method)) = call_member_parts(call) {
                if method == "get" && expr_mentions_remote_word(obj) {
                    return true;
                }
                if expr_performs_remote_resolution(obj) {
                    return true;
                }
            }
            call.arguments.iter().filter_map(arg_as_expr).any(expr_performs_remote_resolution)
        }
        Expression::AwaitExpression(aw) => expr_performs_remote_resolution(&aw.argument),
        _ => false,
    }
}

fn expr_mentions_remote_word(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => {
            let l = id.name.as_str().to_ascii_lowercase();
            l.contains("remote") || l.contains("external") || l.contains("baseurl") || l.contains("registry")
        }
        Expression::StaticMemberExpression(m) => {
            let l = m.property.name.as_str().to_ascii_lowercase();
            l.contains("remote") || l.contains("external") || l.contains("baseurl") || expr_mentions_remote_word(&m.object)
        }
        _ => false,
    }
}

fn is_empty_segment_check(test: &Expression<'_>, key_vars: &BTreeSet<String>) -> bool {
    match unwrap_expr(test) {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            matches!(unwrap_expr(&u.argument), Expression::Identifier(id) if key_vars.contains(id.name.as_str()))
        }
        Expression::BinaryExpression(b) => {
            let eq_empty = matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality)
                && ((matches!(unwrap_expr(&b.left), Expression::Identifier(id) if key_vars.contains(id.name.as_str()))
                    && string_literal(&b.right) == Some(""))
                    || (matches!(unwrap_expr(&b.right), Expression::Identifier(id) if key_vars.contains(id.name.as_str()))
                        && string_literal(&b.left) == Some("")));
            let len_zero = matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality)
                && matches!(unwrap_expr(&b.left), Expression::StaticMemberExpression(m) if m.property.name.as_str() == "length" && expr_mentions_any_ident(&m.object, key_vars))
                && number_literal(&b.right) == Some(0.0);
            eq_empty || len_zero
        }
        _ => false,
    }
}

fn stmt_exits_iteration(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ContinueStatement(_) => true,
        Statement::BlockStatement(b) => b.body.first().is_some_and(stmt_exits_iteration),
        _ => false,
    }
}

fn expr_checks_is_array(expr: &Expression<'_>, cursors: &BTreeSet<String>) -> bool {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            matches!(call_member_parts(call), Some((obj, "isArray")) if is_ident(obj, "Array"))
                && call.arguments.first().and_then(arg_as_expr).is_some_and(|a| expr_mentions_any_ident(a, cursors))
        }
        Expression::LogicalExpression(l) => expr_checks_is_array(&l.left, cursors) || expr_checks_is_array(&l.right, cursors),
        _ => false,
    }
}

fn stmt_does_array_indexing(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::BlockStatement(b) => b.body.iter().any(stmt_does_array_indexing),
        Statement::IfStatement(ifs) => {
            expr_mentions_array_index_token(&ifs.test)
                || stmt_does_array_indexing(&ifs.consequent)
                || ifs.alternate.as_ref().is_some_and(|a| stmt_does_array_indexing(a))
        }
        Statement::VariableDeclaration(vd) => vd.declarations.iter().filter_map(|d| d.init.as_ref()).any(expr_mentions_array_index_token),
        Statement::ExpressionStatement(es) => expr_mentions_array_index_token(&es.expression),
        Statement::ReturnStatement(ret) => ret.argument.as_ref().is_some_and(expr_mentions_array_index_token),
        _ => false,
    }
}

fn expr_mentions_array_index_token(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => s.value.as_str() == Some("-"),
        Expression::CallExpression(call) => {
            if let Expression::Identifier(id) = unwrap_expr(&call.callee)
                && matches!(id.name.as_str(), "Number" | "parseInt")
            {
                return true;
            }
            if let Some((obj, "test")) = call_member_parts(call)
                && let Expression::RegExpLiteral(re) = unwrap_expr(obj)
            {
                let pat = re.regex.pattern.text.as_str();
                if pat.contains("0-9") || pat.contains("\\d") {
                    return true;
                }
            }
            call.arguments.iter().filter_map(arg_as_expr).any(expr_mentions_array_index_token)
        }
        Expression::BinaryExpression(b) => expr_mentions_array_index_token(&b.left) || expr_mentions_array_index_token(&b.right),
        Expression::LogicalExpression(l) => expr_mentions_array_index_token(&l.left) || expr_mentions_array_index_token(&l.right),
        Expression::AssignmentExpression(a) => expr_mentions_array_index_token(&a.right),
        Expression::ComputedMemberExpression(cm) => expr_mentions_array_index_token(&cm.expression),
        _ => false,
    }
}

fn expr_checks_own_property(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::UnaryExpression(u) => expr_checks_own_property(&u.argument),
        Expression::LogicalExpression(l) => expr_checks_own_property(&l.left) || expr_checks_own_property(&l.right),
        Expression::BinaryExpression(b) => b.operator == BinaryOperator::In,
        Expression::CallExpression(call) => {
            if let Some((obj, method)) = call_member_parts(call) {
                if method == "hasOwn" && is_ident(obj, "Object") {
                    return true;
                }
                if method == "hasOwnProperty" {
                    return true;
                }
                if method == "call"
                    && let Expression::StaticMemberExpression(m) = unwrap_expr(obj)
                    && m.property.name.as_str() == "hasOwnProperty"
                {
                    return true;
                }
            }
            false
        }
        _ => false,
    }
}

fn expr_is_bare_falsy_check(expr: &Expression<'_>, cursors: &BTreeSet<String>) -> bool {
    match unwrap_expr(expr) {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            matches!(unwrap_expr(&u.argument), Expression::Identifier(id) if cursors.contains(id.name.as_str()))
        }
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::Or => {
            expr_is_bare_falsy_check(&l.left, cursors) || expr_is_bare_falsy_check(&l.right, cursors)
        }
        _ => false,
    }
}

fn expr_checks_fixed_defs_section(expr: &Expression<'_>, split_vars: &BTreeSet<String>, defs_key_vars: &BTreeSet<String>) -> bool {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            let is_seg0 = |e: &Expression<'_>| matches!(unwrap_expr(e), Expression::ComputedMemberExpression(cm) if expr_mentions_any_ident(&cm.object, split_vars) && number_literal(&cm.expression) == Some(0.0));
            let is_defs_key = |e: &Expression<'_>| {
                matches!(string_literal(e), Some("$defs" | "definitions"))
                    || matches!(unwrap_expr(e), Expression::Identifier(id) if defs_key_vars.contains(id.name.as_str()))
            };
            (is_seg0(&b.left) && is_defs_key(&b.right)) || (is_seg0(&b.right) && is_defs_key(&b.left))
        }
        Expression::LogicalExpression(l) => {
            expr_checks_fixed_defs_section(&l.left, split_vars, defs_key_vars)
                || expr_checks_fixed_defs_section(&l.right, split_vars, defs_key_vars)
        }
        _ => false,
    }
}

fn expr_has_falsy_lookup_rejection(expr: &Expression<'_>, key_vars: &BTreeSet<String>) -> bool {
    match unwrap_expr(expr) {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            // `!ctx.defs[defName]` or `!defs[name]`
            matches!(unwrap_expr(&u.argument), Expression::ComputedMemberExpression(cm) if expr_mentions_any_ident(&cm.expression, key_vars))
        }
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::Or => {
            expr_has_falsy_lookup_rejection(&l.left, key_vars) || expr_has_falsy_lookup_rejection(&l.right, key_vars)
        }
        _ => false,
    }
}

fn expr_validates_schema_object_or_boolean(expr: &Expression<'_>, cursors: &BTreeSet<String>) -> bool {
    has_typeof_check(expr, cursors, "boolean") && has_typeof_check(expr, cursors, "object")
}

fn expr_rejects_boolean_terminal(expr: &Expression<'_>, cursors: &BTreeSet<String>) -> bool {
    !has_typeof_check(expr, cursors, "boolean") && has_typeof_neq_check(expr, cursors, "object")
}

fn has_typeof_check(expr: &Expression<'_>, cursors: &BTreeSet<String>, ty: &str) -> bool {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) => {
            let is_typeof = |e: &Expression<'_>| matches!(unwrap_expr(e), Expression::UnaryExpression(u) if u.operator == UnaryOperator::Typeof && expr_mentions_any_ident(&u.argument, cursors));
            (is_typeof(&b.left) && string_literal(&b.right) == Some(ty)) || (is_typeof(&b.right) && string_literal(&b.left) == Some(ty))
        }
        Expression::LogicalExpression(l) => has_typeof_check(&l.left, cursors, ty) || has_typeof_check(&l.right, cursors, ty),
        Expression::UnaryExpression(u) => has_typeof_check(&u.argument, cursors, ty),
        _ => false,
    }
}

fn has_typeof_neq_check(expr: &Expression<'_>, cursors: &BTreeSet<String>, ty: &str) -> bool {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality) => {
            let is_typeof = |e: &Expression<'_>| matches!(unwrap_expr(e), Expression::UnaryExpression(u) if u.operator == UnaryOperator::Typeof && expr_mentions_any_ident(&u.argument, cursors));
            (is_typeof(&b.left) && string_literal(&b.right) == Some(ty)) || (is_typeof(&b.right) && string_literal(&b.left) == Some(ty))
        }
        Expression::LogicalExpression(l) => has_typeof_neq_check(&l.left, cursors, ty) || has_typeof_neq_check(&l.right, cursors, ty),
        _ => false,
    }
}

fn stmt_throws_or_returns_empty(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ThrowStatement(_) => true,
        Statement::ReturnStatement(r) => match &r.argument {
            None => true,
            Some(arg) => matches!(unwrap_expr(arg), Expression::NullLiteral(_)) || is_ident(arg, "undefined"),
        },
        Statement::BlockStatement(b) => b.body.iter().any(stmt_throws_or_returns_empty),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Caller Evidence ($ref -> resolve -> convert -> cache)
// ---------------------------------------------------------------------------

fn find_caller_evidence<'a>(
    resolver_mod: &'a ParsedModule<'a>,
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    resolver_name: &str,
) -> Option<CallerEvidence> {
    // Prefer same-module callers first, then cross-module callers in deterministic path order.
    if let Some(ev) = find_caller_in_module(resolver_mod, resolver_name) {
        return Some(ev);
    }
    for m in modules.values() {
        if m.file_id == resolver_mod.file_id {
            continue;
        }
        let local_alias = m.imports.iter().find_map(|(local, target)| match target {
            ImportTarget::Resolved { file_id, exported_name } if *file_id == resolver_mod.file_id && exported_name == resolver_name => {
                Some(local.as_str())
            }
            _ => None,
        });
        if let Some(alias) = local_alias
            && let Some(ev) = find_caller_in_module(m, alias)
        {
            return Some(ev);
        }
    }
    None
}

fn find_caller_in_module<'a>(module: &'a ParsedModule<'a>, callee_name: &str) -> Option<CallerEvidence> {
    for fv in &module.all_fns {
        if fv.name == callee_name {
            continue;
        }
        let FnBodyRef::Block(block) = fv.body else { continue };
        let mut info = CallerScan::default();
        scan_caller_stmts(&block.statements, callee_name, &mut info);
        if let Some(call_span) = info.call_span {
            let label = match (info.reads_dollar_ref, info.converts_result, info.caches_by_ref) {
                (true, true, true) => format!("caller `{}` reads `$ref`, resolves, converts, and caches result", fv.name),
                (true, true, false) => format!("caller `{}` reads `$ref`, resolves, and converts result", fv.name),
                (true, false, true) => format!("caller `{}` reads `$ref`, resolves, and caches result", fv.name),
                (true, false, false) => format!("caller `{}` passes `$ref` to pointer resolver", fv.name),
                _ => format!("caller `{}` invokes pointer resolver", fv.name),
            };
            return Some(CallerEvidence {
                path: module.path.clone(),
                fn_name: fv.name.clone(),
                reads_dollar_ref: info.reads_dollar_ref,
                converts_result: info.converts_result,
                caches_by_ref: info.caches_by_ref,
                site: module.site(call_span, label),
            });
        }
    }
    None
}

#[derive(Default)]
struct CallerScan {
    reads_dollar_ref: bool,
    ref_vars: BTreeSet<String>,
    resolved_vars: BTreeSet<String>,
    call_span: Option<Span>,
    converts_result: bool,
    caches_by_ref: bool,
}

fn scan_caller_stmts(stmts: &[Statement<'_>], callee_name: &str, info: &mut CallerScan) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    let var = binding_ident(&d.id);
                    let Some(init) = &d.init else { continue };
                    if expr_reads_dollar_ref(init) {
                        info.reads_dollar_ref = true;
                        if let Some(ref v) = var {
                            info.ref_vars.insert(v.clone());
                        }
                    }
                    if let Expression::CallExpression(call) = unwrap_expr(init) {
                        if is_ident(&call.callee, callee_name) {
                            info.call_span.get_or_insert(call.span);
                            if call
                                .arguments
                                .first()
                                .and_then(arg_as_expr)
                                .is_some_and(|a| expr_reads_dollar_ref(a) || expr_mentions_any_ident(a, &info.ref_vars))
                            {
                                info.reads_dollar_ref = true;
                            }
                            if let Some(ref v) = var {
                                info.resolved_vars.insert(v.clone());
                            }
                        } else if !info.resolved_vars.is_empty()
                            && call.arguments.iter().filter_map(arg_as_expr).any(|a| expr_mentions_any_ident(a, &info.resolved_vars))
                        {
                            info.converts_result = true;
                        }
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::CallExpression(call) = unwrap_expr(&es.expression) {
                    if is_ident(&call.callee, callee_name) {
                        info.call_span.get_or_insert(call.span);
                    }
                    if let Some((_, "set")) = call_member_parts(call)
                        && call
                            .arguments
                            .first()
                            .and_then(arg_as_expr)
                            .is_some_and(|a| expr_reads_dollar_ref(a) || expr_mentions_any_ident(a, &info.ref_vars))
                    {
                        info.caches_by_ref = true;
                    }
                } else if let Expression::AssignmentExpression(assign) = unwrap_expr(&es.expression)
                    && let AssignmentTarget::ComputedMemberExpression(cm) = &assign.left
                    && (expr_reads_dollar_ref(&cm.expression) || expr_mentions_any_ident(&cm.expression, &info.ref_vars))
                {
                    info.caches_by_ref = true;
                }
            }
            Statement::IfStatement(ifs) => {
                if expr_reads_dollar_ref(&ifs.test) {
                    info.reads_dollar_ref = true;
                }
                scan_caller_stmts(std::slice::from_ref(&ifs.consequent), callee_name, info);
                if let Some(alt) = &ifs.alternate {
                    scan_caller_stmts(std::slice::from_ref(alt), callee_name, info);
                }
            }
            Statement::BlockStatement(b) => scan_caller_stmts(&b.body, callee_name, info),
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument
                    && let Expression::CallExpression(call) = unwrap_expr(arg)
                {
                    if is_ident(&call.callee, callee_name) {
                        info.call_span.get_or_insert(call.span);
                    } else if !info.resolved_vars.is_empty()
                        && call.arguments.iter().filter_map(arg_as_expr).any(|a| expr_mentions_any_ident(a, &info.resolved_vars))
                    {
                        info.converts_result = true;
                    }
                }
            }
            Statement::TryStatement(t) => {
                scan_caller_stmts(&t.block.body, callee_name, info);
            }
            _ => {}
        }
    }
}

fn expr_reads_dollar_ref(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) => m.property.name.as_str() == "$ref",
        Expression::ComputedMemberExpression(cm) => string_literal(&cm.expression) == Some("$ref"),
        Expression::LogicalExpression(l) => expr_reads_dollar_ref(&l.left) || expr_reads_dollar_ref(&l.right),
        Expression::BinaryExpression(b) => expr_reads_dollar_ref(&b.left) || expr_reads_dollar_ref(&b.right),
        _ => false,
    }
}

fn caller_uses_dynamic_ref<'a>(
    resolver_mod: &'a ParsedModule<'a>,
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    caller: &CallerEvidence,
) -> bool {
    let target_mod = if resolver_mod.path == caller.path { Some(resolver_mod) } else { modules.values().find(|m| m.path == caller.path) };
    let Some(m) = target_mod else { return false };
    let Some(fv) = m.all_fns.iter().find(|f| f.name == caller.fn_name) else { return false };
    let slice = m.text.get(fv.fn_span.start as usize..fv.fn_span.end as usize).unwrap_or("");
    slice.contains("$dynamicRef")
        || slice.contains("$dynamicAnchor")
        || slice.contains("$recursiveRef")
        || slice.contains("$recursiveAnchor")
}

// ---------------------------------------------------------------------------
// Generic Oxc AST Micro-Helpers
// ---------------------------------------------------------------------------

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(t) => expr = &t.expression,
            Expression::TSTypeAssertion(t) => expr = &t.expression,
            Expression::TSNonNullExpression(t) => expr = &t.expression,
            Expression::TSSatisfiesExpression(t) => expr = &t.expression,
            Expression::TSInstantiationExpression(t) => expr = &t.expression,
            _ => return expr,
        }
    }
}

fn binding_ident(pat: &BindingPattern<'_>) -> Option<String> {
    match pat {
        BindingPattern::BindingIdentifier(id) => Some(id.name.as_str().to_string()),
        BindingPattern::AssignmentPattern(a) => binding_ident(&a.left),
        _ => None,
    }
}

fn for_statement_left_ident(left: &oxc_ast::ast::ForStatementLeft<'_>) -> Option<String> {
    match left {
        oxc_ast::ast::ForStatementLeft::VariableDeclaration(vd) => vd.declarations.first().and_then(|d| binding_ident(&d.id)),
        oxc_ast::ast::ForStatementLeft::AssignmentTargetIdentifier(id) => Some(id.name.as_str().to_string()),
        _ => None,
    }
}

fn property_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_string),
        _ => None,
    }
}

fn arg_as_expr<'a>(arg: &'a Argument<'a>) -> Option<&'a Expression<'a>> {
    arg.as_expression()
}

fn string_literal<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => s.value.as_str(),
        Expression::TemplateLiteral(t) if t.expressions.is_empty() => t.quasis.first().map(|q| q.value.raw.as_str()),
        _ => None,
    }
}

fn number_literal(expr: &Expression<'_>) -> Option<f64> {
    match unwrap_expr(expr) {
        Expression::NumericLiteral(n) => Some(n.value),
        _ => None,
    }
}

fn is_ident(expr: &Expression<'_>, name: &str) -> bool {
    matches!(unwrap_expr(expr), Expression::Identifier(id) if id.name.as_str() == name)
}

fn is_member_of_ident(expr: &Expression<'_>, obj: &str, prop: &str) -> bool {
    matches!(unwrap_expr(expr), Expression::StaticMemberExpression(m) if is_ident(&m.object, obj) && m.property.name.as_str() == prop)
}

fn call_member_parts<'a>(call: &'a CallExpression<'a>) -> Option<(&'a Expression<'a>, &'a str)> {
    match unwrap_expr(&call.callee) {
        Expression::StaticMemberExpression(m) => Some((&m.object, m.property.name.as_str())),
        _ => None,
    }
}

fn expr_mentions_any_ident(expr: &Expression<'_>, names: &BTreeSet<String>) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => names.contains(id.name.as_str()),
        Expression::StaticMemberExpression(m) => expr_mentions_any_ident(&m.object, names),
        Expression::ComputedMemberExpression(m) => {
            expr_mentions_any_ident(&m.object, names) || expr_mentions_any_ident(&m.expression, names)
        }
        Expression::BinaryExpression(b) => expr_mentions_any_ident(&b.left, names) || expr_mentions_any_ident(&b.right, names),
        Expression::LogicalExpression(l) => expr_mentions_any_ident(&l.left, names) || expr_mentions_any_ident(&l.right, names),
        Expression::UnaryExpression(u) => expr_mentions_any_ident(&u.argument, names),
        Expression::CallExpression(c) => {
            expr_mentions_any_ident(&c.callee, names)
                || c.arguments.iter().filter_map(arg_as_expr).any(|a| expr_mentions_any_ident(a, names))
        }
        _ => false,
    }
}
