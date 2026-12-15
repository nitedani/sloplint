//! Front-end Oxc AST + cross-file binding extractor for `form-value-redecode`.
//!
//! Structurally extracts paired `URLSearchParams` query/form encoders and decoders using Oxc AST,
//! resolved `SymbolId` bindings, and `Program` module resolutions (zero hardcoded repo, file, or
//! identifier names):
//! - encoder building pairs or calling `.append`/`.set` on `new URLSearchParams(...)` and
//!   serializing via `.toString()` (or `String(params)` / template string),
//! - paired decoder reading `new URLSearchParams(input)` via `.entries()`, `.forEach(...)`,
//!   `for..of`, or `.get`/`.getAll` and passing each entry value `v` to a scalar converter or inline
//!   expression,
//! - second-decode classification:
//!   - `None`: no `decodeURIComponent` on `URLSearchParams` entry values,
//!   - `ConditionalPercentHex`: guards `decodeURIComponent(v)` with a `/%[0-9A-Fa-f]{2}/` check
//!     (inline or via a resolved local/cross-file helper),
//!   - `Unconditional`: calls `decodeURIComponent(v)` unconditionally (or guarded only by empty /
//!     `typeof` / `includes('%')`),
//!   - `EncodeThenDecode`: calls `decodeURIComponent(encodeURIComponent(v))` (exact identity no-op),
//! - soundness blockers (`Unknown`, silent in default CLI) for explicitly nested/double-encoded
//!   wire formats (`encodeURIComponent` before `URLSearchParams`), custom/unresolved encoders or
//!   decoders, shadowed `URLSearchParams`/`decodeURIComponent`/`encodeURIComponent`, unrecognized
//!   guards, non-string-preserving converters, or standalone unmatched decoders.
//!
//! All Oxc AST/semantic inspection stays strictly inside `src/front/`; `src/study/form_redecode.rs`
//! consumes only the parser-free IR types below.

use crate::front::local::LineIndex;
use crate::model::{FileId, FileKind, Program, RepoPath, Resolution};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrayExpressionElement, ArrowFunctionBody, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, Class,
    ClassElement, Declaration, ExportDefaultDeclarationKind, Expression, ForStatementLeft, FormalParameters, ImportDeclarationSpecifier,
    LogicalOperator, ObjectPropertyKind, PropertyKey, RegExpFlags, Statement, UnaryOperator,
};
use oxc_parser::Parser;
use oxc_semantic::{Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];
const MAX_CANDIDATE_FILES: usize = 64;
const MAX_TOTAL_PARSED_FILES: usize = 192;
const MAX_IMPORT_DEPTH: usize = 4;
const MAX_RESOLVE_DEPTH: usize = 6;

// ---------------------------------------------------------------------------
// Public Parser-Free IR (consumed by `src/study/form_redecode.rs`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FormRedecodeSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SecondDecodeMode {
    /// No `decodeURIComponent` is called on `URLSearchParams` entry values.
    None,
    /// `decodeURIComponent(v)` is guarded by a `/%[0-9A-Fa-f]{2}/` predicate (inline or helper).
    ConditionalPercentHex,
    /// `decodeURIComponent(v)` is called unconditionally on every `URLSearchParams` entry value.
    Unconditional,
    /// `decodeURIComponent(encodeURIComponent(v))` is called — an exact identity no-op.
    EncodeThenDecode,
}

impl SecondDecodeMode {
    pub const fn label(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::ConditionalPercentHex => "conditional-percent-hex",
            Self::Unconditional => "unconditional",
            Self::EncodeThenDecode => "encode-then-decode",
        }
    }

    pub const fn description(self) -> &'static str {
        match self {
            Self::None => "single URLSearchParams form decode (no second decodeURIComponent)",
            Self::ConditionalPercentHex => "conditional decodeURIComponent guarded by /%[0-9A-Fa-f]{2}/",
            Self::Unconditional => "unconditional second decodeURIComponent on URLSearchParams entry values",
            Self::EncodeThenDecode => "safe decodeURIComponent(encodeURIComponent(v)) identity",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FormCodecPairIr {
    pub path: String,
    pub name: String,
    pub encoder_name: String,
    pub decoder_name: String,
    pub source_digests: Vec<(String, String)>,
    pub mode: SecondDecodeMode,
    pub catches_uri_error: bool,
    pub sites: Vec<FormRedecodeSite>,
    pub unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone, Default)]
pub struct FormRedecodeProgramIr {
    pub pairs: Vec<FormCodecPairIr>,
}

// ---------------------------------------------------------------------------
// Internal Module & Function Representation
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
    container: Option<String>,
    fn_span: Span,
    params: &'a FormalParameters<'a>,
    body: FnBodyRef<'a>,
}

struct ParsedModule<'a> {
    file_id: FileId,
    path: String,
    text: &'a str,
    lines: LineIndex<'a>,
    source_digest: String,
    semantic: Semantic<'a>,
    imports: BTreeMap<String, ImportTarget>,
    named_reexports: BTreeMap<String, ImportTarget>,
    star_reexports: Vec<FileId>,
    all_fns: Vec<FnView<'a>>,
    top_fns: BTreeMap<String, FnView<'a>>,
    exported_fns: BTreeMap<String, FnView<'a>>,
    top_regex_vars: BTreeMap<String, (String, bool, Span)>,
    mutates_globals: Option<String>,
}

impl<'a> ParsedModule<'a> {
    fn site(&self, span: Span, label: impl Into<String>) -> FormRedecodeSite {
        let loc = self.lines.span(span.start, span.end);
        let raw = self.text.get(span.start as usize..span.end as usize).unwrap_or("");
        FormRedecodeSite {
            path: self.path.clone(),
            line: loc.line,
            column: loc.column,
            label: label.into(),
            excerpt: compact_snippet(raw, 120),
        }
    }
}

#[derive(Debug, Clone)]
struct EncoderCandidate {
    file_id: FileId,
    name: String,
    container: Option<String>,
    site: FormRedecodeSite,
    unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone)]
struct DecoderCandidate {
    name: String,
    container: Option<String>,
    entry_site: FormRedecodeSite,
    primary_site: FormRedecodeSite,
    helper_site: Option<FormRedecodeSite>,
    helper_file_id: Option<FileId>,
    mode: SecondDecodeMode,
    catches_uri_error: bool,
    unknown_reasons: Vec<String>,
}

// ---------------------------------------------------------------------------
// Public Entry Point
// ---------------------------------------------------------------------------

pub fn extract_program(program: &Program) -> FormRedecodeProgramIr {
    let mut path_to_id: BTreeMap<&str, FileId> = BTreeMap::new();
    let mut candidate_fids: Vec<FileId> = Vec::new();

    for (fid, file) in program.files.iter().enumerate() {
        path_to_id.insert(file.path.as_str(), fid);
    }

    for (fid, file) in program.files.iter().enumerate() {
        if candidate_fids.len() >= MAX_CANDIDATE_FILES {
            break;
        }
        if !is_candidate_source_path(program, &file.path) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        if text.contains("URLSearchParams") {
            candidate_fids.push(fid);
        }
    }

    if candidate_fids.is_empty() {
        return FormRedecodeProgramIr::default();
    }

    // Collect candidate files plus their transitive imports (for helpers like percent-hex checks
    // or value converters in sibling modules) within bounded depth.
    let mut selected_set: BTreeSet<FileId> = BTreeSet::new();
    let mut queue: VecDeque<(FileId, usize)> = VecDeque::new();
    for &fid in &candidate_fids {
        if selected_set.insert(fid) {
            queue.push_back((fid, 0));
        }
    }

    while let Some((fid, depth)) = queue.pop_front() {
        if depth >= MAX_IMPORT_DEPTH || selected_set.len() >= MAX_TOTAL_PARSED_FILES {
            break;
        }
        if let Some(resolutions) = program.resolutions.get(fid) {
            for res in resolutions {
                if selected_set.len() >= MAX_TOTAL_PARSED_FILES {
                    break;
                }
                if let Resolution::File(target_path) = res
                    && let Some(&tid) = path_to_id.get(target_path.as_str())
                    && is_candidate_source_path(program, target_path)
                    && selected_set.insert(tid)
                {
                    queue.push_back((tid, depth + 1));
                }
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
        let semantic = SemanticBuilder::new().with_build_nodes(true).build(ast_prog).semantic;
        let module = index_module(program, &path_to_id, fid, file.path.as_str(), text_ref, ast_prog, semantic);
        parsed_modules.insert(fid, module);
    }

    let mut encoders_by_file: BTreeMap<FileId, Vec<EncoderCandidate>> = BTreeMap::new();
    let mut decoders_by_file: BTreeMap<FileId, Vec<DecoderCandidate>> = BTreeMap::new();

    for &fid in &candidate_fids {
        let Some(module) = parsed_modules.get(&fid) else { continue };
        let mut encs = Vec::new();
        let mut decs = Vec::new();
        for fv in &module.all_fns {
            if let Some(enc) = analyze_encoder(module, &parsed_modules, fv) {
                encs.push(enc);
            }
            if let Some(dec) = analyze_decoder(module, &parsed_modules, fv) {
                decs.push(dec);
            }
        }
        if !encs.is_empty() {
            encoders_by_file.insert(fid, encs);
        }
        if !decs.is_empty() {
            decoders_by_file.insert(fid, decs);
        }
    }

    // Build reverse-importer map to pair split encoder/decoder files imported by a shared barrel.
    let mut importers_of: BTreeMap<FileId, BTreeSet<FileId>> = BTreeMap::new();
    for (fid, _file) in program.files.iter().enumerate() {
        if let Some(resolutions) = program.resolutions.get(fid) {
            for res in resolutions {
                if let Resolution::File(target_path) = res
                    && let Some(&tid) = path_to_id.get(target_path.as_str())
                    && (encoders_by_file.contains_key(&tid) || decoders_by_file.contains_key(&tid))
                {
                    importers_of.entry(tid).or_default().insert(fid);
                }
            }
        }
    }

    let mut pairs = Vec::new();
    for (&dec_fid, decs) in &decoders_by_file {
        let Some(dec_mod) = parsed_modules.get(&dec_fid) else { continue };
        for dec in decs {
            let matched_enc = find_paired_encoder(dec, dec_fid, &encoders_by_file, program, &path_to_id, &importers_of);

            match matched_enc {
                PairedEncoder::Matched(enc) => {
                    let enc_mod = &parsed_modules[&enc.file_id];
                    let mut digests = BTreeMap::new();
                    digests.insert(dec_mod.path.clone(), dec_mod.source_digest.clone());
                    digests.insert(enc_mod.path.clone(), enc_mod.source_digest.clone());
                    if let Some(hfid) = dec.helper_file_id
                        && let Some(hmod) = parsed_modules.get(&hfid)
                    {
                        digests.insert(hmod.path.clone(), hmod.source_digest.clone());
                    }

                    let mut unknown_reasons = Vec::new();
                    if let Some(r) = &dec_mod.mutates_globals {
                        unknown_reasons.push(r.clone());
                    }
                    if let Some(r) = &enc_mod.mutates_globals {
                        unknown_reasons.push(r.clone());
                    }
                    unknown_reasons.extend(enc.unknown_reasons.iter().cloned());
                    unknown_reasons.extend(dec.unknown_reasons.iter().cloned());
                    unknown_reasons.sort();
                    unknown_reasons.dedup();

                    let mut sites = Vec::new();
                    sites.push(dec.primary_site.clone());
                    if dec.entry_site.path != dec.primary_site.path || dec.entry_site.line != dec.primary_site.line {
                        sites.push(dec.entry_site.clone());
                    }
                    sites.push(enc.site.clone());
                    if let Some(hs) = &dec.helper_site {
                        sites.push(hs.clone());
                    }

                    pairs.push(FormCodecPairIr {
                        path: dec_mod.path.clone(),
                        name: format!("{}/{}", enc.name, dec.name),
                        encoder_name: enc.name.clone(),
                        decoder_name: dec.name.clone(),
                        source_digests: digests.into_iter().collect(),
                        mode: dec.mode,
                        catches_uri_error: dec.catches_uri_error,
                        sites,
                        unknown_reasons,
                    });
                }
                PairedEncoder::Ambiguous(reason) => {
                    let mut sites = vec![dec.primary_site.clone()];
                    if dec.entry_site.path != dec.primary_site.path || dec.entry_site.line != dec.primary_site.line {
                        sites.push(dec.entry_site.clone());
                    }
                    pairs.push(FormCodecPairIr {
                        path: dec_mod.path.clone(),
                        name: dec.name.clone(),
                        encoder_name: String::new(),
                        decoder_name: dec.name.clone(),
                        source_digests: vec![(dec_mod.path.clone(), dec_mod.source_digest.clone())],
                        mode: dec.mode,
                        catches_uri_error: dec.catches_uri_error,
                        sites,
                        unknown_reasons: vec![reason],
                    });
                }
                PairedEncoder::None => {
                    // Only emit an `Unknown` abstention record when an unmatched decoder would
                    // otherwise look like a second-decode bug or has explicit blockers; ordinary
                    // one-way `URLSearchParams` readers without `decodeURIComponent` stay silent.
                    if matches!(dec.mode, SecondDecodeMode::ConditionalPercentHex | SecondDecodeMode::Unconditional)
                        || !dec.unknown_reasons.is_empty()
                    {
                        let mut unknown_reasons = dec.unknown_reasons.clone();
                        unknown_reasons.push("no paired URLSearchParams encoder found to prove single-layer wire contract".to_string());
                        unknown_reasons.sort();
                        unknown_reasons.dedup();

                        let mut sites = vec![dec.primary_site.clone()];
                        if dec.entry_site.path != dec.primary_site.path || dec.entry_site.line != dec.primary_site.line {
                            sites.push(dec.entry_site.clone());
                        }
                        if let Some(hs) = &dec.helper_site {
                            sites.push(hs.clone());
                        }
                        pairs.push(FormCodecPairIr {
                            path: dec_mod.path.clone(),
                            name: dec.name.clone(),
                            encoder_name: String::new(),
                            decoder_name: dec.name.clone(),
                            source_digests: vec![(dec_mod.path.clone(), dec_mod.source_digest.clone())],
                            mode: dec.mode,
                            catches_uri_error: dec.catches_uri_error,
                            sites,
                            unknown_reasons,
                        });
                    }
                }
            }
        }
    }

    pairs.sort_by(|a, b| a.path.cmp(&b.path).then_with(|| a.name.cmp(&b.name)));
    FormRedecodeProgramIr { pairs }
}

enum PairedEncoder<'a> {
    Matched(&'a EncoderCandidate),
    Ambiguous(String),
    None,
}

fn find_paired_encoder<'a>(
    dec: &DecoderCandidate,
    dec_fid: FileId,
    encoders_by_file: &'a BTreeMap<FileId, Vec<EncoderCandidate>>,
    program: &Program,
    path_to_id: &BTreeMap<&str, FileId>,
    importers_of: &BTreeMap<FileId, BTreeSet<FileId>>,
) -> PairedEncoder<'a> {
    if let Some(encs) = encoders_by_file.get(&dec_fid) {
        if let Some(ref c) = dec.container {
            let same_container: Vec<&EncoderCandidate> = encs.iter().filter(|e| e.container.as_deref() == Some(c.as_str())).collect();
            if same_container.len() == 1 {
                return PairedEncoder::Matched(same_container[0]);
            }
            if same_container.len() > 1 {
                return pick_consistent_encoder(&same_container);
            }
        }
        let non_self: Vec<&EncoderCandidate> = encs.iter().filter(|e| e.name != dec.name).collect();
        if non_self.len() == 1 {
            return PairedEncoder::Matched(non_self[0]);
        }
        if non_self.len() > 1 {
            return pick_consistent_encoder(&non_self);
        }
    }

    let mut linked_encs: Vec<&EncoderCandidate> = Vec::new();
    let mut linked_fids: BTreeSet<FileId> = BTreeSet::new();

    if let Some(resolutions) = program.resolutions.get(dec_fid) {
        for res in resolutions {
            if let Resolution::File(target_path) = res
                && let Some(&tid) = path_to_id.get(target_path.as_str())
                && tid != dec_fid
                && encoders_by_file.contains_key(&tid)
            {
                linked_fids.insert(tid);
            }
        }
    }
    if let Some(dec_importers) = importers_of.get(&dec_fid) {
        for (&enc_fid, enc_importers) in importers_of {
            if enc_fid != dec_fid
                && encoders_by_file.contains_key(&enc_fid)
                && (dec_importers.contains(&enc_fid) || dec_importers.iter().any(|imp| enc_importers.contains(imp)))
            {
                linked_fids.insert(enc_fid);
            }
        }
    }
    for fid in linked_fids {
        if let Some(encs) = encoders_by_file.get(&fid) {
            linked_encs.extend(encs.iter());
        }
    }

    if linked_encs.len() == 1 {
        return PairedEncoder::Matched(linked_encs[0]);
    }
    if linked_encs.len() > 1 {
        return pick_consistent_encoder(&linked_encs);
    }

    PairedEncoder::None
}

fn pick_consistent_encoder<'a>(candidates: &[&'a EncoderCandidate]) -> PairedEncoder<'a> {
    if candidates.iter().all(|c| c.unknown_reasons.is_empty()) {
        return PairedEncoder::Matched(candidates[0]);
    }
    if let Some(blocked) = candidates.iter().find(|c| !c.unknown_reasons.is_empty()) {
        return PairedEncoder::Matched(blocked);
    }
    PairedEncoder::Ambiguous("multiple conflicting URLSearchParams encoders paired with decoder".to_string())
}

// ---------------------------------------------------------------------------
// Candidate File Filtering & Module Indexing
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

fn compact_snippet(raw: &str, max_chars: usize) -> String {
    let collapsed = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if collapsed.chars().count() <= max_chars {
        return collapsed;
    }
    let mut out: String = collapsed.chars().take(max_chars.saturating_sub(1)).collect();
    out.push('…');
    out
}

fn index_module<'a>(
    program: &Program,
    path_to_id: &BTreeMap<&str, FileId>,
    file_id: FileId,
    path: &str,
    text: &'a str,
    ast_prog: &'a oxc_ast::ast::Program<'a>,
    semantic: Semantic<'a>,
) -> ParsedModule<'a> {
    let lines = LineIndex::new(text);
    let source_digest = format!("xxh3:{:032x}", xxhash_rust::xxh3::xxh3_128(text.as_bytes()));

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
    let mut top_regex_vars = BTreeMap::new();
    let mut mutates_globals = None;

    for stmt in &ast_prog.body {
        if mutates_globals.is_none() {
            mutates_globals = detect_global_mutation_in_stmt(stmt);
        }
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
                                }
                            }
                        }
                    }
                }
            }
            Statement::ExportDeclaration(exp) => {
                collect_declaration_fns(&exp.declaration, true, &mut all_fns, &mut top_fns, &mut exported_fns, &mut top_regex_vars);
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
                        let fv = FnView {
                            name: name.clone(),
                            container: None,
                            fn_span: f.span,
                            params: &f.params,
                            body: FnBodyRef::Stmts(&body.statements),
                        };
                        all_fns.push(fv.clone());
                        if name != "default" {
                            top_fns.insert(name, fv.clone());
                        }
                        exported_fns.insert("default".to_string(), fv);
                    }
                }
                ExportDefaultDeclarationKind::ArrowFunctionExpression(a) => {
                    let fv = FnView {
                        name: "default".to_string(),
                        container: None,
                        fn_span: a.span,
                        params: &a.params,
                        body: arrow_body_ref(&a.body),
                    };
                    all_fns.push(fv.clone());
                    exported_fns.insert("default".to_string(), fv);
                }
                ExportDefaultDeclarationKind::FunctionExpression(f) => {
                    if let Some(body) = &f.body {
                        let name = f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.as_str().to_string());
                        let fv = FnView {
                            name: name.clone(),
                            container: None,
                            fn_span: f.span,
                            params: &f.params,
                            body: FnBodyRef::Stmts(&body.statements),
                        };
                        all_fns.push(fv.clone());
                        if name != "default" {
                            top_fns.insert(name, fv.clone());
                        }
                        exported_fns.insert("default".to_string(), fv);
                    }
                }
                ExportDefaultDeclarationKind::ClassDeclaration(c) | ExportDefaultDeclarationKind::ClassExpression(c) => {
                    collect_class_methods(c, "default", &mut all_fns);
                }
                ExportDefaultDeclarationKind::ObjectExpression(obj) => {
                    collect_object_methods(obj, "default", &mut all_fns);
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
                    collect_declaration_fns(decl, false, &mut all_fns, &mut top_fns, &mut exported_fns, &mut top_regex_vars);
                }
            }
        }
    }

    // Second pass for `export { foo as bar }` declared after the binding.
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
        semantic,
        imports,
        named_reexports,
        star_reexports,
        all_fns,
        top_fns,
        exported_fns,
        top_regex_vars,
        mutates_globals,
    }
}

fn collect_declaration_fns<'a>(
    decl: &'a Declaration<'a>,
    exported: bool,
    all_fns: &mut Vec<FnView<'a>>,
    top_fns: &mut BTreeMap<String, FnView<'a>>,
    exported_fns: &mut BTreeMap<String, FnView<'a>>,
    top_regex_vars: &mut BTreeMap<String, (String, bool, Span)>,
) {
    match decl {
        Declaration::FunctionDeclaration(f) => {
            let Some(body) = &f.body else { return };
            let Some(id) = &f.id else { return };
            let name = id.name.as_str().to_string();
            let fv = FnView {
                name: name.clone(),
                container: None,
                fn_span: f.span,
                params: &f.params,
                body: FnBodyRef::Stmts(&body.statements),
            };
            all_fns.push(fv.clone());
            top_fns.insert(name.clone(), fv.clone());
            if exported {
                exported_fns.insert(name, fv);
            }
        }
        Declaration::VariableDeclaration(var_decl) => {
            for declarator in &var_decl.declarations {
                let BindingPattern::BindingIdentifier(id) = &declarator.id else { continue };
                let Some(init) = &declarator.init else { continue };
                let name = id.name.as_str().to_string();
                let unwrapped = unwrap_expr(init);
                if let Some((pat, ci)) = extract_regex_pattern(unwrapped) {
                    top_regex_vars.insert(name.clone(), (pat, ci, init.span()));
                }
                match unwrapped {
                    Expression::ArrowFunctionExpression(a) => {
                        let fv = FnView {
                            name: name.clone(),
                            container: None,
                            fn_span: a.span,
                            params: &a.params,
                            body: arrow_body_ref(&a.body),
                        };
                        all_fns.push(fv.clone());
                        top_fns.insert(name.clone(), fv.clone());
                        if exported {
                            exported_fns.insert(name, fv);
                        }
                    }
                    Expression::FunctionExpression(f) => {
                        if let Some(body) = &f.body {
                            let fv = FnView {
                                name: name.clone(),
                                container: None,
                                fn_span: f.span,
                                params: &f.params,
                                body: FnBodyRef::Stmts(&body.statements),
                            };
                            all_fns.push(fv.clone());
                            top_fns.insert(name.clone(), fv.clone());
                            if exported {
                                exported_fns.insert(name, fv);
                            }
                        }
                    }
                    Expression::ObjectExpression(obj) => {
                        collect_object_methods(obj, &name, all_fns);
                    }
                    Expression::ClassExpression(c) => {
                        collect_class_methods(c, &name, all_fns);
                    }
                    _ => {}
                }
            }
        }
        Declaration::ClassDeclaration(c) => {
            let cname = c.id.as_ref().map_or_else(|| "class".to_string(), |id| id.name.as_str().to_string());
            collect_class_methods(c, &cname, all_fns);
        }
        _ => {}
    }
}

fn collect_class_methods<'a>(class: &'a Class<'a>, class_name: &str, all_fns: &mut Vec<FnView<'a>>) {
    for el in &class.body.body {
        match el {
            ClassElement::MethodDefinition(m) => {
                let Some(mname) = property_key_name(&m.key) else { continue };
                let Some(body) = &m.value.body else { continue };
                all_fns.push(FnView {
                    name: format!("{class_name}.{mname}"),
                    container: Some(class_name.to_string()),
                    fn_span: m.span,
                    params: &m.value.params,
                    body: FnBodyRef::Stmts(&body.statements),
                });
            }
            ClassElement::PropertyDefinition(p) => {
                let Some(pname) = property_key_name(&p.key) else { continue };
                let Some(val) = &p.value else { continue };
                match unwrap_expr(val) {
                    Expression::ArrowFunctionExpression(a) => {
                        all_fns.push(FnView {
                            name: format!("{class_name}.{pname}"),
                            container: Some(class_name.to_string()),
                            fn_span: a.span,
                            params: &a.params,
                            body: arrow_body_ref(&a.body),
                        });
                    }
                    Expression::FunctionExpression(f) => {
                        if let Some(body) = &f.body {
                            all_fns.push(FnView {
                                name: format!("{class_name}.{pname}"),
                                container: Some(class_name.to_string()),
                                fn_span: f.span,
                                params: &f.params,
                                body: FnBodyRef::Stmts(&body.statements),
                            });
                        }
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
}

fn collect_object_methods<'a>(obj: &'a oxc_ast::ast::ObjectExpression<'a>, obj_name: &str, all_fns: &mut Vec<FnView<'a>>) {
    for prop in &obj.properties {
        let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
        let Some(pname) = property_key_name(&p.key) else { continue };
        match unwrap_expr(&p.value) {
            Expression::ArrowFunctionExpression(a) => {
                all_fns.push(FnView {
                    name: format!("{obj_name}.{pname}"),
                    container: Some(obj_name.to_string()),
                    fn_span: a.span,
                    params: &a.params,
                    body: arrow_body_ref(&a.body),
                });
            }
            Expression::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    all_fns.push(FnView {
                        name: format!("{obj_name}.{pname}"),
                        container: Some(obj_name.to_string()),
                        fn_span: f.span,
                        params: &f.params,
                        body: FnBodyRef::Stmts(&body.statements),
                    });
                }
            }
            _ => {}
        }
    }
}

fn property_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(ToString::to_string),
        _ => None,
    }
}

fn arrow_body_ref<'a>(body: &'a ArrowFunctionBody<'a>) -> FnBodyRef<'a> {
    match body {
        ArrowFunctionBody::FunctionBody(block) => FnBodyRef::Stmts(&block.statements),
        other => other.as_expression().map_or(FnBodyRef::Stmts(&[]), FnBodyRef::Expr),
    }
}

fn detect_global_mutation_in_stmt(stmt: &Statement<'_>) -> Option<String> {
    let Statement::ExpressionStatement(es) = stmt else { return None };
    let Expression::AssignmentExpression(assign) = unwrap_expr(&es.expression) else { return None };
    match &assign.left {
        AssignmentTarget::AssignmentTargetIdentifier(id) => {
            let n = id.name.as_str();
            if matches!(n, "URLSearchParams" | "decodeURIComponent" | "encodeURIComponent") {
                return Some(format!("mutates global intrinsic `{n}`"));
            }
        }
        AssignmentTarget::StaticMemberExpression(mem) => {
            if let Expression::Identifier(obj) = unwrap_expr(&mem.object) {
                let o = obj.name.as_str();
                let p = mem.property.name.as_str();
                if o == "URLSearchParams" && p == "prototype" {
                    return Some("mutates `URLSearchParams.prototype`".to_string());
                }
                if matches!(o, "globalThis" | "window" | "self" | "global")
                    && matches!(p, "URLSearchParams" | "decodeURIComponent" | "encodeURIComponent")
                {
                    return Some(format!("mutates global intrinsic `{o}.{p}`"));
                }
            }
            if let Expression::StaticMemberExpression(inner) = unwrap_expr(&mem.object)
                && let Expression::Identifier(obj) = unwrap_expr(&inner.object)
                && obj.name.as_str() == "URLSearchParams"
                && inner.property.name.as_str() == "prototype"
            {
                return Some("mutates `URLSearchParams.prototype`".to_string());
            }
        }
        _ => {}
    }
    None
}

// ---------------------------------------------------------------------------
// AST & Semantic Utilities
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

fn ref_symbol_id(semantic: &Semantic<'_>, id: &oxc_ast::ast::IdentifierReference<'_>) -> Option<SymbolId> {
    id.reference_id.get().and_then(|rid| semantic.scoping().get_reference(rid).symbol_id())
}

fn binding_symbol_id(pat: &BindingPattern<'_>) -> Option<SymbolId> {
    match pat {
        BindingPattern::BindingIdentifier(id) => id.symbol_id.get(),
        BindingPattern::AssignmentPattern(ap) => binding_symbol_id(&ap.left),
        _ => None,
    }
}

enum GlobalMatch {
    Unshadowed,
    Shadowed,
    Other,
}

fn check_global_callee(semantic: &Semantic<'_>, callee: &Expression<'_>, name: &str) -> GlobalMatch {
    match unwrap_expr(callee) {
        Expression::Identifier(id) if id.name.as_str() == name => {
            if ref_symbol_id(semantic, id).is_none() {
                GlobalMatch::Unshadowed
            } else {
                GlobalMatch::Shadowed
            }
        }
        Expression::StaticMemberExpression(mem) if mem.property.name.as_str() == name => {
            if let Expression::Identifier(obj) = unwrap_expr(&mem.object)
                && matches!(obj.name.as_str(), "globalThis" | "window" | "self")
                && ref_symbol_id(semantic, obj).is_none()
            {
                GlobalMatch::Unshadowed
            } else {
                GlobalMatch::Other
            }
        }
        _ => GlobalMatch::Other,
    }
}

fn is_new_url_search_params<'a>(semantic: &Semantic<'_>, expr: &'a Expression<'a>) -> Option<(&'a oxc_ast::ast::NewExpression<'a>, bool)> {
    let Expression::NewExpression(new_expr) = unwrap_expr(expr) else { return None };
    match check_global_callee(semantic, &new_expr.callee, "URLSearchParams") {
        GlobalMatch::Unshadowed => Some((new_expr, false)),
        GlobalMatch::Shadowed => Some((new_expr, true)),
        GlobalMatch::Other => None,
    }
}

fn resolve_callable<'a>(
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
            resolve_imported_fn(module, modules, name, 0)
        }
        Expression::StaticMemberExpression(mem) => {
            if let Expression::Identifier(obj) = unwrap_expr(&mem.object)
                && let Some(ImportTarget::Namespace { file_id }) = module.imports.get(obj.name.as_str())
                && let Some(target_mod) = modules.get(file_id)
            {
                return resolve_exported_fn(target_mod, modules, mem.property.name.as_str(), 0);
            }
            None
        }
        _ => None,
    }
}

fn resolve_imported_fn<'a>(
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
            let target = modules.get(file_id)?;
            resolve_exported_fn(target, modules, exported_name, depth + 1)
        }
        _ => None,
    }
}

fn resolve_exported_fn<'a>(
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
        && let Some(target) = modules.get(file_id)
        && let Some(found) = resolve_exported_fn(target, modules, inner, depth + 1)
    {
        return Some(found);
    }
    for &star_fid in &module.star_reexports {
        if let Some(target) = modules.get(&star_fid)
            && let Some(found) = resolve_exported_fn(target, modules, exported_name, depth + 1)
        {
            return Some(found);
        }
    }
    None
}

fn collect_local_fns<'a>(stmts: &'a [Statement<'a>], out: &mut BTreeMap<String, FnView<'a>>) {
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let (Some(id), Some(body)) = (&f.id, &f.body) {
                    out.insert(
                        id.name.as_str().to_string(),
                        FnView {
                            name: id.name.as_str().to_string(),
                            container: None,
                            fn_span: f.span,
                            params: &f.params,
                            body: FnBodyRef::Stmts(&body.statements),
                        },
                    );
                }
            }
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
                    let Some(init) = &d.init else { continue };
                    match unwrap_expr(init) {
                        Expression::ArrowFunctionExpression(a) => {
                            out.insert(
                                id.name.as_str().to_string(),
                                FnView {
                                    name: id.name.as_str().to_string(),
                                    container: None,
                                    fn_span: a.span,
                                    params: &a.params,
                                    body: arrow_body_ref(&a.body),
                                },
                            );
                        }
                        Expression::FunctionExpression(f) => {
                            if let Some(body) = &f.body {
                                out.insert(
                                    id.name.as_str().to_string(),
                                    FnView {
                                        name: id.name.as_str().to_string(),
                                        container: None,
                                        fn_span: f.span,
                                        params: &f.params,
                                        body: FnBodyRef::Stmts(&body.statements),
                                    },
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
}

// ---------------------------------------------------------------------------
// Encoder Analysis
// ---------------------------------------------------------------------------

struct EncoderScan {
    params_syms: BTreeSet<SymbolId>,
    new_usp_span: Option<Span>,
    serializes_usp: bool,
    serialize_span: Option<Span>,
    unknown_reasons: Vec<String>,
}

fn analyze_encoder<'a>(
    module: &'a ParsedModule<'a>,
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    fv: &FnView<'a>,
) -> Option<EncoderCandidate> {
    let mut local_fns = BTreeMap::new();
    if let FnBodyRef::Stmts(stmts) = fv.body {
        collect_local_fns(stmts, &mut local_fns);
    }

    let mut scan = EncoderScan {
        params_syms: BTreeSet::new(),
        new_usp_span: None,
        serializes_usp: false,
        serialize_span: None,
        unknown_reasons: Vec::new(),
    };

    match fv.body {
        FnBodyRef::Stmts(stmts) => {
            for stmt in stmts {
                scan_encoder_stmt(module, modules, &local_fns, stmt, &mut scan);
            }
        }
        FnBodyRef::Expr(e) => {
            scan_encoder_expr(module, modules, &local_fns, e, true, &mut scan);
        }
    }

    if scan.new_usp_span.is_none() || !scan.serializes_usp {
        return None;
    }

    let site_span = scan.serialize_span.or(scan.new_usp_span).unwrap_or(fv.fn_span);
    scan.unknown_reasons.sort();
    scan.unknown_reasons.dedup();
    Some(EncoderCandidate {
        file_id: module.file_id,
        name: fv.name.clone(),
        container: fv.container.clone(),
        site: module.site(site_span, format!("paired URLSearchParams encoder `{}`", fv.name)),
        unknown_reasons: scan.unknown_reasons,
    })
}

fn scan_encoder_stmt<'a>(
    module: &'a ParsedModule<'a>,
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    local_fns: &BTreeMap<String, FnView<'a>>,
    stmt: &'a Statement<'a>,
    scan: &mut EncoderScan,
) {
    match stmt {
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(init) = &d.init {
                    if let Some((new_expr, shadowed)) = is_new_url_search_params(&module.semantic, init) {
                        scan.new_usp_span.get_or_insert(new_expr.span);
                        if shadowed {
                            scan.unknown_reasons.push("shadowed intrinsic `URLSearchParams`".to_string());
                        }
                        if let Some(sym) = binding_symbol_id(&d.id) {
                            scan.params_syms.insert(sym);
                        }
                    }
                    scan_encoder_expr(module, modules, local_fns, init, false, scan);
                }
            }
        }
        Statement::ReturnStatement(ret) => {
            if let Some(arg) = &ret.argument {
                scan_encoder_expr(module, modules, local_fns, arg, true, scan);
            }
        }
        Statement::ExpressionStatement(es) => {
            scan_encoder_expr(module, modules, local_fns, &es.expression, false, scan);
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                scan_encoder_stmt(module, modules, local_fns, s, scan);
            }
        }
        Statement::IfStatement(ifs) => {
            scan_encoder_expr(module, modules, local_fns, &ifs.test, false, scan);
            scan_encoder_stmt(module, modules, local_fns, &ifs.consequent, scan);
            if let Some(alt) = &ifs.alternate {
                scan_encoder_stmt(module, modules, local_fns, alt, scan);
            }
        }
        Statement::ForOfStatement(f) => {
            scan_encoder_expr(module, modules, local_fns, &f.right, false, scan);
            scan_encoder_stmt(module, modules, local_fns, &f.body, scan);
        }
        Statement::ForInStatement(f) => {
            scan_encoder_expr(module, modules, local_fns, &f.right, false, scan);
            scan_encoder_stmt(module, modules, local_fns, &f.body, scan);
        }
        Statement::ForStatement(f) => {
            if let Some(test) = &f.test {
                scan_encoder_expr(module, modules, local_fns, test, false, scan);
            }
            scan_encoder_stmt(module, modules, local_fns, &f.body, scan);
        }
        Statement::WhileStatement(w) => {
            scan_encoder_expr(module, modules, local_fns, &w.test, false, scan);
            scan_encoder_stmt(module, modules, local_fns, &w.body, scan);
        }
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                scan_encoder_stmt(module, modules, local_fns, s, scan);
            }
            if let Some(h) = &t.handler {
                for s in &h.body.body {
                    scan_encoder_stmt(module, modules, local_fns, s, scan);
                }
            }
            if let Some(fin) = &t.finalizer {
                for s in &fin.body {
                    scan_encoder_stmt(module, modules, local_fns, s, scan);
                }
            }
        }
        _ => {}
    }
}

fn scan_encoder_expr<'a>(
    module: &'a ParsedModule<'a>,
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    local_fns: &BTreeMap<String, FnView<'a>>,
    expr: &'a Expression<'a>,
    in_return: bool,
    scan: &mut EncoderScan,
) {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::NewExpression(new_expr) => {
            if let Some((_, shadowed)) = is_new_url_search_params(&module.semantic, expr) {
                scan.new_usp_span.get_or_insert(new_expr.span);
                if shadowed {
                    scan.unknown_reasons.push("shadowed intrinsic `URLSearchParams`".to_string());
                }
            }
            for arg in &new_expr.arguments {
                if let Some(e) = arg.as_expression() {
                    scan_encoder_expr(module, modules, local_fns, e, false, scan);
                }
            }
        }
        Expression::CallExpression(call) => {
            for nested_fn in ["encodeURIComponent", "encodeURI", "escape", "btoa"] {
                match check_global_callee(&module.semantic, &call.callee, nested_fn) {
                    GlobalMatch::Unshadowed => {
                        scan.unknown_reasons.push(format!(
                            "encoder applies `{nested_fn}` before URLSearchParams (explicitly nested/double-encoded wire format)"
                        ));
                    }
                    GlobalMatch::Shadowed => {
                        scan.unknown_reasons.push(format!("shadowed intrinsic `{nested_fn}`"));
                    }
                    GlobalMatch::Other => {}
                }
            }

            if let Expression::Identifier(id) = unwrap_expr(&call.callee)
                && matches!(id.name.as_str(), "String" | "Object" | "Array")
                && ref_symbol_id(&module.semantic, id).is_some()
            {
                scan.unknown_reasons.push(format!("shadowed intrinsic `{}`", id.name.as_str()));
            }

            if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) {
                if let Expression::Identifier(obj) = unwrap_expr(&mem.object) {
                    if obj.name.as_str() == "JSON" && mem.property.name.as_str() == "stringify" {
                        scan.unknown_reasons.push("encoder serializes values with `JSON.stringify` before URLSearchParams".to_string());
                    }
                    if matches!(obj.name.as_str(), "Object" | "Array") && ref_symbol_id(&module.semantic, obj).is_some() {
                        scan.unknown_reasons.push(format!("shadowed intrinsic `{}`", obj.name.as_str()));
                    }
                }
                if mem.property.name.as_str() == "toString" {
                    let obj = unwrap_expr(&mem.object);
                    if is_params_expr(&module.semantic, obj, &scan.params_syms, &mut scan.new_usp_span, &mut scan.unknown_reasons) {
                        scan.serializes_usp = true;
                        scan.serialize_span.get_or_insert(call.span);
                    }
                }
            }

            if matches!(check_global_callee(&module.semantic, &call.callee, "String"), GlobalMatch::Unshadowed)
                && let Some(arg0) = call.arguments.first().and_then(Argument::as_expression)
                && is_params_expr(&module.semantic, arg0, &scan.params_syms, &mut scan.new_usp_span, &mut scan.unknown_reasons)
            {
                scan.serializes_usp = true;
                scan.serialize_span.get_or_insert(call.span);
            }

            if let Some((hmod, hfv)) = resolve_callable(module, modules, &call.callee, local_fns)
                && helper_calls_nested_encode(hmod, modules, &hfv, 0)
            {
                scan.unknown_reasons.push(format!(
                    "encoder helper `{}` applies component encoding before URLSearchParams (explicitly double-encoded wire format)",
                    hfv.name
                ));
            }

            scan_encoder_expr(module, modules, local_fns, &call.callee, false, scan);
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    scan_encoder_expr(module, modules, local_fns, e, false, scan);
                }
            }
        }
        Expression::TemplateLiteral(tpl) => {
            for e in &tpl.expressions {
                if in_return && is_params_expr(&module.semantic, e, &scan.params_syms, &mut scan.new_usp_span, &mut scan.unknown_reasons) {
                    scan.serializes_usp = true;
                    scan.serialize_span.get_or_insert(tpl.span);
                }
                scan_encoder_expr(module, modules, local_fns, e, false, scan);
            }
        }
        Expression::BinaryExpression(bin) => {
            scan_encoder_expr(module, modules, local_fns, &bin.left, in_return, scan);
            scan_encoder_expr(module, modules, local_fns, &bin.right, in_return, scan);
        }
        Expression::LogicalExpression(log) => {
            scan_encoder_expr(module, modules, local_fns, &log.left, in_return, scan);
            scan_encoder_expr(module, modules, local_fns, &log.right, in_return, scan);
        }
        Expression::ConditionalExpression(cond) => {
            scan_encoder_expr(module, modules, local_fns, &cond.test, false, scan);
            scan_encoder_expr(module, modules, local_fns, &cond.consequent, in_return, scan);
            scan_encoder_expr(module, modules, local_fns, &cond.alternate, in_return, scan);
        }
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(b) => {
                for s in &b.statements {
                    scan_encoder_stmt(module, modules, local_fns, s, scan);
                }
            }
            other => {
                if let Some(e) = other.as_expression() {
                    scan_encoder_expr(module, modules, local_fns, e, false, scan);
                }
            }
        },
        Expression::FunctionExpression(f) => {
            if let Some(b) = &f.body {
                for s in &b.statements {
                    scan_encoder_stmt(module, modules, local_fns, s, scan);
                }
            }
        }
        Expression::ArrayExpression(arr) => {
            for el in &arr.elements {
                if let Some(e) = el.as_expression() {
                    scan_encoder_expr(module, modules, local_fns, e, false, scan);
                }
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop {
                    scan_encoder_expr(module, modules, local_fns, &p.value, false, scan);
                }
            }
        }
        Expression::AssignmentExpression(a) => {
            scan_encoder_expr(module, modules, local_fns, &a.right, false, scan);
        }
        Expression::StaticMemberExpression(m) => {
            scan_encoder_expr(module, modules, local_fns, &m.object, false, scan);
        }
        Expression::ComputedMemberExpression(m) => {
            scan_encoder_expr(module, modules, local_fns, &m.object, false, scan);
            scan_encoder_expr(module, modules, local_fns, &m.expression, false, scan);
        }
        Expression::SequenceExpression(seq) => {
            for e in &seq.expressions {
                scan_encoder_expr(module, modules, local_fns, e, false, scan);
            }
        }
        Expression::UnaryExpression(u) => {
            scan_encoder_expr(module, modules, local_fns, &u.argument, false, scan);
        }
        _ => {}
    }
}

fn is_params_expr(
    semantic: &Semantic<'_>,
    expr: &Expression<'_>,
    params_syms: &BTreeSet<SymbolId>,
    new_usp_span: &mut Option<Span>,
    unknown_reasons: &mut Vec<String>,
) -> bool {
    let expr = unwrap_expr(expr);
    if let Expression::Identifier(id) = expr
        && let Some(sym) = ref_symbol_id(semantic, id)
        && params_syms.contains(&sym)
    {
        return true;
    }
    if let Some((new_expr, shadowed)) = is_new_url_search_params(semantic, expr) {
        new_usp_span.get_or_insert(new_expr.span);
        if shadowed {
            unknown_reasons.push("shadowed intrinsic `URLSearchParams`".to_string());
        }
        return true;
    }
    false
}

fn helper_calls_nested_encode<'a>(
    module: &'a ParsedModule<'a>,
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    fv: &FnView<'a>,
    depth: usize,
) -> bool {
    if depth >= 3 {
        return false;
    }
    let mut local_fns = BTreeMap::new();
    if let FnBodyRef::Stmts(stmts) = fv.body {
        collect_local_fns(stmts, &mut local_fns);
    }
    match fv.body {
        FnBodyRef::Stmts(stmts) => stmts.iter().any(|s| stmt_calls_nested_encode(module, modules, &local_fns, s, depth)),
        FnBodyRef::Expr(e) => expr_calls_nested_encode(module, modules, &local_fns, e, depth),
    }
}

fn stmt_calls_nested_encode<'a>(
    module: &'a ParsedModule<'a>,
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    local_fns: &BTreeMap<String, FnView<'a>>,
    stmt: &'a Statement<'a>,
    depth: usize,
) -> bool {
    match stmt {
        Statement::ReturnStatement(r) => {
            r.argument.as_ref().is_some_and(|e| expr_calls_nested_encode(module, modules, local_fns, e, depth))
        }
        Statement::VariableDeclaration(vd) => {
            vd.declarations.iter().any(|d| d.init.as_ref().is_some_and(|e| expr_calls_nested_encode(module, modules, local_fns, e, depth)))
        }
        Statement::ExpressionStatement(es) => expr_calls_nested_encode(module, modules, local_fns, &es.expression, depth),
        Statement::BlockStatement(b) => b.body.iter().any(|s| stmt_calls_nested_encode(module, modules, local_fns, s, depth)),
        Statement::IfStatement(i) => {
            expr_calls_nested_encode(module, modules, local_fns, &i.test, depth)
                || stmt_calls_nested_encode(module, modules, local_fns, &i.consequent, depth)
                || i.alternate.as_ref().is_some_and(|a| stmt_calls_nested_encode(module, modules, local_fns, a, depth))
        }
        _ => false,
    }
}

fn expr_calls_nested_encode<'a>(
    module: &'a ParsedModule<'a>,
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    local_fns: &BTreeMap<String, FnView<'a>>,
    expr: &'a Expression<'a>,
    depth: usize,
) -> bool {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::CallExpression(call) => {
            for nested_fn in ["encodeURIComponent", "encodeURI", "escape", "btoa"] {
                if !matches!(check_global_callee(&module.semantic, &call.callee, nested_fn), GlobalMatch::Other) {
                    return true;
                }
            }
            if let Some((hmod, hfv)) = resolve_callable(module, modules, &call.callee, local_fns)
                && helper_calls_nested_encode(hmod, modules, &hfv, depth + 1)
            {
                return true;
            }
            call.arguments
                .iter()
                .filter_map(Argument::as_expression)
                .any(|e| expr_calls_nested_encode(module, modules, local_fns, e, depth))
        }
        Expression::BinaryExpression(b) => {
            expr_calls_nested_encode(module, modules, local_fns, &b.left, depth)
                || expr_calls_nested_encode(module, modules, local_fns, &b.right, depth)
        }
        Expression::ConditionalExpression(c) => {
            expr_calls_nested_encode(module, modules, local_fns, &c.consequent, depth)
                || expr_calls_nested_encode(module, modules, local_fns, &c.alternate, depth)
        }
        Expression::LogicalExpression(l) => {
            expr_calls_nested_encode(module, modules, local_fns, &l.left, depth)
                || expr_calls_nested_encode(module, modules, local_fns, &l.right, depth)
        }
        Expression::TemplateLiteral(t) => t.expressions.iter().any(|e| expr_calls_nested_encode(module, modules, local_fns, e, depth)),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Decoder & Value-Converter Analysis
// ---------------------------------------------------------------------------

struct EntryHandler<'a> {
    value_sym: SymbolId,
    span: Span,
    body: FnBodyRef<'a>,
}

struct DecoderScan<'a> {
    params_syms: BTreeSet<SymbolId>,
    entries_syms: BTreeSet<SymbolId>,
    value_syms: BTreeSet<SymbolId>,
    new_usp_span: Option<Span>,
    entry_read_span: Option<Span>,
    handlers: Vec<EntryHandler<'a>>,
    direct_value_convs: Vec<(&'a Expression<'a>, Span)>,
    unknown_reasons: Vec<String>,
}

enum ValueTransformResult {
    Classified {
        mode: SecondDecodeMode,
        catches: bool,
        site: FormRedecodeSite,
        helper: Option<FormRedecodeSite>,
        helper_fid: Option<FileId>,
    },
    Unknown {
        reason: String,
        site: FormRedecodeSite,
    },
}

fn analyze_decoder<'a>(
    module: &'a ParsedModule<'a>,
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    fv: &FnView<'a>,
) -> Option<DecoderCandidate> {
    let mut local_fns = BTreeMap::new();
    if let FnBodyRef::Stmts(stmts) = fv.body {
        collect_local_fns(stmts, &mut local_fns);
    }

    let mut scan = DecoderScan {
        params_syms: BTreeSet::new(),
        entries_syms: BTreeSet::new(),
        value_syms: BTreeSet::new(),
        new_usp_span: None,
        entry_read_span: None,
        handlers: Vec::new(),
        direct_value_convs: Vec::new(),
        unknown_reasons: Vec::new(),
    };

    match fv.body {
        FnBodyRef::Stmts(stmts) => {
            for stmt in stmts {
                scan_decoder_stmt(module, stmt, &mut scan);
            }
        }
        FnBodyRef::Expr(e) => {
            scan_decoder_expr(module, e, &mut scan);
        }
    }

    if scan.new_usp_span.is_none() || (scan.handlers.is_empty() && scan.value_syms.is_empty() && scan.direct_value_convs.is_empty()) {
        return None;
    }

    let entry_span = scan.entry_read_span.or(scan.new_usp_span).unwrap_or(fv.fn_span);
    let entry_site = module.site(entry_span, format!("URLSearchParams entry reader in `{}`", fv.name));

    let mut classifications: Vec<ValueTransformResult> = Vec::new();
    for handler in &scan.handlers {
        classifications.push(analyze_entry_handler(module, modules, &local_fns, handler));
    }
    for &(conv_callee, conv_span) in &scan.direct_value_convs {
        classifications.push(classify_converter_callee(module, modules, &local_fns, conv_callee, conv_span, 0));
    }
    if classifications.is_empty() && !scan.value_syms.is_empty() {
        for &vsym in &scan.value_syms {
            let h = EntryHandler { value_sym: vsym, span: entry_span, body: fv.body };
            classifications.push(analyze_entry_handler(module, modules, &local_fns, &h));
        }
    }

    let mut unknown_reasons = scan.unknown_reasons;
    let mut chosen_mode = SecondDecodeMode::None;
    let mut catches_uri_error = false;
    let mut primary_site = entry_site.clone();
    let mut helper_site = None;
    let mut helper_file_id = None;
    let mut saw_classified = false;

    for res in classifications {
        match res {
            ValueTransformResult::Classified { mode, catches, site, helper, helper_fid } => {
                if !saw_classified || mode_severity(mode) > mode_severity(chosen_mode) {
                    chosen_mode = mode;
                    catches_uri_error = catches;
                    primary_site = site;
                    helper_site = helper;
                    helper_file_id = helper_fid;
                    saw_classified = true;
                } else if mode != chosen_mode && mode_severity(mode) == mode_severity(chosen_mode) {
                    unknown_reasons.push("inconsistent second-decode modes across entry branches".to_string());
                }
            }
            ValueTransformResult::Unknown { reason, site } => {
                unknown_reasons.push(reason);
                if !saw_classified {
                    primary_site = site;
                }
            }
        }
    }

    unknown_reasons.sort();
    unknown_reasons.dedup();

    Some(DecoderCandidate {
        name: fv.name.clone(),
        container: fv.container.clone(),
        entry_site,
        primary_site,
        helper_site,
        helper_file_id,
        mode: chosen_mode,
        catches_uri_error,
        unknown_reasons,
    })
}

const fn mode_severity(mode: SecondDecodeMode) -> u8 {
    match mode {
        SecondDecodeMode::None | SecondDecodeMode::EncodeThenDecode => 0,
        SecondDecodeMode::ConditionalPercentHex => 1,
        SecondDecodeMode::Unconditional => 2,
    }
}

fn check_decoder_input_arg(module: &ParsedModule<'_>, new_expr: &oxc_ast::ast::NewExpression<'_>, unknown_reasons: &mut Vec<String>) {
    if let Some(arg0) = new_expr.arguments.first().and_then(Argument::as_expression)
        && expr_calls_decode_uri_component(&module.semantic, arg0)
    {
        unknown_reasons.push("input query string is pre-decoded with `decodeURIComponent` before `URLSearchParams`".to_string());
    }
}

fn expr_calls_decode_uri_component(semantic: &Semantic<'_>, expr: &Expression<'_>) -> bool {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::CallExpression(call) => {
            if !matches!(check_global_callee(semantic, &call.callee, "decodeURIComponent"), GlobalMatch::Other) {
                return true;
            }
            call.arguments.iter().filter_map(Argument::as_expression).any(|e| expr_calls_decode_uri_component(semantic, e))
        }
        Expression::BinaryExpression(b) => {
            expr_calls_decode_uri_component(semantic, &b.left) || expr_calls_decode_uri_component(semantic, &b.right)
        }
        Expression::ConditionalExpression(c) => {
            expr_calls_decode_uri_component(semantic, &c.consequent) || expr_calls_decode_uri_component(semantic, &c.alternate)
        }
        Expression::LogicalExpression(l) => {
            expr_calls_decode_uri_component(semantic, &l.left) || expr_calls_decode_uri_component(semantic, &l.right)
        }
        _ => false,
    }
}

fn scan_decoder_stmt<'a>(module: &'a ParsedModule<'a>, stmt: &'a Statement<'a>, scan: &mut DecoderScan<'a>) {
    match stmt {
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                let Some(init) = &d.init else { continue };
                if let Some((new_expr, shadowed)) = is_new_url_search_params(&module.semantic, init) {
                    scan.new_usp_span.get_or_insert(new_expr.span);
                    if shadowed {
                        scan.unknown_reasons.push("shadowed intrinsic `URLSearchParams`".to_string());
                    }
                    check_decoder_input_arg(module, new_expr, &mut scan.unknown_reasons);
                    if let Some(sym) = binding_symbol_id(&d.id) {
                        scan.params_syms.insert(sym);
                    }
                } else if is_entries_collection_expr(
                    &module.semantic,
                    init,
                    &scan.params_syms,
                    &mut scan.new_usp_span,
                    &mut scan.unknown_reasons,
                ) {
                    scan.entry_read_span.get_or_insert(init.span());
                    if let Some(sym) = binding_symbol_id(&d.id) {
                        scan.entries_syms.insert(sym);
                    }
                } else if is_params_get_expr(&module.semantic, init, &scan.params_syms) {
                    scan.entry_read_span.get_or_insert(init.span());
                    if let Some(sym) = binding_symbol_id(&d.id) {
                        scan.value_syms.insert(sym);
                    }
                }
                scan_decoder_expr(module, init, scan);
            }
        }
        Statement::ForOfStatement(f) => {
            if is_entries_iterable_expr(
                &module.semantic,
                &f.right,
                &scan.params_syms,
                &scan.entries_syms,
                &mut scan.new_usp_span,
                &mut scan.unknown_reasons,
            ) {
                scan.entry_read_span.get_or_insert(f.span);
                if let Some(vsym) = extract_for_of_value_sym(&f.left) {
                    let body_stmts = match &f.body {
                        Statement::BlockStatement(b) => b.body.as_slice(),
                        other => std::slice::from_ref(other),
                    };
                    scan.handlers.push(EntryHandler { value_sym: vsym, span: f.span, body: FnBodyRef::Stmts(body_stmts) });
                }
            }
            scan_decoder_expr(module, &f.right, scan);
            scan_decoder_stmt(module, &f.body, scan);
        }
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                scan_decoder_expr(module, arg, scan);
            }
        }
        Statement::ExpressionStatement(es) => {
            scan_decoder_expr(module, &es.expression, scan);
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                scan_decoder_stmt(module, s, scan);
            }
        }
        Statement::IfStatement(i) => {
            scan_decoder_expr(module, &i.test, scan);
            scan_decoder_stmt(module, &i.consequent, scan);
            if let Some(alt) = &i.alternate {
                scan_decoder_stmt(module, alt, scan);
            }
        }
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                scan_decoder_stmt(module, s, scan);
            }
        }
        _ => {}
    }
}

fn scan_decoder_expr<'a>(module: &'a ParsedModule<'a>, expr: &'a Expression<'a>, scan: &mut DecoderScan<'a>) {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::NewExpression(new_expr) => {
            if let Some((_, shadowed)) = is_new_url_search_params(&module.semantic, expr) {
                scan.new_usp_span.get_or_insert(new_expr.span);
                if shadowed {
                    scan.unknown_reasons.push("shadowed intrinsic `URLSearchParams`".to_string());
                }
                check_decoder_input_arg(module, new_expr, &mut scan.unknown_reasons);
            }
            for arg in &new_expr.arguments {
                if let Some(e) = arg.as_expression() {
                    scan_decoder_expr(module, e, scan);
                }
            }
        }
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) {
                let prop = mem.property.name.as_str();
                let obj = unwrap_expr(&mem.object);

                // `params.forEach((value, key) => ...)` — NOTE: `URLSearchParams.forEach` passes `(value, key)`!
                if prop == "forEach"
                    && is_params_expr(&module.semantic, obj, &scan.params_syms, &mut scan.new_usp_span, &mut scan.unknown_reasons)
                {
                    scan.entry_read_span.get_or_insert(call.span);
                    if let Some(cb) = call.arguments.first().and_then(Argument::as_expression)
                        && let Some((params, body)) = extract_callback_fn(cb)
                        && let Some(p0) = params.items.first()
                        && let Some(vsym) = binding_symbol_id(&p0.pattern)
                    {
                        scan.handlers.push(EntryHandler { value_sym: vsym, span: call.span, body });
                    }
                }

                // `entries.reduce((acc, [key, value]) => ..., init)` / `entries.forEach(([key, value]) => ...)` / `entries.map(...)`
                if matches!(prop, "reduce" | "forEach" | "map")
                    && is_entries_iterable_expr(
                        &module.semantic,
                        obj,
                        &scan.params_syms,
                        &scan.entries_syms,
                        &mut scan.new_usp_span,
                        &mut scan.unknown_reasons,
                    )
                {
                    scan.entry_read_span.get_or_insert(call.span);
                    if let Some(cb) = call.arguments.first().and_then(Argument::as_expression)
                        && let Some((params, body)) = extract_callback_fn(cb)
                    {
                        let entry_param_idx = usize::from(prop == "reduce");
                        if let Some(entry_param) = params.items.get(entry_param_idx)
                            && let Some(vsym) = extract_pair_value_sym(&entry_param.pattern)
                        {
                            scan.handlers.push(EntryHandler { value_sym: vsym, span: call.span, body });
                        }
                    }
                }

                // `params.getAll(k).map(toValue)` or `params.getAll(k).map((v) => ...)`
                if prop == "map" && is_params_get_all_expr(&module.semantic, obj, &scan.params_syms) {
                    scan.entry_read_span.get_or_insert(call.span);
                    if let Some(cb) = call.arguments.first().and_then(Argument::as_expression) {
                        if let Some((params, body)) = extract_callback_fn(cb) {
                            if let Some(p0) = params.items.first()
                                && let Some(vsym) = binding_symbol_id(&p0.pattern)
                            {
                                scan.handlers.push(EntryHandler { value_sym: vsym, span: call.span, body });
                            }
                        } else {
                            scan.direct_value_convs.push((cb, call.span));
                        }
                    }
                }

                // `Object.fromEntries(params.entries())` / `Object.fromEntries(params)` (single-decode no-op)
                if prop == "fromEntries"
                    && let Expression::Identifier(id) = obj
                    && id.name.as_str() == "Object"
                    && let Some(arg0) = call.arguments.first().and_then(Argument::as_expression)
                    && is_entries_iterable_expr(
                        &module.semantic,
                        arg0,
                        &scan.params_syms,
                        &scan.entries_syms,
                        &mut scan.new_usp_span,
                        &mut scan.unknown_reasons,
                    )
                {
                    scan.entry_read_span.get_or_insert(call.span);
                }
            }

            scan_decoder_expr(module, &call.callee, scan);
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    scan_decoder_expr(module, e, scan);
                }
            }
        }
        Expression::BinaryExpression(b) => {
            scan_decoder_expr(module, &b.left, scan);
            scan_decoder_expr(module, &b.right, scan);
        }
        Expression::LogicalExpression(l) => {
            scan_decoder_expr(module, &l.left, scan);
            scan_decoder_expr(module, &l.right, scan);
        }
        Expression::ConditionalExpression(c) => {
            scan_decoder_expr(module, &c.test, scan);
            scan_decoder_expr(module, &c.consequent, scan);
            scan_decoder_expr(module, &c.alternate, scan);
        }
        Expression::StaticMemberExpression(m) => {
            scan_decoder_expr(module, &m.object, scan);
        }
        Expression::ComputedMemberExpression(m) => {
            scan_decoder_expr(module, &m.object, scan);
            scan_decoder_expr(module, &m.expression, scan);
        }
        Expression::ArrayExpression(arr) => {
            for el in &arr.elements {
                if let Some(e) = el.as_expression() {
                    scan_decoder_expr(module, e, scan);
                }
            }
        }
        _ => {}
    }
}

fn extract_callback_fn<'a>(expr: &'a Expression<'a>) -> Option<(&'a FormalParameters<'a>, FnBodyRef<'a>)> {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => Some((&a.params, arrow_body_ref(&a.body))),
        Expression::FunctionExpression(f) => f.body.as_ref().map(|b| (&*f.params, FnBodyRef::Stmts(&b.statements))),
        _ => None,
    }
}

fn extract_for_of_value_sym(left: &ForStatementLeft<'_>) -> Option<SymbolId> {
    match left {
        ForStatementLeft::VariableDeclaration(vd) => vd.declarations.first().and_then(|d| extract_pair_value_sym(&d.id)),
        _ => None,
    }
}

fn extract_pair_value_sym(pat: &BindingPattern<'_>) -> Option<SymbolId> {
    match pat {
        BindingPattern::ArrayPattern(arr) => arr.elements.get(1).and_then(|el| el.as_binding_pattern()).and_then(binding_symbol_id),
        BindingPattern::AssignmentPattern(ap) => extract_pair_value_sym(&ap.left),
        _ => None,
    }
}

fn is_params_entries_call(
    semantic: &Semantic<'_>,
    expr: &Expression<'_>,
    params_syms: &BTreeSet<SymbolId>,
    new_usp_span: &mut Option<Span>,
    unknown_reasons: &mut Vec<String>,
) -> bool {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return false };
    let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { return false };
    mem.property.name.as_str() == "entries" && is_params_expr(semantic, &mem.object, params_syms, new_usp_span, unknown_reasons)
}

fn is_entries_collection_expr(
    semantic: &Semantic<'_>,
    expr: &Expression<'_>,
    params_syms: &BTreeSet<SymbolId>,
    new_usp_span: &mut Option<Span>,
    unknown_reasons: &mut Vec<String>,
) -> bool {
    let expr = unwrap_expr(expr);
    if is_params_entries_call(semantic, expr, params_syms, new_usp_span, unknown_reasons) {
        return true;
    }
    if let Expression::ArrayExpression(arr) = expr
        && arr.elements.len() == 1
        && let ArrayExpressionElement::SpreadElement(spread) = &arr.elements[0]
    {
        return is_params_entries_call(semantic, &spread.argument, params_syms, new_usp_span, unknown_reasons)
            || is_params_expr(semantic, &spread.argument, params_syms, new_usp_span, unknown_reasons);
    }
    if let Expression::CallExpression(call) = expr
        && let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
        && let Expression::Identifier(obj) = unwrap_expr(&mem.object)
        && obj.name.as_str() == "Array"
        && mem.property.name.as_str() == "from"
        && let Some(arg0) = call.arguments.first().and_then(Argument::as_expression)
    {
        return is_params_entries_call(semantic, arg0, params_syms, new_usp_span, unknown_reasons)
            || is_params_expr(semantic, arg0, params_syms, new_usp_span, unknown_reasons);
    }
    false
}

fn is_entries_iterable_expr(
    semantic: &Semantic<'_>,
    expr: &Expression<'_>,
    params_syms: &BTreeSet<SymbolId>,
    entries_syms: &BTreeSet<SymbolId>,
    new_usp_span: &mut Option<Span>,
    unknown_reasons: &mut Vec<String>,
) -> bool {
    let expr = unwrap_expr(expr);
    if let Expression::Identifier(id) = expr
        && let Some(sym) = ref_symbol_id(semantic, id)
        && (entries_syms.contains(&sym) || params_syms.contains(&sym))
    {
        return true;
    }
    is_entries_collection_expr(semantic, expr, params_syms, new_usp_span, unknown_reasons)
        || is_params_expr(semantic, expr, params_syms, new_usp_span, unknown_reasons)
}

fn is_params_get_expr(semantic: &Semantic<'_>, expr: &Expression<'_>, params_syms: &BTreeSet<SymbolId>) -> bool {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return false };
    let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { return false };
    if mem.property.name.as_str() != "get" {
        return false;
    }
    if let Expression::Identifier(id) = unwrap_expr(&mem.object)
        && let Some(sym) = ref_symbol_id(semantic, id)
        && params_syms.contains(&sym)
    {
        return true;
    }
    false
}

fn is_params_get_all_expr(semantic: &Semantic<'_>, expr: &Expression<'_>, params_syms: &BTreeSet<SymbolId>) -> bool {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return false };
    let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { return false };
    if mem.property.name.as_str() != "getAll" {
        return false;
    }
    if let Expression::Identifier(id) = unwrap_expr(&mem.object)
        && let Some(sym) = ref_symbol_id(semantic, id)
        && params_syms.contains(&sym)
    {
        return true;
    }
    false
}

// ---------------------------------------------------------------------------
// Entry Handler & Value-Converter Classification
// ---------------------------------------------------------------------------

fn analyze_entry_handler<'a>(
    module: &'a ParsedModule<'a>,
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    local_fns: &BTreeMap<String, FnView<'a>>,
    handler: &EntryHandler<'a>,
) -> ValueTransformResult {
    // 1. First inspect whether the handler passes `value_sym` to a value converter function
    //    (like `toValue(value)`) or applies `decodeURIComponent` inline.
    let mut direct_calls: Vec<&'a CallExpression<'a>> = Vec::new();
    let mut aliases = BTreeSet::new();
    aliases.insert(handler.value_sym);
    collect_value_aliases(&module.semantic, handler.body, &mut aliases);

    // Check if the handler body itself performs inline `decodeURIComponent` on `value_sym`.
    if body_mentions_decode_uri_component(&module.semantic, handler.body) {
        return analyze_value_body(module, modules, local_fns, handler.body, handler.value_sym, handler.span, 0);
    }

    // Collect non-builtin calls taking `value_sym` as argument 0 (ignoring storage calls like `.push(v)` / `.set(k, v)`).
    collect_converter_calls(&module.semantic, handler.body, &aliases, &mut direct_calls);

    if direct_calls.is_empty() {
        return ValueTransformResult::Classified {
            mode: SecondDecodeMode::None,
            catches: false,
            site: module.site(handler.span, "URLSearchParams entry value stored without second decodeURIComponent"),
            helper: None,
            helper_fid: None,
        };
    }

    let mut chosen: Option<ValueTransformResult> = None;
    for call in direct_calls {
        let res = classify_converter_callee(module, modules, local_fns, &call.callee, call.span, 0);
        match (&chosen, &res) {
            (None, _) => chosen = Some(res),
            (Some(ValueTransformResult::Unknown { .. }), _) => {}
            (_, ValueTransformResult::Unknown { .. }) => chosen = Some(res),
            (Some(ValueTransformResult::Classified { mode: m1, .. }), ValueTransformResult::Classified { mode: m2, .. }) => {
                if mode_severity(*m2) > mode_severity(*m1) {
                    chosen = Some(res);
                }
            }
        }
    }

    chosen.unwrap_or_else(|| ValueTransformResult::Classified {
        mode: SecondDecodeMode::None,
        catches: false,
        site: module.site(handler.span, "URLSearchParams entry value stored without second decodeURIComponent"),
        helper: None,
        helper_fid: None,
    })
}

fn classify_converter_callee<'a>(
    module: &'a ParsedModule<'a>,
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    local_fns: &BTreeMap<String, FnView<'a>>,
    callee: &'a Expression<'a>,
    call_span: Span,
    depth: usize,
) -> ValueTransformResult {
    if depth >= 4 {
        return ValueTransformResult::Unknown {
            reason: "value converter call chain exceeded resolution depth".to_string(),
            site: module.site(call_span, "deep value converter call"),
        };
    }

    match check_global_callee(&module.semantic, callee, "decodeURIComponent") {
        GlobalMatch::Unshadowed => {
            return ValueTransformResult::Classified {
                mode: SecondDecodeMode::Unconditional,
                catches: false,
                site: module.site(call_span, "unconditional second `decodeURIComponent` on URLSearchParams entry value"),
                helper: None,
                helper_fid: None,
            };
        }
        GlobalMatch::Shadowed => {
            return ValueTransformResult::Unknown {
                reason: "shadowed intrinsic `decodeURIComponent`".to_string(),
                site: module.site(call_span, "shadowed `decodeURIComponent`"),
            };
        }
        GlobalMatch::Other => {}
    }

    // Standard safe built-ins that do not double-decode.
    if let Expression::Identifier(id) = unwrap_expr(callee)
        && matches!(id.name.as_str(), "String" | "Number" | "Boolean")
        && ref_symbol_id(&module.semantic, id).is_none()
    {
        return ValueTransformResult::Classified {
            mode: SecondDecodeMode::None,
            catches: false,
            site: module.site(call_span, "built-in scalar conversion without second decodeURIComponent"),
            helper: None,
            helper_fid: None,
        };
    }

    let Some((target_mod, target_fv)) = resolve_callable(module, modules, callee, local_fns) else {
        return ValueTransformResult::Unknown {
            reason: "unresolved or custom value decoder on URLSearchParams entry value".to_string(),
            site: module.site(call_span, "custom/unresolved value decoder"),
        };
    };

    let Some(param0) = target_fv.params.items.first() else {
        return ValueTransformResult::Unknown {
            reason: format!("value converter `{}` has no value parameter", target_fv.name),
            site: target_mod.site(target_fv.fn_span, "value converter without parameter"),
        };
    };
    let Some(param_sym) = binding_symbol_id(&param0.pattern) else {
        return ValueTransformResult::Unknown {
            reason: format!("value converter `{}` uses destructured parameter", target_fv.name),
            site: target_mod.site(target_fv.fn_span, "value converter parameter"),
        };
    };

    let mut target_local_fns = BTreeMap::new();
    if let FnBodyRef::Stmts(stmts) = target_fv.body {
        collect_local_fns(stmts, &mut target_local_fns);
    }

    analyze_value_body(target_mod, modules, &target_local_fns, target_fv.body, param_sym, target_fv.fn_span, depth + 1)
}

#[derive(Debug, Clone)]
enum GuardKind {
    PercentHex { helper_site: Option<FormRedecodeSite>, helper_fid: Option<FileId> },
    ContainsPercent,
    TrivialEmptyOrString,
    Unrecognized(String),
}

struct DecodeOccurrence {
    mode: SecondDecodeMode,
    catches: bool,
    span: Span,
    helper_site: Option<FormRedecodeSite>,
    helper_fid: Option<FileId>,
    decoded_target_sym: Option<SymbolId>,
}

struct ValueBodyScan {
    aliases: BTreeSet<SymbolId>,
    local_regex_vars: BTreeMap<String, (String, bool, Span)>,
    occurrences: Vec<DecodeOccurrence>,
    unknown_reasons: Vec<String>,
    unknown_span: Option<Span>,
    delegated_calls: Vec<(Span, String)>,
}

fn analyze_value_body<'a>(
    module: &'a ParsedModule<'a>,
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    local_fns: &BTreeMap<String, FnView<'a>>,
    body: FnBodyRef<'a>,
    param_sym: SymbolId,
    fallback_span: Span,
    depth: usize,
) -> ValueTransformResult {
    let mut aliases = BTreeSet::new();
    aliases.insert(param_sym);
    collect_value_aliases(&module.semantic, body, &mut aliases);

    let mut local_regex_vars = BTreeMap::new();
    if let FnBodyRef::Stmts(stmts) = body {
        collect_local_regex_vars(stmts, &mut local_regex_vars);
    }

    let mut scan = ValueBodyScan {
        aliases,
        local_regex_vars,
        occurrences: Vec::new(),
        unknown_reasons: Vec::new(),
        unknown_span: None,
        delegated_calls: Vec::new(),
    };

    // Track guard prefix from early returns like `if (!isEncoded(v)) return v;`
    let mut active_guard: Option<GuardKind> = None;

    match body {
        FnBodyRef::Stmts(stmts) => {
            scan_value_stmts(module, modules, local_fns, stmts, &mut active_guard, false, &mut scan);
        }
        FnBodyRef::Expr(e) => {
            scan_value_expr(module, modules, local_fns, e, active_guard.as_ref(), false, None, &mut scan);
        }
    }

    if let Some(reason) = scan.unknown_reasons.first() {
        return ValueTransformResult::Unknown {
            reason: reason.clone(),
            site: module.site(scan.unknown_span.unwrap_or(fallback_span), reason.clone()),
        };
    }

    // If no direct `decodeURIComponent` occurred, check if `param_sym` was delegated to another helper.
    if scan.occurrences.is_empty() {
        if let Some((dspan, dname)) = scan.delegated_calls.first() {
            // Check whether it's an unresolved custom decoder.
            if depth < 3
                && let Some((hmod, hfv)) = resolve_name_only(module, modules, local_fns, dname)
                && let Some(p0) = hfv.params.items.first()
                && let Some(psym) = binding_symbol_id(&p0.pattern)
            {
                let mut hlocals = BTreeMap::new();
                if let FnBodyRef::Stmts(stmts) = hfv.body {
                    collect_local_fns(stmts, &mut hlocals);
                }
                return analyze_value_body(hmod, modules, &hlocals, hfv.body, psym, hfv.fn_span, depth + 1);
            }
            return ValueTransformResult::Unknown {
                reason: format!("custom/unresolved value decoder `{dname}`"),
                site: module.site(*dspan, format!("custom value decoder `{dname}`")),
            };
        }
        return ValueTransformResult::Classified {
            mode: SecondDecodeMode::None,
            catches: false,
            site: module.site(fallback_span, "value converter preserves URLSearchParams output without decodeURIComponent"),
            helper: None,
            helper_fid: None,
        };
    }

    // Pick the strongest second-decode occurrence (preferring ConditionalPercentHex / Unconditional over EncodeThenDecode).
    let best =
        scan.occurrences.iter().max_by_key(|o| (mode_severity(o.mode), usize::from(o.mode == SecondDecodeMode::EncodeThenDecode))).unwrap();

    // Verify the converter preserves arbitrary non-numeric/non-boolean strings (not unconditionally
    // converting the decoded string into Number/parseInt/JSON.parse or discarding it).
    if matches!(best.mode, SecondDecodeMode::ConditionalPercentHex | SecondDecodeMode::Unconditional)
        && !converter_preserves_general_strings(&module.semantic, body, param_sym, best.decoded_target_sym)
    {
        return ValueTransformResult::Unknown {
            reason: "value converter does not preserve general string values (intentional non-string coercion or overwritten result)"
                .to_string(),
            site: module.site(best.span, "non-string-preserving converter"),
        };
    }

    ValueTransformResult::Classified {
        mode: best.mode,
        catches: best.catches,
        site: module.site(best.span, format!("second decode on URLSearchParams value ({})", best.mode.description())),
        helper: best.helper_site.clone(),
        helper_fid: best.helper_fid,
    }
}

fn resolve_name_only<'a>(
    module: &'a ParsedModule<'a>,
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    local_fns: &BTreeMap<String, FnView<'a>>,
    name: &str,
) -> Option<(&'a ParsedModule<'a>, FnView<'a>)> {
    if let Some(fv) = local_fns.get(name) {
        return Some((module, fv.clone()));
    }
    if let Some(fv) = module.top_fns.get(name) {
        return Some((module, fv.clone()));
    }
    resolve_imported_fn(module, modules, name, 0)
}

fn scan_value_stmts<'a>(
    module: &'a ParsedModule<'a>,
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    local_fns: &BTreeMap<String, FnView<'a>>,
    stmts: &'a [Statement<'a>],
    active_guard: &mut Option<GuardKind>,
    in_recovering_try: bool,
    scan: &mut ValueBodyScan,
) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    let Some(init) = &d.init else { continue };
                    let target_sym = binding_symbol_id(&d.id);
                    scan_value_expr(module, modules, local_fns, init, active_guard.as_ref(), in_recovering_try, target_sym, scan);
                }
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    scan_value_expr(module, modules, local_fns, arg, active_guard.as_ref(), in_recovering_try, None, scan);
                }
            }
            Statement::ExpressionStatement(es) => {
                let expr = unwrap_expr(&es.expression);
                let target_sym = match expr {
                    Expression::AssignmentExpression(a) => assignment_target_sym(&module.semantic, &a.left),
                    _ => None,
                };
                if let Expression::AssignmentExpression(a) = expr {
                    scan_value_expr(module, modules, local_fns, &a.right, active_guard.as_ref(), in_recovering_try, target_sym, scan);
                } else {
                    scan_value_expr(module, modules, local_fns, expr, active_guard.as_ref(), in_recovering_try, None, scan);
                }
            }
            Statement::BlockStatement(b) => {
                let mut inner_guard = active_guard.clone();
                scan_value_stmts(module, modules, local_fns, &b.body, &mut inner_guard, in_recovering_try, scan);
            }
            Statement::IfStatement(ifs) => {
                let test_guard = classify_guard_expr(module, modules, local_fns, &ifs.test, &scan.aliases, &scan.local_regex_vars);
                let negated_test = unwrap_negated_expr(&ifs.test);

                // Pattern: `if (!isEncoded(v)) return v;` or `if (!v) return '';` or `if (v === 'false') return false;`
                if stmt_always_exits(&ifs.consequent) && ifs.alternate.is_none() {
                    if let Some(inner_test) = negated_test {
                        let inner_guard =
                            classify_guard_expr(module, modules, local_fns, inner_test, &scan.aliases, &scan.local_regex_vars);
                        if !matches!(inner_guard, GuardKind::TrivialEmptyOrString) {
                            *active_guard = Some(inner_guard);
                        }
                    } else if stmt_mentions_decode_uri_component(&module.semantic, &ifs.consequent) {
                        let mut cons_guard =
                            if matches!(test_guard, GuardKind::TrivialEmptyOrString) { active_guard.clone() } else { Some(test_guard) };
                        scan_value_stmts(
                            module,
                            modules,
                            local_fns,
                            std::slice::from_ref(&ifs.consequent),
                            &mut cons_guard,
                            in_recovering_try,
                            scan,
                        );
                    } else if !matches!(test_guard, GuardKind::TrivialEmptyOrString)
                        && !is_benign_early_exit_test(&module.semantic, &ifs.test, &scan.aliases)
                    {
                        *active_guard = Some(GuardKind::Unrecognized("early-exit guard excludes a subset of inputs".to_string()));
                    }
                    continue;
                }

                // Normal `if (test) { consequent } else { alternate }`
                let cons_has_decode = stmt_mentions_decode_uri_component(&module.semantic, &ifs.consequent);
                let alt_has_decode = ifs.alternate.as_ref().is_some_and(|a| stmt_mentions_decode_uri_component(&module.semantic, a));

                if cons_has_decode {
                    let mut cons_guard =
                        if matches!(test_guard, GuardKind::TrivialEmptyOrString) { active_guard.clone() } else { Some(test_guard.clone()) };
                    scan_value_stmts(
                        module,
                        modules,
                        local_fns,
                        std::slice::from_ref(&ifs.consequent),
                        &mut cons_guard,
                        in_recovering_try,
                        scan,
                    );
                }
                if let Some(alt) = &ifs.alternate
                    && alt_has_decode
                {
                    let mut alt_guard = if let Some(inner_test) = negated_test {
                        let inner = classify_guard_expr(module, modules, local_fns, inner_test, &scan.aliases, &scan.local_regex_vars);
                        if matches!(inner, GuardKind::TrivialEmptyOrString) { active_guard.clone() } else { Some(inner) }
                    } else if matches!(test_guard, GuardKind::TrivialEmptyOrString) {
                        active_guard.clone()
                    } else {
                        Some(GuardKind::Unrecognized("else branch of non-trivial guard".to_string()))
                    };
                    scan_value_stmts(module, modules, local_fns, std::slice::from_ref(alt), &mut alt_guard, in_recovering_try, scan);
                }
            }
            Statement::TryStatement(t) => {
                let try_has_decode = t.block.body.iter().any(|s| stmt_mentions_decode_uri_component(&module.semantic, s));
                if !try_has_decode {
                    continue;
                }
                let recovery = classify_catch_recovery(&module.semantic, t.handler.as_deref(), &scan.aliases);
                match recovery {
                    CatchRecovery::RecoversToInput => {
                        let mut g = active_guard.clone();
                        scan_value_stmts(module, modules, local_fns, &t.block.body, &mut g, true, scan);
                    }
                    CatchRecovery::Rethrows => {
                        let mut g = active_guard.clone();
                        scan_value_stmts(module, modules, local_fns, &t.block.body, &mut g, false, scan);
                    }
                    CatchRecovery::Unknown => {
                        scan.unknown_reasons.push("try/catch around `decodeURIComponent` has custom catch recovery behavior".to_string());
                        scan.unknown_span.get_or_insert(t.span);
                    }
                }
            }
            _ => {}
        }
    }
}

enum CatchRecovery {
    RecoversToInput,
    Rethrows,
    Unknown,
}

fn classify_catch_recovery(
    semantic: &Semantic<'_>,
    handler: Option<&oxc_ast::ast::CatchClause<'_>>,
    aliases: &BTreeSet<SymbolId>,
) -> CatchRecovery {
    let Some(h) = handler else { return CatchRecovery::Rethrows };
    let body = &h.body.body;
    if body.is_empty() {
        return CatchRecovery::RecoversToInput;
    }
    if body.len() == 1 {
        match &body[0] {
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument
                    && expr_is_alias(semantic, arg, aliases)
                {
                    return CatchRecovery::RecoversToInput;
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
                    && expr_is_alias(semantic, &a.right, aliases)
                {
                    return CatchRecovery::RecoversToInput;
                }
            }
            Statement::ThrowStatement(_) => return CatchRecovery::Rethrows,
            _ => {}
        }
    }
    CatchRecovery::Unknown
}

#[allow(clippy::too_many_arguments)]
fn scan_value_expr<'a>(
    module: &'a ParsedModule<'a>,
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    local_fns: &BTreeMap<String, FnView<'a>>,
    expr: &'a Expression<'a>,
    active_guard: Option<&GuardKind>,
    in_recovering_try: bool,
    target_sym: Option<SymbolId>,
    scan: &mut ValueBodyScan,
) {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::ConditionalExpression(cond) => {
            let cons_has = expr_mentions_decode_uri_component(&module.semantic, &cond.consequent);
            let alt_has = expr_mentions_decode_uri_component(&module.semantic, &cond.alternate);
            if !cons_has && !alt_has {
                return;
            }
            let test_guard = classify_guard_expr(module, modules, local_fns, &cond.test, &scan.aliases, &scan.local_regex_vars);
            let negated = unwrap_negated_expr(&cond.test);

            // Handle `guard(v) ? decodeURIComponent(v) : safe_branch` (including TanStack Router's
            // `hasUriEncodedChars(mix) ? decodeURIComponent(mix) : decodeURIComponent(encodeURIComponent(mix))`).
            if let Some(inner_test) = negated {
                let inner_guard = classify_guard_expr(module, modules, local_fns, inner_test, &scan.aliases, &scan.local_regex_vars);
                if alt_has && is_safe_identity_branch(&module.semantic, &cond.consequent, &scan.aliases) {
                    let g = if matches!(inner_guard, GuardKind::TrivialEmptyOrString) { active_guard } else { Some(&inner_guard) };
                    scan_value_expr(module, modules, local_fns, &cond.alternate, g, in_recovering_try, target_sym, scan);
                    return;
                }
            }

            if cons_has && is_safe_identity_branch(&module.semantic, &cond.alternate, &scan.aliases) {
                let g = if matches!(test_guard, GuardKind::TrivialEmptyOrString) { active_guard } else { Some(&test_guard) };
                scan_value_expr(module, modules, local_fns, &cond.consequent, g, in_recovering_try, target_sym, scan);
                return;
            }

            // Both branches call `decodeURIComponent` (not one safe identity branch) or unknown else branch.
            let g_cons = if matches!(test_guard, GuardKind::TrivialEmptyOrString) { active_guard } else { Some(&test_guard) };
            if cons_has {
                scan_value_expr(module, modules, local_fns, &cond.consequent, g_cons, in_recovering_try, target_sym, scan);
            }
            if alt_has {
                let alt_g = GuardKind::Unrecognized("alternate branch of conditional expression".to_string());
                scan_value_expr(module, modules, local_fns, &cond.alternate, Some(&alt_g), in_recovering_try, target_sym, scan);
            }
        }
        Expression::CallExpression(call) => {
            match check_global_callee(&module.semantic, &call.callee, "decodeURIComponent") {
                GlobalMatch::Shadowed => {
                    scan.unknown_reasons.push("shadowed intrinsic `decodeURIComponent`".to_string());
                    scan.unknown_span.get_or_insert(call.span);
                    return;
                }
                GlobalMatch::Unshadowed => {
                    let Some(arg0) = call.arguments.first().and_then(Argument::as_expression) else {
                        scan.unknown_reasons.push("`decodeURIComponent` called with no arguments".to_string());
                        scan.unknown_span.get_or_insert(call.span);
                        return;
                    };
                    // Check `decodeURIComponent(encodeURIComponent(v))`!
                    if let Some(enc_shadowed) = is_encode_uri_component_of_alias(&module.semantic, arg0, &scan.aliases) {
                        if enc_shadowed {
                            scan.unknown_reasons.push("shadowed intrinsic `encodeURIComponent`".to_string());
                            scan.unknown_span.get_or_insert(call.span);
                        } else {
                            scan.occurrences.push(DecodeOccurrence {
                                mode: SecondDecodeMode::EncodeThenDecode,
                                catches: in_recovering_try,
                                span: call.span,
                                helper_site: None,
                                helper_fid: None,
                                decoded_target_sym: target_sym,
                            });
                        }
                        return;
                    }
                    // Check `decodeURIComponent(v)`.
                    if expr_is_alias(&module.semantic, arg0, &scan.aliases) {
                        match active_guard {
                            None | Some(GuardKind::TrivialEmptyOrString) | Some(GuardKind::ContainsPercent) => {
                                scan.occurrences.push(DecodeOccurrence {
                                    mode: SecondDecodeMode::Unconditional,
                                    catches: in_recovering_try,
                                    span: call.span,
                                    helper_site: None,
                                    helper_fid: None,
                                    decoded_target_sym: target_sym,
                                });
                            }
                            Some(GuardKind::PercentHex { helper_site, helper_fid }) => {
                                scan.occurrences.push(DecodeOccurrence {
                                    mode: SecondDecodeMode::ConditionalPercentHex,
                                    catches: in_recovering_try,
                                    span: call.span,
                                    helper_site: helper_site.clone(),
                                    helper_fid: *helper_fid,
                                    decoded_target_sym: target_sym,
                                });
                            }
                            Some(GuardKind::Unrecognized(reason)) => {
                                scan.unknown_reasons.push(format!("unrecognized guard on `decodeURIComponent`: {reason}"));
                                scan.unknown_span.get_or_insert(call.span);
                            }
                        }
                        return;
                    }
                    scan.unknown_reasons.push("`decodeURIComponent` called on derived/non-entry expression".to_string());
                    scan.unknown_span.get_or_insert(call.span);
                    return;
                }
                GlobalMatch::Other => {}
            }

            // Record non-builtin delegated calls taking `param_sym` (e.g. `customDecode(v)`).
            if let Expression::Identifier(id) = unwrap_expr(&call.callee) {
                let cname = id.name.as_str();
                let is_builtin = matches!(cname, "String" | "Number" | "Boolean" | "parseInt" | "parseFloat" | "isNaN" | "isFinite");
                if !is_builtin
                    && call
                        .arguments
                        .first()
                        .and_then(Argument::as_expression)
                        .is_some_and(|a| expr_is_alias(&module.semantic, a, &scan.aliases))
                {
                    scan.delegated_calls.push((call.span, cname.to_string()));
                }
            }

            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    scan_value_expr(module, modules, local_fns, e, active_guard, in_recovering_try, target_sym, scan);
                }
            }
        }
        Expression::LogicalExpression(l) => {
            if l.operator == LogicalOperator::And && expr_mentions_decode_uri_component(&module.semantic, &l.right) {
                let g = classify_guard_expr(module, modules, local_fns, &l.left, &scan.aliases, &scan.local_regex_vars);
                let eff = if matches!(g, GuardKind::TrivialEmptyOrString) { active_guard } else { Some(&g) };
                scan_value_expr(module, modules, local_fns, &l.right, eff, in_recovering_try, target_sym, scan);
            } else {
                scan_value_expr(module, modules, local_fns, &l.left, active_guard, in_recovering_try, target_sym, scan);
                scan_value_expr(module, modules, local_fns, &l.right, active_guard, in_recovering_try, target_sym, scan);
            }
        }
        Expression::BinaryExpression(b) => {
            scan_value_expr(module, modules, local_fns, &b.left, active_guard, in_recovering_try, target_sym, scan);
            scan_value_expr(module, modules, local_fns, &b.right, active_guard, in_recovering_try, target_sym, scan);
        }
        Expression::AssignmentExpression(a) => {
            let sym = assignment_target_sym(&module.semantic, &a.left).or(target_sym);
            scan_value_expr(module, modules, local_fns, &a.right, active_guard, in_recovering_try, sym, scan);
        }
        Expression::ArrayExpression(arr) => {
            for el in &arr.elements {
                if let Some(e) = el.as_expression() {
                    scan_value_expr(module, modules, local_fns, e, active_guard, in_recovering_try, None, scan);
                }
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop {
                    scan_value_expr(module, modules, local_fns, &p.value, active_guard, in_recovering_try, None, scan);
                }
            }
        }
        _ => {}
    }
}

fn is_encode_uri_component_of_alias(semantic: &Semantic<'_>, expr: &Expression<'_>, aliases: &BTreeSet<SymbolId>) -> Option<bool> {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return None };
    let shadowed = match check_global_callee(semantic, &call.callee, "encodeURIComponent") {
        GlobalMatch::Unshadowed => false,
        GlobalMatch::Shadowed => true,
        GlobalMatch::Other => return None,
    };
    let arg0 = call.arguments.first()?.as_expression()?;
    if expr_is_alias(semantic, arg0, aliases) { Some(shadowed) } else { None }
}

fn is_safe_identity_branch(semantic: &Semantic<'_>, expr: &Expression<'_>, aliases: &BTreeSet<SymbolId>) -> bool {
    if expr_is_alias(semantic, expr, aliases) {
        return true;
    }
    if let Expression::CallExpression(call) = unwrap_expr(expr)
        && matches!(check_global_callee(semantic, &call.callee, "decodeURIComponent"), GlobalMatch::Unshadowed)
        && let Some(arg0) = call.arguments.first().and_then(Argument::as_expression)
        && matches!(is_encode_uri_component_of_alias(semantic, arg0, aliases), Some(false))
    {
        return true;
    }
    false
}

fn expr_is_alias(semantic: &Semantic<'_>, expr: &Expression<'_>, aliases: &BTreeSet<SymbolId>) -> bool {
    let Expression::Identifier(id) = unwrap_expr(expr) else { return false };
    ref_symbol_id(semantic, id).is_some_and(|s| aliases.contains(&s))
}

fn assignment_target_sym(semantic: &Semantic<'_>, target: &AssignmentTarget<'_>) -> Option<SymbolId> {
    match target {
        AssignmentTarget::AssignmentTargetIdentifier(id) => ref_symbol_id(semantic, id),
        _ => None,
    }
}

fn unwrap_negated_expr<'a>(expr: &'a Expression<'a>) -> Option<&'a Expression<'a>> {
    if let Expression::UnaryExpression(u) = unwrap_expr(expr)
        && u.operator == UnaryOperator::LogicalNot
    {
        return Some(&u.argument);
    }
    None
}

fn stmt_always_exits(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(_) | Statement::ThrowStatement(_) | Statement::ContinueStatement(_) | Statement::BreakStatement(_) => {
            true
        }
        Statement::BlockStatement(b) => b.body.last().is_some_and(stmt_always_exits),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Guard Predicate & `%[0-9A-Fa-f]{2}` Regex Verification
// ---------------------------------------------------------------------------

fn classify_guard_expr<'a>(
    module: &'a ParsedModule<'a>,
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    local_fns: &BTreeMap<String, FnView<'a>>,
    expr: &'a Expression<'a>,
    aliases: &BTreeSet<SymbolId>,
    local_regex_vars: &BTreeMap<String, (String, bool, Span)>,
) -> GuardKind {
    let expr = unwrap_expr(expr);

    // Trivial empty / truthiness / `typeof v === 'string'` checks.
    if expr_is_alias(&module.semantic, expr, aliases) {
        return GuardKind::TrivialEmptyOrString;
    }
    if let Expression::BinaryExpression(bin) = expr {
        if is_typeof_string_check(&module.semantic, bin, aliases) || is_empty_string_check(&module.semantic, bin, aliases) {
            return GuardKind::TrivialEmptyOrString;
        }
        if is_index_of_percent_check(&module.semantic, bin, aliases) {
            return GuardKind::ContainsPercent;
        }
    }

    // `Boolean(expr)` wrapper
    if let Expression::CallExpression(call) = expr
        && let Expression::Identifier(id) = unwrap_expr(&call.callee)
        && id.name.as_str() == "Boolean"
        && ref_symbol_id(&module.semantic, id).is_none()
        && let Some(arg0) = call.arguments.first().and_then(Argument::as_expression)
    {
        return classify_guard_expr(module, modules, local_fns, arg0, aliases, local_regex_vars);
    }

    // `!!expr` wrapper
    if let Expression::UnaryExpression(u1) = expr
        && u1.operator == UnaryOperator::LogicalNot
        && let Expression::UnaryExpression(u2) = unwrap_expr(&u1.argument)
        && u2.operator == UnaryOperator::LogicalNot
    {
        return classify_guard_expr(module, modules, local_fns, &u2.argument, aliases, local_regex_vars);
    }

    // `v.includes('%')`
    if let Expression::CallExpression(call) = expr
        && let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
        && mem.property.name.as_str() == "includes"
        && expr_is_alias(&module.semantic, &mem.object, aliases)
        && let Some(arg0) = call.arguments.first().and_then(Argument::as_expression)
        && let Expression::StringLiteral(s) = unwrap_expr(arg0)
        && s.value.as_str() == Some("%")
    {
        return GuardKind::ContainsPercent;
    }

    // Inline regex test: `/%[0-9A-Fa-f]{2}/.test(v)`, `regexVar.test(v)`, `v.match(/%[0-9A-Fa-f]{2}/)`
    if let Some((pat, ci, span)) = match_regex_test_on_alias(&module.semantic, expr, aliases, local_regex_vars, &module.top_regex_vars) {
        if is_percent_hex_regex(&pat, ci) {
            return GuardKind::PercentHex {
                helper_site: Some(module.site(span, format!("percent-hex guard `/{pat}/`"))),
                helper_fid: None,
            };
        }
        return GuardKind::Unrecognized(format!("regex `/{pat}/` is not `/%[0-9A-Fa-f]{{2}}/`"));
    }

    // Helper predicate call: `hasUriEncodedChars(v)` or `utils.hasUriEncodedChars(v)`
    if let Expression::CallExpression(call) = expr
        && let Some(arg0) = call.arguments.first().and_then(Argument::as_expression)
        && expr_is_alias(&module.semantic, arg0, aliases)
    {
        if let Some((hmod, hfv)) = resolve_callable(module, modules, &call.callee, local_fns) {
            return classify_helper_predicate(hmod, modules, &hfv, 0);
        }
        return GuardKind::Unrecognized("unresolved helper predicate".to_string());
    }

    GuardKind::Unrecognized("custom conditional expression".to_string())
}

fn classify_helper_predicate<'a>(
    module: &'a ParsedModule<'a>,
    modules: &'a BTreeMap<FileId, ParsedModule<'a>>,
    fv: &FnView<'a>,
    depth: usize,
) -> GuardKind {
    if depth >= 3 {
        return GuardKind::Unrecognized("predicate helper call chain too deep".to_string());
    }
    let Some(p0) = fv.params.items.first() else {
        return GuardKind::Unrecognized(format!("predicate `{}` has no parameter", fv.name));
    };
    let Some(psym) = binding_symbol_id(&p0.pattern) else {
        return GuardKind::Unrecognized(format!("predicate `{}` has destructured parameter", fv.name));
    };

    let mut aliases = BTreeSet::new();
    aliases.insert(psym);
    collect_value_aliases(&module.semantic, fv.body, &mut aliases);

    let mut local_regex_vars = BTreeMap::new();
    let mut local_fns = BTreeMap::new();
    let return_expr = match fv.body {
        FnBodyRef::Expr(e) => Some(e),
        FnBodyRef::Stmts(stmts) => {
            collect_local_regex_vars(stmts, &mut local_regex_vars);
            collect_local_fns(stmts, &mut local_fns);
            find_single_return_expr(stmts)
        }
    };

    let Some(ret) = return_expr else {
        return GuardKind::Unrecognized(format!("predicate `{}` has multiple or complex return paths", fv.name));
    };

    if let Some((pat, ci, _)) = match_regex_test_on_alias(&module.semantic, ret, &aliases, &local_regex_vars, &module.top_regex_vars) {
        if is_percent_hex_regex(&pat, ci) {
            return GuardKind::PercentHex {
                helper_site: Some(module.site(fv.fn_span, format!("percent-hex helper `{}` testing `/{pat}/`", fv.name))),
                helper_fid: Some(module.file_id),
            };
        }
        return GuardKind::Unrecognized(format!("predicate `{}` regex `/{pat}/` is not `/%[0-9A-Fa-f]{{2}}/`", fv.name));
    }

    // Check `s.includes('%')` inside helper.
    if let Expression::CallExpression(call) = unwrap_expr(ret)
        && let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
        && mem.property.name.as_str() == "includes"
        && expr_is_alias(&module.semantic, &mem.object, &aliases)
        && let Some(arg0) = call.arguments.first().and_then(Argument::as_expression)
        && let Expression::StringLiteral(s) = unwrap_expr(arg0)
        && s.value.as_str() == Some("%")
    {
        return GuardKind::ContainsPercent;
    }

    // Check forwarding helper `return otherHelper(s)`.
    if let Expression::CallExpression(call) = unwrap_expr(ret)
        && let Some(arg0) = call.arguments.first().and_then(Argument::as_expression)
        && expr_is_alias(&module.semantic, arg0, &aliases)
        && let Some((next_mod, next_fv)) = resolve_callable(module, modules, &call.callee, &local_fns)
    {
        return classify_helper_predicate(next_mod, modules, &next_fv, depth + 1);
    }

    GuardKind::Unrecognized(format!("predicate `{}` body is not a recognized percent-hex test", fv.name))
}

fn find_single_return_expr<'a>(stmts: &'a [Statement<'a>]) -> Option<&'a Expression<'a>> {
    let mut found = None;
    for stmt in stmts {
        match stmt {
            Statement::ReturnStatement(r) => {
                if found.is_some() {
                    return None;
                }
                found = r.argument.as_ref();
            }
            Statement::VariableDeclaration(_) => {}
            Statement::IfStatement(ifs) => {
                // Allow a simple leading guard like `if (!str) return false` before the main return.
                if ifs.alternate.is_none()
                    && let Some(Statement::ReturnStatement(r)) = single_stmt(&ifs.consequent)
                    && let Some(Expression::BooleanLiteral(b)) = r.argument.as_ref().map(|e| unwrap_expr(e))
                    && !b.value
                {
                    continue;
                }
                return None;
            }
            _ => return None,
        }
    }
    found
}

fn single_stmt<'a>(stmt: &'a Statement<'a>) -> Option<&'a Statement<'a>> {
    match stmt {
        Statement::BlockStatement(b) if b.body.len() == 1 => Some(&b.body[0]),
        other => Some(other),
    }
}

fn match_regex_test_on_alias(
    semantic: &Semantic<'_>,
    expr: &Expression<'_>,
    aliases: &BTreeSet<SymbolId>,
    local_regex_vars: &BTreeMap<String, (String, bool, Span)>,
    top_regex_vars: &BTreeMap<String, (String, bool, Span)>,
) -> Option<(String, bool, Span)> {
    let expr = unwrap_expr(expr);
    let Expression::CallExpression(call) = expr else { return None };
    let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { return None };
    let prop = mem.property.name.as_str();

    // `re.test(v)` or `re.exec(v)`
    if matches!(prop, "test" | "exec")
        && let Some(arg0) = call.arguments.first().and_then(Argument::as_expression)
        && expr_is_alias(semantic, arg0, aliases)
    {
        return resolve_regex_expr(&mem.object, local_regex_vars, top_regex_vars);
    }

    // `v.match(re)`
    if prop == "match"
        && expr_is_alias(semantic, &mem.object, aliases)
        && let Some(arg0) = call.arguments.first().and_then(Argument::as_expression)
    {
        return resolve_regex_expr(arg0, local_regex_vars, top_regex_vars);
    }

    None
}

fn resolve_regex_expr(
    expr: &Expression<'_>,
    local_regex_vars: &BTreeMap<String, (String, bool, Span)>,
    top_regex_vars: &BTreeMap<String, (String, bool, Span)>,
) -> Option<(String, bool, Span)> {
    let unwrapped = unwrap_expr(expr);
    if let Some((pat, ci)) = extract_regex_pattern(unwrapped) {
        return Some((pat, ci, unwrapped.span()));
    }
    if let Expression::Identifier(id) = unwrapped {
        let name = id.name.as_str();
        if let Some(found) = local_regex_vars.get(name) {
            return Some(found.clone());
        }
        if let Some(found) = top_regex_vars.get(name) {
            return Some(found.clone());
        }
    }
    None
}

fn extract_regex_pattern(expr: &Expression<'_>) -> Option<(String, bool)> {
    match unwrap_expr(expr) {
        Expression::RegExpLiteral(re) => Some((re.regex.pattern.text.as_str().to_string(), re.regex.flags.contains(RegExpFlags::I))),
        Expression::NewExpression(ne) => {
            if let Expression::Identifier(id) = unwrap_expr(&ne.callee)
                && id.name.as_str() == "RegExp"
                && let Some(Expression::StringLiteral(pat)) = ne.arguments.first().and_then(Argument::as_expression).map(unwrap_expr)
            {
                let ci = ne
                    .arguments
                    .get(1)
                    .and_then(Argument::as_expression)
                    .and_then(|e| match unwrap_expr(e) {
                        Expression::StringLiteral(f) => f.value.as_str().map(|s| s.contains('i')),
                        _ => None,
                    })
                    .unwrap_or(false);
                return pat.value.as_str().map(|p| (p.to_string(), ci));
            }
            None
        }
        _ => None,
    }
}

/// Checks whether a JS regex pattern + `i` flag matches exactly an unanchored `%` followed by
/// two ASCII hex digits (`/%[0-9A-Fa-f]{2}/` and all equivalent hex-class spellings).
pub(crate) fn is_percent_hex_regex(pattern: &str, case_insensitive: bool) -> bool {
    let mut p = pattern;
    // Strip optional outer grouping `(...)` or `(?:...)`.
    if let Some(inner) = p.strip_prefix("(?:").and_then(|s| s.strip_suffix(')')) {
        p = inner;
    } else if let Some(inner) = p.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
        p = inner;
    }
    let Some(rest) = p.strip_prefix('%') else { return false };
    let Some(after_open) = rest.strip_prefix('[') else { return false };
    let Some(close_idx) = after_open.find(']') else { return false };
    let class_body = &after_open[..close_idx];
    if !is_exact_hex_char_class(class_body, case_insensitive) {
        return false;
    }
    let tail = &after_open[close_idx + 1..];
    if tail == "{2}" {
        return true;
    }
    if let Some(second) = tail.strip_prefix('[')
        && let Some(second_close) = second.find(']')
        && second[second_close + 1..].is_empty()
    {
        return is_exact_hex_char_class(&second[..second_close], case_insensitive);
    }
    false
}

fn is_exact_hex_char_class(class_body: &str, case_insensitive: bool) -> bool {
    if class_body.starts_with('^') || class_body.is_empty() {
        return false;
    }
    let mut matched = [false; 128];
    let bytes = class_body.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            if i + 1 >= bytes.len() {
                return false;
            }
            match bytes[i + 1] {
                b'd' => {
                    for d in b'0'..=b'9' {
                        matched[d as usize] = true;
                    }
                    i += 2;
                }
                _ => return false,
            }
            continue;
        }
        if i + 2 < bytes.len() && bytes[i + 1] == b'-' && bytes[i] <= bytes[i + 2] && bytes[i + 2] < 128 {
            for b in bytes[i]..=bytes[i + 2] {
                matched[b as usize] = true;
                if case_insensitive {
                    matched[b.to_ascii_lowercase() as usize] = true;
                    matched[b.to_ascii_uppercase() as usize] = true;
                }
            }
            i += 3;
            continue;
        }
        if bytes[i] >= 128 {
            return false;
        }
        matched[bytes[i] as usize] = true;
        if case_insensitive {
            matched[bytes[i].to_ascii_lowercase() as usize] = true;
            matched[bytes[i].to_ascii_uppercase() as usize] = true;
        }
        i += 1;
    }

    (0u8..128).all(|b| matched[b as usize] == b.is_ascii_hexdigit())
}

fn is_typeof_string_check(semantic: &Semantic<'_>, bin: &oxc_ast::ast::BinaryExpression<'_>, aliases: &BTreeSet<SymbolId>) -> bool {
    if !matches!(
        bin.operator,
        BinaryOperator::StrictEquality | BinaryOperator::Equality | BinaryOperator::StrictInequality | BinaryOperator::Inequality
    ) {
        return false;
    }
    let check = |lhs: &Expression<'_>, rhs: &Expression<'_>| {
        matches!(unwrap_expr(lhs), Expression::UnaryExpression(u) if u.operator == UnaryOperator::Typeof && expr_is_alias(semantic, &u.argument, aliases))
            && matches!(unwrap_expr(rhs), Expression::StringLiteral(s) if s.value.as_str() == Some("string"))
    };
    check(&bin.left, &bin.right) || check(&bin.right, &bin.left)
}

fn is_empty_string_check(semantic: &Semantic<'_>, bin: &oxc_ast::ast::BinaryExpression<'_>, aliases: &BTreeSet<SymbolId>) -> bool {
    if !matches!(
        bin.operator,
        BinaryOperator::StrictEquality | BinaryOperator::Equality | BinaryOperator::StrictInequality | BinaryOperator::Inequality
    ) {
        return false;
    }
    let check = |lhs: &Expression<'_>, rhs: &Expression<'_>| {
        expr_is_alias(semantic, lhs, aliases) && matches!(unwrap_expr(rhs), Expression::StringLiteral(s) if s.value.as_str() == Some(""))
    };
    check(&bin.left, &bin.right) || check(&bin.right, &bin.left)
}

fn is_benign_early_exit_test(semantic: &Semantic<'_>, expr: &Expression<'_>, aliases: &BTreeSet<SymbolId>) -> bool {
    let Expression::BinaryExpression(bin) = unwrap_expr(expr) else { return false };
    if !matches!(bin.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) {
        return false;
    }
    let check = |lhs: &Expression<'_>, rhs: &Expression<'_>| {
        if !expr_is_alias(semantic, lhs, aliases) {
            return false;
        }
        match unwrap_expr(rhs) {
            Expression::NullLiteral(_) => true,
            Expression::Identifier(id) => id.name.as_str() == "undefined",
            Expression::StringLiteral(s) => matches!(s.value.as_str(), Some("true" | "false" | "null" | "undefined" | "")),
            _ => false,
        }
    };
    check(&bin.left, &bin.right) || check(&bin.right, &bin.left)
}

fn is_index_of_percent_check(semantic: &Semantic<'_>, bin: &oxc_ast::ast::BinaryExpression<'_>, aliases: &BTreeSet<SymbolId>) -> bool {
    if !matches!(bin.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality | BinaryOperator::GreaterEqualThan) {
        return false;
    }
    let Expression::CallExpression(call) = unwrap_expr(&bin.left) else { return false };
    let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { return false };
    if mem.property.name.as_str() != "indexOf" || !expr_is_alias(semantic, &mem.object, aliases) {
        return false;
    }
    let Some(Expression::StringLiteral(arg0)) = call.arguments.first().and_then(Argument::as_expression).map(unwrap_expr) else {
        return false;
    };
    if arg0.value.as_str() != Some("%") {
        return false;
    }
    match bin.operator {
        BinaryOperator::StrictInequality | BinaryOperator::Inequality => {
            matches!(unwrap_expr(&bin.right), Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation && matches!(unwrap_expr(&u.argument), Expression::NumericLiteral(n) if (n.value - 1.0).abs() < f64::EPSILON))
        }
        BinaryOperator::GreaterEqualThan => {
            matches!(unwrap_expr(&bin.right), Expression::NumericLiteral(n) if n.value == 0.0)
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Alias Collection, String-Preservation Check, and Traversal Helpers
// ---------------------------------------------------------------------------

fn collect_local_regex_vars(stmts: &[Statement<'_>], out: &mut BTreeMap<String, (String, bool, Span)>) {
    for stmt in stmts {
        if let Statement::VariableDeclaration(vd) = stmt {
            for d in &vd.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(init) = &d.init
                    && let Some((pat, ci)) = extract_regex_pattern(init)
                {
                    out.insert(id.name.as_str().to_string(), (pat, ci, init.span()));
                }
            }
        }
    }
}

fn collect_value_aliases(semantic: &Semantic<'_>, body: FnBodyRef<'_>, aliases: &mut BTreeSet<SymbolId>) {
    let FnBodyRef::Stmts(stmts) = body else { return };
    for stmt in stmts {
        if let Statement::VariableDeclaration(vd) = stmt {
            for d in &vd.declarations {
                if let Some(init) = &d.init
                    && expr_is_alias(semantic, init, aliases)
                    && let Some(sym) = binding_symbol_id(&d.id)
                {
                    aliases.insert(sym);
                }
            }
        }
    }
}

fn collect_converter_calls<'a>(
    semantic: &Semantic<'_>,
    body: FnBodyRef<'a>,
    aliases: &BTreeSet<SymbolId>,
    out: &mut Vec<&'a CallExpression<'a>>,
) {
    match body {
        FnBodyRef::Stmts(stmts) => {
            for s in stmts {
                collect_converter_calls_stmt(semantic, s, aliases, out);
            }
        }
        FnBodyRef::Expr(e) => collect_converter_calls_expr(semantic, e, aliases, out),
    }
}

fn collect_converter_calls_stmt<'a>(
    semantic: &Semantic<'_>,
    stmt: &'a Statement<'a>,
    aliases: &BTreeSet<SymbolId>,
    out: &mut Vec<&'a CallExpression<'a>>,
) {
    match stmt {
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(init) = &d.init {
                    collect_converter_calls_expr(semantic, init, aliases, out);
                }
            }
        }
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                collect_converter_calls_expr(semantic, arg, aliases, out);
            }
        }
        Statement::ExpressionStatement(es) => collect_converter_calls_expr(semantic, &es.expression, aliases, out),
        Statement::BlockStatement(b) => {
            for s in &b.body {
                collect_converter_calls_stmt(semantic, s, aliases, out);
            }
        }
        Statement::IfStatement(i) => {
            collect_converter_calls_expr(semantic, &i.test, aliases, out);
            collect_converter_calls_stmt(semantic, &i.consequent, aliases, out);
            if let Some(a) = &i.alternate {
                collect_converter_calls_stmt(semantic, a, aliases, out);
            }
        }
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                collect_converter_calls_stmt(semantic, s, aliases, out);
            }
        }
        _ => {}
    }
}

fn collect_converter_calls_expr<'a>(
    semantic: &Semantic<'_>,
    expr: &'a Expression<'a>,
    aliases: &BTreeSet<SymbolId>,
    out: &mut Vec<&'a CallExpression<'a>>,
) {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::CallExpression(call) => {
            let is_container_mutator = matches!(
                unwrap_expr(&call.callee),
                Expression::StaticMemberExpression(mem)
                    if matches!(mem.property.name.as_str(), "push" | "set" | "append" | "add" | "concat" | "splice" | "unshift")
            );
            if !is_container_mutator
                && call.arguments.first().and_then(Argument::as_expression).is_some_and(|a| expr_is_alias(semantic, a, aliases))
            {
                out.push(call);
            }
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_converter_calls_expr(semantic, e, aliases, out);
                }
            }
        }
        Expression::AssignmentExpression(a) => collect_converter_calls_expr(semantic, &a.right, aliases, out),
        Expression::ArrayExpression(arr) => {
            for el in &arr.elements {
                if let Some(e) = el.as_expression() {
                    collect_converter_calls_expr(semantic, e, aliases, out);
                }
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop {
                    collect_converter_calls_expr(semantic, &p.value, aliases, out);
                }
            }
        }
        Expression::ConditionalExpression(c) => {
            collect_converter_calls_expr(semantic, &c.consequent, aliases, out);
            collect_converter_calls_expr(semantic, &c.alternate, aliases, out);
        }
        Expression::LogicalExpression(l) => {
            collect_converter_calls_expr(semantic, &l.left, aliases, out);
            collect_converter_calls_expr(semantic, &l.right, aliases, out);
        }
        Expression::BinaryExpression(b) => {
            collect_converter_calls_expr(semantic, &b.left, aliases, out);
            collect_converter_calls_expr(semantic, &b.right, aliases, out);
        }
        _ => {}
    }
}

fn body_mentions_decode_uri_component(semantic: &Semantic<'_>, body: FnBodyRef<'_>) -> bool {
    match body {
        FnBodyRef::Stmts(stmts) => stmts.iter().any(|s| stmt_mentions_decode_uri_component(semantic, s)),
        FnBodyRef::Expr(e) => expr_mentions_decode_uri_component(semantic, e),
    }
}

fn stmt_mentions_decode_uri_component(semantic: &Semantic<'_>, stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::VariableDeclaration(vd) => {
            vd.declarations.iter().any(|d| d.init.as_ref().is_some_and(|e| expr_mentions_decode_uri_component(semantic, e)))
        }
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|e| expr_mentions_decode_uri_component(semantic, e)),
        Statement::ExpressionStatement(es) => expr_mentions_decode_uri_component(semantic, &es.expression),
        Statement::BlockStatement(b) => b.body.iter().any(|s| stmt_mentions_decode_uri_component(semantic, s)),
        Statement::IfStatement(i) => {
            expr_mentions_decode_uri_component(semantic, &i.test)
                || stmt_mentions_decode_uri_component(semantic, &i.consequent)
                || i.alternate.as_ref().is_some_and(|a| stmt_mentions_decode_uri_component(semantic, a))
        }
        Statement::TryStatement(t) => {
            t.block.body.iter().any(|s| stmt_mentions_decode_uri_component(semantic, s))
                || t.handler.as_ref().is_some_and(|h| h.body.body.iter().any(|s| stmt_mentions_decode_uri_component(semantic, s)))
        }
        _ => false,
    }
}

fn expr_mentions_decode_uri_component(semantic: &Semantic<'_>, expr: &Expression<'_>) -> bool {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::CallExpression(call) => {
            if !matches!(check_global_callee(semantic, &call.callee, "decodeURIComponent"), GlobalMatch::Other) {
                return true;
            }
            expr_mentions_decode_uri_component(semantic, &call.callee)
                || call.arguments.iter().filter_map(Argument::as_expression).any(|e| expr_mentions_decode_uri_component(semantic, e))
        }
        Expression::ConditionalExpression(c) => {
            expr_mentions_decode_uri_component(semantic, &c.test)
                || expr_mentions_decode_uri_component(semantic, &c.consequent)
                || expr_mentions_decode_uri_component(semantic, &c.alternate)
        }
        Expression::LogicalExpression(l) => {
            expr_mentions_decode_uri_component(semantic, &l.left) || expr_mentions_decode_uri_component(semantic, &l.right)
        }
        Expression::BinaryExpression(b) => {
            expr_mentions_decode_uri_component(semantic, &b.left) || expr_mentions_decode_uri_component(semantic, &b.right)
        }
        Expression::AssignmentExpression(a) => expr_mentions_decode_uri_component(semantic, &a.right),
        Expression::ArrayExpression(arr) => {
            arr.elements.iter().filter_map(ArrayExpressionElement::as_expression).any(|e| expr_mentions_decode_uri_component(semantic, e))
        }
        Expression::ObjectExpression(obj) => obj.properties.iter().any(|p| match p {
            ObjectPropertyKind::ObjectProperty(op) => expr_mentions_decode_uri_component(semantic, &op.value),
            _ => false,
        }),
        _ => false,
    }
}

/// Checks that the decoded string symbol (or `decodeURIComponent(...)` expression) flows into a
/// return value or accumulator storage as a string rather than being unconditionally converted to
/// a number/JSON object or overwritten.
fn converter_preserves_general_strings(
    semantic: &Semantic<'_>,
    body: FnBodyRef<'_>,
    param_sym: SymbolId,
    decoded_sym: Option<SymbolId>,
) -> bool {
    let mut tracked = BTreeSet::new();
    tracked.insert(param_sym);
    if let Some(ds) = decoded_sym {
        tracked.insert(ds);
    }

    match body {
        FnBodyRef::Expr(e) => expr_returns_string_value(semantic, e, &tracked),
        FnBodyRef::Stmts(stmts) => {
            // Check whether any return statement or accumulator write preserves the decoded string.
            let mut saw_return = false;
            let mut preserved_return = false;
            let mut preserved_write = false;
            check_preservation_in_stmts(semantic, stmts, &tracked, &mut saw_return, &mut preserved_return, &mut preserved_write);
            let _ = saw_return;
            preserved_return || preserved_write
        }
    }
}

fn check_preservation_in_stmts(
    semantic: &Semantic<'_>,
    stmts: &[Statement<'_>],
    tracked: &BTreeSet<SymbolId>,
    saw_return: &mut bool,
    preserved_return: &mut bool,
    preserved_write: &mut bool,
) {
    for stmt in stmts {
        match stmt {
            Statement::ReturnStatement(r) => {
                *saw_return = true;
                if let Some(arg) = &r.argument
                    && expr_returns_string_value(semantic, arg, tracked)
                {
                    *preserved_return = true;
                }
            }
            Statement::ExpressionStatement(es) => match unwrap_expr(&es.expression) {
                Expression::AssignmentExpression(a) => {
                    let is_member_write =
                        matches!(&a.left, AssignmentTarget::ComputedMemberExpression(_) | AssignmentTarget::StaticMemberExpression(_));
                    if is_member_write && expr_returns_string_value(semantic, &a.right, tracked) {
                        *preserved_write = true;
                    }
                }
                Expression::CallExpression(call) => {
                    if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
                        && matches!(mem.property.name.as_str(), "push" | "set" | "append")
                        && call
                            .arguments
                            .iter()
                            .filter_map(Argument::as_expression)
                            .any(|e| expr_returns_string_value(semantic, e, tracked))
                    {
                        *preserved_write = true;
                    }
                }
                _ => {}
            },
            Statement::BlockStatement(b) => {
                check_preservation_in_stmts(semantic, &b.body, tracked, saw_return, preserved_return, preserved_write);
            }
            Statement::IfStatement(i) => {
                check_preservation_in_stmts(
                    semantic,
                    std::slice::from_ref(&i.consequent),
                    tracked,
                    saw_return,
                    preserved_return,
                    preserved_write,
                );
                if let Some(alt) = &i.alternate {
                    check_preservation_in_stmts(
                        semantic,
                        std::slice::from_ref(alt),
                        tracked,
                        saw_return,
                        preserved_return,
                        preserved_write,
                    );
                }
            }
            Statement::TryStatement(t) => {
                check_preservation_in_stmts(semantic, &t.block.body, tracked, saw_return, preserved_return, preserved_write);
            }
            _ => {}
        }
    }
}

fn expr_returns_string_value(semantic: &Semantic<'_>, expr: &Expression<'_>, tracked: &BTreeSet<SymbolId>) -> bool {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::Identifier(id) => ref_symbol_id(semantic, id).is_some_and(|s| tracked.contains(&s)),
        Expression::CallExpression(call) => {
            !matches!(check_global_callee(semantic, &call.callee, "decodeURIComponent"), GlobalMatch::Other)
        }
        Expression::ConditionalExpression(c) => {
            expr_returns_string_value(semantic, &c.consequent, tracked) || expr_returns_string_value(semantic, &c.alternate, tracked)
        }
        Expression::LogicalExpression(l) => {
            expr_returns_string_value(semantic, &l.left, tracked) || expr_returns_string_value(semantic, &l.right, tracked)
        }
        Expression::ArrayExpression(arr) => {
            arr.elements.iter().filter_map(ArrayExpressionElement::as_expression).any(|e| expr_returns_string_value(semantic, e, tracked))
        }
        _ => false,
    }
}
