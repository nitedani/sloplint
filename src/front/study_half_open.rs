//! Front-end Oxc AST extractor for the binary64 half-open range rounding prover.
//!
//! Structurally locates functions that map a `[0, 1)` fractional draw onto a half-open range
//! `[lo, hi)` via `draw * (hi - lo) + lo` (directly, inside a thunk/callback, or delegated to a
//! local/imported range helper), infers the fraction lattice precision via bit-interval algebra,
//! checks upper-endpoint exclusion contract evidence, and lowers any upper-endpoint guard or
//! IEEE-754 predecessor/retry protection into a parser-free IR (`HalfOpenProgramIr`).
//!
//! Zero repository, file-path, or identifier names are hardcoded. All Oxc AST inspection stays
//! inside `src/front/`; `src/study/half_open.rs` consumes only the parser-free IR below.

use crate::front::local::LineIndex;
use crate::model::{FileId, FileKind, Program, Resolution};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    ArrowFunctionBody, AssignmentExpression, AssignmentOperator, AssignmentTarget, BinaryExpression, BinaryOperator, BindingPattern,
    ClassElement, Declaration, ExportDefaultDeclarationKind, Expression, FormalParameters, FunctionBody, ImportDeclarationSpecifier,
    LogicalOperator, MethodDefinitionKind, ObjectPropertyKind, PropertyKey, Statement, TSSignature, TSType, UnaryOperator,
    VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];
const MAX_CANDIDATE_FILES: usize = 128;
const MAX_RESOLVE_DEPTH: usize = 4;
const MAX_CALLBACK_DEPTH: usize = 3;

// ---------------------------------------------------------------------------
// Public Parser-Free IR (consumed by `src/study/half_open.rs`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HalfOpenSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FractionSource {
    /// Built-in `Math.random()` (IEEE-754 binary64 uniform 53-bit draw in `[0, 1)`).
    MathRandom,
    /// Verified 53-bit uniform integer assembly divided by `2^53`.
    Bits53 { detail: String },
    /// Custom RNG dividing by a non-53-bit scale or assembling a non-53-bit numerator.
    Non53Bit { detail: String },
    /// Unresolved or opaque fraction draw whose lattice precision cannot be proved.
    Unverified { reason: String },
}

impl FractionSource {
    pub fn is_53_bit(&self) -> bool {
        matches!(self, Self::MathRandom | Self::Bits53 { .. })
    }

    pub fn label(&self) -> String {
        match self {
            Self::MathRandom => "Math.random() (53-bit uniform [0, 1))".to_string(),
            Self::Bits53 { detail } => format!("53-bit uniform draw ({detail})"),
            Self::Non53Bit { detail } => format!("non-53-bit RNG ({detail})"),
            Self::Unverified { reason } => format!("unverified fraction source ({reason})"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExclusionContract {
    /// Leading doc comment explicitly specifies `[lo, hi)` or upper-bound exclusion.
    DocHalfOpen { detail: String },
    /// Runtime order guard enforces non-empty strict ordering (`lo >= hi` / `hi > lo`).
    RuntimeOrderGuard { detail: String },
    /// Strict upper-bound check on the mapped result (`v < hi` / `v >= hi` / `v === hi` / `v !== hi`).
    EndpointGuard { detail: String },
    /// Leading doc comment specifies a closed interval `[lo, hi]` or inclusive upper bound.
    ExplicitClosed { detail: String },
    /// No exclusion evidence found (ambiguous closed vs half-open contract).
    Ambiguous,
}

impl ExclusionContract {
    pub fn proves_exclusive(&self) -> bool {
        matches!(self, Self::DocHalfOpen { .. } | Self::RuntimeOrderGuard { .. } | Self::EndpointGuard { .. })
    }

    pub fn label(&self) -> String {
        match self {
            Self::DocHalfOpen { detail } => format!("doc half-open contract ({detail})"),
            Self::RuntimeOrderGuard { detail } => format!("runtime order guard ({detail})"),
            Self::EndpointGuard { detail } => format!("upper-endpoint guard ({detail})"),
            Self::ExplicitClosed { detail } => format!("explicit closed interval ({detail})"),
            Self::Ambiguous => "no upper-bound exclusion evidence".to_string(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TransformKind {
    /// Canonical `draw * (hi - lo) + lo` (or commutative equivalents).
    CanonicalAffine,
    /// Equivalent in real arithmetic but different IEEE-754 rounding order (e.g. `(1 - draw) * lo + draw * hi`).
    ChangedRoundingOrder { detail: String },
    /// Non-affine float transform applied to the draw (e.g. `Math.pow(draw, ...)`).
    NonAffine { detail: String },
}

impl TransformKind {
    pub fn label(&self) -> String {
        match self {
            Self::CanonicalAffine => "draw * (hi - lo) + lo".to_string(),
            Self::ChangedRoundingOrder { detail } => format!("changed rounding order ({detail})"),
            Self::NonAffine { detail } => format!("non-affine transform ({detail})"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BitStep {
    Sub1,
    Add1,
    Unchanged,
}

impl BitStep {
    pub fn label(self) -> &'static str {
        match self {
            Self::Sub1 => "bits - 1n",
            Self::Add1 => "bits + 1n",
            Self::Unchanged => "bits",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ZeroCase {
    /// Returns `-Number.MIN_VALUE` (exact `0.0_f64.next_down()`).
    NegMinValue,
    /// Returns `+Number.MIN_VALUE` (exceeds `0`).
    PosMinValue,
    /// Returns `0` / `-0` (still equals `0`).
    Zero,
    /// No zero special case: falls through to bit adjustment on `+0.0`.
    Fallthrough,
}

impl ZeroCase {
    pub fn label(self) -> &'static str {
        match self {
            Self::NegMinValue => "-Number.MIN_VALUE",
            Self::PosMinValue => "+Number.MIN_VALUE",
            Self::Zero => "0",
            Self::Fallthrough => "fallthrough (no max === 0 guard)",
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum EndpointPolicy {
    /// Unprotected `draw * (hi - lo) + lo`.
    Raw,
    /// Clamps back to `hi` (`Math.min(v, hi)` / `if (v >= hi) return hi`) — still emits `hi`.
    ClampedToMax,
    /// Clamps back to `lo` (`if (v >= hi) return lo`).
    ClampedToLo,
    /// IEEE-754 bit-level predecessor via `DataView` or `Float64Array`/`BigUint64Array`.
    PrevFloat { zero_case: ZeroCase, positive_step: BitStep, negative_step: BitStep, helper_name: Option<String> },
    /// Subtracts a constant delta from `hi` (`hi - Number.EPSILON`, etc.).
    SubtractConstant { delta: f64, expr: String },
    /// Rejection loop or recursive redraw while `v >= hi` with a fresh draw on each attempt.
    RejectionRetry { mechanism: String },
    /// Unrecognized upper-endpoint branch that cannot be soundly modeled.
    Opaque { reason: String },
}

impl EndpointPolicy {
    pub fn label(&self) -> String {
        match self {
            Self::Raw => "unprotected affine map".to_string(),
            Self::ClampedToMax => "broken clamp returning max".to_string(),
            Self::ClampedToLo => "fallback returning min".to_string(),
            Self::PrevFloat { zero_case, positive_step, negative_step, helper_name } => {
                let via = helper_name.as_deref().map_or_else(String::new, |h| format!(" via `{h}`"));
                format!(
                    "bit-level predecessor{via} (zero: {}, hi>0: {}, hi<0: {})",
                    zero_case.label(),
                    positive_step.label(),
                    negative_step.label(),
                )
            }
            Self::SubtractConstant { expr, .. } => format!("constant subtraction fallback ({expr})"),
            Self::RejectionRetry { mechanism } => format!("rejection retry ({mechanism})"),
            Self::Opaque { reason } => format!("opaque endpoint protection ({reason})"),
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct HalfOpenCandidateIr {
    pub path: String,
    pub fn_name: String,
    pub lo_param: String,
    pub hi_param: String,
    pub fraction_source: FractionSource,
    pub transform: TransformKind,
    pub contract: ExclusionContract,
    pub policy: EndpointPolicy,
    pub sites: Vec<HalfOpenSite>,
    pub source_digests: Vec<(String, String)>,
}

#[derive(Debug, Clone, Default, PartialEq)]
pub struct HalfOpenProgramIr {
    pub candidates: Vec<HalfOpenCandidateIr>,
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
    methods_by_name: BTreeMap<String, Vec<FnView<'a>>>,
    interface_docs_by_name: BTreeMap<String, Vec<String>>,
}

impl<'a> ParsedModule<'a> {
    fn site(&self, span: Span, label: impl Into<String>) -> HalfOpenSite {
        let loc = self.lines.span(span.start, span.end);
        let raw = self.text.get(span.start as usize..span.end as usize).unwrap_or("");
        let excerpt = raw.lines().next().unwrap_or("").trim().chars().take(120).collect();
        HalfOpenSite { path: self.path.clone(), line: loc.line, column: loc.column, label: label.into(), excerpt }
    }

    fn snippet(&self, span: Span) -> String {
        let raw = self.text.get(span.start as usize..span.end as usize).unwrap_or("");
        raw.lines().next().unwrap_or("").trim().chars().take(80).collect()
    }

    /// Returns the leading comment text immediately preceding `span.start` (only whitespace between).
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

pub fn extract_program(program: &Program) -> HalfOpenProgramIr {
    let mut source_files: Vec<(FileId, &str, &str)> = Vec::new();
    let mut path_to_id: BTreeMap<&str, FileId> = BTreeMap::new();
    for (idx, file) in program.files.iter().enumerate() {
        if file.kind == FileKind::Source
            && file.parsed
            && !is_non_prod_path(file.path.as_str())
            && let Some(text) = program.snapshot.text(&file.path)
        {
            source_files.push((idx, file.path.as_str(), text));
            path_to_id.insert(file.path.as_str(), idx);
        }
    }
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

    let mut candidates = Vec::new();
    for module in modules.values() {
        extract_module_candidates(module, &modules, &mut candidates);
    }
    candidates.sort_by(|a, b| a.path.cmp(&b.path).then_with(|| a.fn_name.cmp(&b.fn_name)));
    HalfOpenProgramIr { candidates }
}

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

    let resolve_spec = |specifier: &str| -> Option<FileId> { spec_to_target.get(specifier).copied() };

    let mut all_fns = Vec::new();
    let mut top_fns = BTreeMap::new();
    let mut exported_fns = BTreeMap::new();
    let mut methods_by_name: BTreeMap<String, Vec<FnView<'a>>> = BTreeMap::new();
    let mut interface_docs_by_name: BTreeMap<String, Vec<String>> = BTreeMap::new();

    for stmt in &ast_prog.body {
        match stmt {
            Statement::ImportDeclaration(imp) => {
                let Some(spec) = imp.source.value.as_str() else { continue };
                let target_fid = resolve_spec(spec);
                if let Some(specs) = &imp.specifiers {
                    for s in specs {
                        match s {
                            ImportDeclarationSpecifier::ImportSpecifier(named) => {
                                let local = named.local.name.as_str().to_string();
                                let exported = named.imported.name().as_str().to_string();
                                let entry = match target_fid {
                                    Some(fid) => ImportTarget::Resolved { file_id: fid, exported_name: exported },
                                    None => ImportTarget::Unresolved { specifier: spec.to_string(), imported_name: exported },
                                };
                                imports.insert(local, entry);
                            }
                            ImportDeclarationSpecifier::ImportDefaultSpecifier(def) => {
                                let local = def.local.name.as_str().to_string();
                                let entry = match target_fid {
                                    Some(fid) => ImportTarget::Resolved { file_id: fid, exported_name: "default".to_string() },
                                    None => ImportTarget::Unresolved { specifier: spec.to_string(), imported_name: "default".to_string() },
                                };
                                imports.insert(local, entry);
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
                collect_declaration(
                    &exp.declaration,
                    exp.span,
                    true,
                    &comments,
                    text,
                    &mut all_fns,
                    &mut top_fns,
                    &mut exported_fns,
                    &mut methods_by_name,
                    &mut interface_docs_by_name,
                );
            }
            Statement::ExportFromDeclaration(ef) => {
                let Some(spec) = ef.source.value.as_str() else { continue };
                let target_fid = resolve_spec(spec);
                for s in &ef.specifiers {
                    let exp_name = s.exported.name().as_str().to_string();
                    let orig_name = s.local.name().as_str().to_string();
                    let entry = match target_fid {
                        Some(fid) => ImportTarget::Resolved { file_id: fid, exported_name: orig_name },
                        None => ImportTarget::Unresolved { specifier: spec.to_string(), imported_name: orig_name },
                    };
                    named_reexports.insert(exp_name, entry);
                }
            }
            Statement::ExportNamedDeclaration(exp) => {
                for s in &exp.specifiers {
                    let exp_name = s.exported.name().as_str().to_string();
                    let local_name = s.local.name().as_str().to_string();
                    if let Some(f) = top_fns.get(&local_name) {
                        exported_fns.insert(exp_name, f.clone());
                    }
                }
            }
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some(body) = &f.body {
                        let name = f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.as_str().to_string());
                        let view = FnView {
                            name: name.clone(),
                            decl_span: exp.span,
                            fn_span: f.span,
                            params: &f.params,
                            body: FnBodyRef::Block(body),
                        };
                        exported_fns.insert("default".to_string(), view.clone());
                        top_fns.insert(name, view.clone());
                        all_fns.push(view);
                    }
                }
                _ => {
                    if let Some(expr) = exp.declaration.as_expression() {
                        if let Some(view) = fn_view_from_expr("default", exp.span, expr) {
                            exported_fns.insert("default".to_string(), view.clone());
                            top_fns.insert("default".to_string(), view.clone());
                            all_fns.push(view);
                        }
                        collect_nested_methods(expr, &mut methods_by_name, &mut all_fns);
                    }
                }
            },
            Statement::ExportAllDeclaration(exp) => {
                if let Some(spec) = exp.source.value.as_str()
                    && let Some(fid) = resolve_spec(spec)
                {
                    star_reexports.push(fid);
                }
            }
            _ => {
                if let Some(decl) = stmt.as_declaration() {
                    collect_declaration(
                        decl,
                        stmt.span(),
                        false,
                        &comments,
                        text,
                        &mut all_fns,
                        &mut top_fns,
                        &mut exported_fns,
                        &mut methods_by_name,
                        &mut interface_docs_by_name,
                    );
                }
            }
        }
    }

    ParsedModule {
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
        methods_by_name,
        interface_docs_by_name,
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_declaration<'a>(
    decl: &'a Declaration<'a>,
    outer_span: Span,
    exported: bool,
    comments: &[(Span, &'a str)],
    text: &'a str,
    all_fns: &mut Vec<FnView<'a>>,
    top_fns: &mut BTreeMap<String, FnView<'a>>,
    exported_fns: &mut BTreeMap<String, FnView<'a>>,
    methods_by_name: &mut BTreeMap<String, Vec<FnView<'a>>>,
    interface_docs_by_name: &mut BTreeMap<String, Vec<String>>,
) {
    match decl {
        Declaration::FunctionDeclaration(f) => {
            if let (Some(id), Some(body)) = (&f.id, &f.body) {
                let name = id.name.as_str().to_string();
                let view =
                    FnView { name: name.clone(), decl_span: outer_span, fn_span: f.span, params: &f.params, body: FnBodyRef::Block(body) };
                if exported {
                    exported_fns.insert(name.clone(), view.clone());
                }
                top_fns.insert(name, view.clone());
                all_fns.push(view);
                collect_methods_in_stmts(&body.statements, methods_by_name, all_fns);
            }
        }
        Declaration::VariableDeclaration(vd) => {
            collect_var_decl(vd, outer_span, exported, all_fns, top_fns, exported_fns, methods_by_name);
        }
        Declaration::ClassDeclaration(cls) => {
            let cls_name = cls.id.as_ref().map(|id| id.name.as_str()).unwrap_or("class");
            for el in &cls.body.body {
                if let ClassElement::MethodDefinition(m) = el {
                    if m.kind != MethodDefinitionKind::Method {
                        continue;
                    }
                    if let (Some(mname), Some(body)) = (prop_key_name(&m.key), &m.value.body) {
                        let view = FnView {
                            name: format!("{cls_name}.{mname}"),
                            decl_span: m.span,
                            fn_span: m.value.span,
                            params: &m.value.params,
                            body: FnBodyRef::Block(body),
                        };
                        methods_by_name.entry(mname).or_default().push(view.clone());
                        all_fns.push(view);
                        collect_methods_in_stmts(&body.statements, methods_by_name, all_fns);
                    }
                } else if let ClassElement::PropertyDefinition(p) = el
                    && let (Some(pname), Some(init)) = (prop_key_name(&p.key), &p.value)
                    && let Some(view) = fn_view_from_expr(&format!("{cls_name}.{pname}"), p.span, init)
                {
                    methods_by_name.entry(pname).or_default().push(view.clone());
                    all_fns.push(view);
                }
            }
        }
        Declaration::TSInterfaceDeclaration(iface) => {
            collect_ts_signatures(&iface.body.body, comments, text, interface_docs_by_name);
        }
        Declaration::TSTypeAliasDeclaration(ta) => {
            if let TSType::TSTypeLiteral(lit) = &ta.type_annotation {
                collect_ts_signatures(&lit.members, comments, text, interface_docs_by_name);
            }
        }
        _ => {}
    }
}

fn collect_ts_signatures<'a>(
    sigs: &'a [TSSignature<'a>],
    comments: &[(Span, &'a str)],
    text: &'a str,
    out: &mut BTreeMap<String, Vec<String>>,
) {
    for sig in sigs {
        let (name, span) = match sig {
            TSSignature::TSMethodSignature(m) => (prop_key_name(&m.key), m.span),
            TSSignature::TSPropertySignature(p) => (prop_key_name(&p.key), p.span),
            _ => (None, Span::default()),
        };
        let Some(name) = name else { continue };
        if let Some(doc) = leading_comment_from(comments, text, span) {
            out.entry(name).or_default().push(doc);
        }
    }
}

fn leading_comment_from(comments: &[(Span, &str)], text: &str, span: Span) -> Option<String> {
    let mut idx = comments.partition_point(|(cs, _)| cs.end <= span.start);
    if idx == 0 {
        return None;
    }
    let mut cursor = span.start as usize;
    let mut collected = Vec::new();
    while idx > 0 {
        idx -= 1;
        let (cs, body) = comments[idx];
        let between = text.get(cs.end as usize..cursor).unwrap_or("");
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

#[allow(clippy::too_many_arguments)]
fn collect_var_decl<'a>(
    vd: &'a VariableDeclaration<'a>,
    outer_span: Span,
    exported: bool,
    all_fns: &mut Vec<FnView<'a>>,
    top_fns: &mut BTreeMap<String, FnView<'a>>,
    exported_fns: &mut BTreeMap<String, FnView<'a>>,
    methods_by_name: &mut BTreeMap<String, Vec<FnView<'a>>>,
) {
    for decl in &vd.declarations {
        let Some(init) = &decl.init else { continue };
        let decl_span = if vd.declarations.len() == 1 { outer_span } else { decl.span };
        if let BindingPattern::BindingIdentifier(id) = &decl.id {
            let name = id.name.as_str().to_string();
            if let Some(view) = fn_view_from_expr(&name, decl_span, init) {
                if exported {
                    exported_fns.insert(name.clone(), view.clone());
                }
                top_fns.insert(name, view.clone());
                all_fns.push(view.clone());
                if let FnBodyRef::Block(body) = view.body {
                    collect_methods_in_stmts(&body.statements, methods_by_name, all_fns);
                } else if let FnBodyRef::Expr(e) = view.body {
                    collect_nested_methods(e, methods_by_name, all_fns);
                }
            } else {
                collect_nested_methods(init, methods_by_name, all_fns);
            }
        }
    }
}

fn collect_methods_in_stmts<'a>(
    stmts: &'a [Statement<'a>],
    methods_by_name: &mut BTreeMap<String, Vec<FnView<'a>>>,
    all_fns: &mut Vec<FnView<'a>>,
) {
    for stmt in stmts {
        match stmt {
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    collect_nested_methods(arg, methods_by_name, all_fns);
                }
            }
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let Some(init) = &d.init {
                        if let BindingPattern::BindingIdentifier(id) = &d.id
                            && let Some(view) = fn_view_from_expr(id.name.as_str(), d.span, init)
                        {
                            methods_by_name.entry(id.name.as_str().to_string()).or_default().push(view.clone());
                            if let FnBodyRef::Block(body) = view.body {
                                collect_methods_in_stmts(&body.statements, methods_by_name, all_fns);
                            } else if let FnBodyRef::Expr(e) = view.body {
                                collect_nested_methods(e, methods_by_name, all_fns);
                            }
                        } else {
                            collect_nested_methods(init, methods_by_name, all_fns);
                        }
                    }
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let (Some(id), Some(body)) = (&f.id, &f.body) {
                    let name = id.name.as_str().to_string();
                    let view =
                        FnView { name: name.clone(), decl_span: f.span, fn_span: f.span, params: &f.params, body: FnBodyRef::Block(body) };
                    methods_by_name.entry(name).or_default().push(view);
                    collect_methods_in_stmts(&body.statements, methods_by_name, all_fns);
                }
            }
            Statement::ExpressionStatement(e) => {
                collect_nested_methods(&e.expression, methods_by_name, all_fns);
            }
            Statement::BlockStatement(b) => collect_methods_in_stmts(&b.body, methods_by_name, all_fns),
            Statement::IfStatement(i) => {
                collect_methods_in_stmts(std::slice::from_ref(&i.consequent), methods_by_name, all_fns);
                if let Some(alt) = &i.alternate {
                    collect_methods_in_stmts(std::slice::from_ref(alt), methods_by_name, all_fns);
                }
            }
            _ => {}
        }
    }
}

fn collect_nested_methods<'a>(
    expr: &'a Expression<'a>,
    methods_by_name: &mut BTreeMap<String, Vec<FnView<'a>>>,
    all_fns: &mut Vec<FnView<'a>>,
) {
    match unwrap_expr(expr) {
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop
                    && let Some(pname) = prop_key_name(&p.key)
                    && let Some(view) = fn_view_from_expr(&pname, p.span, &p.value)
                {
                    methods_by_name.entry(pname).or_default().push(view.clone());
                    all_fns.push(view);
                }
            }
        }
        Expression::CallExpression(call) => {
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_nested_methods(e, methods_by_name, all_fns);
                }
            }
        }
        Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
            ArrowFunctionBody::FunctionBody(body) => collect_methods_in_stmts(&body.statements, methods_by_name, all_fns),
            _ => {
                if let Some(expr_body) = arrow.body.as_expression() {
                    collect_nested_methods(expr_body, methods_by_name, all_fns);
                }
            }
        },
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                collect_methods_in_stmts(&body.statements, methods_by_name, all_fns);
            }
        }
        Expression::NewExpression(n) => {
            for arg in &n.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_nested_methods(e, methods_by_name, all_fns);
                }
            }
        }
        _ => {}
    }
}

fn fn_view_from_expr<'a>(name: &str, decl_span: Span, expr: &'a Expression<'a>) -> Option<FnView<'a>> {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(arrow) => {
            let body = match &arrow.body {
                ArrowFunctionBody::FunctionBody(b) => FnBodyRef::Block(b),
                _ => FnBodyRef::Expr(arrow.body.as_expression()?),
            };
            Some(FnView { name: name.to_string(), decl_span, fn_span: arrow.span, params: &arrow.params, body })
        }
        Expression::FunctionExpression(f) => {
            let body = FnBodyRef::Block(f.body.as_ref()?);
            Some(FnView { name: name.to_string(), decl_span, fn_span: f.span, params: &f.params, body })
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Candidate Extraction
// ---------------------------------------------------------------------------

fn extract_module_candidates<'a>(
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    out: &mut Vec<HalfOpenCandidateIr>,
) {
    let mut seen_fns: BTreeSet<(u32, u32)> = BTreeSet::new();
    for fn_view in &module.all_fns {
        let key = (fn_view.fn_span.start, fn_view.fn_span.end);
        if !seen_fns.insert(key) {
            continue;
        }
        let param_names = collect_param_names(fn_view.params);
        if param_names.len() < 2 {
            continue;
        }
        if let Some(cand) = analyze_candidate_fn(module, modules, fn_view, &param_names) {
            out.push(cand);
        }
    }
}

fn collect_param_names(params: &FormalParameters<'_>) -> Vec<String> {
    let mut names = Vec::new();
    for p in &params.items {
        collect_binding_names(&p.pattern, &mut names);
    }
    names
}

fn collect_binding_names(pat: &BindingPattern<'_>, out: &mut Vec<String>) {
    match pat {
        BindingPattern::BindingIdentifier(id) => out.push(id.name.as_str().to_string()),
        BindingPattern::AssignmentPattern(ap) => collect_binding_names(&ap.left, out),
        BindingPattern::ObjectPattern(obj) => {
            for prop in &obj.properties {
                collect_binding_names(&prop.value, out);
            }
        }
        BindingPattern::ArrayPattern(arr) => {
            for elem in &arr.elements {
                if let Some(pat) = elem.as_binding_pattern() {
                    collect_binding_names(pat, out);
                }
            }
        }
    }
}

struct BodyMatch<'a> {
    lo_param: String,
    hi_param: String,
    draw_expr: &'a Expression<'a>,
    transform: TransformKind,
    policy: EndpointPolicy,
    has_order_guard: Option<String>,
    has_endpoint_guard: Option<String>,
    extra_sites: Vec<HalfOpenSite>,
    extra_digests: Vec<(String, String)>,
}

fn analyze_candidate_fn<'a>(
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    fn_view: &FnView<'a>,
    param_names: &[String],
) -> Option<HalfOpenCandidateIr> {
    let param_set: BTreeSet<&str> = param_names.iter().map(String::as_str).collect();
    let mut locals: BTreeMap<String, &'a Expression<'a>> = BTreeMap::new();
    let matched = match fn_view.body {
        FnBodyRef::Expr(e) => match_body_expr(module, modules, fn_view, e, &param_set, &locals, 0)?,
        FnBodyRef::Block(body) => match_body_stmts(module, modules, fn_view, &body.statements, &param_set, &mut locals, 0)?,
    };

    // Skip pure helpers whose draw expression is simply one of the function's own parameters
    // (e.g. `nextBetween(min, max, draw)`), which are analyzed via their callers instead.
    if let Expression::Identifier(id) = unwrap_expr(matched.draw_expr)
        && param_set.contains(id.name.as_str())
    {
        return None;
    }

    let fraction_source = resolve_fraction_source(module, modules, matched.draw_expr, &locals, 0);
    let contract = resolve_exclusion_contract(
        module,
        fn_view,
        &matched.lo_param,
        &matched.hi_param,
        matched.has_order_guard.as_deref(),
        matched.has_endpoint_guard.as_deref(),
    );

    // Avoid emitting noise on unrelated interpolation functions (e.g. `getProgress() * (b - a) + a`)
    // when neither the draw source looks like an RNG nor any half-open range contract is present.
    if matches!(fraction_source, FractionSource::Unverified { .. }) && !contract.proves_exclusive() {
        return None;
    }

    let mut sites = vec![module.site(fn_view.fn_span, format!("range function `{}`", fn_view.name))];
    sites.push(module.site(matched.draw_expr.span(), format!("fraction draw `{}`", module.snippet(matched.draw_expr.span()))));
    sites.extend(matched.extra_sites);

    let mut source_digests = Vec::new();
    push_unique_digest(&mut source_digests, &module.path, &module.digest);
    for (p, d) in matched.extra_digests {
        push_unique_digest(&mut source_digests, &p, &d);
    }

    Some(HalfOpenCandidateIr {
        path: module.path.clone(),
        fn_name: fn_view.name.clone(),
        lo_param: matched.lo_param,
        hi_param: matched.hi_param,
        fraction_source,
        transform: matched.transform,
        contract,
        policy: matched.policy,
        sites,
        source_digests,
    })
}

fn match_body_expr<'a>(
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    fn_view: &FnView<'a>,
    expr: &'a Expression<'a>,
    param_set: &BTreeSet<&str>,
    locals: &BTreeMap<String, &'a Expression<'a>>,
    cb_depth: usize,
) -> Option<BodyMatch<'a>> {
    let e = unwrap_expr(expr);

    // 1. Direct affine or guarded-ternary / Math.min range expression.
    if let Some(m) = match_range_return_expr(module, modules, e, param_set, locals) {
        return Some(m);
    }

    // 2. Call to a helper function `helper(lo, hi, draw)` or thunk/callback wrapper `wrap(() => ...)`.
    if let Expression::CallExpression(call) = e {
        if let Some(m) = match_delegated_range_call(module, modules, call, param_set, locals) {
            return Some(m);
        }
        if cb_depth < MAX_CALLBACK_DEPTH {
            for arg in &call.arguments {
                let Some(arg_expr) = arg.as_expression() else { continue };
                match unwrap_expr(arg_expr) {
                    Expression::ArrowFunctionExpression(arrow) => {
                        let mut inner_locals = locals.clone();
                        let res = match &arrow.body {
                            ArrowFunctionBody::FunctionBody(body) => {
                                match_body_stmts(module, modules, fn_view, &body.statements, param_set, &mut inner_locals, cb_depth + 1)
                            }
                            _ => arrow
                                .body
                                .as_expression()
                                .and_then(|ae| match_body_expr(module, modules, fn_view, ae, param_set, &inner_locals, cb_depth + 1)),
                        };
                        if res.is_some() {
                            return res;
                        }
                    }
                    Expression::FunctionExpression(f) => {
                        if let Some(body) = &f.body {
                            let mut inner_locals = locals.clone();
                            let res =
                                match_body_stmts(module, modules, fn_view, &body.statements, param_set, &mut inner_locals, cb_depth + 1);
                            if res.is_some() {
                                return res;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    None
}

fn match_body_stmts<'a>(
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    fn_view: &FnView<'a>,
    stmts: &'a [Statement<'a>],
    param_set: &BTreeSet<&str>,
    locals: &mut BTreeMap<String, &'a Expression<'a>>,
    cb_depth: usize,
) -> Option<BodyMatch<'a>> {
    let mut order_guard: Option<String> = None;
    let mut affine_var: Option<(String, AffineExtract<'a>)> = None;

    for (idx, stmt) in stmts.iter().enumerate() {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let (BindingPattern::BindingIdentifier(id), Some(init)) = (&d.id, &d.init) {
                        let vname = id.name.as_str().to_string();
                        if affine_var.is_none()
                            && let Some(aff) = match_affine_expr(init, param_set, locals)
                        {
                            affine_var = Some((vname.clone(), aff));
                        }
                        locals.insert(vname, init);
                    }
                }
            }
            Statement::IfStatement(if_stmt) => {
                if let Some(og) = detect_order_guard_expr(&if_stmt.test, param_set, module) {
                    order_guard.get_or_insert(og);
                }
                // Check if this `if` guards the computed affine value against `hi`.
                if let Some((ref vname, ref aff)) = affine_var
                    && let Some(res) = match_guarded_block(module, modules, fn_view, stmts, idx, vname, aff, locals, order_guard.clone())
                {
                    return Some(res);
                }
            }
            Statement::WhileStatement(w) => {
                if let Some(res) = match_while_retry_loop(module, w, affine_var.as_ref(), param_set, locals, order_guard.clone()) {
                    return Some(res);
                }
            }
            Statement::DoWhileStatement(dw) => {
                if let Some(res) = match_do_while_retry_loop(module, dw, param_set, locals, order_guard.clone()) {
                    return Some(res);
                }
            }
            Statement::ReturnStatement(ret) => {
                let Some(arg) = &ret.argument else { continue };
                if let Some((ref vname, ref aff)) = affine_var
                    && matches!(unwrap_expr(arg), Expression::Identifier(id) if id.name.as_str() == vname)
                {
                    return Some(BodyMatch {
                        lo_param: aff.lo.clone(),
                        hi_param: aff.hi.clone(),
                        draw_expr: aff.draw_expr,
                        transform: aff.transform.clone(),
                        policy: EndpointPolicy::Raw,
                        has_order_guard: order_guard,
                        has_endpoint_guard: None,
                        extra_sites: Vec::new(),
                        extra_digests: Vec::new(),
                    });
                }
                if let Some(mut m) = match_body_expr(module, modules, fn_view, arg, param_set, locals, cb_depth) {
                    if m.has_order_guard.is_none() {
                        m.has_order_guard = order_guard;
                    }
                    return Some(m);
                }
            }
            _ => {}
        }
    }

    None
}

// ---------------------------------------------------------------------------
// Affine Expression Matcher
// ---------------------------------------------------------------------------

#[derive(Clone)]
struct AffineExtract<'a> {
    lo: String,
    hi: String,
    draw_expr: &'a Expression<'a>,
    transform: TransformKind,
}

fn is_integer_rounding_wrapper(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && matches!(unwrap_expr(&m.object), Expression::Identifier(o) if o.name.as_str() == "Math")
                && matches!(m.property.name.as_str(), "floor" | "ceil" | "round" | "trunc")
            {
                return true;
            }
            false
        }
        Expression::BinaryExpression(b) => {
            matches!(b.operator, BinaryOperator::BitwiseOR | BinaryOperator::ShiftRight | BinaryOperator::ShiftRightZeroFill)
                && matches!(unwrap_expr(&b.right), Expression::NumericLiteral(n) if n.value == 0.0)
        }
        _ => false,
    }
}

fn match_affine_expr<'a>(
    expr: &'a Expression<'a>,
    param_set: &BTreeSet<&str>,
    locals: &BTreeMap<String, &'a Expression<'a>>,
) -> Option<AffineExtract<'a>> {
    let e = unwrap_expr(expr);
    if is_integer_rounding_wrapper(e) {
        return None;
    }

    // Inline a local identifier if it wasn't a parameter.
    if let Expression::Identifier(id) = e {
        if !param_set.contains(id.name.as_str())
            && let Some(&rhs) = locals.get(id.name.as_str())
        {
            return match_affine_expr(rhs, param_set, locals);
        }
        return None;
    }

    let Expression::BinaryExpression(add) = e else { return None };
    if add.operator != BinaryOperator::Addition {
        return None;
    }

    // Check canonical `mul + lo` or `lo + mul`.
    for (lo_side, mul_side) in [(&add.right, &add.left), (&add.left, &add.right)] {
        if let Some(lo_name) = ident_in_set(lo_side, param_set)
            && let Some((hi_name, draw_expr, transform)) = match_scaled_width(mul_side, &lo_name, param_set, locals)
        {
            return Some(AffineExtract { lo: lo_name, hi: hi_name, draw_expr, transform });
        }
    }

    // Check changed rounding order: `(1 - draw) * lo + draw * hi` or `draw * hi + (1 - draw) * lo`.
    if let Some((lo_name, hi_name, draw_expr)) = match_convex_combination(add, param_set, locals) {
        return Some(AffineExtract {
            lo: lo_name,
            hi: hi_name,
            draw_expr,
            transform: TransformKind::ChangedRoundingOrder { detail: "convex combination (1 - draw) * lo + draw * hi".to_string() },
        });
    }

    None
}

fn match_scaled_width<'a>(
    expr: &'a Expression<'a>,
    lo_name: &str,
    param_set: &BTreeSet<&str>,
    locals: &BTreeMap<String, &'a Expression<'a>>,
) -> Option<(String, &'a Expression<'a>, TransformKind)> {
    let e = resolve_local_expr(expr, param_set, locals, 0);
    let Expression::BinaryExpression(mul) = e else { return None };
    if mul.operator != BinaryOperator::Multiplication {
        return None;
    }

    for (width_side, draw_side) in [(&mul.right, &mul.left), (&mul.left, &mul.right)] {
        if let Some(hi_name) = match_width_diff(width_side, lo_name, param_set, locals) {
            let draw_resolved = resolve_local_expr(draw_side, param_set, locals, 0);
            if let Some((inner_draw, detail)) = detect_nonlinear_draw_wrapper(draw_resolved) {
                return Some((hi_name, inner_draw, TransformKind::NonAffine { detail }));
            }
            return Some((hi_name, draw_resolved, TransformKind::CanonicalAffine));
        }
    }
    None
}

fn match_width_diff(
    expr: &Expression<'_>,
    lo_name: &str,
    param_set: &BTreeSet<&str>,
    locals: &BTreeMap<String, &Expression<'_>>,
) -> Option<String> {
    let e = resolve_local_expr(expr, param_set, locals, 0);
    let Expression::BinaryExpression(sub) = e else { return None };
    if sub.operator != BinaryOperator::Subtraction {
        return None;
    }
    let rhs = ident_in_set(&sub.right, param_set)?;
    if rhs != lo_name {
        return None;
    }
    let lhs = ident_in_set(&sub.left, param_set)?;
    if lhs == lo_name {
        return None;
    }
    Some(lhs)
}

fn match_convex_combination<'a>(
    add: &'a BinaryExpression<'a>,
    param_set: &BTreeSet<&str>,
    locals: &BTreeMap<String, &'a Expression<'a>>,
) -> Option<(String, String, &'a Expression<'a>)> {
    for (one_minus_side, direct_side) in [(&add.left, &add.right), (&add.right, &add.left)] {
        let Expression::BinaryExpression(m1) = resolve_local_expr(one_minus_side, param_set, locals, 0) else { continue };
        let Expression::BinaryExpression(m2) = resolve_local_expr(direct_side, param_set, locals, 0) else { continue };
        if m1.operator != BinaryOperator::Multiplication || m2.operator != BinaryOperator::Multiplication {
            continue;
        }
        let lo = ident_in_set(&m1.right, param_set).or_else(|| ident_in_set(&m1.left, param_set));
        let hi = ident_in_set(&m2.right, param_set).or_else(|| ident_in_set(&m2.left, param_set));
        let (Some(lo_name), Some(hi_name)) = (lo, hi) else { continue };
        if lo_name == hi_name {
            continue;
        }
        let one_minus_expr = if ident_in_set(&m1.right, param_set).is_some() { &m1.left } else { &m1.right };
        let direct_draw = if ident_in_set(&m2.right, param_set).is_some() { &m2.left } else { &m2.right };
        if let Expression::BinaryExpression(sub) = resolve_local_expr(one_minus_expr, param_set, locals, 0)
            && sub.operator == BinaryOperator::Subtraction
            && matches!(unwrap_expr(&sub.left), Expression::NumericLiteral(n) if n.value == 1.0)
        {
            return Some((lo_name, hi_name, resolve_local_expr(direct_draw, param_set, locals, 0)));
        }
    }
    None
}

fn detect_nonlinear_draw_wrapper<'a>(expr: &'a Expression<'a>) -> Option<(&'a Expression<'a>, String)> {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && matches!(unwrap_expr(&m.object), Expression::Identifier(o) if o.name.as_str() == "Math")
                && matches!(m.property.name.as_str(), "pow" | "sqrt" | "cbrt" | "sin" | "cos" | "log" | "exp")
                && let Some(first_arg) = call.arguments.first().and_then(|a| a.as_expression())
            {
                return Some((unwrap_expr(first_arg), format!("Math.{}", m.property.name)));
            }
            None
        }
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Exponential => {
            Some((unwrap_expr(&b.left), "exponentiation on draw".to_string()))
        }
        _ => None,
    }
}

fn resolve_local_expr<'a>(
    expr: &'a Expression<'a>,
    param_set: &BTreeSet<&str>,
    locals: &BTreeMap<String, &'a Expression<'a>>,
    depth: usize,
) -> &'a Expression<'a> {
    let e = unwrap_expr(expr);
    if depth >= 6 {
        return e;
    }
    if let Expression::Identifier(id) = e
        && !param_set.contains(id.name.as_str())
        && let Some(&rhs) = locals.get(id.name.as_str())
    {
        return resolve_local_expr(rhs, param_set, locals, depth + 1);
    }
    e
}

// ---------------------------------------------------------------------------
// Delegated Range Helper Resolution (cross-file and local)
// ---------------------------------------------------------------------------

fn match_delegated_range_call<'a>(
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    call: &'a oxc_ast::ast::CallExpression<'a>,
    param_set: &BTreeSet<&str>,
    locals: &BTreeMap<String, &'a Expression<'a>>,
) -> Option<BodyMatch<'a>> {
    if call.arguments.len() < 3 {
        return None;
    }
    let args: Vec<&Expression<'a>> = call.arguments.iter().filter_map(|a| a.as_expression()).collect();
    if args.len() < 3 {
        return None;
    }

    // Check that at least two arguments are outer bound parameters.
    let mut param_arg_positions: Vec<(usize, String)> = Vec::new();
    for (idx, a) in args.iter().enumerate() {
        if let Some(p) = ident_in_set(a, param_set) {
            param_arg_positions.push((idx, p));
        }
    }
    if param_arg_positions.len() < 2 {
        return None;
    }

    let (target_mod, target_fn) = resolve_call_target(module, modules, &call.callee, 0)?;
    let target_params = collect_param_names(target_fn.params);
    if target_params.len() < 3 {
        return None;
    }

    let target_param_set: BTreeSet<&str> = target_params.iter().map(String::as_str).collect();
    let mut helper_locals: BTreeMap<String, &'a Expression<'a>> = BTreeMap::new();
    let helper_match = match target_fn.body {
        FnBodyRef::Expr(e) => match_body_expr(target_mod, modules, target_fn, e, &target_param_set, &helper_locals, 0)?,
        FnBodyRef::Block(body) => {
            match_body_stmts(target_mod, modules, target_fn, &body.statements, &target_param_set, &mut helper_locals, 0)?
        }
    };

    // Map helper's (lo, hi, draw) back to caller's arguments.
    let lo_idx = target_params.iter().position(|p| p == &helper_match.lo_param)?;
    let hi_idx = target_params.iter().position(|p| p == &helper_match.hi_param)?;
    let caller_lo = ident_in_set(args.get(lo_idx)?, param_set)?;
    let caller_hi = ident_in_set(args.get(hi_idx)?, param_set)?;

    let caller_draw = if let Expression::Identifier(draw_id) = unwrap_expr(helper_match.draw_expr) {
        let draw_idx = target_params.iter().position(|p| p == draw_id.name.as_str())?;
        resolve_local_expr(args.get(draw_idx)?, param_set, locals, 0)
    } else {
        return None;
    };

    let mut extra_sites = vec![target_mod.site(target_fn.fn_span, format!("range helper `{}`", target_fn.name))];
    extra_sites.extend(helper_match.extra_sites);
    let mut extra_digests = vec![(target_mod.path.clone(), target_mod.digest.clone())];
    extra_digests.extend(helper_match.extra_digests);

    let policy = match helper_match.policy {
        EndpointPolicy::PrevFloat { zero_case, positive_step, negative_step, helper_name } => EndpointPolicy::PrevFloat {
            zero_case,
            positive_step,
            negative_step,
            helper_name: helper_name.or_else(|| Some(target_fn.name.clone())),
        },
        other => other,
    };

    Some(BodyMatch {
        lo_param: caller_lo,
        hi_param: caller_hi,
        draw_expr: caller_draw,
        transform: helper_match.transform,
        policy,
        has_order_guard: helper_match.has_order_guard,
        has_endpoint_guard: helper_match.has_endpoint_guard,
        extra_sites,
        extra_digests,
    })
}

fn resolve_call_target<'a, 'm>(
    module: &'m ParsedModule<'a>,
    modules: &'m BTreeMap<FileId, ParsedModule<'a>>,
    callee: &Expression<'a>,
    depth: usize,
) -> Option<(&'m ParsedModule<'a>, &'m FnView<'a>)> {
    if depth >= MAX_RESOLVE_DEPTH {
        return None;
    }
    match unwrap_expr(callee) {
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            if let Some(f) = module.top_fns.get(name) {
                return Some((module, f));
            }
            if let Some(ImportTarget::Resolved { file_id, exported_name }) = module.imports.get(name) {
                return resolve_export(modules, *file_id, exported_name, depth + 1);
            }
            if let Some(list) = module.methods_by_name.get(name)
                && let Some(first) = list.first()
            {
                return Some((module, first));
            }
            None
        }
        Expression::StaticMemberExpression(mem) => {
            let prop = mem.property.name.as_str();
            if let Expression::Identifier(obj) = unwrap_expr(&mem.object)
                && let Some(ImportTarget::Namespace { file_id }) = module.imports.get(obj.name.as_str())
            {
                return resolve_export(modules, *file_id, prop, depth + 1);
            }
            if let Some(list) = module.methods_by_name.get(prop)
                && let Some(first) = list.first()
            {
                return Some((module, first));
            }
            None
        }
        _ => None,
    }
}

fn resolve_export<'a, 'm>(
    modules: &'m BTreeMap<FileId, ParsedModule<'a>>,
    file_id: FileId,
    exported_name: &str,
    depth: usize,
) -> Option<(&'m ParsedModule<'a>, &'m FnView<'a>)> {
    if depth >= MAX_RESOLVE_DEPTH {
        return None;
    }
    let m = modules.get(&file_id)?;
    if let Some(f) = m.exported_fns.get(exported_name) {
        return Some((m, f));
    }
    if let Some(ImportTarget::Resolved { file_id: next_fid, exported_name: next_name }) = m.named_reexports.get(exported_name) {
        return resolve_export(modules, *next_fid, next_name, depth + 1);
    }
    for &star_fid in &m.star_reexports {
        if let Some(found) = resolve_export(modules, star_fid, exported_name, depth + 1) {
            return Some(found);
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Return-Expression, Guarded-Block, and Retry-Loop Policy Analysis
// ---------------------------------------------------------------------------

fn match_range_return_expr<'a>(
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    expr: &'a Expression<'a>,
    param_set: &BTreeSet<&str>,
    locals: &BTreeMap<String, &'a Expression<'a>>,
) -> Option<BodyMatch<'a>> {
    let e = unwrap_expr(expr);

    // Direct affine expression: `return draw * (hi - lo) + lo`
    if let Some(aff) = match_affine_expr(e, param_set, locals) {
        return Some(BodyMatch {
            lo_param: aff.lo,
            hi_param: aff.hi,
            draw_expr: aff.draw_expr,
            transform: aff.transform,
            policy: EndpointPolicy::Raw,
            has_order_guard: None,
            has_endpoint_guard: None,
            extra_sites: Vec::new(),
            extra_digests: Vec::new(),
        });
    }

    // Ternary guard: `v < hi ? v : fallback` or `v >= hi ? fallback : v`
    if let Expression::ConditionalExpression(cond) = e
        && let Some((vname, aff, hits_fallback_when_true)) = classify_endpoint_test(&cond.test, None, param_set, locals)
    {
        let (interior_expr, fallback_expr) =
            if hits_fallback_when_true { (&cond.alternate, &cond.consequent) } else { (&cond.consequent, &cond.alternate) };
        if matches!(unwrap_expr(interior_expr), Expression::Identifier(id) if id.name.as_str() == vname) {
            let (policy, extra_sites, extra_digests) = classify_fallback_expr(module, modules, fallback_expr, &aff.lo, &aff.hi, locals);
            return Some(BodyMatch {
                lo_param: aff.lo,
                hi_param: aff.hi,
                draw_expr: aff.draw_expr,
                transform: aff.transform,
                policy,
                has_order_guard: None,
                has_endpoint_guard: Some(module.snippet(cond.test.span())),
                extra_sites,
                extra_digests,
            });
        }
    }

    // `Math.min(v, fallback)`
    if let Expression::CallExpression(call) = e
        && let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
        && matches!(unwrap_expr(&m.object), Expression::Identifier(o) if o.name.as_str() == "Math")
        && m.property.name.as_str() == "min"
        && call.arguments.len() == 2
        && let (Some(a0), Some(a1)) = (call.arguments[0].as_expression(), call.arguments[1].as_expression())
    {
        for (val_arg, bound_arg) in [(a0, a1), (a1, a0)] {
            if let Some(aff) = match_affine_expr(val_arg, param_set, locals) {
                let (policy, extra_sites, extra_digests) = classify_fallback_expr(module, modules, bound_arg, &aff.lo, &aff.hi, locals);
                return Some(BodyMatch {
                    lo_param: aff.lo,
                    hi_param: aff.hi,
                    draw_expr: aff.draw_expr,
                    transform: aff.transform,
                    policy,
                    has_order_guard: None,
                    has_endpoint_guard: Some(module.snippet(call.span)),
                    extra_sites,
                    extra_digests,
                });
            }
        }
    }

    None
}

#[allow(clippy::too_many_arguments)]
fn match_guarded_block<'a>(
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    fn_view: &FnView<'a>,
    stmts: &'a [Statement<'a>],
    if_idx: usize,
    vname: &str,
    aff: &AffineExtract<'a>,
    locals: &BTreeMap<String, &'a Expression<'a>>,
    order_guard: Option<String>,
) -> Option<BodyMatch<'a>> {
    let Statement::IfStatement(if_stmt) = &stmts[if_idx] else { return None };

    // Case A: Early-return interior guard: `if (v !== hi || lo >= hi || !Number.isFinite(hi)) return v; <fallback...>`
    // or `if (v < hi) return v; <fallback...>`
    if let Some((is_interior_guard, extra_order_guard)) = classify_if_endpoint_test(&if_stmt.test, vname, &aff.lo, &aff.hi) {
        let og = order_guard.or(extra_order_guard);
        let guard_snip = module.snippet(if_stmt.test.span());

        if is_interior_guard && block_returns_ident(&if_stmt.consequent, vname) {
            let fallback_stmts: &[Statement<'a>] = if let Some(alt) = &if_stmt.alternate {
                match alt {
                    Statement::BlockStatement(b) => &b.body,
                    other => std::slice::from_ref(other),
                }
            } else {
                &stmts[if_idx + 1..]
            };
            let (policy, extra_sites, extra_digests) =
                classify_fallback_stmts(module, modules, fn_view, fallback_stmts, vname, &aff.lo, &aff.hi, locals);
            return Some(BodyMatch {
                lo_param: aff.lo.clone(),
                hi_param: aff.hi.clone(),
                draw_expr: aff.draw_expr,
                transform: aff.transform.clone(),
                policy,
                has_order_guard: og,
                has_endpoint_guard: Some(guard_snip),
                extra_sites,
                extra_digests,
            });
        }

        // Case B: Guarded fallback: `if (v >= hi) { return <fallback>; } return v;`
        // or `if (v === hi) { v = <fallback>; } return v;`
        if !is_interior_guard {
            let cons_stmts: &[Statement<'a>] = match &if_stmt.consequent {
                Statement::BlockStatement(b) => &b.body,
                other => std::slice::from_ref(other),
            };
            let (policy, extra_sites, extra_digests) =
                classify_fallback_stmts(module, modules, fn_view, cons_stmts, vname, &aff.lo, &aff.hi, locals);
            return Some(BodyMatch {
                lo_param: aff.lo.clone(),
                hi_param: aff.hi.clone(),
                draw_expr: aff.draw_expr,
                transform: aff.transform.clone(),
                policy,
                has_order_guard: og,
                has_endpoint_guard: Some(guard_snip),
                extra_sites,
                extra_digests,
            });
        }
    }

    None
}

fn match_while_retry_loop<'a>(
    module: &ParsedModule<'a>,
    w: &'a oxc_ast::ast::WhileStatement<'a>,
    prior_affine: Option<&(String, AffineExtract<'a>)>,
    param_set: &BTreeSet<&str>,
    locals: &BTreeMap<String, &'a Expression<'a>>,
    order_guard: Option<String>,
) -> Option<BodyMatch<'a>> {
    let body_stmts: &[Statement<'a>] = match &w.body {
        Statement::BlockStatement(b) => &b.body,
        other => std::slice::from_ref(other),
    };

    // Pattern 1: `while (true) { const v = draw * (hi - lo) + lo; if (v < hi) return v; }`
    if matches!(unwrap_expr(&w.test), Expression::BooleanLiteral(b) if b.value) {
        let mut loop_locals = locals.clone();
        let mut loop_aff: Option<(String, AffineExtract<'a>)> = None;
        for st in body_stmts {
            match st {
                Statement::VariableDeclaration(vd) => {
                    for d in &vd.declarations {
                        if let (BindingPattern::BindingIdentifier(id), Some(init)) = (&d.id, &d.init) {
                            if let Some(aff) = match_affine_expr(init, param_set, &loop_locals) {
                                loop_aff = Some((id.name.as_str().to_string(), aff));
                            }
                            loop_locals.insert(id.name.as_str().to_string(), init);
                        }
                    }
                }
                Statement::IfStatement(if_stmt) => {
                    if let Some((ref vname, ref aff)) = loop_aff
                        && let Some((is_interior, _)) = classify_if_endpoint_test(&if_stmt.test, vname, &aff.lo, &aff.hi)
                        && is_interior
                        && block_returns_ident(&if_stmt.consequent, vname)
                    {
                        let policy = if is_fresh_draw_expr(aff.draw_expr, locals) {
                            EndpointPolicy::RejectionRetry { mechanism: "while (true) rejection loop".to_string() }
                        } else {
                            EndpointPolicy::Opaque { reason: "retry loop reuses pre-loop draw without redrawing".to_string() }
                        };
                        return Some(BodyMatch {
                            lo_param: aff.lo.clone(),
                            hi_param: aff.hi.clone(),
                            draw_expr: aff.draw_expr,
                            transform: aff.transform.clone(),
                            policy,
                            has_order_guard: order_guard,
                            has_endpoint_guard: Some(module.snippet(if_stmt.test.span())),
                            extra_sites: vec![module.site(w.span, "rejection retry loop")],
                            extra_digests: Vec::new(),
                        });
                    }
                }
                _ => {}
            }
        }
    }

    // Pattern 2: `let v = draw * (hi - lo) + lo; while (v >= hi) { v = draw * (hi - lo) + lo; } return v;`
    if let Some((vname, aff)) = prior_affine
        && let Some((is_interior, _)) = classify_if_endpoint_test(&w.test, vname, &aff.lo, &aff.hi)
        && !is_interior
    {
        let mut redraws = false;
        for st in body_stmts {
            if let Statement::ExpressionStatement(es) = st
                && let Expression::AssignmentExpression(assign) = unwrap_expr(&es.expression)
                && assign.operator == AssignmentOperator::Assign
                && matches!(&assign.left, AssignmentTarget::AssignmentTargetIdentifier(id) if id.name.as_str() == vname)
                && let Some(loop_aff) = match_affine_expr(&assign.right, param_set, locals)
                && is_fresh_draw_expr(loop_aff.draw_expr, locals)
            {
                redraws = true;
            }
        }
        let policy = if redraws {
            EndpointPolicy::RejectionRetry { mechanism: "while (v >= hi) rejection loop".to_string() }
        } else {
            EndpointPolicy::Opaque { reason: "while loop does not recompute a fresh draw".to_string() }
        };
        return Some(BodyMatch {
            lo_param: aff.lo.clone(),
            hi_param: aff.hi.clone(),
            draw_expr: aff.draw_expr,
            transform: aff.transform.clone(),
            policy,
            has_order_guard: order_guard,
            has_endpoint_guard: Some(module.snippet(w.test.span())),
            extra_sites: vec![module.site(w.span, "rejection retry loop")],
            extra_digests: Vec::new(),
        });
    }

    None
}

fn match_do_while_retry_loop<'a>(
    module: &ParsedModule<'a>,
    dw: &'a oxc_ast::ast::DoWhileStatement<'a>,
    param_set: &BTreeSet<&str>,
    locals: &BTreeMap<String, &'a Expression<'a>>,
    order_guard: Option<String>,
) -> Option<BodyMatch<'a>> {
    let body_stmts: &[Statement<'a>] = match &dw.body {
        Statement::BlockStatement(b) => &b.body,
        other => std::slice::from_ref(other),
    };
    let mut loop_locals = locals.clone();
    let mut loop_aff: Option<(String, AffineExtract<'a>)> = None;
    for st in body_stmts {
        match st {
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(assign) = unwrap_expr(&es.expression)
                    && assign.operator == AssignmentOperator::Assign
                    && let AssignmentTarget::AssignmentTargetIdentifier(id) = &assign.left
                    && let Some(aff) = match_affine_expr(&assign.right, param_set, &loop_locals)
                {
                    loop_aff = Some((id.name.as_str().to_string(), aff));
                }
            }
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let (BindingPattern::BindingIdentifier(id), Some(init)) = (&d.id, &d.init) {
                        loop_locals.insert(id.name.as_str().to_string(), init);
                    }
                }
            }
            _ => {}
        }
    }
    let (vname, aff) = loop_aff?;
    let (is_interior, _) = classify_if_endpoint_test(&dw.test, &vname, &aff.lo, &aff.hi)?;
    if is_interior {
        return None;
    }
    let policy = if is_fresh_draw_expr(aff.draw_expr, locals) {
        EndpointPolicy::RejectionRetry { mechanism: "do-while rejection loop".to_string() }
    } else {
        EndpointPolicy::Opaque { reason: "do-while loop reuses pre-loop draw without redrawing".to_string() }
    };
    Some(BodyMatch {
        lo_param: aff.lo,
        hi_param: aff.hi,
        draw_expr: aff.draw_expr,
        transform: aff.transform,
        policy,
        has_order_guard: order_guard,
        has_endpoint_guard: Some(module.snippet(dw.test.span())),
        extra_sites: vec![module.site(dw.span, "do-while rejection loop")],
        extra_digests: Vec::new(),
    })
}

fn is_fresh_draw_expr(draw_expr: &Expression<'_>, pre_loop_locals: &BTreeMap<String, &Expression<'_>>) -> bool {
    match unwrap_expr(draw_expr) {
        Expression::CallExpression(_) => true,
        Expression::Identifier(id) => !pre_loop_locals.contains_key(id.name.as_str()),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Endpoint Condition & Fallback Policy Classifiers
// ---------------------------------------------------------------------------

/// Classifies a ternary test like `v < hi` or `v >= hi` where `v` is bound in `locals`.
fn classify_endpoint_test<'a>(
    test: &'a Expression<'a>,
    bound_vname: Option<&str>,
    param_set: &BTreeSet<&str>,
    locals: &BTreeMap<String, &'a Expression<'a>>,
) -> Option<(String, AffineExtract<'a>, bool)> {
    let Expression::BinaryExpression(b) = unwrap_expr(test) else { return None };
    let (lhs_id, rhs_id) = match (unwrap_expr(&b.left), unwrap_expr(&b.right)) {
        (Expression::Identifier(l), Expression::Identifier(r)) => (l.name.as_str(), r.name.as_str()),
        _ => return None,
    };
    for (v_cand, hi_cand, swapped) in [(lhs_id, rhs_id, false), (rhs_id, lhs_id, true)] {
        if let Some(expected) = bound_vname
            && v_cand != expected
        {
            continue;
        }
        if !param_set.contains(hi_cand) {
            continue;
        }
        let Some(&v_rhs) = locals.get(v_cand) else { continue };
        let Some(aff) = match_affine_expr(v_rhs, param_set, locals) else { continue };
        if aff.hi != hi_cand {
            continue;
        }
        let hits_fallback = match (b.operator, swapped) {
            (BinaryOperator::LessThan, false) | (BinaryOperator::GreaterThan, true) => false,
            (BinaryOperator::StrictInequality | BinaryOperator::Inequality, _) => false,
            (BinaryOperator::GreaterEqualThan, false) | (BinaryOperator::LessEqualThan, true) => true,
            (BinaryOperator::StrictEquality | BinaryOperator::Equality, _) => true,
            _ => continue,
        };
        return Some((v_cand.to_string(), aff, hits_fallback));
    }
    None
}

/// Classifies an `if` condition testing `vname` against `hi` (possibly combined with `|| lo >= hi || !Number.isFinite(hi)`).
/// Returns `(is_interior_guard, optional_order_guard_snippet)`.
fn classify_if_endpoint_test(test: &Expression<'_>, vname: &str, lo: &str, hi: &str) -> Option<(bool, Option<String>)> {
    match unwrap_expr(test) {
        Expression::BinaryExpression(b) => {
            let (lhs_id, rhs_id) = match (unwrap_expr(&b.left), unwrap_expr(&b.right)) {
                (Expression::Identifier(l), Expression::Identifier(r)) => (l.name.as_str(), r.name.as_str()),
                _ => return None,
            };
            if lhs_id == vname && rhs_id == hi {
                match b.operator {
                    BinaryOperator::LessThan | BinaryOperator::StrictInequality | BinaryOperator::Inequality => Some((true, None)),
                    BinaryOperator::GreaterEqualThan | BinaryOperator::StrictEquality | BinaryOperator::Equality => Some((false, None)),
                    _ => None,
                }
            } else if lhs_id == hi && rhs_id == vname {
                match b.operator {
                    BinaryOperator::GreaterThan | BinaryOperator::StrictInequality | BinaryOperator::Inequality => Some((true, None)),
                    BinaryOperator::LessEqualThan | BinaryOperator::StrictEquality | BinaryOperator::Equality => Some((false, None)),
                    _ => None,
                }
            } else {
                None
            }
        }
        Expression::LogicalExpression(log) if log.operator == LogicalOperator::Or => {
            let l = classify_if_endpoint_test(&log.left, vname, lo, hi);
            let r = classify_if_endpoint_test(&log.right, vname, lo, hi);
            let og = check_order_comparison(&log.left, lo, hi).or_else(|| check_order_comparison(&log.right, lo, hi));
            match (l, r) {
                (Some((true, og1)), _) => Some((true, og1.or(og))),
                (_, Some((true, og2))) => Some((true, og2.or(og))),
                _ => None,
            }
        }
        Expression::LogicalExpression(log) if log.operator == LogicalOperator::And => {
            let l = classify_if_endpoint_test(&log.left, vname, lo, hi);
            let r = classify_if_endpoint_test(&log.right, vname, lo, hi);
            let og = check_order_comparison(&log.left, lo, hi).or_else(|| check_order_comparison(&log.right, lo, hi));
            match (l, r) {
                (Some((false, og1)), _) => Some((false, og1.or(og))),
                (_, Some((false, og2))) => Some((false, og2.or(og))),
                _ => None,
            }
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            let (inner, og) = classify_if_endpoint_test(&u.argument, vname, lo, hi)?;
            Some((!inner, og))
        }
        _ => None,
    }
}

fn check_order_comparison(expr: &Expression<'_>, lo: &str, hi: &str) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) => {
            let (l, r) = match (unwrap_expr(&b.left), unwrap_expr(&b.right)) {
                (Expression::Identifier(l), Expression::Identifier(r)) => (l.name.as_str(), r.name.as_str()),
                _ => return None,
            };
            let matches_order = (l == lo
                && r == hi
                && matches!(
                    b.operator,
                    BinaryOperator::GreaterEqualThan
                        | BinaryOperator::LessThan
                        | BinaryOperator::GreaterThan
                        | BinaryOperator::LessEqualThan
                ))
                || (l == hi
                    && r == lo
                    && matches!(
                        b.operator,
                        BinaryOperator::LessEqualThan
                            | BinaryOperator::GreaterThan
                            | BinaryOperator::LessThan
                            | BinaryOperator::GreaterEqualThan
                    ));
            matches_order.then(|| format!("{l} {:?} {r}", b.operator))
        }
        Expression::LogicalExpression(log) => {
            check_order_comparison(&log.left, lo, hi).or_else(|| check_order_comparison(&log.right, lo, hi))
        }
        _ => None,
    }
}

fn block_returns_ident(stmt: &Statement<'_>, ident: &str) -> bool {
    match stmt {
        Statement::ReturnStatement(r) => {
            r.argument.as_ref().is_some_and(|a| matches!(unwrap_expr(a), Expression::Identifier(id) if id.name.as_str() == ident))
        }
        Statement::BlockStatement(b) => b.body.len() == 1 && block_returns_ident(&b.body[0], ident),
        _ => false,
    }
}

fn classify_fallback_expr<'a>(
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    expr: &'a Expression<'a>,
    lo: &str,
    hi: &str,
    locals: &BTreeMap<String, &'a Expression<'a>>,
) -> (EndpointPolicy, Vec<HalfOpenSite>, Vec<(String, String)>) {
    let e = unwrap_expr(expr);
    if let Expression::Identifier(id) = e {
        if id.name.as_str() == hi {
            return (EndpointPolicy::ClampedToMax, Vec::new(), Vec::new());
        }
        if id.name.as_str() == lo {
            return (EndpointPolicy::ClampedToLo, Vec::new(), Vec::new());
        }
        if let Some(&rhs) = locals.get(id.name.as_str()) {
            return classify_fallback_expr(module, modules, rhs, lo, hi, locals);
        }
    }

    // `hi - const` (e.g. `max - Number.EPSILON` or `max - 1e-15`)
    if let Expression::BinaryExpression(b) = e
        && b.operator == BinaryOperator::Subtraction
        && matches!(unwrap_expr(&b.left), Expression::Identifier(id) if id.name.as_str() == hi)
        && let Some(delta) = eval_const_f64(&b.right)
    {
        return (EndpointPolicy::SubtractConstant { delta, expr: module.snippet(b.span) }, Vec::new(), Vec::new());
    }

    // Call to a 1-arg predecessor helper `nextDown(hi)` / `prevFloat(hi)`
    if let Expression::CallExpression(call) = e
        && call.arguments.len() == 1
        && let Some(arg) = call.arguments[0].as_expression()
        && matches!(unwrap_expr(arg), Expression::Identifier(id) if id.name.as_str() == hi)
        && let Some((hmod, hfn)) = resolve_call_target(module, modules, &call.callee, 0)
    {
        let hparams = collect_param_names(hfn.params);
        if let Some(hparam) = hparams.first()
            && let Some(policy) = analyze_prev_float_fn(hfn, hparam)
        {
            let sites = vec![hmod.site(hfn.fn_span, format!("predecessor helper `{}`", hfn.name))];
            let digests = vec![(hmod.path.clone(), hmod.digest.clone())];
            return (policy, sites, digests);
        }
    }

    (EndpointPolicy::Opaque { reason: format!("unrecognized fallback `{}`", module.snippet(e.span())) }, Vec::new(), Vec::new())
}

#[allow(clippy::too_many_arguments)]
fn classify_fallback_stmts<'a>(
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    fn_view: &FnView<'a>,
    stmts: &'a [Statement<'a>],
    vname: &str,
    lo: &str,
    hi: &str,
    locals: &BTreeMap<String, &'a Expression<'a>>,
) -> (EndpointPolicy, Vec<HalfOpenSite>, Vec<(String, String)>) {
    // Single-statement return or assignment to `vname`
    if stmts.len() == 1 {
        match &stmts[0] {
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    // Recursive retry: `if (v >= hi) return self(lo, hi)`
                    if is_recursive_retry(arg, &fn_view.name, lo, hi) {
                        return (EndpointPolicy::RejectionRetry { mechanism: "recursive redraw".to_string() }, Vec::new(), Vec::new());
                    }
                    return classify_fallback_expr(module, modules, arg, lo, hi, locals);
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
                    && a.operator == AssignmentOperator::Assign
                    && matches!(&a.left, AssignmentTarget::AssignmentTargetIdentifier(id) if id.name.as_str() == vname)
                {
                    return classify_fallback_expr(module, modules, &a.right, lo, hi, locals);
                }
            }
            _ => {}
        }
    }

    // Inline DataView / Float64Array+BigUint64Array bit-level predecessor block
    if let Some(policy) = analyze_prev_float_stmts(stmts, hi, None) {
        return (policy, Vec::new(), Vec::new());
    }

    // Check if the block ends with a simple `return expr`
    if let Some(Statement::ReturnStatement(r)) = stmts.last()
        && let Some(arg) = &r.argument
    {
        return classify_fallback_expr(module, modules, arg, lo, hi, locals);
    }

    (EndpointPolicy::Opaque { reason: "unmodeled endpoint fallback block".to_string() }, Vec::new(), Vec::new())
}

fn is_recursive_retry(expr: &Expression<'_>, fn_name: &str, lo: &str, hi: &str) -> bool {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return false };
    let short_name = fn_name.rsplit('.').next().unwrap_or(fn_name);
    let callee_matches = match unwrap_expr(&call.callee) {
        Expression::Identifier(id) => id.name.as_str() == short_name,
        Expression::StaticMemberExpression(m) => {
            matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) && m.property.name.as_str() == short_name
        }
        _ => false,
    };
    if !callee_matches || call.arguments.len() < 2 {
        return false;
    }
    let a0 = call.arguments[0].as_expression().and_then(|e| match unwrap_expr(e) {
        Expression::Identifier(id) => Some(id.name.as_str()),
        _ => None,
    });
    let a1 = call.arguments[1].as_expression().and_then(|e| match unwrap_expr(e) {
        Expression::Identifier(id) => Some(id.name.as_str()),
        _ => None,
    });
    (a0 == Some(lo) && a1 == Some(hi)) || (a0 == Some(hi) && a1 == Some(lo))
}

fn analyze_prev_float_fn(hfn: &FnView<'_>, hi_param: &str) -> Option<EndpointPolicy> {
    match hfn.body {
        FnBodyRef::Block(body) => analyze_prev_float_stmts(&body.statements, hi_param, Some(hfn.name.clone())),
        FnBodyRef::Expr(_) => None,
    }
}

/// Structurally recognizes IEEE-754 binary64 bit-level predecessor logic using `DataView`
/// (`setFloat64` -> `getBigUint64` -> `± 1n` -> `setBigUint64` -> `getFloat64`) or
/// aliased `Float64Array`/`BigUint64Array` typed arrays, including the `hi === 0` special case.
fn analyze_prev_float_stmts(stmts: &[Statement<'_>], hi: &str, helper_name: Option<String>) -> Option<EndpointPolicy> {
    let mut zero_case = ZeroCase::Fallthrough;
    let mut view_name: Option<String> = None;
    let mut f64_arr_name: Option<String> = None;
    let mut u64_arr_name: Option<String> = None;
    let mut bits_var: Option<String> = None;
    let mut set_float_hi = false;
    let mut bit_steps: Option<(BitStep, BitStep)> = None;
    let mut returns_float = false;

    for stmt in stmts {
        match stmt {
            Statement::IfStatement(if_stmt) => {
                if is_zero_equality_check(&if_stmt.test, hi)
                    && let Some(zc) = classify_zero_return_stmt(&if_stmt.consequent)
                {
                    zero_case = zc;
                }
            }
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    let (BindingPattern::BindingIdentifier(id), Some(init)) = (&d.id, &d.init) else { continue };
                    let name = id.name.as_str();
                    match unwrap_expr(init) {
                        Expression::NewExpression(ne) => {
                            if let Expression::Identifier(ctor) = unwrap_expr(&ne.callee) {
                                match ctor.name.as_str() {
                                    "DataView" => view_name = Some(name.to_string()),
                                    "Float64Array" => f64_arr_name = Some(name.to_string()),
                                    "BigUint64Array" => u64_arr_name = Some(name.to_string()),
                                    _ => {}
                                }
                            }
                        }
                        Expression::CallExpression(call) => {
                            if let Some(ref vn) = view_name
                                && is_member_call(call, vn, "getBigUint64")
                            {
                                bits_var = Some(name.to_string());
                            }
                        }
                        Expression::ComputedMemberExpression(cm) => {
                            if let Some(ref un) = u64_arr_name
                                && matches!(unwrap_expr(&cm.object), Expression::Identifier(o) if o.name.as_str() == un)
                            {
                                bits_var = Some(name.to_string());
                            }
                        }
                        _ => {}
                    }
                }
            }
            Statement::ExpressionStatement(es) => match unwrap_expr(&es.expression) {
                Expression::CallExpression(call) => {
                    if let Some(ref vn) = view_name {
                        if is_member_call(call, vn, "setFloat64")
                            && call.arguments.get(1).and_then(|a| a.as_expression()).is_some_and(|e| is_ident(e, hi))
                        {
                            set_float_hi = true;
                        } else if is_member_call(call, vn, "setBigUint64")
                            && let Some(adj_expr) = call.arguments.get(1).and_then(|a| a.as_expression())
                            && let Some(ref bv) = bits_var
                        {
                            bit_steps = classify_bit_adjustment(adj_expr, hi, bv);
                        }
                    }
                }
                Expression::AssignmentExpression(a) => {
                    inspect_typed_array_assign(
                        a,
                        f64_arr_name.as_deref(),
                        u64_arr_name.as_deref(),
                        bits_var.as_deref(),
                        hi,
                        &mut set_float_hi,
                        &mut bit_steps,
                    );
                }
                _ => {}
            },
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    match unwrap_expr(arg) {
                        Expression::CallExpression(call) => {
                            if let Some(ref vn) = view_name
                                && is_member_call(call, vn, "getFloat64")
                            {
                                returns_float = true;
                            }
                        }
                        Expression::ComputedMemberExpression(cm) => {
                            if let Some(ref fnm) = f64_arr_name
                                && matches!(unwrap_expr(&cm.object), Expression::Identifier(o) if o.name.as_str() == fnm)
                            {
                                returns_float = true;
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    if set_float_hi
        && returns_float
        && let Some((positive_step, negative_step)) = bit_steps
    {
        return Some(EndpointPolicy::PrevFloat { zero_case, positive_step, negative_step, helper_name });
    }
    None
}

fn inspect_typed_array_assign(
    a: &AssignmentExpression<'_>,
    f64_arr: Option<&str>,
    u64_arr: Option<&str>,
    bits_var: Option<&str>,
    hi: &str,
    set_float_hi: &mut bool,
    bit_steps: &mut Option<(BitStep, BitStep)>,
) {
    let AssignmentTarget::ComputedMemberExpression(cm) = &a.left else { return };
    let Expression::Identifier(obj) = unwrap_expr(&cm.object) else { return };
    if Some(obj.name.as_str()) == f64_arr && is_ident(&a.right, hi) {
        *set_float_hi = true;
    } else if Some(obj.name.as_str()) == u64_arr
        && let Some(bv) = bits_var
    {
        *bit_steps = classify_bit_adjustment(&a.right, hi, bv);
    }
}

fn is_zero_equality_check(test: &Expression<'_>, hi: &str) -> bool {
    match unwrap_expr(test) {
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            (is_ident(&b.left, hi) && is_zero_literal(&b.right)) || (is_ident(&b.right, hi) && is_zero_literal(&b.left))
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => is_ident(&u.argument, hi),
        _ => false,
    }
}

fn classify_zero_return_stmt(stmt: &Statement<'_>) -> Option<ZeroCase> {
    let expr = match stmt {
        Statement::ReturnStatement(r) => r.argument.as_ref()?,
        Statement::BlockStatement(b) if b.body.len() == 1 => {
            if let Statement::ReturnStatement(r) = &b.body[0] {
                r.argument.as_ref()?
            } else {
                return None;
            }
        }
        _ => return None,
    };
    let val = eval_const_f64(expr)?;
    if val == -f64::from_bits(1) {
        Some(ZeroCase::NegMinValue)
    } else if val == f64::from_bits(1) {
        Some(ZeroCase::PosMinValue)
    } else if val == 0.0 {
        Some(ZeroCase::Zero)
    } else {
        None
    }
}

fn classify_bit_adjustment(expr: &Expression<'_>, hi: &str, bits_var: &str) -> Option<(BitStep, BitStep)> {
    match unwrap_expr(expr) {
        Expression::ConditionalExpression(cond) => {
            let positive_first = classify_sign_test(&cond.test, hi)?;
            let cons_step = classify_single_bit_step(&cond.consequent, bits_var)?;
            let alt_step = classify_single_bit_step(&cond.alternate, bits_var)?;
            if positive_first { Some((cons_step, alt_step)) } else { Some((alt_step, cons_step)) }
        }
        other => {
            let step = classify_single_bit_step(other, bits_var)?;
            Some((step, step))
        }
    }
}

/// Returns `Some(true)` if `test` is true for positive `hi` (`hi > 0`, `0 < hi`, `hi >= 0`, `0 <= hi`),
/// or `Some(false)` if `test` is true for negative `hi` (`hi < 0`, `0 > hi`, `hi <= 0`, `0 >= hi`).
fn classify_sign_test(test: &Expression<'_>, hi: &str) -> Option<bool> {
    let Expression::BinaryExpression(b) = unwrap_expr(test) else { return None };
    if is_ident(&b.left, hi) && is_zero_literal(&b.right) {
        match b.operator {
            BinaryOperator::GreaterThan | BinaryOperator::GreaterEqualThan => Some(true),
            BinaryOperator::LessThan | BinaryOperator::LessEqualThan => Some(false),
            _ => None,
        }
    } else if is_zero_literal(&b.left) && is_ident(&b.right, hi) {
        match b.operator {
            BinaryOperator::LessThan | BinaryOperator::LessEqualThan => Some(true),
            BinaryOperator::GreaterThan | BinaryOperator::GreaterEqualThan => Some(false),
            _ => None,
        }
    } else {
        None
    }
}

fn classify_single_bit_step(expr: &Expression<'_>, bits_var: &str) -> Option<BitStep> {
    let e = unwrap_expr(expr);
    if is_ident(e, bits_var) {
        return Some(BitStep::Unchanged);
    }
    let Expression::BinaryExpression(b) = e else { return None };
    match b.operator {
        BinaryOperator::Subtraction if is_ident(&b.left, bits_var) && is_bigint_one(&b.right) => Some(BitStep::Sub1),
        BinaryOperator::Addition if is_ident(&b.left, bits_var) && is_bigint_one(&b.right) => Some(BitStep::Add1),
        BinaryOperator::Addition if is_bigint_one(&b.left) && is_ident(&b.right, bits_var) => Some(BitStep::Add1),
        _ => None,
    }
}

fn is_bigint_one(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::BigIntLiteral(b) => b.raw.as_deref().is_some_and(|r| r == "1n" || r == "0x1n"),
        Expression::CallExpression(c) => {
            matches!(unwrap_expr(&c.callee), Expression::Identifier(id) if id.name.as_str() == "BigInt")
                && c.arguments.len() == 1
                && c.arguments[0].as_expression().is_some_and(|a| matches!(unwrap_expr(a), Expression::NumericLiteral(n) if n.value == 1.0))
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Fraction Source & 53-Bit Uniform Bit-Interval Algebra
// ---------------------------------------------------------------------------

fn resolve_fraction_source<'a>(
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    expr: &'a Expression<'a>,
    locals: &BTreeMap<String, &'a Expression<'a>>,
    depth: usize,
) -> FractionSource {
    if depth >= MAX_RESOLVE_DEPTH {
        return FractionSource::Unverified { reason: "fraction source resolution depth exceeded".to_string() };
    }
    let e = unwrap_expr(expr);

    // 1. Built-in `Math.random()`
    if let Expression::CallExpression(call) = e
        && let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
        && matches!(unwrap_expr(&m.object), Expression::Identifier(o) if o.name.as_str() == "Math")
        && m.property.name.as_str() == "random"
    {
        return FractionSource::MathRandom;
    }

    // 2. Direct scaling expression `num / denom` or `num * inv_denom`
    if let Some(src) = analyze_scaling_expr(module, modules, e, locals, depth) {
        return src;
    }

    // 3. Local variable reference
    if let Expression::Identifier(id) = e
        && let Some(&rhs) = locals.get(id.name.as_str())
    {
        return resolve_fraction_source(module, modules, rhs, locals, depth + 1);
    }

    // 4. Function or method call: resolve callee and inspect its body
    if let Expression::CallExpression(call) = e {
        if let Some((target_mod, target_fn)) = resolve_call_target(module, modules, &call.callee, 0) {
            return analyze_draw_fn_body(target_mod, modules, target_fn, depth + 1);
        }
        return FractionSource::Unverified { reason: format!("unresolved draw call `{}`", module.snippet(call.span)) };
    }

    FractionSource::Unverified { reason: format!("unmodeled draw expression `{}`", module.snippet(e.span())) }
}

fn analyze_draw_fn_body<'a>(
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    fn_view: &FnView<'a>,
    depth: usize,
) -> FractionSource {
    let mut locals: BTreeMap<String, &'a Expression<'a>> = BTreeMap::new();
    match fn_view.body {
        FnBodyRef::Expr(e) => resolve_fraction_source(module, modules, e, &locals, depth),
        FnBodyRef::Block(body) => {
            for stmt in &body.statements {
                match stmt {
                    Statement::VariableDeclaration(vd) => {
                        for d in &vd.declarations {
                            if let (BindingPattern::BindingIdentifier(id), Some(init)) = (&d.id, &d.init) {
                                locals.insert(id.name.as_str().to_string(), init);
                            }
                        }
                    }
                    Statement::ReturnStatement(r) => {
                        if let Some(arg) = &r.argument {
                            return resolve_fraction_source(module, modules, arg, &locals, depth);
                        }
                    }
                    _ => {}
                }
            }
            FractionSource::Unverified { reason: format!("no return in `{}`", fn_view.name) }
        }
    }
}

fn analyze_scaling_expr<'a>(
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    expr: &'a Expression<'a>,
    locals: &BTreeMap<String, &'a Expression<'a>>,
    depth: usize,
) -> Option<FractionSource> {
    let Expression::BinaryExpression(b) = unwrap_expr(expr) else { return None };
    let (num_expr, scale_bits): (&Expression<'a>, Option<u32>) = match b.operator {
        BinaryOperator::Division => {
            let denom = eval_const_f64(&b.right)?;
            if denom <= 0.0 || !denom.is_finite() {
                return None;
            }
            (&b.left, exact_pow2_exp(denom))
        }
        BinaryOperator::Multiplication => {
            if let Some(f) = eval_const_f64(&b.right)
                && f > 0.0
                && f < 1.0
            {
                (&b.left, exact_neg_pow2_exp(f))
            } else if let Some(f) = eval_const_f64(&b.left)
                && f > 0.0
                && f < 1.0
            {
                (&b.right, exact_neg_pow2_exp(f))
            } else {
                return None;
            }
        }
        _ => return None,
    };

    match scale_bits {
        Some(53) => {
            // Confirm numerator covers `[0, 53)` bit range!
            if let Some(num_bits) = infer_uint_bit_width(module, modules, num_expr, locals, depth) {
                if num_bits == 53 {
                    Some(FractionSource::Bits53 { detail: "53-bit integer / 2^53".to_string() })
                } else {
                    Some(FractionSource::Non53Bit { detail: format!("{num_bits}-bit numerator divided by 2^53") })
                }
            } else {
                Some(FractionSource::Unverified { reason: "numerator bit-width not proved to span [0, 53)".to_string() })
            }
        }
        Some(other_bits) => Some(FractionSource::Non53Bit { detail: format!("divides by 2^{other_bits} instead of 2^53") }),
        None => Some(FractionSource::Non53Bit { detail: format!("non-power-of-two denominator `{}`", module.snippet(b.span)) }),
    }
}

/// Bit-interval representation `[lo, hi)` (e.g. `0..53`) for non-negative integer assemblies.
#[derive(Debug, Clone, PartialEq, Eq)]
struct BitRanges(Vec<(u32, u32)>);

impl BitRanges {
    fn single(lo: u32, hi: u32) -> Option<Self> {
        (lo < hi && hi <= 64).then(|| Self(vec![(lo, hi)]))
    }

    fn shift_left(self, shift: u32) -> Option<Self> {
        let mut out = Vec::with_capacity(self.0.len());
        for (lo, hi) in self.0 {
            let nlo = lo.checked_add(shift)?;
            let nhi = hi.checked_add(shift)?;
            if nhi > 64 {
                return None;
            }
            out.push((nlo, nhi));
        }
        Some(Self(out))
    }

    fn union_disjoint(mut self, other: Self) -> Option<Self> {
        self.0.extend(other.0);
        self.0.sort_unstable();
        for w in self.0.windows(2) {
            if w[0].1 > w[1].0 {
                return None; // overlapping bit ranges
            }
        }
        Some(self)
    }

    fn exact_contiguous_width(&self) -> Option<u32> {
        if self.0.is_empty() || self.0[0].0 != 0 {
            return None;
        }
        let mut cursor = 0u32;
        for &(lo, hi) in &self.0 {
            if lo != cursor {
                return None;
            }
            cursor = hi;
        }
        Some(cursor)
    }
}

fn infer_uint_bit_width<'a>(
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    expr: &'a Expression<'a>,
    locals: &BTreeMap<String, &'a Expression<'a>>,
    depth: usize,
) -> Option<u32> {
    let ranges = infer_bit_ranges(module, modules, expr, locals, &BTreeMap::new(), depth)?;
    ranges.exact_contiguous_width()
}

fn infer_bit_ranges<'a>(
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    expr: &'a Expression<'a>,
    locals: &BTreeMap<String, &'a Expression<'a>>,
    param_elem_bits: &BTreeMap<String, u32>,
    depth: usize,
) -> Option<BitRanges> {
    if depth >= 10 {
        return None;
    }
    let e = unwrap_expr(expr);
    match e {
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            if let Some(&rhs) = locals.get(name) {
                return infer_bit_ranges(module, modules, rhs, locals, param_elem_bits, depth + 1);
            }
            None
        }
        Expression::ComputedMemberExpression(cm) => {
            // Typed array element read: `bytes[i]` where `bytes: Uint8Array` -> 8 bits.
            if let Expression::Identifier(arr) = unwrap_expr(&cm.object)
                && let Some(&bits) = param_elem_bits.get(arr.name.as_str())
            {
                return BitRanges::single(0, bits);
            }
            None
        }
        Expression::CallExpression(call) => {
            // `Number(bigint_expr)` unwraps BigInt to JS number
            if matches!(unwrap_expr(&call.callee), Expression::Identifier(id) if id.name.as_str() == "Number")
                && call.arguments.len() == 1
                && let Some(arg) = call.arguments[0].as_expression()
            {
                return infer_bit_ranges(module, modules, arg, locals, param_elem_bits, depth + 1);
            }
            // `BigInt.asUintN(53, x)`
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                && matches!(unwrap_expr(&m.object), Expression::Identifier(o) if o.name.as_str() == "BigInt")
                && m.property.name.as_str() == "asUintN"
                && let Some(first) = call.arguments.first().and_then(|a| a.as_expression())
                && let Some(bits) = eval_const_u32(first)
            {
                return BitRanges::single(0, bits);
            }
            // `view.getUint8` / `getUint16` / `getUint32` / `getBigUint64`
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) {
                match m.property.name.as_str() {
                    "getUint8" => return BitRanges::single(0, 8),
                    "getUint16" => return BitRanges::single(0, 16),
                    "getUint32" => return BitRanges::single(0, 32),
                    "getBigUint64" => return BitRanges::single(0, 64),
                    _ => {}
                }
            }
            // Resolve helper call (e.g. `readUint53(randomBytes(7))`)
            if let Some((target_mod, target_fn)) = resolve_call_target(module, modules, &call.callee, 0) {
                return infer_fn_return_bit_ranges(target_mod, modules, target_fn, depth + 1);
            }
            None
        }
        Expression::BinaryExpression(b) => match b.operator {
            BinaryOperator::BitwiseAnd => {
                if let Some(mask) = eval_const_u64(&b.right).or_else(|| eval_const_u64(&b.left))
                    && let Some(bits) = low_bit_mask_width(mask)
                {
                    return BitRanges::single(0, bits);
                }
                None
            }
            BinaryOperator::ShiftRightZeroFill => {
                let shift = eval_const_u32(&b.right)?;
                if shift < 32 { BitRanges::single(0, 32 - shift) } else { None }
            }
            BinaryOperator::ShiftRight => {
                let shift = eval_const_u32(&b.right)?;
                // BigInt `u64 >> 11n` where LHS is 64-bit unsigned (or inferred width W).
                if let Some(lhs_ranges) = infer_bit_ranges(module, modules, &b.left, locals, param_elem_bits, depth + 1)
                    && let Some(w) = lhs_ranges.exact_contiguous_width()
                    && shift < w
                {
                    return BitRanges::single(0, w - shift);
                }
                // `BigUint64` style `x >> 11n` when RHS is a BigInt literal
                if matches!(unwrap_expr(&b.right), Expression::BigIntLiteral(_)) && shift < 64 {
                    return BitRanges::single(0, 64 - shift);
                }
                None
            }
            BinaryOperator::ShiftLeft => {
                let shift = eval_const_u32(&b.right)?;
                let lhs = infer_bit_ranges(module, modules, &b.left, locals, param_elem_bits, depth + 1)?;
                lhs.shift_left(shift)
            }
            BinaryOperator::Multiplication => {
                if let Some(exp) = eval_const_f64(&b.right).and_then(exact_pow2_exp) {
                    let lhs = infer_bit_ranges(module, modules, &b.left, locals, param_elem_bits, depth + 1)?;
                    return lhs.shift_left(exp);
                }
                if let Some(exp) = eval_const_f64(&b.left).and_then(exact_pow2_exp) {
                    let rhs = infer_bit_ranges(module, modules, &b.right, locals, param_elem_bits, depth + 1)?;
                    return rhs.shift_left(exp);
                }
                None
            }
            BinaryOperator::Addition | BinaryOperator::BitwiseOR => {
                let lhs = infer_bit_ranges(module, modules, &b.left, locals, param_elem_bits, depth + 1)?;
                let rhs = infer_bit_ranges(module, modules, &b.right, locals, param_elem_bits, depth + 1)?;
                lhs.union_disjoint(rhs)
            }
            _ => None,
        },
        _ => None,
    }
}

fn infer_fn_return_bit_ranges<'a>(
    module: &ParsedModule<'a>,
    modules: &BTreeMap<FileId, ParsedModule<'a>>,
    fn_view: &FnView<'a>,
    depth: usize,
) -> Option<BitRanges> {
    let mut param_elem_bits = BTreeMap::new();
    for p in &fn_view.params.items {
        if let BindingPattern::BindingIdentifier(id) = &p.pattern
            && let Some(ta) = &p.type_annotation
            && let Some(bits) = typed_array_elem_bits(&ta.type_annotation)
        {
            param_elem_bits.insert(id.name.as_str().to_string(), bits);
        }
    }
    let mut locals: BTreeMap<String, &'a Expression<'a>> = BTreeMap::new();
    match fn_view.body {
        FnBodyRef::Expr(e) => infer_bit_ranges(module, modules, e, &locals, &param_elem_bits, depth),
        FnBodyRef::Block(body) => {
            for stmt in &body.statements {
                match stmt {
                    Statement::VariableDeclaration(vd) => {
                        for d in &vd.declarations {
                            if let (BindingPattern::BindingIdentifier(id), Some(init)) = (&d.id, &d.init) {
                                locals.insert(id.name.as_str().to_string(), init);
                            }
                        }
                    }
                    Statement::ReturnStatement(r) => {
                        if let Some(arg) = &r.argument {
                            return infer_bit_ranges(module, modules, arg, &locals, &param_elem_bits, depth);
                        }
                    }
                    _ => {}
                }
            }
            None
        }
    }
}

fn typed_array_elem_bits(ty: &TSType<'_>) -> Option<u32> {
    if let TSType::TSTypeReference(tr) = ty
        && let oxc_ast::ast::TSTypeName::IdentifierReference(id) = &tr.type_name
    {
        return match id.name.as_str() {
            "Uint8Array" | "Uint8ClampedArray" | "Buffer" => Some(8),
            "Uint16Array" => Some(16),
            "Uint32Array" => Some(32),
            "BigUint64Array" => Some(64),
            _ => None,
        };
    }
    None
}

// ---------------------------------------------------------------------------
// Exclusion Contract Evidence
// ---------------------------------------------------------------------------

fn resolve_exclusion_contract(
    module: &ParsedModule<'_>,
    fn_view: &FnView<'_>,
    lo: &str,
    hi: &str,
    order_guard: Option<&str>,
    endpoint_guard: Option<&str>,
) -> ExclusionContract {
    let mut doc_texts = Vec::new();
    if let Some(doc) = module.leading_comment(fn_view.decl_span) {
        doc_texts.push(doc);
    }
    let short_name = fn_view.name.rsplit('.').next().unwrap_or(&fn_view.name);
    if let Some(iface_docs) = module.interface_docs_by_name.get(short_name) {
        doc_texts.extend(iface_docs.iter().cloned());
    }

    // Explicit closed-interval documentation overrides heuristic guards so we never false-positive
    // on an intentionally closed `[lo, hi]` API.
    for doc in &doc_texts {
        if let Some(closed) = detect_doc_closed_interval(doc, lo, hi) {
            return ExclusionContract::ExplicitClosed { detail: closed };
        }
    }
    for doc in &doc_texts {
        if let Some(half_open) = detect_doc_half_open(doc, lo, hi) {
            return ExclusionContract::DocHalfOpen { detail: half_open };
        }
    }
    if let Some(eg) = endpoint_guard {
        return ExclusionContract::EndpointGuard { detail: eg.to_string() };
    }
    if let Some(og) = order_guard {
        return ExclusionContract::RuntimeOrderGuard { detail: og.to_string() };
    }
    ExclusionContract::Ambiguous
}

fn detect_doc_half_open(doc: &str, lo: &str, hi: &str) -> Option<String> {
    // Check explicit bracket notation `[a, b)` in doc text.
    let bytes = doc.as_bytes();
    for (i, &b) in bytes.iter().enumerate() {
        if b == b'['
            && let Some(rel_end) = doc[i + 1..].find(')')
        {
            let inside = &doc[i + 1..i + 1 + rel_end];
            if !inside.contains('\n') && !inside.contains('[') && !inside.contains(']') && !inside.contains('(') {
                let parts: Vec<&str> = inside.split(',').map(str::trim).collect();
                if parts.len() == 2 && !parts[0].is_empty() && !parts[1].is_empty() {
                    return Some(format!("[{}, {})", parts[0], parts[1]));
                }
            }
        }
    }
    let lower = doc.to_ascii_lowercase();
    if lower.contains("half-open")
        || lower.contains("half open")
        || lower.contains("exclusive upper")
        || lower.contains("upper exclusive")
        || lower.contains("upper-exclusive")
        || lower.contains("upper bound exclusive")
        || lower.contains("excluding the upper")
        || lower.contains(&format!("{hi} (exclusive)").to_ascii_lowercase())
        || lower.contains(&format!("excluding {hi}").to_ascii_lowercase())
        || lower.contains(&format!("strictly less than {hi}").to_ascii_lowercase())
        || lower.contains(&format!("< {hi}").to_ascii_lowercase())
    {
        return Some(format!("exclusive upper bound `{hi}` for `{lo}`..`{hi}`"));
    }
    None
}

fn detect_doc_closed_interval(doc: &str, lo: &str, hi: &str) -> Option<String> {
    let bytes = doc.as_bytes();
    for (i, &b) in bytes.iter().enumerate() {
        if b == b'['
            && let Some(rel_end) = doc[i + 1..].find(']')
        {
            let inside = &doc[i + 1..i + 1 + rel_end];
            if !inside.contains('\n') && !inside.contains('[') && !inside.contains('(') && !inside.contains(')') {
                let parts: Vec<&str> = inside.split(',').map(str::trim).collect();
                if parts.len() == 2
                    && (parts[0].eq_ignore_ascii_case(lo) || parts[1].eq_ignore_ascii_case(hi) || (parts[0] == "0" && parts[1] == "1"))
                {
                    return Some(format!("[{}, {}]", parts[0], parts[1]));
                }
            }
        }
    }
    let lower = doc.to_ascii_lowercase();
    if lower.contains("closed interval")
        || lower.contains("inclusive upper")
        || lower.contains(&format!("{hi} (inclusive)").to_ascii_lowercase())
        || lower.contains("both endpoints inclusive")
    {
        return Some(format!("inclusive upper bound `{hi}`"));
    }
    None
}

fn detect_order_guard_expr(test: &Expression<'_>, param_set: &BTreeSet<&str>, module: &ParsedModule<'_>) -> Option<String> {
    match unwrap_expr(test) {
        Expression::BinaryExpression(b)
            if matches!(
                b.operator,
                BinaryOperator::GreaterEqualThan | BinaryOperator::LessEqualThan | BinaryOperator::GreaterThan | BinaryOperator::LessThan
            ) =>
        {
            let l = ident_in_set(&b.left, param_set)?;
            let r = ident_in_set(&b.right, param_set)?;
            if l != r { Some(module.snippet(b.span)) } else { None }
        }
        Expression::LogicalExpression(log) => {
            detect_order_guard_expr(&log.left, param_set, module).or_else(|| detect_order_guard_expr(&log.right, param_set, module))
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            detect_order_guard_expr(&u.argument, param_set, module)
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Constant Evaluators & Small AST Utilities
// ---------------------------------------------------------------------------

fn eval_const_f64(expr: &Expression<'_>) -> Option<f64> {
    match unwrap_expr(expr) {
        Expression::NumericLiteral(n) => Some(n.value),
        Expression::UnaryExpression(u) => match u.operator {
            UnaryOperator::UnaryNegation => Some(-eval_const_f64(&u.argument)?),
            UnaryOperator::UnaryPlus => eval_const_f64(&u.argument),
            _ => None,
        },
        Expression::StaticMemberExpression(m) => {
            if matches!(unwrap_expr(&m.object), Expression::Identifier(o) if o.name.as_str() == "Number") {
                match m.property.name.as_str() {
                    "EPSILON" => Some(f64::EPSILON),
                    "MIN_VALUE" => Some(f64::from_bits(1)),
                    "MAX_SAFE_INTEGER" => Some(9_007_199_254_740_991.0),
                    _ => None,
                }
            } else {
                None
            }
        }
        Expression::BinaryExpression(b) => {
            let l = eval_const_f64(&b.left)?;
            let r = eval_const_f64(&b.right)?;
            match b.operator {
                BinaryOperator::Addition => Some(l + r),
                BinaryOperator::Subtraction => Some(l - r),
                BinaryOperator::Multiplication => Some(l * r),
                BinaryOperator::Division => Some(l / r),
                BinaryOperator::Exponential => Some(l.powf(r)),
                _ => None,
            }
        }
        Expression::CallExpression(c) => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee)
                && matches!(unwrap_expr(&m.object), Expression::Identifier(o) if o.name.as_str() == "Math")
                && m.property.name.as_str() == "pow"
                && c.arguments.len() == 2
                && let (Some(a), Some(b)) = (c.arguments[0].as_expression(), c.arguments[1].as_expression())
            {
                return Some(eval_const_f64(a)?.powf(eval_const_f64(b)?));
            }
            None
        }
        _ => None,
    }
}

fn eval_const_u64(expr: &Expression<'_>) -> Option<u64> {
    match unwrap_expr(expr) {
        Expression::BigIntLiteral(b) => parse_bigint_u64(b.raw.as_deref()?),
        _ => {
            let v = eval_const_f64(expr)?;
            if v.is_finite() && v >= 0.0 && v.fract() == 0.0 && v <= 9_007_199_254_740_992.0 { Some(v as u64) } else { None }
        }
    }
}

fn eval_const_u32(expr: &Expression<'_>) -> Option<u32> {
    u32::try_from(eval_const_u64(expr)?).ok()
}

fn parse_bigint_u64(raw: &str) -> Option<u64> {
    let s = raw.strip_suffix('n')?.replace('_', "");
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()
    } else if let Some(bin) = s.strip_prefix("0b").or_else(|| s.strip_prefix("0B")) {
        u64::from_str_radix(bin, 2).ok()
    } else {
        s.parse::<u64>().ok()
    }
}

fn exact_pow2_exp(v: f64) -> Option<u32> {
    if !v.is_finite() || v < 1.0 {
        return None;
    }
    let bits = v.to_bits();
    let mantissa = bits & ((1u64 << 52) - 1);
    if mantissa != 0 {
        return None;
    }
    let exp = ((bits >> 52) & 0x7ff) as i32 - 1023;
    u32::try_from(exp).ok()
}

fn exact_neg_pow2_exp(v: f64) -> Option<u32> {
    if !v.is_finite() || v <= 0.0 || v >= 1.0 {
        return None;
    }
    let bits = v.to_bits();
    let mantissa = bits & ((1u64 << 52) - 1);
    if mantissa != 0 {
        return None;
    }
    let exp = ((bits >> 52) & 0x7ff) as i32 - 1023;
    u32::try_from(-exp).ok()
}

fn low_bit_mask_width(mask: u64) -> Option<u32> {
    if mask == 0 {
        return None;
    }
    if mask == u64::MAX {
        return Some(64);
    }
    let plus1 = mask.checked_add(1)?;
    plus1.is_power_of_two().then(|| plus1.trailing_zeros())
}

fn is_ident(expr: &Expression<'_>, name: &str) -> bool {
    matches!(unwrap_expr(expr), Expression::Identifier(id) if id.name.as_str() == name)
}

fn ident_in_set(expr: &Expression<'_>, set: &BTreeSet<&str>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) if set.contains(id.name.as_str()) => Some(id.name.as_str().to_string()),
        _ => None,
    }
}

fn is_zero_literal(expr: &Expression<'_>) -> bool {
    matches!(unwrap_expr(expr), Expression::NumericLiteral(n) if n.value == 0.0)
}

fn is_member_call(call: &oxc_ast::ast::CallExpression<'_>, receiver: &str, method: &str) -> bool {
    matches!(
        unwrap_expr(&call.callee),
        Expression::StaticMemberExpression(m)
            if matches!(unwrap_expr(&m.object), Expression::Identifier(o) if o.name.as_str() == receiver)
                && m.property.name.as_str() == method
    )
}

fn prop_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_string),
        _ => None,
    }
}

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(a) => expr = &a.expression,
            Expression::TSTypeAssertion(a) => expr = &a.expression,
            Expression::TSNonNullExpression(a) => expr = &a.expression,
            Expression::TSSatisfiesExpression(a) => expr = &a.expression,
            _ => return expr,
        }
    }
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn digest_text(text: &str) -> String {
    let mut hash: u64 = 0xcbf29ce484222325;
    for b in text.as_bytes() {
        hash ^= u64::from(*b);
        hash = hash.wrapping_mul(0x100000001b3);
    }
    format!("{hash:016x}")
}

fn push_unique_digest(list: &mut Vec<(String, String)>, path: &str, digest: &str) {
    if !list.iter().any(|(p, _)| p == path) {
        list.push((path.to_string(), digest.to_string()));
    }
}
