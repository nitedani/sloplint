//! Front-end Oxc AST + resolved-binding extractor for `logical-clock-id-reuse`.
//!
//! Structurally extracts bit-packed Snowflake / logical-clock ID generators using Oxc AST and
//! resolved `SymbolId` bindings (zero hardcoded repo, file, or identifier names):
//! - bit-packing layout (timestamp shift, optional machine/worker shift, sequence modulus/mask
//!   `M = 2^b` with `1 <= b <= 13`, `BigInt` exact arithmetic vs 32-bit truncation),
//! - local and cross-file imported constants and packer helpers,
//! - private logical-clock and sequence state slots (closure variables, class fields, or module
//!   state) and their initializers,
//! - 3-case symbolic evaluation of the clock comparison branches (`now < t`, `now === t`,
//!   `now > t`) and sequence-exhaustion carry policy (`>=`, `>`, `===`, masked wrap, or omitted),
//! - soundness blockers (`Unknown`, silent in CLI) for external state resets, dynamic machine
//!   reassignment per call, truncated high bits, shadowed `BigInt`/`Math`/`Date` intrinsics,
//!   or sequence widths beyond the 13-bit bound.
//!
//! All Oxc AST/semantic inspection stays strictly inside `src/front/`; `src/study/logical_clock.rs`
//! consumes only the parser-free IR types below.

use crate::front::local::LineIndex;
use crate::model::{FileId, FileKind, Program, RepoPath, Resolution};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern, Class, ClassElement, Declaration,
    ExportDefaultDeclarationKind, Expression, FormalParameters, FunctionBody, ImportDeclarationSpecifier, MethodDefinitionKind,
    ObjectPropertyKind, PropertyKey, SimpleAssignmentTarget, Statement, UnaryOperator, UpdateOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_semantic::{Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, SourceType, Span};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];
const MAX_CANDIDATE_FILES: usize = 64;
const MAX_CONST_DEPTH: usize = 12;
const MAX_SEQUENCE_BITS: u32 = 13;

// ---------------------------------------------------------------------------
// Public Parser-Free IR (consumed by `src/study/logical_clock.rs`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogicalClockSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InitialClockKind {
    /// Logical timestamp initialized from the clock source at construction (`t = 0`).
    FromClockRead,
    /// Logical timestamp initialized to a sentinel (e.g. `-1` or `0`) before the first call.
    SentinelBeforeFirstCall,
}

impl InitialClockKind {
    pub const fn label(self) -> &'static str {
        match self {
            Self::FromClockRead => "initialized from clock read",
            Self::SentinelBeforeFirstCall => "sentinel before first call",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BackwardAction {
    /// Backward/borrowed clock (`now < t`) clamps or skips the sequence-exhaustion carry check.
    ClampSkipCarry,
    /// Backward/borrowed clock (`now < t`) still checks sequence exhaustion and carries into `t + 1`.
    CheckCarry,
    /// Backward clock (`now < t`) throws an error instead of emitting an ID.
    ThrowError,
    /// Backward clock unconditionally resets logical time backwards to `now`.
    ResetClockBackward,
    /// Backward clock waits in a loop until the clock advances.
    WaitSpin,
}

impl BackwardAction {
    pub const fn label(self) -> &'static str {
        match self {
            Self::ClampSkipCarry => "clamp-skip-carry",
            Self::CheckCarry => "check-carry",
            Self::ThrowError => "throw-error",
            Self::ResetClockBackward => "reset-clock-backward",
            Self::WaitSpin => "wait-spin",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ForwardAction {
    /// Advancing clock (`now > t`) updates `t = now` and resets sequence to `reset_to`.
    ResetSequence { reset_to: i64 },
    /// Advancing clock updates `t = now` without resetting sequence.
    KeepSequence,
}

impl ForwardAction {
    pub fn label(self) -> String {
        match self {
            Self::ResetSequence { reset_to } => format!("reset sequence to {reset_to}"),
            Self::KeepSequence => "keep sequence".to_string(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CarryPolicy {
    /// When `sequence >= threshold`, advances logical clock by `advance_delta` and resets sequence to `reset_to`.
    Threshold { threshold: i64, advance_delta: i64, reset_to: i64 },
    /// Pre-increment masked modulo `M`: when wrapped sequence equals `0`, advances logical clock by `advance_delta`.
    MaskedWrapZero { advance_delta: i64 },
    /// No sequence-exhaustion carry check on same-tick calls.
    None,
}

impl CarryPolicy {
    pub fn label(self) -> String {
        match self {
            Self::Threshold { threshold, advance_delta, reset_to } => {
                format!("sequence >= {threshold} -> t += {advance_delta}, seq = {reset_to}")
            }
            Self::MaskedWrapZero { advance_delta } => format!("(seq + 1) & (M - 1) === 0 -> t += {advance_delta}"),
            Self::None => "no carry check".to_string(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IncrementTiming {
    /// Emits current `sequence` and post-increments `sequence++`.
    PostEmit,
    /// Increments `sequence` inside the non-advancing clock branch before packing.
    PreEmitInBranch,
    /// Increments `sequence` before the clock comparison branches.
    PreEmitBeforeBranch,
}

impl IncrementTiming {
    pub const fn label(self) -> &'static str {
        match self {
            Self::PostEmit => "post-increment",
            Self::PreEmitInBranch => "pre-increment in branch",
            Self::PreEmitBeforeBranch => "pre-increment before branch",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BitLayout {
    pub sequence_bits: u32,
    pub sequence_modulus: i64,
    pub machine_bits: Option<u32>,
    pub machine_shift: Option<u32>,
    pub timestamp_shift: u32,
    pub uses_bigint: bool,
    pub packer_name: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogicalClockGeneratorIr {
    pub path: String,
    pub generator_name: String,
    pub source_digests: Vec<(String, String)>,
    pub layout: BitLayout,
    pub initial_sequence: i64,
    pub initial_clock: InitialClockKind,
    pub backward_action: BackwardAction,
    pub forward_action: ForwardAction,
    pub carry_policy: CarryPolicy,
    pub increment_timing: IncrementTiming,
    pub sites: Vec<LogicalClockSite>,
    pub unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone, Default)]
pub struct LogicalClockProgramIr {
    pub generators: Vec<LogicalClockGeneratorIr>,
}

// ---------------------------------------------------------------------------
// Internal Extraction Structures
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum StateSlot {
    Local(SymbolId),
    Field(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ConstInt {
    value: i64,
    is_bigint: bool,
    shadowed_bigint: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum PackerSig {
    Object { ts_prop: String, seq_prop: String, machine_prop: Option<String> },
    Positional { ts_index: usize, seq_index: usize, machine_index: Option<usize> },
}

#[derive(Debug, Clone)]
struct PackerInfo {
    path: String,
    source_digest: String,
    layout: BitLayout,
    sig: PackerSig,
    site: LogicalClockSite,
    blockers: Vec<String>,
}

#[derive(Debug, Clone)]
struct ExportedModuleInfo {
    packers: BTreeMap<String, PackerInfo>,
}

#[derive(Debug, Clone)]
enum InputRef {
    ParamIdent(String),
    ParamProp { param: String, prop: String },
    ExprSpan,
}

#[derive(Debug, Clone)]
struct PackFieldTerm {
    shift: u32,
    modulus: Option<i64>,
    is_bigint: bool,
    input: InputRef,
    ts_truncated_small: bool,
    shadowed_bigint: bool,
}

#[derive(Debug, Clone)]
struct InlinePackMatch<'a> {
    layout: BitLayout,
    ts_expr: &'a Expression<'a>,
    seq_expr: &'a Expression<'a>,
    machine_expr: Option<&'a Expression<'a>>,
    site_span: Span,
    blockers: Vec<String>,
    extra_site: Option<LogicalClockSite>,
    extra_digest: Option<(String, String)>,
}

#[derive(Debug, Clone)]
struct FnOwnerContext<'a> {
    class_node: Option<&'a Class<'a>>,
    enclosing_name: Option<String>,
}

// ---------------------------------------------------------------------------
// Public Entry Point
// ---------------------------------------------------------------------------

pub fn extract_program(program: &Program) -> LogicalClockProgramIr {
    let mut out = LogicalClockProgramIr::default();

    let prod_files: Vec<(FileId, RepoPath, &str)> = program
        .files
        .iter()
        .enumerate()
        .filter_map(|(idx, f)| {
            if !is_candidate_source_path(f.kind, &f.path) {
                return None;
            }
            let text = program.snapshot.text(&f.path)?;
            Some((idx, f.path.clone(), text.as_ref()))
        })
        .collect();

    if prod_files.is_empty() {
        return out;
    }

    let path_to_file: BTreeMap<&str, (FileId, &str)> = prod_files.iter().map(|(fid, p, text)| (p.as_str(), (*fid, *text))).collect();

    // Pass 1: discover exported constants & bit-packer functions in files containing `<<`.
    let mut exported_modules: BTreeMap<String, ExportedModuleInfo> = BTreeMap::new();
    let mut parsed_pass1 = 0usize;
    for (fid, path, text) in &prod_files {
        if parsed_pass1 >= MAX_CANDIDATE_FILES {
            break;
        }
        if !might_contain_packer(text) {
            continue;
        }
        parsed_pass1 += 1;
        let spec_map = build_spec_map(program, *fid);
        if let Some(info) = extract_module_exports(path.as_str(), text, &spec_map, &path_to_file) {
            exported_modules.insert(path.as_str().to_string(), info);
        }
    }

    // Pass 2: analyze files that either contain bit-packing directly or import a discovered packer.
    let mut parsed_pass2 = 0usize;
    for (fid, path, text) in &prod_files {
        if parsed_pass2 >= MAX_CANDIDATE_FILES {
            break;
        }
        let imports_known_packer = file_imports_any(program, *fid, &exported_modules);
        if !might_contain_packer(text) && !imports_known_packer {
            continue;
        }
        if !might_contain_generator_step(text) {
            continue;
        }
        parsed_pass2 += 1;
        let spec_map = build_spec_map(program, *fid);
        extract_generators_in_file(path.as_str(), text, &spec_map, &path_to_file, &exported_modules, &mut out.generators);
    }

    out.generators.sort_by(|a, b| a.path.cmp(&b.path).then_with(|| a.generator_name.cmp(&b.generator_name)));
    out
}

fn is_candidate_source_path(kind: FileKind, path: &RepoPath) -> bool {
    if kind != FileKind::Source {
        return false;
    }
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
    !s.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn might_contain_packer(text: &str) -> bool {
    text.contains("<<") && (text.contains('|') || text.contains('+'))
}

fn might_contain_generator_step(text: &str) -> bool {
    let has_inc = text.contains("++") || text.contains("+= 1") || text.contains("+=1") || text.contains("+ 1");
    let has_cmp = text.contains('>') || text.contains('<');
    has_inc && has_cmp
}

fn file_imports_any(program: &Program, fid: FileId, exported: &BTreeMap<String, ExportedModuleInfo>) -> bool {
    let Some(resolutions) = program.resolutions.get(fid) else { return false };
    resolutions.iter().any(|r| matches!(r, Resolution::File(p) if exported.get(p.as_str()).is_some_and(|m| !m.packers.is_empty())))
}

// ---------------------------------------------------------------------------
// Cross-File Constants & Packer Imports
// ---------------------------------------------------------------------------

fn build_spec_map(program: &Program, fid: FileId) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let Some(resolutions) = program.resolutions.get(fid) else { return out };
    let file_facts = &program.files[fid];
    for (imp, res) in file_facts.imports.iter().zip(resolutions.iter()) {
        if imp.type_only {
            continue;
        }
        if let Resolution::File(target_path) = res {
            out.insert(imp.specifier.clone(), target_path.as_str().to_string());
        }
    }
    out
}

fn collect_imports_from_ast(
    prog: &oxc_ast::ast::Program<'_>,
    spec_map: &BTreeMap<String, String>,
    path_to_file: &BTreeMap<&str, (FileId, &str)>,
    exported_modules: &BTreeMap<String, ExportedModuleInfo>,
) -> (BTreeMap<String, ConstInt>, BTreeMap<String, PackerInfo>) {
    let mut imported_consts = BTreeMap::new();
    let mut imported_packers = BTreeMap::new();
    let mut target_consts: BTreeMap<String, BTreeMap<String, ConstInt>> = BTreeMap::new();

    for stmt in &prog.body {
        let Statement::ImportDeclaration(imp) = stmt else { continue };
        let Some(spec) = imp.source.value.as_str() else { continue };
        let Some(target_path) = spec_map.get(spec) else { continue };
        let Some(specs) = &imp.specifiers else { continue };

        let consts = target_consts.entry(target_path.clone()).or_insert_with(|| {
            path_to_file
                .get(target_path.as_str())
                .map_or_else(BTreeMap::new, |&(_, txt)| extract_exported_constants_only(target_path.as_str(), txt))
        });
        let module_packers = exported_modules.get(target_path.as_str());

        for s in specs {
            match s {
                ImportDeclarationSpecifier::ImportSpecifier(named) => {
                    let local = named.local.name.as_str();
                    let exported = named.imported.name().as_str();
                    if let Some(&val) = consts.get(exported) {
                        imported_consts.insert(local.to_string(), val);
                    }
                    if let Some(p) = module_packers.and_then(|m| m.packers.get(exported)) {
                        imported_packers.insert(local.to_string(), p.clone());
                    }
                }
                ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) => {
                    let local = ns.local.name.as_str();
                    if let Some(m) = module_packers {
                        for (name, p) in &m.packers {
                            imported_packers.insert(format!("{local}.{name}"), p.clone());
                        }
                    }
                }
                ImportDeclarationSpecifier::ImportDefaultSpecifier(_) => {}
            }
        }
    }
    (imported_consts, imported_packers)
}

fn extract_exported_constants_only(path: &str, text: &str) -> BTreeMap<String, ConstInt> {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return BTreeMap::new();
    }
    let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
    let local_consts = collect_const_env(&parsed.program, &semantic, &BTreeMap::new());
    let mut exported = BTreeMap::new();
    for stmt in &parsed.program.body {
        match stmt {
            Statement::ExportDeclaration(exp) => {
                if let Declaration::VariableDeclaration(vd) = &exp.declaration {
                    for decl in &vd.declarations {
                        if let Some(sym) = binding_symbol(&decl.id)
                            && let Some(&val) = local_consts.by_sym.get(&sym)
                            && let Some(ident) = decl.id.get_binding_identifier()
                        {
                            exported.insert(ident.name.to_string(), val);
                        }
                    }
                }
            }
            Statement::ExportNamedDeclaration(exp) => {
                for spec in &exp.specifiers {
                    let local = spec.local.name().as_str();
                    if let Some(&val) = local_consts.by_name.get(local) {
                        exported.insert(spec.exported.name().to_string(), val);
                    }
                }
            }
            _ => {}
        }
    }
    exported
}

// ---------------------------------------------------------------------------
// Utility Helpers & Constant Evaluator
// ---------------------------------------------------------------------------

fn fnv1a_digest(text: &str) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    format!("fnv1a:{hash:016x}")
}

fn make_site(path: &str, text: &str, lines: &LineIndex, span: Span, label: impl Into<String>) -> LogicalClockSite {
    let resolved = lines.span(span.start, span.end);
    let excerpt =
        text.get(span.start as usize..span.end as usize).unwrap_or("").lines().next().unwrap_or("").trim().chars().take(120).collect();
    LogicalClockSite { path: path.to_string(), line: resolved.line, column: resolved.column, label: label.into(), excerpt }
}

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

fn ref_symbol(semantic: &Semantic<'_>, id: &oxc_ast::ast::IdentifierReference<'_>) -> Option<SymbolId> {
    id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id())
}

fn binding_symbol(pat: &BindingPattern<'_>) -> Option<SymbolId> {
    pat.get_binding_identifier().and_then(|b| b.symbol_id.get())
}

fn is_intrinsic_shadowed(semantic: &Semantic<'_>, id: &oxc_ast::ast::IdentifierReference<'_>) -> bool {
    let Some(sym) = ref_symbol(semantic, id) else { return false };
    !semantic.scoping().symbol_flags(sym).is_ambient()
}

fn property_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.to_string()),
        PropertyKey::PrivateIdentifier(id) => Some(format!("#{}", id.name)),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_string),
        _ => None,
    }
}

fn expr_to_slot(semantic: &Semantic<'_>, expr: &Expression<'_>) -> Option<StateSlot> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => ref_symbol(semantic, id).map(StateSlot::Local),
        Expression::StaticMemberExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(StateSlot::Field(m.property.name.to_string()))
        }
        Expression::PrivateFieldExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(StateSlot::Field(format!("#{}", m.field.name)))
        }
        _ => None,
    }
}

fn simple_target_to_slot(semantic: &Semantic<'_>, target: &SimpleAssignmentTarget<'_>) -> Option<StateSlot> {
    match target {
        SimpleAssignmentTarget::AssignmentTargetIdentifier(id) => ref_symbol(semantic, id).map(StateSlot::Local),
        SimpleAssignmentTarget::StaticMemberExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(StateSlot::Field(m.property.name.to_string()))
        }
        SimpleAssignmentTarget::PrivateFieldExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(StateSlot::Field(format!("#{}", m.field.name)))
        }
        _ => None,
    }
}

fn target_to_slot(semantic: &Semantic<'_>, target: &AssignmentTarget<'_>) -> Option<StateSlot> {
    match target {
        AssignmentTarget::AssignmentTargetIdentifier(id) => ref_symbol(semantic, id).map(StateSlot::Local),
        AssignmentTarget::StaticMemberExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(StateSlot::Field(m.property.name.to_string()))
        }
        AssignmentTarget::PrivateFieldExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(StateSlot::Field(format!("#{}", m.field.name)))
        }
        _ => None,
    }
}

#[derive(Default)]
struct ConstEnv {
    by_sym: BTreeMap<SymbolId, ConstInt>,
    by_name: BTreeMap<String, ConstInt>,
    imported: BTreeMap<String, ConstInt>,
}

fn parse_bigint_i64(lit: &oxc_ast::ast::BigIntLiteral<'_>) -> Option<i64> {
    if let Some(raw) = lit.raw.as_deref() {
        let s = raw.strip_suffix('n').unwrap_or(raw).replace('_', "");
        if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
            return i64::from_str_radix(hex, 16).ok();
        }
        if let Some(bin) = s.strip_prefix("0b").or_else(|| s.strip_prefix("0B")) {
            return i64::from_str_radix(bin, 2).ok();
        }
        if let Some(oct) = s.strip_prefix("0o").or_else(|| s.strip_prefix("0O")) {
            return i64::from_str_radix(oct, 8).ok();
        }
        return s.parse::<i64>().ok();
    }
    lit.value.as_str().parse::<i64>().ok()
}

fn eval_const_int(expr: &Expression<'_>, semantic: &Semantic<'_>, env: &ConstEnv, depth: usize) -> Option<ConstInt> {
    if depth > MAX_CONST_DEPTH {
        return None;
    }
    match unwrap_expr(expr) {
        Expression::NumericLiteral(n) => {
            if n.value.is_finite() && n.value.fract() == 0.0 && n.value.abs() <= 9_007_199_254_740_992.0 {
                Some(ConstInt { value: n.value as i64, is_bigint: false, shadowed_bigint: false })
            } else {
                None
            }
        }
        Expression::BigIntLiteral(b) => Some(ConstInt { value: parse_bigint_i64(b)?, is_bigint: true, shadowed_bigint: false }),
        Expression::Identifier(id) => {
            if let Some(sym) = ref_symbol(semantic, id)
                && let Some(&v) = env.by_sym.get(&sym)
            {
                return Some(v);
            }
            env.imported.get(id.name.as_str()).copied()
        }
        Expression::UnaryExpression(u) => {
            let inner = eval_const_int(&u.argument, semantic, env, depth + 1)?;
            match u.operator {
                UnaryOperator::UnaryNegation => {
                    Some(ConstInt { value: inner.value.checked_neg()?, is_bigint: inner.is_bigint, shadowed_bigint: inner.shadowed_bigint })
                }
                UnaryOperator::UnaryPlus => Some(inner),
                UnaryOperator::BitwiseNot => {
                    Some(ConstInt { value: !inner.value, is_bigint: inner.is_bigint, shadowed_bigint: inner.shadowed_bigint })
                }
                _ => None,
            }
        }
        Expression::CallExpression(c) => {
            let Expression::Identifier(callee) = unwrap_expr(&c.callee) else { return None };
            if c.arguments.len() != 1 {
                return None;
            }
            let arg = c.arguments[0].as_expression()?;
            let inner = eval_const_int(arg, semantic, env, depth + 1)?;
            let shadowed = is_intrinsic_shadowed(semantic, callee);
            match callee.name.as_str() {
                "BigInt" => Some(ConstInt { value: inner.value, is_bigint: true, shadowed_bigint: inner.shadowed_bigint || shadowed }),
                "Number" if !shadowed => Some(ConstInt { value: inner.value, is_bigint: false, shadowed_bigint: inner.shadowed_bigint }),
                _ => None,
            }
        }
        Expression::BinaryExpression(b) => {
            let l = eval_const_int(&b.left, semantic, env, depth + 1)?;
            let r = eval_const_int(&b.right, semantic, env, depth + 1)?;
            let is_bigint = l.is_bigint || r.is_bigint;
            let shadowed_bigint = l.shadowed_bigint || r.shadowed_bigint;
            let value = match b.operator {
                BinaryOperator::Addition => l.value.checked_add(r.value)?,
                BinaryOperator::Subtraction => l.value.checked_sub(r.value)?,
                BinaryOperator::Multiplication => l.value.checked_mul(r.value)?,
                BinaryOperator::ShiftLeft => {
                    let s = u32::try_from(r.value).ok()?;
                    if s >= 62 {
                        return None;
                    }
                    l.value.checked_shl(s)?
                }
                BinaryOperator::ShiftRight => {
                    let s = u32::try_from(r.value).ok()?;
                    if s >= 62 {
                        return None;
                    }
                    l.value.checked_shr(s)?
                }
                BinaryOperator::Exponential => {
                    let exp = u32::try_from(r.value).ok()?;
                    if exp > 40 {
                        return None;
                    }
                    l.value.checked_pow(exp)?
                }
                BinaryOperator::BitwiseOR => l.value | r.value,
                BinaryOperator::BitwiseAnd => l.value & r.value,
                BinaryOperator::BitwiseXOR => l.value ^ r.value,
                _ => return None,
            };
            Some(ConstInt { value, is_bigint, shadowed_bigint })
        }
        _ => None,
    }
}

fn collect_const_env(prog: &oxc_ast::ast::Program<'_>, semantic: &Semantic<'_>, imported: &BTreeMap<String, ConstInt>) -> ConstEnv {
    let mut env = ConstEnv { by_sym: BTreeMap::new(), by_name: BTreeMap::new(), imported: imported.clone() };
    // Two passes allow constants defined in terms of earlier constants.
    for _ in 0..3 {
        for stmt in &prog.body {
            let vd = match stmt {
                Statement::VariableDeclaration(vd) => Some(vd.as_ref()),
                Statement::ExportDeclaration(exp) => match &exp.declaration {
                    Declaration::VariableDeclaration(vd) => Some(vd.as_ref()),
                    _ => None,
                },
                _ => None,
            };
            if let Some(vd) = vd {
                collect_const_from_var_decl(vd, semantic, &mut env);
            }
        }
    }
    env
}

fn collect_const_from_var_decl(vd: &VariableDeclaration<'_>, semantic: &Semantic<'_>, env: &mut ConstEnv) {
    if !vd.kind.is_const() {
        return;
    }
    for decl in &vd.declarations {
        let Some(init) = &decl.init else { continue };
        let Some(sym) = binding_symbol(&decl.id) else { continue };
        if env.by_sym.contains_key(&sym) {
            continue;
        }
        if let Some(val) = eval_const_int(init, semantic, env, 0) {
            env.by_sym.insert(sym, val);
            if let Some(id) = decl.id.get_binding_identifier() {
                env.by_name.insert(id.name.to_string(), val);
            }
        }
    }
}

fn pow2_bits(modulus: i64) -> Option<u32> {
    if modulus >= 2 && (modulus & (modulus - 1)) == 0 { Some(modulus.trailing_zeros()) } else { None }
}

// ---------------------------------------------------------------------------
// Bit-Packed Layout Analysis (Packer Functions & Inline Expressions)
// ---------------------------------------------------------------------------

fn flatten_or_add<'a>(expr: &'a Expression<'a>, out: &mut Vec<&'a Expression<'a>>) {
    let e = unwrap_expr(expr);
    if let Expression::BinaryExpression(b) = e
        && matches!(b.operator, BinaryOperator::BitwiseOR | BinaryOperator::Addition)
    {
        flatten_or_add(&b.left, out);
        flatten_or_add(&b.right, out);
        return;
    }
    out.push(e);
}

fn is_bigint_call<'a>(expr: &'a Expression<'a>, semantic: &Semantic<'_>) -> Option<(&'a Expression<'a>, bool)> {
    let Expression::CallExpression(c) = unwrap_expr(expr) else { return None };
    let Expression::Identifier(callee) = unwrap_expr(&c.callee) else { return None };
    if callee.name != "BigInt" || c.arguments.len() != 1 {
        return None;
    }
    let inner = c.arguments[0].as_expression()?;
    Some((inner, is_intrinsic_shadowed(semantic, callee)))
}

fn strip_bigint_and_mod<'a>(
    expr: &'a Expression<'a>,
    semantic: &Semantic<'_>,
    env: &ConstEnv,
) -> (&'a Expression<'a>, Option<i64>, bool, bool) {
    let mut cur = unwrap_expr(expr);
    let mut modulus: Option<i64> = None;
    let mut is_bigint = false;
    let mut shadowed_bigint = false;

    for _ in 0..4 {
        if let Some((inner, shadowed)) = is_bigint_call(cur, semantic) {
            is_bigint = true;
            shadowed_bigint |= shadowed;
            cur = unwrap_expr(inner);
            continue;
        }
        if let Expression::BinaryExpression(b) = cur {
            if b.operator == BinaryOperator::Remainder
                && let Some(c) = eval_const_int(&b.right, semantic, env, 0)
                && c.value > 0
            {
                modulus = Some(c.value);
                is_bigint |= c.is_bigint;
                cur = unwrap_expr(&b.left);
                continue;
            }
            if b.operator == BinaryOperator::BitwiseAnd
                && let Some(c) = eval_const_int(&b.right, semantic, env, 0)
                && c.value > 0
                && let Some(m) = c.value.checked_add(1)
            {
                modulus = Some(m);
                is_bigint |= c.is_bigint;
                cur = unwrap_expr(&b.left);
                continue;
            }
        }
        break;
    }

    (cur, modulus, is_bigint, shadowed_bigint)
}

fn classify_input_ref(expr: &Expression<'_>, param_names: &BTreeSet<String>) -> InputRef {
    let cur = unwrap_expr(expr);
    // Recognize `ts - epoch` or `BigInt(ts) - BigInt(epoch)`
    if let Expression::BinaryExpression(b) = cur
        && b.operator == BinaryOperator::Subtraction
    {
        return classify_input_ref(&b.left, param_names);
    }
    if let Expression::CallExpression(c) = cur
        && let Expression::Identifier(callee) = unwrap_expr(&c.callee)
        && callee.name == "BigInt"
        && c.arguments.len() == 1
        && let Some(arg) = c.arguments[0].as_expression()
    {
        return classify_input_ref(arg, param_names);
    }
    match cur {
        Expression::Identifier(id) if param_names.contains(id.name.as_str()) => InputRef::ParamIdent(id.name.to_string()),
        Expression::StaticMemberExpression(m) => {
            if let Expression::Identifier(obj) = unwrap_expr(&m.object)
                && param_names.contains(obj.name.as_str())
            {
                return InputRef::ParamProp { param: obj.name.to_string(), prop: m.property.name.to_string() };
            }
            InputRef::ExprSpan
        }
        _ => InputRef::ExprSpan,
    }
}

fn analyze_pack_term(
    term: &Expression<'_>,
    semantic: &Semantic<'_>,
    env: &ConstEnv,
    param_names: &BTreeSet<String>,
) -> Option<PackFieldTerm> {
    let e = unwrap_expr(term);
    let (lhs, shift, shift_is_bigint, shift_shadowed) = match e {
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::ShiftLeft => {
            let s = eval_const_int(&b.right, semantic, env, 0)?;
            let shift_u32 = u32::try_from(s.value).ok()?;
            (unwrap_expr(&b.left), shift_u32, s.is_bigint, s.shadowed_bigint)
        }
        _ => (e, 0, false, false),
    };

    let (core, modulus, core_is_bigint, shadowed_bigint) = strip_bigint_and_mod(lhs, semantic, env);
    let input = classify_input_ref(core, param_names);
    let is_bigint = shift_is_bigint || core_is_bigint;
    let ts_truncated_small = shift > 0 && modulus.is_some_and(|m| m < 16);

    Some(PackFieldTerm { shift, modulus, is_bigint, input, ts_truncated_small, shadowed_bigint: shadowed_bigint || shift_shadowed })
}

#[allow(clippy::too_many_arguments)]
fn extract_packer_from_fn(
    name: &str,
    path: &str,
    text: &str,
    digest: &str,
    lines: &LineIndex,
    params: &FormalParameters<'_>,
    ret_expr: &Expression<'_>,
    fn_span: Span,
    semantic: &Semantic<'_>,
    env: &ConstEnv,
) -> Option<PackerInfo> {
    let mut param_names: BTreeSet<String> = BTreeSet::new();
    let mut positional_params: Vec<String> = Vec::new();
    let mut destructured_props: BTreeMap<String, String> = BTreeMap::new();

    for p in &params.items {
        match &p.pattern {
            BindingPattern::BindingIdentifier(id) => {
                let s = id.name.to_string();
                param_names.insert(s.clone());
                positional_params.push(s);
            }
            BindingPattern::ObjectPattern(obj) => {
                for prop in &obj.properties {
                    if let Some(key) = property_key_name(&prop.key)
                        && let Some(local) = prop.value.get_binding_identifier()
                    {
                        param_names.insert(local.name.to_string());
                        destructured_props.insert(local.name.to_string(), key);
                    }
                }
            }
            _ => {}
        }
    }

    let mut raw_terms = Vec::new();
    flatten_or_add(ret_expr, &mut raw_terms);
    if raw_terms.len() < 2 || raw_terms.len() > 4 {
        return None;
    }

    let mut terms: Vec<PackFieldTerm> = Vec::new();
    for t in raw_terms {
        terms.push(analyze_pack_term(t, semantic, env, &param_names)?);
    }

    // Must have at least one shifted timestamp field and one unshifted sequence field.
    let ts_idx = terms.iter().enumerate().max_by_key(|(_, t)| t.shift).map(|(i, _)| i)?;
    let seq_idx = terms.iter().enumerate().min_by_key(|(_, t)| t.shift).map(|(i, _)| i)?;
    if ts_idx == seq_idx || terms[ts_idx].shift == 0 || terms[seq_idx].shift != 0 {
        return None;
    }

    let machine_idx = (0..terms.len()).find(|&i| i != ts_idx && i != seq_idx && terms[i].shift > 0 && terms[i].shift < terms[ts_idx].shift);

    let ts_term = &terms[ts_idx];
    let seq_term = &terms[seq_idx];
    let machine_term = machine_idx.map(|i| &terms[i]);

    // Ensure every field actually references a parameter (not unrelated constants).
    if matches!(ts_term.input, InputRef::ExprSpan) || matches!(seq_term.input, InputRef::ExprSpan) {
        return None;
    }

    let mut blockers = Vec::new();
    if terms.iter().any(|t| t.shadowed_bigint) {
        blockers.push("shadowed intrinsic `BigInt` in bit-packing helper".to_string());
    }
    let uses_bigint = ts_term.is_bigint;
    if !uses_bigint {
        blockers.push("32-bit number shift without BigInt truncates high timestamp bits".to_string());
    }
    if ts_term.ts_truncated_small {
        blockers.push("timestamp field is truncated to fewer than 4 bits".to_string());
    }

    let seq_mod = seq_term.modulus.unwrap_or_else(|| {
        let low = machine_term.map_or(ts_term.shift, |m| m.shift);
        if low <= 30 { 1i64 << low } else { 0 }
    });
    let seq_bits = match pow2_bits(seq_mod) {
        Some(b) => b,
        None => {
            blockers.push(format!("non-power-of-two sequence modulus {seq_mod}"));
            0
        }
    };
    if seq_bits > MAX_SEQUENCE_BITS {
        blockers.push(format!("sequence width ({seq_bits} bits, modulus {seq_mod}) exceeds {MAX_SEQUENCE_BITS}-bit scope bound"));
    }

    let (machine_shift, machine_bits) = if let Some(mt) = machine_term {
        let mb = mt.modulus.and_then(pow2_bits).or_else(|| ts_term.shift.checked_sub(mt.shift));
        if mt.shift < seq_bits {
            blockers.push(format!("machine shift ({}) overlaps {seq_bits}-bit sequence field", mt.shift));
        }
        if let Some(bits) = mb
            && ts_term.shift < mt.shift + bits
        {
            blockers.push(format!("timestamp shift ({}) overlaps machine field ({} + {bits})", ts_term.shift, mt.shift));
        }
        (Some(mt.shift), mb)
    } else {
        if ts_term.shift < seq_bits {
            blockers.push(format!("timestamp shift ({}) overlaps {seq_bits}-bit sequence field", ts_term.shift));
        }
        (None, None)
    };

    // Build signature mapping (object options vs positional).
    let sig = match (&ts_term.input, &seq_term.input) {
        (InputRef::ParamProp { param: p1, prop: ts_prop }, InputRef::ParamProp { param: p2, prop: seq_prop }) if p1 == p2 => {
            let machine_prop = machine_term.and_then(|mt| match &mt.input {
                InputRef::ParamProp { param: pm, prop } if pm == p1 => Some(prop.clone()),
                _ => None,
            });
            PackerSig::Object { ts_prop: ts_prop.clone(), seq_prop: seq_prop.clone(), machine_prop }
        }
        (InputRef::ParamIdent(ts_id), InputRef::ParamIdent(seq_id))
            if destructured_props.contains_key(ts_id) && destructured_props.contains_key(seq_id) =>
        {
            let machine_prop = machine_term.and_then(|mt| match &mt.input {
                InputRef::ParamIdent(id) => destructured_props.get(id).cloned(),
                _ => None,
            });
            PackerSig::Object { ts_prop: destructured_props[ts_id].clone(), seq_prop: destructured_props[seq_id].clone(), machine_prop }
        }
        (InputRef::ParamIdent(ts_id), InputRef::ParamIdent(seq_id)) => {
            let ts_index = positional_params.iter().position(|p| p == ts_id)?;
            let seq_index = positional_params.iter().position(|p| p == seq_id)?;
            let machine_index = machine_term.and_then(|mt| match &mt.input {
                InputRef::ParamIdent(id) => positional_params.iter().position(|p| p == id),
                _ => None,
            });
            PackerSig::Positional { ts_index, seq_index, machine_index }
        }
        _ => return None,
    };

    Some(PackerInfo {
        path: path.to_string(),
        source_digest: digest.to_string(),
        layout: BitLayout {
            sequence_bits: seq_bits,
            sequence_modulus: seq_mod,
            machine_bits,
            machine_shift,
            timestamp_shift: ts_term.shift,
            uses_bigint,
            packer_name: Some(name.to_string()),
        },
        sig,
        site: make_site(path, text, lines, fn_span, format!("bit-packed ID layout `{name}`")),
        blockers,
    })
}

fn single_return_expr<'a>(body: &'a FunctionBody<'a>) -> Option<&'a Expression<'a>> {
    if body.statements.len() == 1
        && let Statement::ReturnStatement(r) = &body.statements[0]
    {
        return r.argument.as_ref();
    }
    None
}

fn extract_local_packers(
    path: &str,
    text: &str,
    digest: &str,
    lines: &LineIndex,
    prog: &oxc_ast::ast::Program<'_>,
    semantic: &Semantic<'_>,
    env: &ConstEnv,
) -> (BTreeMap<String, PackerInfo>, BTreeSet<String>) {
    let mut packers = BTreeMap::new();
    let mut exported_names = BTreeSet::new();

    for stmt in &prog.body {
        match stmt {
            Statement::ExportNamedDeclaration(exp) => {
                for spec in &exp.specifiers {
                    exported_names.insert(spec.local.name().to_string());
                }
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id
                        && let Some(body) = &f.body
                        && let Some(ret) = single_return_expr(body)
                        && let Some(info) =
                            extract_packer_from_fn(id.name.as_str(), path, text, digest, lines, &f.params, ret, f.span, semantic, env)
                    {
                        packers.insert(id.name.to_string(), info);
                        exported_names.insert(id.name.to_string());
                    }
                }
                Declaration::VariableDeclaration(vd) => {
                    collect_packers_from_var_decl(vd, true, path, text, digest, lines, semantic, env, &mut packers, &mut exported_names);
                }
                _ => {}
            },
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && let Some(body) = &f.body
                    && let Some(ret) = single_return_expr(body)
                    && let Some(info) =
                        extract_packer_from_fn(id.name.as_str(), path, text, digest, lines, &f.params, ret, f.span, semantic, env)
                {
                    packers.insert(id.name.to_string(), info);
                }
            }
            Statement::VariableDeclaration(vd) => {
                collect_packers_from_var_decl(vd, false, path, text, digest, lines, semantic, env, &mut packers, &mut exported_names);
            }
            _ => {}
        }
    }

    (packers, exported_names)
}

#[allow(clippy::too_many_arguments)]
fn collect_packers_from_var_decl(
    vd: &VariableDeclaration<'_>,
    is_exported: bool,
    path: &str,
    text: &str,
    digest: &str,
    lines: &LineIndex,
    semantic: &Semantic<'_>,
    env: &ConstEnv,
    packers: &mut BTreeMap<String, PackerInfo>,
    exported_names: &mut BTreeSet<String>,
) {
    for decl in &vd.declarations {
        let Some(ident) = decl.id.get_binding_identifier() else { continue };
        let Some(init) = &decl.init else { continue };
        let name = ident.name.as_str();
        let ret_and_params = match unwrap_expr(init) {
            Expression::ArrowFunctionExpression(a) => {
                let ret = match &a.body {
                    ArrowFunctionBody::FunctionBody(fb) => single_return_expr(fb),
                    other => other.as_expression(),
                };
                ret.map(|r| (&a.params, r, a.span))
            }
            Expression::FunctionExpression(f) => f.body.as_ref().and_then(|b| single_return_expr(b)).map(|r| (&f.params, r, f.span)),
            _ => None,
        };
        if let Some((params, ret, span)) = ret_and_params
            && let Some(info) = extract_packer_from_fn(name, path, text, digest, lines, params, ret, span, semantic, env)
        {
            packers.insert(name.to_string(), info);
            if is_exported {
                exported_names.insert(name.to_string());
            }
        }
    }
}

fn extract_module_exports(
    path: &str,
    text: &str,
    spec_map: &BTreeMap<String, String>,
    path_to_file: &BTreeMap<&str, (FileId, &str)>,
) -> Option<ExportedModuleInfo> {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return None;
    }
    let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
    let lines = LineIndex::new(text);
    let digest = fnv1a_digest(text);
    let (imported_consts, _) = collect_imports_from_ast(&parsed.program, spec_map, path_to_file, &BTreeMap::new());
    let env = collect_const_env(&parsed.program, &semantic, &imported_consts);
    let (local_packers, exported_names) = extract_local_packers(path, text, &digest, &lines, &parsed.program, &semantic, &env);

    let mut exported_packers = BTreeMap::new();
    for (name, info) in local_packers {
        if exported_names.contains(&name) {
            exported_packers.insert(name, info);
        }
    }
    if exported_packers.is_empty() {
        return None;
    }
    Some(ExportedModuleInfo { packers: exported_packers })
}

// ---------------------------------------------------------------------------
// Pass 2: Generator Discovery & Extraction
// ---------------------------------------------------------------------------

fn extract_generators_in_file(
    path: &str,
    text: &str,
    spec_map: &BTreeMap<String, String>,
    path_to_file: &BTreeMap<&str, (FileId, &str)>,
    exported_modules: &BTreeMap<String, ExportedModuleInfo>,
    out: &mut Vec<LogicalClockGeneratorIr>,
) {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return;
    }
    let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
    let lines = LineIndex::new(text);
    let digest = fnv1a_digest(text);
    let (imported_consts, imported_packers) = collect_imports_from_ast(&parsed.program, spec_map, path_to_file, exported_modules);
    let env = collect_const_env(&parsed.program, &semantic, &imported_consts);
    let (mut packers, _) = extract_local_packers(path, text, &digest, &lines, &parsed.program, &semantic, &env);
    for (k, v) in imported_packers {
        packers.entry(k).or_insert(v);
    }

    let ctx = FileCtx { path, text, digest: &digest, lines: &lines, semantic: &semantic, env: &env, packers: &packers };

    walk_statements(&parsed.program.body, &ctx, &FnOwnerContext { class_node: None, enclosing_name: None }, out);
}

struct FileCtx<'a> {
    path: &'a str,
    text: &'a str,
    digest: &'a str,
    lines: &'a LineIndex<'a>,
    semantic: &'a Semantic<'a>,
    env: &'a ConstEnv,
    packers: &'a BTreeMap<String, PackerInfo>,
}

fn walk_statements<'a>(stmts: &'a [Statement<'a>], ctx: &FileCtx<'a>, owner: &FnOwnerContext<'a>, out: &mut Vec<LogicalClockGeneratorIr>) {
    for stmt in stmts {
        walk_statement(stmt, ctx, owner, out);
    }
}

fn walk_statement<'a>(stmt: &'a Statement<'a>, ctx: &FileCtx<'a>, owner: &FnOwnerContext<'a>, out: &mut Vec<LogicalClockGeneratorIr>) {
    match stmt {
        Statement::FunctionDeclaration(f) => {
            let name = f.id.as_ref().map_or_else(|| "anonymous".to_string(), |i| i.name.to_string());
            if let Some(body) = &f.body {
                if let Some(generator) = analyze_generator_body(&name, f.span, body, ctx, owner) {
                    out.push(generator);
                }
                let child = FnOwnerContext { class_node: owner.class_node, enclosing_name: Some(name) };
                walk_statements(&body.statements, ctx, &child, out);
            }
        }
        Statement::VariableDeclaration(vd) => {
            for decl in &vd.declarations {
                let name = decl.id.get_binding_identifier().map(|i| i.name.to_string());
                if let Some(init) = &decl.init {
                    let child =
                        FnOwnerContext { class_node: owner.class_node, enclosing_name: name.or_else(|| owner.enclosing_name.clone()) };
                    walk_expr(init, ctx, &child, out);
                }
            }
        }
        Statement::ClassDeclaration(c) => {
            walk_class(c, ctx, out);
        }
        Statement::ExportDeclaration(exp) => match &exp.declaration {
            Declaration::FunctionDeclaration(f) => {
                let name = f.id.as_ref().map_or_else(|| "anonymous".to_string(), |i| i.name.to_string());
                if let Some(body) = &f.body {
                    if let Some(generator) = analyze_generator_body(&name, f.span, body, ctx, owner) {
                        out.push(generator);
                    }
                    let child = FnOwnerContext { class_node: owner.class_node, enclosing_name: Some(name) };
                    walk_statements(&body.statements, ctx, &child, out);
                }
            }
            Declaration::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    let name = d.id.get_binding_identifier().map(|i| i.name.to_string());
                    if let Some(init) = &d.init {
                        let child =
                            FnOwnerContext { class_node: owner.class_node, enclosing_name: name.or_else(|| owner.enclosing_name.clone()) };
                        walk_expr(init, ctx, &child, out);
                    }
                }
            }
            Declaration::ClassDeclaration(c) => walk_class(c, ctx, out),
            _ => {}
        },
        Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                let name = f.id.as_ref().map_or_else(|| "default".to_string(), |i| i.name.to_string());
                if let Some(body) = &f.body {
                    if let Some(generator) = analyze_generator_body(&name, f.span, body, ctx, owner) {
                        out.push(generator);
                    }
                    let child = FnOwnerContext { class_node: owner.class_node, enclosing_name: Some(name) };
                    walk_statements(&body.statements, ctx, &child, out);
                }
            }
            ExportDefaultDeclarationKind::ClassDeclaration(c) => walk_class(c, ctx, out),
            other => {
                if let Some(expr) = other.as_expression() {
                    walk_expr(expr, ctx, owner, out);
                }
            }
        },
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                walk_expr(arg, ctx, owner, out);
            }
        }
        Statement::ExpressionStatement(es) => walk_expr(&es.expression, ctx, owner, out),
        Statement::BlockStatement(b) => walk_statements(&b.body, ctx, owner, out),
        Statement::IfStatement(i) => {
            walk_statement(&i.consequent, ctx, owner, out);
            if let Some(alt) = &i.alternate {
                walk_statement(alt, ctx, owner, out);
            }
        }
        _ => {}
    }
}

fn walk_class<'a>(class: &'a Class<'a>, ctx: &FileCtx<'a>, out: &mut Vec<LogicalClockGeneratorIr>) {
    let class_name = class.id.as_ref().map_or_else(|| "AnonymousClass".to_string(), |i| i.name.to_string());
    let owner = FnOwnerContext { class_node: Some(class), enclosing_name: Some(class_name.clone()) };
    for elem in &class.body.body {
        match elem {
            ClassElement::MethodDefinition(m) if m.kind == MethodDefinitionKind::Method => {
                let m_name = property_key_name(&m.key).unwrap_or_else(|| "method".to_string());
                let full_name = format!("{class_name}.{m_name}");
                if let Some(body) = &m.value.body {
                    if let Some(generator) = analyze_generator_body(&full_name, m.span, body, ctx, &owner) {
                        out.push(generator);
                    }
                    walk_statements(&body.statements, ctx, &owner, out);
                }
            }
            ClassElement::PropertyDefinition(p) => {
                if let Some(val) = &p.value {
                    let p_name = property_key_name(&p.key).unwrap_or_else(|| "field".to_string());
                    let child = FnOwnerContext { class_node: Some(class), enclosing_name: Some(format!("{class_name}.{p_name}")) };
                    walk_expr(val, ctx, &child, out);
                }
            }
            _ => {}
        }
    }
}

fn walk_expr<'a>(expr: &'a Expression<'a>, ctx: &FileCtx<'a>, owner: &FnOwnerContext<'a>, out: &mut Vec<LogicalClockGeneratorIr>) {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(a) => {
            let name = owner.enclosing_name.clone().unwrap_or_else(|| "arrow".to_string());
            match &a.body {
                ArrowFunctionBody::FunctionBody(fb) => {
                    if let Some(generator) = analyze_generator_body(&name, a.span, fb, ctx, owner) {
                        out.push(generator);
                    }
                    walk_statements(&fb.statements, ctx, owner, out);
                }
                other => {
                    if let Some(e) = other.as_expression() {
                        walk_expr(e, ctx, owner, out);
                    }
                }
            }
        }
        Expression::FunctionExpression(f) => {
            let name =
                f.id.as_ref().map(|i| i.name.to_string()).or_else(|| owner.enclosing_name.clone()).unwrap_or_else(|| "fn".to_string());
            if let Some(body) = &f.body {
                if let Some(generator) = analyze_generator_body(&name, f.span, body, ctx, owner) {
                    out.push(generator);
                }
                walk_statements(&body.statements, ctx, owner, out);
            }
        }
        Expression::ClassExpression(c) => walk_class(c, ctx, out),
        Expression::CallExpression(c) => {
            for arg in &c.arguments {
                if let Some(e) = arg.as_expression() {
                    walk_expr(e, ctx, owner, out);
                }
            }
            walk_expr(&c.callee, ctx, owner, out);
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                match prop {
                    ObjectPropertyKind::ObjectProperty(p) => {
                        let key = property_key_name(&p.key);
                        let child_name = match (&owner.enclosing_name, key) {
                            (Some(base), Some(k)) => Some(format!("{base}.{k}")),
                            (None, Some(k)) => Some(k),
                            (base, None) => base.clone(),
                        };
                        let child = FnOwnerContext { class_node: owner.class_node, enclosing_name: child_name };
                        walk_expr(&p.value, ctx, &child, out);
                    }
                    ObjectPropertyKind::MethodProperty(m) => {
                        let key = property_key_name(&m.key);
                        let child_name = match (&owner.enclosing_name, key) {
                            (Some(base), Some(k)) => format!("{base}.{k}"),
                            (None, Some(k)) => k,
                            (Some(base), None) => base.clone(),
                            (None, None) => "method".to_string(),
                        };
                        if let Some(body) = &m.value.body {
                            if let Some(generator) = analyze_generator_body(&child_name, m.span, body, ctx, owner) {
                                out.push(generator);
                            }
                            let child = FnOwnerContext { class_node: owner.class_node, enclosing_name: Some(child_name) };
                            walk_statements(&body.statements, ctx, &child, out);
                        }
                    }
                    ObjectPropertyKind::SpreadProperty(_) => {}
                }
            }
        }
        Expression::SequenceExpression(seq) => {
            for e in &seq.expressions {
                walk_expr(e, ctx, owner, out);
            }
        }
        Expression::ConditionalExpression(c) => {
            walk_expr(&c.consequent, ctx, owner, out);
            walk_expr(&c.alternate, ctx, owner, out);
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Generator Body Analysis
// ---------------------------------------------------------------------------

fn find_pack_emission<'a>(body: &'a FunctionBody<'a>, ctx: &FileCtx<'a>) -> Option<InlinePackMatch<'a>> {
    // Also support local `const id = make(...)` followed by `return id` (or inline packing in local var).
    let mut local_inits: BTreeMap<SymbolId, &'a Expression<'a>> = BTreeMap::new();
    for stmt in &body.statements {
        if let Statement::VariableDeclaration(vd) = stmt {
            for d in &vd.declarations {
                if let Some(sym) = binding_symbol(&d.id)
                    && let Some(init) = &d.init
                {
                    local_inits.insert(sym, init);
                }
            }
        }
    }

    for stmt in body.statements.iter().rev() {
        let Statement::ReturnStatement(ret) = stmt else { continue };
        let Some(arg) = ret.argument.as_ref() else { continue };
        let resolved_arg = match unwrap_expr(arg) {
            Expression::Identifier(id) => ref_symbol(ctx.semantic, id).and_then(|sym| local_inits.get(&sym).copied()).unwrap_or(arg),
            _ => arg,
        };

        if let Some(m) = match_packer_call(resolved_arg, ctx) {
            return Some(m);
        }
        if let Some(m) = match_inline_pack(resolved_arg, &local_inits, ctx) {
            return Some(m);
        }
    }
    None
}

fn callee_key(expr: &Expression<'_>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => Some(id.name.to_string()),
        Expression::StaticMemberExpression(m) => {
            let obj = match unwrap_expr(&m.object) {
                Expression::Identifier(id) => id.name.as_str(),
                _ => return None,
            };
            Some(format!("{obj}.{}", m.property.name))
        }
        _ => None,
    }
}

fn match_packer_call<'a>(expr: &'a Expression<'a>, ctx: &FileCtx<'a>) -> Option<InlinePackMatch<'a>> {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return None };
    let key = callee_key(&call.callee)?;
    let packer = ctx.packers.get(&key)?;

    match &packer.sig {
        PackerSig::Object { ts_prop, seq_prop, machine_prop } => {
            let arg = call.arguments.first()?.as_expression()?;
            let Expression::ObjectExpression(obj) = unwrap_expr(arg) else { return None };
            let mut props: BTreeMap<String, &'a Expression<'a>> = BTreeMap::new();
            for p in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(op) = p
                    && let Some(k) = property_key_name(&op.key)
                {
                    props.insert(k, &op.value);
                }
            }
            let ts_expr = *props.get(ts_prop)?;
            let seq_expr = *props.get(seq_prop)?;
            let machine_expr = machine_prop.as_ref().and_then(|mp| props.get(mp).copied());
            let extra_digest = (packer.path != ctx.path).then(|| (packer.path.clone(), packer.source_digest.clone()));
            Some(InlinePackMatch {
                layout: packer.layout.clone(),
                ts_expr,
                seq_expr,
                machine_expr,
                site_span: call.span,
                blockers: packer.blockers.clone(),
                extra_site: Some(packer.site.clone()),
                extra_digest,
            })
        }
        PackerSig::Positional { ts_index, seq_index, machine_index } => {
            let ts_expr = call.arguments.get(*ts_index)?.as_expression()?;
            let seq_expr = call.arguments.get(*seq_index)?.as_expression()?;
            let machine_expr = machine_index.and_then(|idx| call.arguments.get(idx)?.as_expression());
            let extra_digest = (packer.path != ctx.path).then(|| (packer.path.clone(), packer.source_digest.clone()));
            Some(InlinePackMatch {
                layout: packer.layout.clone(),
                ts_expr,
                seq_expr,
                machine_expr,
                site_span: call.span,
                blockers: packer.blockers.clone(),
                extra_site: Some(packer.site.clone()),
                extra_digest,
            })
        }
    }
}

fn match_inline_pack<'a>(
    expr: &'a Expression<'a>,
    local_inits: &BTreeMap<SymbolId, &'a Expression<'a>>,
    ctx: &FileCtx<'a>,
) -> Option<InlinePackMatch<'a>> {
    let mut raw_terms = Vec::new();
    flatten_or_add(expr, &mut raw_terms);
    if raw_terms.len() < 2 || raw_terms.len() > 4 {
        return None;
    }

    // Substitute local const aliases (e.g. `const tsPart = ... << 22n`).
    let mut resolved_terms = Vec::new();
    for t in raw_terms {
        let rt = match unwrap_expr(t) {
            Expression::Identifier(id) => ref_symbol(ctx.semantic, id).and_then(|sym| local_inits.get(&sym).copied()).unwrap_or(t),
            _ => t,
        };
        resolved_terms.push(rt);
    }

    struct RawParsed<'a> {
        shift: u32,
        modulus: Option<i64>,
        is_bigint: bool,
        core_expr: &'a Expression<'a>,
        ts_truncated_small: bool,
        shadowed_bigint: bool,
    }

    let mut parsed = Vec::new();
    for t in resolved_terms {
        let e = unwrap_expr(t);
        let (lhs, shift, shift_is_bigint, shift_shadowed) = match e {
            Expression::BinaryExpression(b) if b.operator == BinaryOperator::ShiftLeft => {
                let s = eval_const_int(&b.right, ctx.semantic, ctx.env, 0)?;
                let shift_u32 = u32::try_from(s.value).ok()?;
                (unwrap_expr(&b.left), shift_u32, s.is_bigint, s.shadowed_bigint)
            }
            _ => (e, 0, false, false),
        };
        let (core, modulus, core_is_bigint, shadowed_bigint) = strip_bigint_and_mod(lhs, ctx.semantic, ctx.env);
        let core_unwrapped = match unwrap_expr(core) {
            Expression::BinaryExpression(b) if b.operator == BinaryOperator::Subtraction => unwrap_expr(&b.left),
            other => other,
        };
        let core_unwrapped = match is_bigint_call(core_unwrapped, ctx.semantic) {
            Some((inner, _)) => unwrap_expr(inner),
            None => core_unwrapped,
        };
        parsed.push(RawParsed {
            shift,
            modulus,
            is_bigint: shift_is_bigint || core_is_bigint,
            core_expr: core_unwrapped,
            ts_truncated_small: shift > 0 && modulus.is_some_and(|m| m < 16),
            shadowed_bigint: shadowed_bigint || shift_shadowed,
        });
    }

    let ts_idx = parsed.iter().enumerate().max_by_key(|(_, p)| p.shift).map(|(i, _)| i)?;
    let seq_idx = parsed.iter().enumerate().min_by_key(|(_, p)| p.shift).map(|(i, _)| i)?;
    if ts_idx == seq_idx || parsed[ts_idx].shift == 0 || parsed[seq_idx].shift != 0 {
        return None;
    }
    let machine_idx =
        (0..parsed.len()).find(|&i| i != ts_idx && i != seq_idx && parsed[i].shift > 0 && parsed[i].shift < parsed[ts_idx].shift);

    let ts = &parsed[ts_idx];
    let seq = &parsed[seq_idx];
    let machine = machine_idx.map(|i| &parsed[i]);

    let mut blockers = Vec::new();
    if parsed.iter().any(|p| p.shadowed_bigint) {
        blockers.push("shadowed intrinsic `BigInt` in inline bit packing".to_string());
    }
    if !ts.is_bigint {
        blockers.push("32-bit number shift without BigInt truncates high timestamp bits".to_string());
    }
    if ts.ts_truncated_small {
        blockers.push("timestamp field is truncated to fewer than 4 bits".to_string());
    }

    let seq_mod = seq.modulus.unwrap_or_else(|| {
        let low = machine.map_or(ts.shift, |m| m.shift);
        if low <= 30 { 1i64 << low } else { 0 }
    });
    let seq_bits = match pow2_bits(seq_mod) {
        Some(b) => b,
        None => {
            blockers.push(format!("non-power-of-two sequence modulus {seq_mod}"));
            0
        }
    };
    if seq_bits > MAX_SEQUENCE_BITS {
        blockers.push(format!("sequence width ({seq_bits} bits, modulus {seq_mod}) exceeds {MAX_SEQUENCE_BITS}-bit scope bound"));
    }

    let (machine_shift, machine_bits) = if let Some(mt) = machine {
        let mb = mt.modulus.and_then(pow2_bits).or_else(|| ts.shift.checked_sub(mt.shift));
        if mt.shift < seq_bits {
            blockers.push(format!("machine shift ({}) overlaps {seq_bits}-bit sequence field", mt.shift));
        }
        if let Some(bits) = mb
            && ts.shift < mt.shift + bits
        {
            blockers.push(format!("timestamp shift ({}) overlaps machine field ({} + {bits})", ts.shift, mt.shift));
        }
        (Some(mt.shift), mb)
    } else {
        if ts.shift < seq_bits {
            blockers.push(format!("timestamp shift ({}) overlaps {seq_bits}-bit sequence field", ts.shift));
        }
        (None, None)
    };

    Some(InlinePackMatch {
        layout: BitLayout {
            sequence_bits: seq_bits,
            sequence_modulus: seq_mod,
            machine_bits,
            machine_shift,
            timestamp_shift: ts.shift,
            uses_bigint: ts.is_bigint,
            packer_name: None,
        },
        ts_expr: ts.core_expr,
        seq_expr: seq.core_expr,
        machine_expr: machine.map(|m| m.core_expr),
        site_span: expr.span(),
        blockers,
        extra_site: None,
        extra_digest: None,
    })
}

fn unwrap_seq_slot(expr: &Expression<'_>, semantic: &Semantic<'_>) -> Option<(StateSlot, bool)> {
    let e = unwrap_expr(expr);
    if let Expression::UpdateExpression(u) = e
        && u.operator == UpdateOperator::Increment
        && !u.prefix
    {
        let slot = simple_target_to_slot(semantic, &u.argument)?;
        return Some((slot, true));
    }
    if let Some(slot) = expr_to_slot(semantic, e) {
        return Some((slot, false));
    }
    None
}

#[derive(Debug, Clone)]
struct ClockReadInfo {
    var_sym: SymbolId,
    shadowed_intrinsics: Vec<String>,
}

fn extract_clock_read_key(expr: &Expression<'_>, semantic: &Semantic<'_>, shadowed: &mut Vec<String>) -> Option<String> {
    let cur = unwrap_expr(expr);
    // Unwrap `BigInt(...)`
    if let Some((inner, is_shadowed)) = is_bigint_call(cur, semantic) {
        if is_shadowed {
            shadowed.push("shadowed intrinsic `BigInt` on clock read".to_string());
        }
        return extract_clock_read_key(inner, semantic, shadowed);
    }
    // Unwrap `Math.floor(x)` / `Math.trunc(x)`
    if let Expression::CallExpression(c) = cur {
        if let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee)
            && let Expression::Identifier(obj) = unwrap_expr(&m.object)
            && obj.name == "Math"
            && matches!(m.property.name.as_str(), "floor" | "trunc")
            && c.arguments.len() == 1
            && let Some(arg) = c.arguments[0].as_expression()
        {
            if is_intrinsic_shadowed(semantic, obj) {
                shadowed.push("shadowed intrinsic `Math` on clock read".to_string());
            }
            return extract_clock_read_key(arg, semantic, shadowed);
        }
        // `Date.now()`
        if let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee)
            && let Expression::Identifier(obj) = unwrap_expr(&m.object)
            && obj.name == "Date"
            && m.property.name == "now"
        {
            if is_intrinsic_shadowed(semantic, obj) {
                shadowed.push("shadowed intrinsic `Date` on clock read".to_string());
            }
            return Some("Date.now".to_string());
        }
        // `obj.method()` or `this.obj.method()` or `fn()`
        if c.arguments.is_empty() {
            match unwrap_expr(&c.callee) {
                Expression::StaticMemberExpression(m) => {
                    let obj_key = match unwrap_expr(&m.object) {
                        Expression::Identifier(id) => format!("sym:{:?}", ref_symbol(semantic, id)),
                        Expression::StaticMemberExpression(inner)
                            if matches!(unwrap_expr(&inner.object), Expression::ThisExpression(_)) =>
                        {
                            format!("this.{}", inner.property.name)
                        }
                        Expression::PrivateFieldExpression(inner)
                            if matches!(unwrap_expr(&inner.object), Expression::ThisExpression(_)) =>
                        {
                            format!("this.#{}", inner.field.name)
                        }
                        Expression::ThisExpression(_) => "this".to_string(),
                        _ => return None,
                    };
                    return Some(format!("{obj_key}.{}", m.property.name));
                }
                Expression::Identifier(id) => {
                    return Some(format!("call:{:?}", ref_symbol(semantic, id)));
                }
                _ => {}
            }
        }
    }
    None
}

fn find_clock_read_in_body(body: &FunctionBody<'_>, semantic: &Semantic<'_>) -> Option<ClockReadInfo> {
    for stmt in &body.statements {
        let Statement::VariableDeclaration(vd) = stmt else { continue };
        for decl in &vd.declarations {
            let Some(sym) = binding_symbol(&decl.id) else { continue };
            let Some(init) = &decl.init else { continue };
            let mut shadowed = Vec::new();
            if extract_clock_read_key(init, semantic, &mut shadowed).is_some() {
                return Some(ClockReadInfo { var_sym: sym, shadowed_intrinsics: shadowed });
            }
        }
    }
    None
}

fn is_slot_outside_fn(slot: &StateSlot, fn_span: Span, semantic: &Semantic<'_>) -> bool {
    match slot {
        StateSlot::Field(_) => true,
        StateSlot::Local(sym) => {
            let decl_span = semantic.nodes().kind(semantic.scoping().symbol_declaration(*sym)).span();
            decl_span.start < fn_span.start || decl_span.end > fn_span.end
        }
    }
}

fn find_compared_clock_slot(
    stmts: &[Statement<'_>],
    now_sym: SymbolId,
    seq_slot: &StateSlot,
    fn_span: Span,
    semantic: &Semantic<'_>,
) -> Option<StateSlot> {
    for stmt in stmts {
        if let Some(slot) = find_compared_clock_slot_in_stmt(stmt, now_sym, seq_slot, fn_span, semantic) {
            return Some(slot);
        }
    }
    None
}

fn find_compared_clock_slot_in_stmt(
    stmt: &Statement<'_>,
    now_sym: SymbolId,
    seq_slot: &StateSlot,
    fn_span: Span,
    semantic: &Semantic<'_>,
) -> Option<StateSlot> {
    match stmt {
        Statement::IfStatement(i) => {
            if let Some(slot) = find_compared_slot_in_expr(&i.test, now_sym, seq_slot, fn_span, semantic) {
                return Some(slot);
            }
            if let Some(slot) = find_compared_clock_slot_in_stmt(&i.consequent, now_sym, seq_slot, fn_span, semantic) {
                return Some(slot);
            }
            i.alternate.as_ref().and_then(|a| find_compared_clock_slot_in_stmt(a, now_sym, seq_slot, fn_span, semantic))
        }
        Statement::BlockStatement(b) => find_compared_clock_slot(&b.body, now_sym, seq_slot, fn_span, semantic),
        _ => None,
    }
}

fn find_compared_slot_in_expr(
    expr: &Expression<'_>,
    now_sym: SymbolId,
    seq_slot: &StateSlot,
    fn_span: Span,
    semantic: &Semantic<'_>,
) -> Option<StateSlot> {
    if let Expression::BinaryExpression(b) = unwrap_expr(expr)
        && matches!(
            b.operator,
            BinaryOperator::LessThan
                | BinaryOperator::LessEqualThan
                | BinaryOperator::GreaterThan
                | BinaryOperator::GreaterEqualThan
                | BinaryOperator::StrictEquality
                | BinaryOperator::Equality
                | BinaryOperator::StrictInequality
                | BinaryOperator::Inequality
        )
    {
        let l_is_now = matches!(unwrap_expr(&b.left), Expression::Identifier(id) if ref_symbol(semantic, id) == Some(now_sym));
        let r_is_now = matches!(unwrap_expr(&b.right), Expression::Identifier(id) if ref_symbol(semantic, id) == Some(now_sym));
        if l_is_now
            && let Some(slot) = expr_to_slot(semantic, &b.right)
            && &slot != seq_slot
            && is_slot_outside_fn(&slot, fn_span, semantic)
        {
            return Some(slot);
        }
        if r_is_now
            && let Some(slot) = expr_to_slot(semantic, &b.left)
            && &slot != seq_slot
            && is_slot_outside_fn(&slot, fn_span, semantic)
        {
            return Some(slot);
        }
    }
    None
}

// ---------------------------------------------------------------------------
// State Initialization & Ownership / Blocker Checks
// ---------------------------------------------------------------------------

fn inspect_state_init(
    slot: &StateSlot,
    owner: &FnOwnerContext<'_>,
    ctx: &FileCtx<'_>,
) -> (Option<ConstInt>, Option<String>, Option<Span>, Vec<String>) {
    let mut shadowed = Vec::new();
    match slot {
        StateSlot::Local(sym) => {
            let decl_node = ctx.semantic.scoping().symbol_declaration(*sym);
            let kind = ctx.semantic.nodes().kind(decl_node);
            if let AstKind::VariableDeclarator(vd) = kind
                && let Some(init) = &vd.init
            {
                let c = eval_const_int(init, ctx.semantic, ctx.env, 0);
                let clk = extract_clock_read_key(init, ctx.semantic, &mut shadowed);
                return (c, clk, Some(vd.span), shadowed);
            }
            (None, None, Some(kind.span()), shadowed)
        }
        StateSlot::Field(name) => {
            let Some(class) = owner.class_node else { return (None, None, None, shadowed) };
            let mut found_const = None;
            let mut found_clk = None;
            let mut found_span = None;
            for elem in &class.body.body {
                match elem {
                    ClassElement::PropertyDefinition(p) if property_key_name(&p.key).as_deref() == Some(name.as_str()) => {
                        found_span = Some(p.span);
                        if let Some(val) = &p.value {
                            found_const = eval_const_int(val, ctx.semantic, ctx.env, 0);
                            found_clk = extract_clock_read_key(val, ctx.semantic, &mut shadowed);
                        }
                    }
                    ClassElement::MethodDefinition(m) if m.kind == MethodDefinitionKind::Constructor => {
                        if let Some(body) = &m.value.body {
                            for stmt in &body.statements {
                                if let Statement::ExpressionStatement(es) = stmt
                                    && let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
                                    && a.operator == AssignmentOperator::Assign
                                    && target_to_slot(ctx.semantic, &a.left).as_ref() == Some(slot)
                                {
                                    found_span.get_or_insert(a.span);
                                    if let Some(c) = eval_const_int(&a.right, ctx.semantic, ctx.env, 0) {
                                        found_const = Some(c);
                                    }
                                    if let Some(clk) = extract_clock_read_key(&a.right, ctx.semantic, &mut shadowed) {
                                        found_clk = Some(clk);
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            (found_const, found_clk, found_span, shadowed)
        }
    }
}

fn has_external_write(slot: &StateSlot, fn_span: Span, owner: &FnOwnerContext<'_>, semantic: &Semantic<'_>) -> bool {
    match slot {
        StateSlot::Local(sym) => {
            let decl_span = semantic.nodes().kind(semantic.scoping().symbol_declaration(*sym)).span();
            for r in semantic.scoping().get_resolved_references(*sym) {
                if !r.is_write() {
                    continue;
                }
                let r_span = semantic.nodes().kind(r.node_id()).span();
                let inside_fn = r_span.start >= fn_span.start && r_span.end <= fn_span.end;
                let inside_decl = r_span.start >= decl_span.start && r_span.end <= decl_span.end;
                if !inside_fn && !inside_decl {
                    return true;
                }
            }
            false
        }
        StateSlot::Field(_) => {
            let Some(class) = owner.class_node else { return false };
            for elem in &class.body.body {
                if let ClassElement::MethodDefinition(m) = elem
                    && m.kind != MethodDefinitionKind::Constructor
                    && (m.span.end <= fn_span.start || m.span.start >= fn_span.end)
                    && let Some(body) = &m.value.body
                    && body_writes_slot(&body.statements, slot, semantic)
                {
                    return true;
                }
            }
            false
        }
    }
}

fn body_writes_slot(stmts: &[Statement<'_>], slot: &StateSlot, semantic: &Semantic<'_>) -> bool {
    stmts.iter().any(|s| stmt_writes_slot(s, slot, semantic))
}

fn stmt_writes_slot(stmt: &Statement<'_>, slot: &StateSlot, semantic: &Semantic<'_>) -> bool {
    match stmt {
        Statement::ExpressionStatement(es) => expr_writes_slot(&es.expression, slot, semantic),
        Statement::BlockStatement(b) => body_writes_slot(&b.body, slot, semantic),
        Statement::IfStatement(i) => {
            expr_writes_slot(&i.test, slot, semantic)
                || stmt_writes_slot(&i.consequent, slot, semantic)
                || i.alternate.as_ref().is_some_and(|a| stmt_writes_slot(a, slot, semantic))
        }
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|e| expr_writes_slot(e, slot, semantic)),
        Statement::WhileStatement(w) => expr_writes_slot(&w.test, slot, semantic) || stmt_writes_slot(&w.body, slot, semantic),
        Statement::ForStatement(f) => stmt_writes_slot(&f.body, slot, semantic),
        Statement::TryStatement(t) => {
            body_writes_slot(&t.block.body, slot, semantic)
                || t.handler.as_ref().is_some_and(|h| body_writes_slot(&h.body.body, slot, semantic))
                || t.finalizer.as_ref().is_some_and(|f| body_writes_slot(&f.body, slot, semantic))
        }
        Statement::VariableDeclaration(vd) => {
            vd.declarations.iter().any(|d| d.init.as_ref().is_some_and(|e| expr_writes_slot(e, slot, semantic)))
        }
        _ => false,
    }
}

fn expr_writes_slot(expr: &Expression<'_>, slot: &StateSlot, semantic: &Semantic<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::AssignmentExpression(a) => {
            target_to_slot(semantic, &a.left).as_ref() == Some(slot) || expr_writes_slot(&a.right, slot, semantic)
        }
        Expression::UpdateExpression(u) => simple_target_to_slot(semantic, &u.argument).as_ref() == Some(slot),
        Expression::CallExpression(c) => {
            expr_writes_slot(&c.callee, slot, semantic)
                || c.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_writes_slot(e, slot, semantic)))
        }
        Expression::BinaryExpression(b) => expr_writes_slot(&b.left, slot, semantic) || expr_writes_slot(&b.right, slot, semantic),
        Expression::LogicalExpression(l) => expr_writes_slot(&l.left, slot, semantic) || expr_writes_slot(&l.right, slot, semantic),
        Expression::ConditionalExpression(c) => {
            expr_writes_slot(&c.test, slot, semantic)
                || expr_writes_slot(&c.consequent, slot, semantic)
                || expr_writes_slot(&c.alternate, slot, semantic)
        }
        Expression::ObjectExpression(o) => o.properties.iter().any(|p| match p {
            ObjectPropertyKind::ObjectProperty(op) => expr_writes_slot(&op.value, slot, semantic),
            ObjectPropertyKind::MethodProperty(m) => m.value.body.as_ref().is_some_and(|b| body_writes_slot(&b.statements, slot, semantic)),
            ObjectPropertyKind::SpreadProperty(sp) => expr_writes_slot(&sp.argument, slot, semantic),
        }),
        Expression::SequenceExpression(s) => s.expressions.iter().any(|e| expr_writes_slot(e, slot, semantic)),
        _ => false,
    }
}

fn is_dynamic_machine_expr(expr: &Expression<'_>, body: &FunctionBody<'_>, fn_span: Span, semantic: &Semantic<'_>) -> bool {
    let e = unwrap_expr(expr);
    match e {
        Expression::NumericLiteral(_) | Expression::BigIntLiteral(_) => false,
        Expression::CallExpression(_) | Expression::UpdateExpression(_) => true,
        _ => {
            if let Some(slot) = expr_to_slot(semantic, e) {
                match &slot {
                    StateSlot::Local(sym) => {
                        // Local declared INSIDE `next()` (e.g. `const w = getWorker()`) or reassigned inside `next()`.
                        let decl_span = semantic.nodes().kind(semantic.scoping().symbol_declaration(*sym)).span();
                        let declared_inside = decl_span.start >= fn_span.start && decl_span.end <= fn_span.end;
                        if declared_inside {
                            return true;
                        }
                        semantic.scoping().get_resolved_references(*sym).any(|r| {
                            if !r.is_write() {
                                return false;
                            }
                            let rs = semantic.nodes().kind(r.node_id()).span();
                            rs.start >= fn_span.start && rs.end <= fn_span.end
                        })
                    }
                    StateSlot::Field(_) => body_writes_slot(&body.statements, &slot, semantic),
                }
            } else {
                true
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 3-Case Symbolic Branch Evaluator
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ClockTest {
    /// Holds for the given ordering(s) between `now` and `clock_slot`.
    Less,
    LessOrEqual,
    Greater,
    GreaterOrEqual,
    Equal,
    NotEqual,
}

impl ClockTest {
    fn eval(self, ord: Ordering) -> bool {
        match self {
            Self::Less => ord == Ordering::Less,
            Self::LessOrEqual => ord != Ordering::Greater,
            Self::Greater => ord == Ordering::Greater,
            Self::GreaterOrEqual => ord != Ordering::Less,
            Self::Equal => ord == Ordering::Equal,
            Self::NotEqual => ord != Ordering::Equal,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SeqTest {
    /// `sequence >= threshold` (covers `>= K` and `> K - 1` and `=== K`).
    AtLeast(i64),
    /// `sequence === 0` (after masked wrap `(sequence + 1) & (M - 1)`).
    EqualsZero,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct BranchEffect {
    eff_ord: Ordering,
    now_clamped_to_clock: bool,
    t_set_to_now: bool,
    t_inc: i64,
    seq_reset: Option<i64>,
    seq_pre_inc: bool,
    seq_masked_mod: Option<i64>,
    carry: Option<CarryPolicy>,
    throws: bool,
    waits: bool,
    unsupported: Option<String>,
    branch_span: Option<Span>,
}

impl BranchEffect {
    fn new(ord: Ordering) -> Self {
        Self {
            eff_ord: ord,
            now_clamped_to_clock: false,
            t_set_to_now: false,
            t_inc: 0,
            seq_reset: None,
            seq_pre_inc: false,
            seq_masked_mod: None,
            carry: None,
            throws: false,
            waits: false,
            unsupported: None,
            branch_span: None,
        }
    }
}

fn parse_clock_test(expr: &Expression<'_>, now_sym: SymbolId, clock_slot: &StateSlot, semantic: &Semantic<'_>) -> Option<ClockTest> {
    let Expression::BinaryExpression(b) = unwrap_expr(expr) else { return None };
    let l_now = matches!(unwrap_expr(&b.left), Expression::Identifier(id) if ref_symbol(semantic, id) == Some(now_sym));
    let r_now = matches!(unwrap_expr(&b.right), Expression::Identifier(id) if ref_symbol(semantic, id) == Some(now_sym));
    let l_clk = expr_to_slot(semantic, &b.left).as_ref() == Some(clock_slot);
    let r_clk = expr_to_slot(semantic, &b.right).as_ref() == Some(clock_slot);

    if l_now && r_clk {
        return match b.operator {
            BinaryOperator::LessThan => Some(ClockTest::Less),
            BinaryOperator::LessEqualThan => Some(ClockTest::LessOrEqual),
            BinaryOperator::GreaterThan => Some(ClockTest::Greater),
            BinaryOperator::GreaterEqualThan => Some(ClockTest::GreaterOrEqual),
            BinaryOperator::StrictEquality | BinaryOperator::Equality => Some(ClockTest::Equal),
            BinaryOperator::StrictInequality | BinaryOperator::Inequality => Some(ClockTest::NotEqual),
            _ => None,
        };
    }
    if l_clk && r_now {
        return match b.operator {
            BinaryOperator::GreaterThan => Some(ClockTest::Less),
            BinaryOperator::GreaterEqualThan => Some(ClockTest::LessOrEqual),
            BinaryOperator::LessThan => Some(ClockTest::Greater),
            BinaryOperator::LessEqualThan => Some(ClockTest::GreaterOrEqual),
            BinaryOperator::StrictEquality | BinaryOperator::Equality => Some(ClockTest::Equal),
            BinaryOperator::StrictInequality | BinaryOperator::Inequality => Some(ClockTest::NotEqual),
            _ => None,
        };
    }
    None
}

fn parse_seq_test(expr: &Expression<'_>, seq_slot: &StateSlot, semantic: &Semantic<'_>, env: &ConstEnv) -> Option<SeqTest> {
    let Expression::BinaryExpression(b) = unwrap_expr(expr) else { return None };
    let l_seq = expr_to_slot(semantic, &b.left).as_ref() == Some(seq_slot);
    let r_seq = expr_to_slot(semantic, &b.right).as_ref() == Some(seq_slot);

    if l_seq && let Some(c) = eval_const_int(&b.right, semantic, env, 0) {
        return match b.operator {
            BinaryOperator::GreaterEqualThan => Some(SeqTest::AtLeast(c.value)),
            BinaryOperator::GreaterThan => Some(SeqTest::AtLeast(c.value.checked_add(1)?)),
            BinaryOperator::StrictEquality | BinaryOperator::Equality if c.value == 0 => Some(SeqTest::EqualsZero),
            BinaryOperator::StrictEquality | BinaryOperator::Equality if c.value > 0 => Some(SeqTest::AtLeast(c.value)),
            _ => None,
        };
    }
    if r_seq && let Some(c) = eval_const_int(&b.left, semantic, env, 0) {
        return match b.operator {
            BinaryOperator::LessEqualThan => Some(SeqTest::AtLeast(c.value)),
            BinaryOperator::LessThan => Some(SeqTest::AtLeast(c.value.checked_add(1)?)),
            BinaryOperator::StrictEquality | BinaryOperator::Equality if c.value == 0 => Some(SeqTest::EqualsZero),
            BinaryOperator::StrictEquality | BinaryOperator::Equality if c.value > 0 => Some(SeqTest::AtLeast(c.value)),
            _ => None,
        };
    }
    None
}

fn eval_stmts_symbolic(
    stmts: &[Statement<'_>],
    now_sym: SymbolId,
    clock_slot: &StateSlot,
    seq_slot: &StateSlot,
    ctx: &FileCtx<'_>,
    eff: &mut BranchEffect,
) {
    for stmt in stmts {
        if eff.throws || eff.waits || eff.unsupported.is_some() {
            return;
        }
        match stmt {
            Statement::ReturnStatement(_) => return,
            Statement::VariableDeclaration(vd) => {
                // Handle `let now = Math.max(rawNow, clock_slot)` or `if` setup; skip simple clock read init.
                for d in &vd.declarations {
                    if binding_symbol(&d.id) == Some(now_sym)
                        && let Some(init) = &d.init
                        && is_math_max_with_slot(init, clock_slot, ctx.semantic)
                        && eff.eff_ord == Ordering::Less
                    {
                        eff.eff_ord = Ordering::Equal;
                        eff.now_clamped_to_clock = true;
                    }
                }
            }
            Statement::BlockStatement(b) => {
                eval_stmts_symbolic(&b.body, now_sym, clock_slot, seq_slot, ctx, eff);
            }
            Statement::ThrowStatement(_) => {
                eff.throws = true;
                return;
            }
            Statement::WhileStatement(w) => {
                if parse_clock_test(&w.test, now_sym, clock_slot, ctx.semantic).is_some_and(|t| t.eval(eff.eff_ord)) {
                    eff.waits = true;
                    return;
                }
            }
            Statement::IfStatement(i) => {
                if eff.branch_span.is_none() {
                    eff.branch_span = Some(i.span);
                }
                if let Some(clk_test) = parse_clock_test(&i.test, now_sym, clock_slot, ctx.semantic) {
                    if clk_test.eval(eff.eff_ord) {
                        eval_stmts_symbolic(std::slice::from_ref(&i.consequent), now_sym, clock_slot, seq_slot, ctx, eff);
                    } else if let Some(alt) = &i.alternate {
                        eval_stmts_symbolic(std::slice::from_ref(alt), now_sym, clock_slot, seq_slot, ctx, eff);
                    }
                } else if let Some(seq_test) = parse_seq_test(&i.test, seq_slot, ctx.semantic, ctx.env) {
                    let mut body_eff = BranchEffect::new(eff.eff_ord);
                    eval_stmts_symbolic(std::slice::from_ref(&i.consequent), now_sym, clock_slot, seq_slot, ctx, &mut body_eff);
                    if body_eff.unsupported.is_some() {
                        eff.unsupported = body_eff.unsupported;
                        return;
                    }
                    if body_eff.throws {
                        eff.throws = true;
                        return;
                    }
                    if body_eff.waits {
                        eff.waits = true;
                        return;
                    }
                    let delta = body_eff.t_inc;
                    if delta > 0 {
                        match seq_test {
                            SeqTest::AtLeast(threshold) => {
                                let reset_to = body_eff.seq_reset.unwrap_or(0);
                                eff.carry = Some(CarryPolicy::Threshold { threshold, advance_delta: delta, reset_to });
                            }
                            SeqTest::EqualsZero if eff.seq_masked_mod.is_some() => {
                                eff.carry = Some(CarryPolicy::MaskedWrapZero { advance_delta: delta });
                            }
                            _ => {
                                eff.unsupported = Some("unrecognized sequence exhaustion condition".to_string());
                            }
                        }
                    } else {
                        eff.unsupported = Some("sequence exhaustion branch does not advance logical timestamp".to_string());
                    }
                } else if stmt_writes_slot(&i.consequent, clock_slot, ctx.semantic)
                    || i.alternate.as_ref().is_some_and(|a| stmt_writes_slot(a, clock_slot, ctx.semantic))
                {
                    eff.unsupported = Some("unrecognized branch guard mutating logical timestamp".to_string());
                }
            }
            Statement::ExpressionStatement(es) => {
                eval_expr_stmt_symbolic(&es.expression, now_sym, clock_slot, seq_slot, ctx, eff);
            }
            _ => {}
        }
    }
}

fn is_math_max_with_slot(expr: &Expression<'_>, clock_slot: &StateSlot, semantic: &Semantic<'_>) -> bool {
    let Expression::CallExpression(c) = unwrap_expr(expr) else { return false };
    let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee) else { return false };
    let Expression::Identifier(obj) = unwrap_expr(&m.object) else { return false };
    obj.name == "Math"
        && m.property.name == "max"
        && c.arguments.iter().any(|a| a.as_expression().and_then(|e| expr_to_slot(semantic, e)).as_ref() == Some(clock_slot))
}

fn eval_expr_stmt_symbolic(
    expr: &Expression<'_>,
    now_sym: SymbolId,
    clock_slot: &StateSlot,
    seq_slot: &StateSlot,
    ctx: &FileCtx<'_>,
    eff: &mut BranchEffect,
) {
    match unwrap_expr(expr) {
        Expression::UpdateExpression(u) if u.operator == UpdateOperator::Increment => {
            let Some(slot) = simple_target_to_slot(ctx.semantic, &u.argument) else { return };
            if &slot == clock_slot {
                eff.t_inc += 1;
            } else if &slot == seq_slot {
                eff.seq_pre_inc = true;
            }
        }
        Expression::AssignmentExpression(a) => {
            // `now = clock_slot`
            if let Some(StateSlot::Local(sym)) = target_to_slot(ctx.semantic, &a.left)
                && sym == now_sym
                && a.operator == AssignmentOperator::Assign
            {
                if expr_to_slot(ctx.semantic, &a.right).as_ref() == Some(clock_slot) {
                    if eff.eff_ord == Ordering::Less {
                        eff.eff_ord = Ordering::Equal;
                        eff.now_clamped_to_clock = true;
                    }
                    return;
                }
                if is_math_max_with_slot(&a.right, clock_slot, ctx.semantic) && eff.eff_ord == Ordering::Less {
                    eff.eff_ord = Ordering::Equal;
                    eff.now_clamped_to_clock = true;
                    return;
                }
            }
            let Some(slot) = target_to_slot(ctx.semantic, &a.left) else { return };
            if &slot == clock_slot {
                match a.operator {
                    AssignmentOperator::Assign => {
                        if matches!(unwrap_expr(&a.right), Expression::Identifier(id) if ref_symbol(ctx.semantic, id) == Some(now_sym)) {
                            eff.t_set_to_now = true;
                        } else if let Expression::BinaryExpression(b) = unwrap_expr(&a.right)
                            && b.operator == BinaryOperator::Addition
                            && expr_to_slot(ctx.semantic, &b.left).as_ref() == Some(clock_slot)
                            && let Some(c) = eval_const_int(&b.right, ctx.semantic, ctx.env, 0)
                        {
                            eff.t_inc += c.value;
                        } else {
                            eff.unsupported = Some("unsupported logical timestamp assignment".to_string());
                        }
                    }
                    AssignmentOperator::Addition => {
                        if let Some(c) = eval_const_int(&a.right, ctx.semantic, ctx.env, 0) {
                            eff.t_inc += c.value;
                        } else {
                            eff.unsupported = Some("non-constant logical timestamp increment".to_string());
                        }
                    }
                    _ => {
                        eff.unsupported = Some("unsupported logical timestamp mutation".to_string());
                    }
                }
            } else if &slot == seq_slot {
                match a.operator {
                    AssignmentOperator::Assign => {
                        if let Some(c) = eval_const_int(&a.right, ctx.semantic, ctx.env, 0) {
                            eff.seq_reset = Some(c.value);
                        } else if let Some(masked_mod) = parse_masked_seq_inc(&a.right, seq_slot, ctx.semantic, ctx.env) {
                            eff.seq_pre_inc = true;
                            eff.seq_masked_mod = masked_mod;
                        } else {
                            eff.unsupported = Some("unsupported sequence counter assignment".to_string());
                        }
                    }
                    AssignmentOperator::Addition => {
                        if let Some(c) = eval_const_int(&a.right, ctx.semantic, ctx.env, 0)
                            && c.value == 1
                        {
                            eff.seq_pre_inc = true;
                        } else {
                            eff.unsupported = Some("non-unit sequence increment".to_string());
                        }
                    }
                    _ => {
                        eff.unsupported = Some("unsupported sequence counter mutation".to_string());
                    }
                }
            }
        }
        _ => {}
    }
}

/// Recognizes `(seq + 1) & mask` -> `Some(Some(mask + 1))`, `(seq + 1) % M` -> `Some(Some(M))`, or `seq + 1` -> `Some(None)`.
fn parse_masked_seq_inc(expr: &Expression<'_>, seq_slot: &StateSlot, semantic: &Semantic<'_>, env: &ConstEnv) -> Option<Option<i64>> {
    let e = unwrap_expr(expr);
    if let Expression::BinaryExpression(b) = e {
        if b.operator == BinaryOperator::BitwiseAnd
            && let Some(c) = eval_const_int(&b.right, semantic, env, 0)
            && c.value > 0
            && is_seq_plus_one(&b.left, seq_slot, semantic, env)
        {
            return Some(Some(c.value.checked_add(1)?));
        }
        if b.operator == BinaryOperator::Remainder
            && let Some(c) = eval_const_int(&b.right, semantic, env, 0)
            && c.value > 0
            && is_seq_plus_one(&b.left, seq_slot, semantic, env)
        {
            return Some(Some(c.value));
        }
        if is_seq_plus_one(e, seq_slot, semantic, env) {
            return Some(None);
        }
    }
    None
}

fn is_seq_plus_one(expr: &Expression<'_>, seq_slot: &StateSlot, semantic: &Semantic<'_>, env: &ConstEnv) -> bool {
    let Expression::BinaryExpression(b) = unwrap_expr(expr) else { return false };
    b.operator == BinaryOperator::Addition
        && ((expr_to_slot(semantic, &b.left).as_ref() == Some(seq_slot)
            && eval_const_int(&b.right, semantic, env, 0).is_some_and(|c| c.value == 1))
            || (expr_to_slot(semantic, &b.right).as_ref() == Some(seq_slot)
                && eval_const_int(&b.left, semantic, env, 0).is_some_and(|c| c.value == 1)))
}

// ---------------------------------------------------------------------------
// Assemble `LogicalClockGeneratorIr` for One Generator Body
// ---------------------------------------------------------------------------

fn analyze_generator_body<'a>(
    name: &str,
    fn_span: Span,
    body: &'a FunctionBody<'a>,
    ctx: &FileCtx<'a>,
    owner: &FnOwnerContext<'a>,
) -> Option<LogicalClockGeneratorIr> {
    let pack = find_pack_emission(body, ctx)?;
    let (seq_slot, seq_post_inc_in_pack) = unwrap_seq_slot(pack.seq_expr, ctx.semantic)?;
    if !is_slot_outside_fn(&seq_slot, fn_span, ctx.semantic) {
        return None;
    }

    let clock_read = find_clock_read_in_body(body, ctx.semantic)?;

    // Determine `clock_slot`: either directly passed to packer or compared against `now_var`.
    let ts_direct_slot = expr_to_slot(ctx.semantic, pack.ts_expr);
    let (clock_slot, ts_passed_as_now) = match ts_direct_slot {
        Some(slot) if slot != seq_slot && is_slot_outside_fn(&slot, fn_span, ctx.semantic) => (slot, false),
        Some(StateSlot::Local(sym)) if sym == clock_read.var_sym => {
            let slot = find_compared_clock_slot(&body.statements, clock_read.var_sym, &seq_slot, fn_span, ctx.semantic)?;
            (slot, true)
        }
        _ => return None,
    };

    let mut blockers = pack.blockers;
    blockers.extend(clock_read.shadowed_intrinsics);

    // Inspect initializers of `seq_slot` and `clock_slot`.
    let (seq_init_const, _, seq_init_span, seq_shadowed) = inspect_state_init(&seq_slot, owner, ctx);
    let (clk_init_const, clk_init_read, clk_init_span, clk_shadowed) = inspect_state_init(&clock_slot, owner, ctx);
    blockers.extend(seq_shadowed);
    blockers.extend(clk_shadowed);

    let initial_sequence = match seq_init_const {
        Some(c) => c.value,
        None => {
            blockers.push("sequence counter initial value could not be resolved to an integer constant".to_string());
            0
        }
    };

    let initial_clock = if clk_init_read.is_some() {
        InitialClockKind::FromClockRead
    } else if clk_init_const.is_some_and(|c| c.value <= 0) {
        InitialClockKind::SentinelBeforeFirstCall
    } else {
        blockers.push("logical timestamp initial value could not be resolved to a clock read or sentinel".to_string());
        InitialClockKind::FromClockRead
    };

    // Ownership checks: external resets & dynamic machine reassignment.
    if has_external_write(&seq_slot, fn_span, owner, ctx.semantic) || has_external_write(&clock_slot, fn_span, owner, ctx.semantic) {
        blockers.push("external write/reset mutates logical clock or sequence state outside generator step".to_string());
    }
    if let Some(m_expr) = pack.machine_expr
        && is_dynamic_machine_expr(m_expr, body, fn_span, ctx.semantic)
    {
        blockers.push("machine/worker field is dynamically computed or reassigned inside generator step".to_string());
    }

    // Symbolically evaluate the branch structure under `Less`, `Equal`, `Greater`.
    let mut eff_less = BranchEffect::new(Ordering::Less);
    let mut eff_eq = BranchEffect::new(Ordering::Equal);
    let mut eff_gt = BranchEffect::new(Ordering::Greater);
    eval_stmts_symbolic(&body.statements, clock_read.var_sym, &clock_slot, &seq_slot, ctx, &mut eff_less);
    eval_stmts_symbolic(&body.statements, clock_read.var_sym, &clock_slot, &seq_slot, ctx, &mut eff_eq);
    eval_stmts_symbolic(&body.statements, clock_read.var_sym, &clock_slot, &seq_slot, ctx, &mut eff_gt);

    for e in [&eff_less, &eff_eq, &eff_gt] {
        if let Some(reason) = &e.unsupported {
            blockers.push(reason.clone());
        }
    }

    // If the packer receives `now` directly (not `clock_slot`), verify `now` is clamped on `Less`.
    if ts_passed_as_now && !eff_less.now_clamped_to_clock && !eff_less.throws && !eff_less.waits && !eff_less.t_set_to_now {
        blockers.push("packer receives unclamped raw clock reading on backward branch".to_string());
    }

    // Determine forward action.
    let forward_action = if eff_gt.t_set_to_now {
        match eff_gt.seq_reset {
            Some(reset_to) => ForwardAction::ResetSequence { reset_to },
            None => ForwardAction::KeepSequence,
        }
    } else {
        blockers.push("advancing clock branch (`now > t`) does not update logical timestamp".to_string());
        ForwardAction::ResetSequence { reset_to: 0 }
    };

    // Determine carry policy (from `Equal` branch).
    let carry_policy = eff_eq.carry.unwrap_or(CarryPolicy::None);

    // Determine backward action (from `Less` branch).
    let backward_action = if eff_less.throws {
        BackwardAction::ThrowError
    } else if eff_less.waits {
        BackwardAction::WaitSpin
    } else if eff_less.t_set_to_now {
        BackwardAction::ResetClockBackward
    } else if eff_less.carry.is_some() {
        if eff_less.carry != eff_eq.carry {
            blockers.push("backward clock carry policy differs from same-tick carry policy".to_string());
        }
        BackwardAction::CheckCarry
    } else {
        BackwardAction::ClampSkipCarry
    };

    // Determine increment timing.
    let increment_timing = if seq_post_inc_in_pack {
        IncrementTiming::PostEmit
    } else if eff_gt.seq_pre_inc && eff_eq.seq_pre_inc {
        IncrementTiming::PreEmitBeforeBranch
    } else if eff_eq.seq_pre_inc {
        IncrementTiming::PreEmitInBranch
    } else if has_post_pack_seq_inc(body, pack.site_span, &seq_slot, ctx.semantic, ctx.env) {
        IncrementTiming::PostEmit
    } else {
        blockers.push("sequence counter increment timing could not be determined".to_string());
        IncrementTiming::PostEmit
    };

    // If sequence modulus came from masked wrap in the generator (e.g. `(seq + 1) & 4095`), verify consistency.
    let mut layout = pack.layout;
    if let Some(m) = eff_eq.seq_masked_mod
        && let Some(bits) = pow2_bits(m)
        && bits <= MAX_SEQUENCE_BITS
        && (layout.sequence_modulus == 0 || layout.sequence_modulus > m)
    {
        layout.sequence_bits = bits;
        layout.sequence_modulus = m;
    }

    // Deduplicate blockers in deterministic order.
    let mut seen = BTreeSet::new();
    blockers.retain(|b| seen.insert(b.clone()));

    // Assemble evidence sites: primary site at the clock branch (or generator step), then pack layout and state.
    let mut sites = Vec::new();
    let primary_span = eff_less.branch_span.or(eff_eq.branch_span).unwrap_or(fn_span);
    sites.push(make_site(ctx.path, ctx.text, ctx.lines, primary_span, format!("logical-clock branch in `{name}`")));
    sites.push(make_site(ctx.path, ctx.text, ctx.lines, pack.site_span, "bit-packed ID emission"));
    if let Some(extra) = pack.extra_site {
        sites.push(extra);
    }
    if let Some(span) = clk_init_span.or(seq_init_span) {
        sites.push(make_site(ctx.path, ctx.text, ctx.lines, span, "generator clock/sequence state"));
    }

    let mut source_digests = vec![(ctx.path.to_string(), ctx.digest.to_string())];
    if let Some(extra_digest) = pack.extra_digest {
        source_digests.push(extra_digest);
    }

    Some(LogicalClockGeneratorIr {
        path: ctx.path.to_string(),
        generator_name: name.to_string(),
        source_digests,
        layout,
        initial_sequence,
        initial_clock,
        backward_action,
        forward_action,
        carry_policy,
        increment_timing,
        sites,
        unknown_reasons: blockers,
    })
}

fn has_post_pack_seq_inc(body: &FunctionBody<'_>, pack_span: Span, seq_slot: &StateSlot, semantic: &Semantic<'_>, env: &ConstEnv) -> bool {
    for stmt in &body.statements {
        if stmt.span().start < pack_span.end {
            continue;
        }
        if let Statement::ExpressionStatement(es) = stmt {
            match unwrap_expr(&es.expression) {
                Expression::UpdateExpression(u)
                    if u.operator == UpdateOperator::Increment
                        && simple_target_to_slot(semantic, &u.argument).as_ref() == Some(seq_slot) =>
                {
                    return true;
                }
                Expression::AssignmentExpression(a)
                    if a.operator == AssignmentOperator::Addition
                        && target_to_slot(semantic, &a.left).as_ref() == Some(seq_slot)
                        && eval_const_int(&a.right, semantic, env, 0).is_some_and(|c| c.value == 1) =>
                {
                    return true;
                }
                _ => {}
            }
        }
    }
    false
}
