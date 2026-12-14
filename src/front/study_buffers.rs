//! Front-end AST & semantic extractor for hidden backing-buffer retention sites (`--study buffers`).
//! Keeps all Oxc parser and semantic inspection strictly inside `src/front/`.

use super::fingerprint;
use super::local::{self, LineIndex};
use crate::model::{FileKind, Program};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrayExpressionElement, ArrowFunctionBody, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, ChainElement,
    Class, ClassElement, Expression, FormalParameter, FormalParameters, ObjectPropertyKind, Statement, TSType, TSTypeName,
    VariableDeclarator,
};
use oxc_parser::Parser;
use oxc_semantic::{NodeId, Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, SourceType, Span};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

const BUFFER_KEYWORDS: &[&str] = &[
    "subarray",
    "Uint8Array",
    "Int8Array",
    "Uint8ClampedArray",
    "Int16Array",
    "Uint16Array",
    "Int32Array",
    "Uint32Array",
    "Float32Array",
    "Float64Array",
    "BigInt64Array",
    "BigUint64Array",
    "DataView",
    "ArrayBuffer",
    "Buffer",
];

const TYPED_ARRAY_NAMES: &[&str] = &[
    "Uint8Array",
    "Int8Array",
    "Uint8ClampedArray",
    "Int16Array",
    "Uint16Array",
    "Int32Array",
    "Uint32Array",
    "Float16Array",
    "Float32Array",
    "Float64Array",
    "BigInt64Array",
    "BigUint64Array",
    "DataView",
    "ArrayBufferView",
];

const PUSH_METHOD_NAMES: &[&str] = &["push", "unshift", "enqueue", "add", "append"];

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum BufferType {
    NodeBuffer,
    TypedArray,
    ArrayBuffer,
    UnknownBinary,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ViewOp {
    Subarray,
    NodeBufferSlice,
    TypedArrayOverArrayBuffer,
    BufferFromArrayBuffer,
}

impl ViewOp {
    pub fn label(self) -> &'static str {
        match self {
            Self::Subarray => "TypedArray.subarray() zero-copy view",
            Self::NodeBufferSlice => "Buffer.prototype.slice() zero-copy view",
            Self::TypedArrayOverArrayBuffer => "new TypedArray(buf.buffer, ...) zero-copy view",
            Self::BufferFromArrayBuffer => "Buffer.from(buf.buffer, ...) zero-copy view",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CopyOp {
    TypedArrayCopyCtor,
    TypedArraySlice,
    BufferFromCopy,
    AllocAndCopy,
    StructuredClone,
    HelperCopy,
}

impl CopyOp {
    pub fn label(self) -> &'static str {
        match self {
            Self::TypedArrayCopyCtor => "new Uint8Array(view) owned copy",
            Self::TypedArraySlice => "Uint8Array.prototype.slice() owned copy",
            Self::BufferFromCopy => "Buffer.from(view) owned copy",
            Self::AllocAndCopy => "fresh buffer allocation + copy",
            Self::StructuredClone => "structuredClone(view) owned copy",
            Self::HelperCopy => "ownership helper copy",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum EnqueueOwnership {
    ZeroCopyView(ViewOp),
    OwnedCopy(CopyOp),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum QueueTopology {
    /// Sibling queues (keyed Map / indexed array of queues or >=2 queues) share the same chunk store.
    MultiQueueDemux,
    /// Single persistent queue retaining slices from incoming chunks.
    SingleQueue,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum SinkKind {
    QueuePush,
    MapSet,
    ArrayAssign,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SiteAnchor {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BufferRetentionIr {
    pub id_key: String,
    pub path: String,
    pub function_name: String,
    pub queue_name: String,
    pub ownership: EnqueueOwnership,
    pub topology: QueueTopology,
    pub sink_kind: SinkKind,
    pub buffer_type: BufferType,
    pub view_site: Option<SiteAnchor>,
    pub copy_site: Option<SiteAnchor>,
    pub enqueue_site: SiteAnchor,
    pub source_digest: String,
}

// ---------------------------------------------------------------------------
// Cross-file helper summaries (Pass 1)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum HelperSummary {
    View { op: ViewOp, buffer_type: BufferType },
    ViewFields { fields: BTreeMap<String, (ViewOp, BufferType)>, tuple_indices: BTreeMap<usize, (ViewOp, BufferType)> },
    OwnedCopy { op: CopyOp, buffer_type: BufferType },
}

#[derive(Debug, Default)]
struct ProgramIndex {
    helpers_by_name: BTreeMap<String, HelperSummary>,
    map_held_classes: BTreeSet<String>,
}

/// Extracts all candidate persistent buffer-retention sites across production source files.
pub fn extract_program(program: &Program) -> Vec<BufferRetentionIr> {
    let mut index = ProgramIndex::default();

    // Pass 1: gather helper summaries (multi-hop fixed point, up to 3 rounds) and Map-held stream classes across source files.
    for round in 0..3 {
        let before_helpers = index.helpers_by_name.len();
        let known_helpers: Vec<String> = index.helpers_by_name.keys().cloned().collect();
        for file in &program.files {
            if file.kind != FileKind::Source {
                continue;
            }
            let Some(text) = program.snapshot.text(&file.path) else { continue };
            if !might_reference_buffers(text) && (round == 0 || !known_helpers.iter().any(|h| text.contains(h.as_str()))) {
                continue;
            }
            let allocator = Allocator::default();
            let source_type = SourceType::from_path(file.path.as_str()).unwrap_or_default();
            let parsed = Parser::new(&allocator, text, source_type).parse();
            if !parsed.diagnostics.is_empty() {
                continue;
            }
            let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
            collect_program_index(&semantic, &mut index);
        }
        if index.helpers_by_name.len() == before_helpers {
            break;
        }
    }

    // Pass 2: analyze every function/method in candidate files.
    let helper_names: Vec<String> = index.helpers_by_name.keys().cloned().collect();
    let mut results = Vec::new();
    for file in &program.files {
        if file.kind != FileKind::Source {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        if !might_reference_buffers(text) && !helper_names.iter().any(|h| text.contains(h.as_str())) {
            continue;
        }
        let allocator = Allocator::default();
        let source_type = SourceType::from_path(file.path.as_str()).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
        extract_file(file.path.as_str(), text, &semantic, &index, &mut results);
    }

    results.sort_by(|a, b| {
        a.path
            .cmp(&b.path)
            .then_with(|| a.enqueue_site.line.cmp(&b.enqueue_site.line))
            .then_with(|| a.enqueue_site.column.cmp(&b.enqueue_site.column))
            .then_with(|| a.queue_name.cmp(&b.queue_name))
    });
    results
        .dedup_by(|a, b| a.path == b.path && a.enqueue_site.line == b.enqueue_site.line && a.enqueue_site.column == b.enqueue_site.column);
    results
}

fn might_reference_buffers(text: &str) -> bool {
    BUFFER_KEYWORDS.iter().any(|kw| text.contains(kw))
}

// ---------------------------------------------------------------------------
// Pass 1: helper function & Map-held class discovery
// ---------------------------------------------------------------------------

fn collect_program_index(semantic: &Semantic<'_>, index: &mut ProgramIndex) {
    let nodes = semantic.nodes();
    for node in nodes.iter() {
        match node.kind() {
            AstKind::Function(f) => {
                let Some(body) = &f.body else { continue };
                let Some(name) = direct_function_name(semantic, node.id()) else { continue };
                if let Some(summary) = summarize_helper_block(semantic, &f.params, &body.statements, index) {
                    index.helpers_by_name.entry(name).or_insert(summary);
                }
            }
            AstKind::ArrowFunctionExpression(f) => {
                let Some(name) = direct_function_name(semantic, node.id()) else { continue };
                let summary = match &f.body {
                    ArrowFunctionBody::FunctionBody(b) => summarize_helper_block(semantic, &f.params, &b.statements, index),
                    other => other.as_expression().and_then(|e| summarize_helper_expr(semantic, &f.params, e, index)),
                };
                if let Some(summary) = summary {
                    index.helpers_by_name.entry(name).or_insert(summary);
                }
            }
            AstKind::NewExpression(ne) => {
                if expr_ident_name(&ne.callee) == Some("Map")
                    && let Some(type_args) = &ne.type_arguments
                    && let Some(val_ty) = type_args.params.get(1)
                {
                    collect_named_type_refs(val_ty, &mut index.map_held_classes);
                }
            }
            AstKind::PropertyDefinition(prop) => {
                if let Some(ann) = &prop.type_annotation {
                    collect_map_value_classes(&ann.type_annotation, &mut index.map_held_classes);
                }
            }
            AstKind::CallExpression(call) => {
                if let Some((_, "set")) = member_call_parts(&call.callee)
                    && let Some(val) = call.arguments.get(1).and_then(Argument::as_expression)
                    && let Expression::NewExpression(ne) = val.get_inner_expression()
                    && let Some(cls) = expr_ident_name(&ne.callee)
                {
                    index.map_held_classes.insert(cls.to_string());
                }
            }
            _ => {}
        }
    }
}

fn collect_map_value_classes(ty: &TSType<'_>, out: &mut BTreeSet<String>) {
    match ty {
        TSType::TSTypeReference(r) => {
            if matches!(&r.type_name, TSTypeName::IdentifierReference(id) if id.name == "Map")
                && let Some(args) = &r.type_arguments
                && let Some(val_ty) = args.params.get(1)
            {
                collect_named_type_refs(val_ty, out);
            }
        }
        TSType::TSUnionType(u) => {
            for t in &u.types {
                collect_map_value_classes(t, out);
            }
        }
        _ => {}
    }
}

fn collect_named_type_refs(ty: &TSType<'_>, out: &mut BTreeSet<String>) {
    match ty {
        TSType::TSTypeReference(r) => {
            if let TSTypeName::IdentifierReference(id) = &r.type_name {
                out.insert(id.name.to_string());
            }
        }
        TSType::TSUnionType(u) => {
            for t in &u.types {
                collect_named_type_refs(t, out);
            }
        }
        _ => {}
    }
}

fn summarize_helper_block(
    semantic: &Semantic<'_>,
    params: &FormalParameters<'_>,
    statements: &[Statement<'_>],
    index: &ProgramIndex,
) -> Option<HelperSummary> {
    let mut env = LocalEnv::default();
    let mut param_syms = BTreeSet::new();
    for param in &params.items {
        bind_param_types(param, &mut env);
        collect_pattern_symbols(&param.pattern, &mut param_syms);
    }

    let mut returned_copies: Vec<(CopyOp, BufferType)> = Vec::new();
    let mut returned_views: Vec<(ViewOp, BufferType)> = Vec::new();
    let mut returned_fields: BTreeMap<String, (ViewOp, BufferType)> = BTreeMap::new();
    let mut returned_tuple: BTreeMap<usize, (ViewOp, BufferType)> = BTreeMap::new();
    let mut returned_unguarded_param = false;

    for stmt in statements {
        collect_helper_returns(
            semantic,
            stmt,
            &mut env,
            index,
            &param_syms,
            false,
            &mut returned_copies,
            &mut returned_views,
            &mut returned_fields,
            &mut returned_tuple,
            &mut returned_unguarded_param,
        );
    }

    finalize_helper_summary(returned_copies, returned_views, returned_fields, returned_tuple, returned_unguarded_param)
}

fn summarize_helper_expr(
    semantic: &Semantic<'_>,
    params: &FormalParameters<'_>,
    expr: &Expression<'_>,
    index: &ProgramIndex,
) -> Option<HelperSummary> {
    let mut env = LocalEnv::default();
    let mut param_syms = BTreeSet::new();
    for param in &params.items {
        bind_param_types(param, &mut env);
        collect_pattern_symbols(&param.pattern, &mut param_syms);
    }

    let mut returned_copies: Vec<(CopyOp, BufferType)> = Vec::new();
    let mut returned_views: Vec<(ViewOp, BufferType)> = Vec::new();
    let mut returned_fields: BTreeMap<String, (ViewOp, BufferType)> = BTreeMap::new();
    let mut returned_tuple: BTreeMap<usize, (ViewOp, BufferType)> = BTreeMap::new();
    let mut returned_unguarded_param = false;

    record_helper_return_expr(
        semantic,
        expr,
        &env,
        index,
        &param_syms,
        false,
        &mut returned_copies,
        &mut returned_views,
        &mut returned_fields,
        &mut returned_tuple,
        &mut returned_unguarded_param,
    );

    finalize_helper_summary(returned_copies, returned_views, returned_fields, returned_tuple, returned_unguarded_param)
}

fn finalize_helper_summary(
    returned_copies: Vec<(CopyOp, BufferType)>,
    returned_views: Vec<(ViewOp, BufferType)>,
    returned_fields: BTreeMap<String, (ViewOp, BufferType)>,
    returned_tuple: BTreeMap<usize, (ViewOp, BufferType)>,
    returned_unguarded_param: bool,
) -> Option<HelperSummary> {
    if !returned_fields.is_empty() || !returned_tuple.is_empty() {
        return Some(HelperSummary::ViewFields { fields: returned_fields, tuple_indices: returned_tuple });
    }
    if let Some(&(op, bt)) = returned_views.first() {
        return Some(HelperSummary::View { op, buffer_type: bt });
    }
    if let Some(&(op, bt)) = returned_copies.first()
        && !returned_unguarded_param
    {
        return Some(HelperSummary::OwnedCopy { op, buffer_type: bt });
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn collect_helper_returns(
    semantic: &Semantic<'_>,
    stmt: &Statement<'_>,
    env: &mut LocalEnv,
    index: &ProgramIndex,
    param_syms: &BTreeSet<SymbolId>,
    under_whole_buffer_guard: bool,
    returned_copies: &mut Vec<(CopyOp, BufferType)>,
    returned_views: &mut Vec<(ViewOp, BufferType)>,
    returned_fields: &mut BTreeMap<String, (ViewOp, BufferType)>,
    returned_tuple: &mut BTreeMap<usize, (ViewOp, BufferType)>,
    returned_unguarded_param: &mut bool,
) {
    match stmt {
        Statement::VariableDeclaration(decl) => {
            for d in &decl.declarations {
                process_declarator_simple(semantic, d, env, index);
            }
        }
        Statement::ExpressionStatement(es) => {
            process_expr_side_effects_simple(semantic, &es.expression, env, index);
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                collect_helper_returns(
                    semantic,
                    s,
                    env,
                    index,
                    param_syms,
                    under_whole_buffer_guard,
                    returned_copies,
                    returned_views,
                    returned_fields,
                    returned_tuple,
                    returned_unguarded_param,
                );
            }
        }
        Statement::IfStatement(ifs) => {
            let guard = under_whole_buffer_guard || is_whole_buffer_ownership_guard(&ifs.test);
            let mut then_env = env.clone();
            collect_helper_returns(
                semantic,
                &ifs.consequent,
                &mut then_env,
                index,
                param_syms,
                guard,
                returned_copies,
                returned_views,
                returned_fields,
                returned_tuple,
                returned_unguarded_param,
            );
            if let Some(alt) = &ifs.alternate {
                let mut else_env = env.clone();
                collect_helper_returns(
                    semantic,
                    alt,
                    &mut else_env,
                    index,
                    param_syms,
                    under_whole_buffer_guard,
                    returned_copies,
                    returned_views,
                    returned_fields,
                    returned_tuple,
                    returned_unguarded_param,
                );
            }
        }
        Statement::ReturnStatement(ret) => {
            let Some(arg) = &ret.argument else { return };
            record_helper_return_expr(
                semantic,
                arg,
                env,
                index,
                param_syms,
                under_whole_buffer_guard,
                returned_copies,
                returned_views,
                returned_fields,
                returned_tuple,
                returned_unguarded_param,
            );
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn record_helper_return_expr(
    semantic: &Semantic<'_>,
    expr: &Expression<'_>,
    env: &LocalEnv,
    index: &ProgramIndex,
    param_syms: &BTreeSet<SymbolId>,
    under_whole_buffer_guard: bool,
    returned_copies: &mut Vec<(CopyOp, BufferType)>,
    returned_views: &mut Vec<(ViewOp, BufferType)>,
    returned_fields: &mut BTreeMap<String, (ViewOp, BufferType)>,
    returned_tuple: &mut BTreeMap<usize, (ViewOp, BufferType)>,
    returned_unguarded_param: &mut bool,
) {
    let inner = unwrap_expr(expr);
    if let Expression::ObjectExpression(obj) = inner {
        for prop in &obj.properties {
            let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
            let Some(k) = local::key_name(&p.key) else { continue };
            if let Some(val) = eval_expr(semantic, &p.value, env, index, None)
                && let Some(EnqueueOwnership::ZeroCopyView(op)) = val.ownership
            {
                returned_fields.insert(k.to_string(), (op, val.buffer_type));
            }
        }
        return;
    }
    if let Expression::ArrayExpression(arr) = inner {
        for (idx, elem) in arr.elements.iter().enumerate() {
            let Some(e) = elem.as_expression() else { continue };
            if let Some(val) = eval_expr(semantic, e, env, index, None)
                && let Some(EnqueueOwnership::ZeroCopyView(op)) = val.ownership
            {
                returned_tuple.insert(idx, (op, val.buffer_type));
            }
        }
        return;
    }
    if let Some(val) = eval_expr(semantic, inner, env, index, None) {
        for (k, fv) in &val.compound_fields {
            if let Some(EnqueueOwnership::ZeroCopyView(op)) = fv.ownership {
                returned_fields.insert(k.clone(), (op, fv.buffer_type));
            }
        }
        for (&idx, tv) in &val.compound_tuple {
            if let Some(EnqueueOwnership::ZeroCopyView(op)) = tv.ownership {
                returned_tuple.insert(idx, (op, tv.buffer_type));
            }
        }
        match val.ownership {
            Some(EnqueueOwnership::ZeroCopyView(op)) => returned_views.push((op, val.buffer_type)),
            Some(EnqueueOwnership::OwnedCopy(op)) => returned_copies.push((op, val.buffer_type)),
            None => {
                if let Some(sym) = expr_symbol(semantic, inner)
                    && param_syms.contains(&sym)
                    && !under_whole_buffer_guard
                {
                    *returned_unguarded_param = true;
                }
            }
        }
    }
}

/// Recognizes Telefunc-style whole-buffer ownership fast paths:
/// `payload.byteOffset === 0 && payload.byteLength === payload.buffer.byteLength`
fn is_whole_buffer_ownership_guard(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::LogicalExpression(l) => is_whole_buffer_ownership_guard(&l.left) || is_whole_buffer_ownership_guard(&l.right),
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            let has_buf_len = expr_mentions_prop(&b.left, "buffer") || expr_mentions_prop(&b.right, "buffer");
            let has_byte_len = expr_mentions_prop(&b.left, "byteLength") || expr_mentions_prop(&b.right, "byteLength");
            has_buf_len && has_byte_len
        }
        _ => false,
    }
}

fn expr_mentions_prop(expr: &Expression<'_>, prop: &str) -> bool {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(m) => m.property.name == prop || expr_mentions_prop(&m.object, prop),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Pass 2: Function & Method Analysis
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct ValInfo {
    buffer_type: BufferType,
    ownership: Option<EnqueueOwnership>,
    fresh_alloc: bool,
    view_span: Option<(Span, ViewOp)>,
    copy_span: Option<(Span, CopyOp)>,
    compound_fields: BTreeMap<String, Box<ValInfo>>,
    compound_tuple: BTreeMap<usize, Box<ValInfo>>,
}

impl ValInfo {
    fn plain(buffer_type: BufferType) -> Self {
        Self {
            buffer_type,
            ownership: None,
            fresh_alloc: false,
            view_span: None,
            copy_span: None,
            compound_fields: BTreeMap::new(),
            compound_tuple: BTreeMap::new(),
        }
    }

    fn view(buffer_type: BufferType, op: ViewOp, span: Span) -> Self {
        Self {
            buffer_type,
            ownership: Some(EnqueueOwnership::ZeroCopyView(op)),
            fresh_alloc: false,
            view_span: Some((span, op)),
            copy_span: None,
            compound_fields: BTreeMap::new(),
            compound_tuple: BTreeMap::new(),
        }
    }

    fn copy(buffer_type: BufferType, op: CopyOp, copy_span: Span, view_span: Option<(Span, ViewOp)>) -> Self {
        Self {
            buffer_type,
            ownership: Some(EnqueueOwnership::OwnedCopy(op)),
            fresh_alloc: true,
            view_span,
            copy_span: Some((copy_span, op)),
            compound_fields: BTreeMap::new(),
            compound_tuple: BTreeMap::new(),
        }
    }

    fn fresh(buffer_type: BufferType, span: Span) -> Self {
        Self {
            buffer_type,
            ownership: None,
            fresh_alloc: true,
            view_span: None,
            copy_span: Some((span, CopyOp::AllocAndCopy)),
            compound_fields: BTreeMap::new(),
            compound_tuple: BTreeMap::new(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum QueueBinding {
    /// Keyed queue retrieved from a persistent Map or indexed queue array (e.g. `this.queues.get(idx)`).
    KeyedDemuxQueue(String),
    /// Stream/entry object retrieved from a persistent Map (e.g. `const s = this.streams.get(idx); s.pending.push(...)`).
    KeyedDemuxContainer(String),
    /// Single persistent queue (e.g. `this.pending`, module-level `pending`, or param `queue`).
    SingleQueue(String),
    /// Persistent Map itself (`this.map`, module-level `map`, or param `map`).
    PersistentMap(String),
    /// Purely local array/map declared inside this function and not yet escaped.
    LocalUnescaped(String),
}

#[derive(Debug, Clone, Default)]
struct LocalEnv {
    vals: BTreeMap<SymbolId, ValInfo>,
    queues: BTreeMap<SymbolId, QueueBinding>,
}

impl LocalEnv {
    fn join(&mut self, other: &Self) {
        for (sym, other_val) in &other.vals {
            match self.vals.get_mut(sym) {
                Some(cur) => {
                    // Conservative join: if either branch carries a zero-copy view, keep zero-copy view.
                    if matches!(other_val.ownership, Some(EnqueueOwnership::ZeroCopyView(_))) {
                        *cur = other_val.clone();
                    }
                }
                None => {
                    self.vals.insert(*sym, other_val.clone());
                }
            }
        }
        for (sym, q) in &other.queues {
            if !matches!(q, QueueBinding::LocalUnescaped(_)) {
                self.queues.insert(*sym, q.clone());
            }
        }
    }
}

#[derive(Debug, Default)]
struct ClassInfo {
    name: Option<String>,
    map_fields: BTreeSet<String>,
    queue_fields: BTreeSet<String>,
    buffer_fields: BTreeMap<String, BufferType>,
    is_map_held: bool,
}

type CallArgViews = BTreeMap<(Option<String>, String, usize), ValInfo>;

struct ExtractCtx<'a> {
    path: &'a str,
    text: &'a str,
    lines: &'a LineIndex<'a>,
    source_digest: &'a str,
    semantic: &'a Semantic<'a>,
    index: &'a ProgramIndex,
    fn_span: Span,
    function_name: String,
    class_info: Option<ClassInfo>,
    call_args: &'a RefCell<CallArgViews>,
}

enum FnBodyRef<'a> {
    Stmts(&'a [Statement<'a>]),
    Expr(&'a Expression<'a>),
}

fn extract_file(path: &str, text: &str, semantic: &Semantic<'_>, index: &ProgramIndex, out: &mut Vec<BufferRetentionIr>) {
    let lines = LineIndex::new(text);
    let source_digest = format!("xxh3:{:032x}", xxhash_rust::xxh3::xxh3_128(text.as_bytes()));
    let nodes = semantic.nodes();
    let call_args: RefCell<CallArgViews> = RefCell::new(BTreeMap::new());

    // Pass 0 records intra-file / intra-class call-argument view provenance (e.g. `this.dispatch(f.index, f.payload)`),
    // and Pass 1 seeds callee parameters with those argument views before collecting final retention sites.
    for pass in 0..2 {
        let seeded_args = if pass == 1 { call_args.borrow().clone() } else { BTreeMap::new() };
        for node in nodes.iter() {
            let (fn_span, params, body_ref) = match node.kind() {
                AstKind::Function(f) => {
                    let Some(body) = &f.body else { continue };
                    (f.span, &f.params, FnBodyRef::Stmts(&body.statements))
                }
                AstKind::ArrowFunctionExpression(f) => match &f.body {
                    ArrowFunctionBody::FunctionBody(b) => (f.span, &f.params, FnBodyRef::Stmts(&b.statements)),
                    other => {
                        let Some(e) = other.as_expression() else { continue };
                        (f.span, &f.params, FnBodyRef::Expr(e))
                    }
                },
                _ => continue,
            };

            let class_info = enclosing_class(semantic, node.id()).and_then(|cid| {
                let AstKind::Class(c) = nodes.kind(cid) else { return None };
                Some(inspect_class(c, index))
            });
            let direct_name = direct_function_name(semantic, node.id());
            let class_key = class_info.as_ref().and_then(|c| c.name.clone());

            let function_name = format_function_name(semantic, node.id(), Some(node.id()));
            let ctx = ExtractCtx {
                path,
                text,
                lines: &lines,
                source_digest: &source_digest,
                semantic,
                index,
                fn_span,
                function_name,
                class_info,
                call_args: &call_args,
            };

            let mut env = LocalEnv::default();
            for (idx, param) in params.items.iter().enumerate() {
                bind_param_types(param, &mut env);
                bind_param_queues(param, &mut env);
                if pass == 1
                    && let Some(ref callee_name) = direct_name
                    && let BindingPattern::BindingIdentifier(id) = &param.pattern
                    && let Some(sym) = id.symbol_id.get()
                    && let Some(arg_val) = seeded_args.get(&(class_key.clone(), callee_name.clone(), idx))
                {
                    env.vals.insert(sym, arg_val.clone());
                }
            }

            let mut fn_records = Vec::new();
            match body_ref {
                FnBodyRef::Stmts(stmts) => analyze_statements(&ctx, stmts, &mut env, &mut fn_records),
                FnBodyRef::Expr(expr) => analyze_expr_for_effects(&ctx, expr, &mut env, &mut fn_records),
            }

            if pass == 0 {
                continue;
            }

            // If this function writes buffer slices to 2+ distinct persistent queues, promote to MultiQueueDemux.
            let distinct_queues: BTreeSet<&str> = fn_records.iter().map(|r| r.queue_name.as_str()).collect();
            if distinct_queues.len() >= 2 {
                for rec in &mut fn_records {
                    rec.topology = QueueTopology::MultiQueueDemux;
                }
            }
            // If this method lives in a class held inside a Map<K, StreamClass>, promote to MultiQueueDemux.
            if ctx.class_info.as_ref().is_some_and(|c| c.is_map_held) {
                for rec in &mut fn_records {
                    rec.topology = QueueTopology::MultiQueueDemux;
                }
            }

            out.extend(fn_records);
        }
    }
}

fn inspect_class(cls: &Class<'_>, index: &ProgramIndex) -> ClassInfo {
    let mut info = ClassInfo { name: cls.id.as_ref().map(|id| id.name.to_string()), ..ClassInfo::default() };
    if let Some(name) = &info.name
        && index.map_held_classes.contains(name)
    {
        info.is_map_held = true;
    }

    for elem in &cls.body.body {
        let ClassElement::PropertyDefinition(prop) = elem else { continue };
        let Some(key) = local::key_name(&prop.key) else { continue };
        let name = key.to_string();

        if let Some(ann) = &prop.type_annotation {
            if ts_type_is_map(&ann.type_annotation) {
                info.map_fields.insert(name.clone());
            } else if let Some(bt) = ts_type_buffer_kind(&ann.type_annotation) {
                info.buffer_fields.insert(name.clone(), bt);
            } else if ts_type_is_queue_like(&ann.type_annotation) {
                info.queue_fields.insert(name.clone());
            }
        }
        if let Some(val) = &prop.value {
            match unwrap_expr(val) {
                Expression::NewExpression(ne) => {
                    if expr_ident_name(&ne.callee) == Some("Map") {
                        info.map_fields.insert(name.clone());
                    } else if matches!(expr_ident_name(&ne.callee), Some("Fifo" | "Queue" | "Deque" | "Set" | "Array")) {
                        info.queue_fields.insert(name.clone());
                    }
                }
                Expression::ArrayExpression(_) => {
                    info.queue_fields.insert(name.clone());
                }
                _ => {}
            }
        }
    }
    info
}

fn analyze_statements(ctx: &ExtractCtx<'_>, stmts: &[Statement<'_>], env: &mut LocalEnv, out: &mut Vec<BufferRetentionIr>) {
    for stmt in stmts {
        analyze_statement(ctx, stmt, env, out);
    }
}

fn analyze_statement(ctx: &ExtractCtx<'_>, stmt: &Statement<'_>, env: &mut LocalEnv, out: &mut Vec<BufferRetentionIr>) {
    match stmt {
        Statement::VariableDeclaration(decl) => {
            for d in &decl.declarations {
                analyze_declarator(ctx, d, env, out);
            }
        }
        Statement::ExpressionStatement(es) => {
            analyze_expr_for_effects(ctx, &es.expression, env, out);
        }
        Statement::BlockStatement(b) => {
            analyze_statements(ctx, &b.body, env, out);
        }
        Statement::IfStatement(ifs) => {
            // Check for `Buffer.isBuffer(x)` narrowing in the then-branch.
            let mut then_env = env.clone();
            if let Some(sym) = buffer_is_buffer_guard(ctx.semantic, &ifs.test) {
                then_env.vals.entry(sym).or_insert_with(|| ValInfo::plain(BufferType::NodeBuffer)).buffer_type = BufferType::NodeBuffer;
            }
            analyze_statement(ctx, &ifs.consequent, &mut then_env, out);

            let then_terminates = stmt_always_terminates(&ifs.consequent);
            if let Some(alt) = &ifs.alternate {
                let mut else_env = env.clone();
                analyze_statement(ctx, alt, &mut else_env, out);
                let else_terminates = stmt_always_terminates(alt);
                match (then_terminates, else_terminates) {
                    (true, false) => *env = else_env,
                    (false, true) => *env = then_env,
                    (false, false) => {
                        let mut joined = then_env;
                        joined.join(&else_env);
                        *env = joined;
                    }
                    (true, true) => {}
                }
            } else if !then_terminates {
                env.join(&then_env);
            }
        }
        Statement::WhileStatement(w) => {
            analyze_statement(ctx, &w.body, env, out);
        }
        Statement::DoWhileStatement(w) => {
            analyze_statement(ctx, &w.body, env, out);
        }
        Statement::ForStatement(f) => {
            if let Some(oxc_ast::ast::ForStatementInit::VariableDeclaration(decl)) = &f.init {
                for d in &decl.declarations {
                    analyze_declarator(ctx, d, env, out);
                }
            }
            analyze_statement(ctx, &f.body, env, out);
        }
        Statement::ForOfStatement(f) => {
            analyze_statement(ctx, &f.body, env, out);
        }
        Statement::ForInStatement(f) => {
            analyze_statement(ctx, &f.body, env, out);
        }
        Statement::SwitchStatement(sw) => {
            for case in &sw.cases {
                let mut case_env = env.clone();
                analyze_statements(ctx, &case.consequent, &mut case_env, out);
            }
        }
        Statement::TryStatement(t) => {
            analyze_statements(ctx, &t.block.body, env, out);
            if let Some(handler) = &t.handler {
                let mut catch_env = env.clone();
                analyze_statements(ctx, &handler.body.body, &mut catch_env, out);
            }
            if let Some(fin) = &t.finalizer {
                analyze_statements(ctx, &fin.body, env, out);
            }
        }
        Statement::ReturnStatement(ret) => {
            if let Some(arg) = &ret.argument {
                analyze_expr_for_effects(ctx, arg, env, out);
            }
        }
        _ => {}
    }
}

fn analyze_declarator(ctx: &ExtractCtx<'_>, decl: &VariableDeclarator<'_>, env: &mut LocalEnv, out: &mut Vec<BufferRetentionIr>) {
    if let Some(init) = &decl.init {
        analyze_expr_for_effects(ctx, init, env, out);
    }

    let declared_bt = decl.type_annotation.as_ref().and_then(|a| ts_type_buffer_kind(&a.type_annotation));
    let evaluated = decl.init.as_ref().and_then(|init| eval_expr(ctx.semantic, init, env, ctx.index, ctx.class_info.as_ref()));

    match &decl.id {
        BindingPattern::BindingIdentifier(id) => {
            let Some(sym) = id.symbol_id.get() else { return };
            if let Some(mut val) = evaluated {
                if let Some(bt) = declared_bt
                    && val.buffer_type == BufferType::UnknownBinary
                {
                    val.buffer_type = bt;
                }
                env.vals.insert(sym, val);
            } else if let Some(bt) = declared_bt {
                env.vals.insert(sym, ValInfo::plain(bt));
            }
            if let Some(init) = &decl.init
                && let Some(qb) = classify_queue_expr(ctx, init, env)
            {
                env.queues.insert(sym, qb);
            } else if decl.init.as_ref().is_some_and(|e| is_fresh_local_collection(e)) {
                env.queues.insert(sym, QueueBinding::LocalUnescaped(id.name.to_string()));
            }
        }
        BindingPattern::ObjectPattern(obj) => {
            let Some(val) = evaluated else { return };
            for prop in &obj.properties {
                let Some(key) = local::key_name(&prop.key) else { continue };
                if let BindingPattern::BindingIdentifier(id) = &prop.value
                    && let Some(sym) = id.symbol_id.get()
                    && let Some(field_val) = val.compound_fields.get(key)
                {
                    env.vals.insert(sym, (**field_val).clone());
                }
            }
        }
        BindingPattern::ArrayPattern(arr) => {
            let Some(val) = evaluated else { return };
            for (idx, elem) in arr.elements.iter().enumerate() {
                if let Some(BindingPattern::BindingIdentifier(id)) = elem.as_binding_pattern()
                    && let Some(sym) = id.symbol_id.get()
                    && let Some(slot_val) = val.compound_tuple.get(&idx)
                {
                    env.vals.insert(sym, (**slot_val).clone());
                }
            }
        }
        _ => {}
    }
}

fn analyze_expr_for_effects(ctx: &ExtractCtx<'_>, expr: &Expression<'_>, env: &mut LocalEnv, out: &mut Vec<BufferRetentionIr>) {
    match unwrap_expr(expr) {
        Expression::AssignmentExpression(assign) => {
            analyze_expr_for_effects(ctx, &assign.right, env, out);

            // Track local variable reassignment (`payload = new Uint8Array(payload)` or `q = []`).
            if let AssignmentTarget::AssignmentTargetIdentifier(id) = &assign.left
                && let Some(sym) = id.reference_id.get().and_then(|r| ctx.semantic.scoping().get_reference(r).symbol_id())
            {
                if let Some(val) = eval_expr(ctx.semantic, &assign.right, env, ctx.index, ctx.class_info.as_ref()) {
                    env.vals.insert(sym, val);
                }
                if let Some(qb) = classify_queue_expr(ctx, &assign.right, env) {
                    env.queues.insert(sym, qb);
                }
                return;
            }

            // Track `persistentArr[idx] = view` or `persistentRecord[key] = view`.
            if let AssignmentTarget::ComputedMemberExpression(m) = &assign.left
                && let Some((queue_name, topology)) = resolve_persistent_sink(ctx, &m.object, env)
                && let Some(val) = extract_retained_value(ctx.semantic, &assign.right, env, ctx.index, ctx.class_info.as_ref())
            {
                record_retention(ctx, assign.span, queue_name, topology, SinkKind::ArrayAssign, &val, out);
            }
        }
        Expression::ChainExpression(chain) => {
            if let ChainElement::CallExpression(call) = &chain.expression {
                for arg in &call.arguments {
                    if let Some(e) = arg.as_expression() {
                        analyze_expr_for_effects(ctx, e, env, out);
                    }
                }
                handle_call_effect(ctx, call, env, out);
            }
        }
        Expression::CallExpression(call) => {
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    analyze_expr_for_effects(ctx, e, env, out);
                }
            }
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee) {
                analyze_expr_for_effects(ctx, &m.object, env, out);
            }
            handle_call_effect(ctx, call, env, out);
        }
        Expression::LogicalExpression(l) => {
            analyze_expr_for_effects(ctx, &l.left, env, out);
            analyze_expr_for_effects(ctx, &l.right, env, out);
        }
        Expression::ConditionalExpression(c) => {
            analyze_expr_for_effects(ctx, &c.test, env, out);
            analyze_expr_for_effects(ctx, &c.consequent, env, out);
            analyze_expr_for_effects(ctx, &c.alternate, env, out);
        }
        Expression::SequenceExpression(seq) => {
            for e in &seq.expressions {
                analyze_expr_for_effects(ctx, e, env, out);
            }
        }
        _ => {}
    }
}

fn handle_call_effect(ctx: &ExtractCtx<'_>, call: &CallExpression<'_>, env: &mut LocalEnv, out: &mut Vec<BufferRetentionIr>) {
    // 0. Record intra-class (`this.method(...)`) and same-file (`helper(...)`) call-argument view provenance.
    let call_target: Option<(Option<String>, String)> = if let Some((recv, m)) = member_call_parts(&call.callee) {
        if matches!(unwrap_expr(recv), Expression::ThisExpression(_)) {
            Some((ctx.class_info.as_ref().and_then(|c| c.name.clone()), m.to_string()))
        } else {
            None
        }
    } else {
        expr_ident_name(&call.callee).map(|name| (None, name.to_string()))
    };
    if let Some((class_key, callee_name)) = call_target {
        for (idx, arg) in call.arguments.iter().enumerate() {
            let Some(arg_expr) = arg.as_expression() else { continue };
            if let Some(val) = extract_retained_value(ctx.semantic, arg_expr, env, ctx.index, ctx.class_info.as_ref()) {
                let mut map = ctx.call_args.borrow_mut();
                let key = (class_key.clone(), callee_name.clone(), idx);
                match map.get(&key) {
                    Some(cur) if matches!(cur.ownership, Some(EnqueueOwnership::ZeroCopyView(_))) => {}
                    _ => {
                        map.insert(key, val);
                    }
                }
            }
        }
    }

    let Some((receiver, method)) = member_call_parts(&call.callee) else { return };

    // 1. Detect `dst.set(src)` where `dst` is a freshly allocated TypedArray/Buffer -> upgrades `dst` to OwnedCopy.
    if method == "set"
        && call.arguments.len() == 1
        && let Some(dst_sym) = expr_symbol(ctx.semantic, receiver)
        && env.vals.get(&dst_sym).is_some_and(|v| v.fresh_alloc)
        && let Some(src_expr) = call.arguments.first().and_then(Argument::as_expression)
        && let Some(src_val) = eval_expr(ctx.semantic, src_expr, env, ctx.index, ctx.class_info.as_ref())
    {
        let bt = env.vals[&dst_sym].buffer_type;
        env.vals.insert(dst_sym, ValInfo::copy(bt, CopyOp::AllocAndCopy, call.span, src_val.view_span));
        return;
    }

    // 2. Detect `src.copy(dst, ...)` (Node Buffer.prototype.copy) -> upgrades `dst` to OwnedCopy.
    if method == "copy"
        && let Some(dst_expr) = call.arguments.first().and_then(Argument::as_expression)
        && let Some(dst_sym) = expr_symbol(ctx.semantic, dst_expr)
        && env.vals.get(&dst_sym).is_some_and(|v| v.fresh_alloc)
        && let Some(src_val) = eval_expr(ctx.semantic, receiver, env, ctx.index, ctx.class_info.as_ref())
    {
        let bt = env.vals[&dst_sym].buffer_type;
        env.vals.insert(dst_sym, ValInfo::copy(bt, CopyOp::AllocAndCopy, call.span, src_val.view_span));
        return;
    }

    // 3. Detect `persistentMap.set(key, val)`:
    //    - If `val` is a local array/queue/entry (`let q = []; this.queues.set(id, q)`), promote `q` to KeyedDemuxQueue!
    //    - If `val` carries a buffer view or copy, record a MapSet retention site!
    if method == "set"
        && call.arguments.len() >= 2
        && let Some((map_name, _)) = resolve_persistent_sink(ctx, receiver, env)
        && let Some(val_expr) = call.arguments.get(1).and_then(Argument::as_expression)
    {
        if let Some(val_sym) = expr_symbol(ctx.semantic, val_expr) {
            if matches!(env.queues.get(&val_sym), Some(QueueBinding::LocalUnescaped(_))) {
                env.queues.insert(val_sym, QueueBinding::KeyedDemuxQueue(map_name.clone()));
            } else if !env.vals.contains_key(&val_sym) {
                // Storing a newly-built container object (`stream = { pending: [] }; this.streams.set(id, stream)`).
                env.queues.insert(val_sym, QueueBinding::KeyedDemuxContainer(map_name.clone()));
            }
        }
        if let Some(val) = extract_retained_value(ctx.semantic, val_expr, env, ctx.index, ctx.class_info.as_ref()) {
            record_retention(ctx, call.span, map_name, QueueTopology::MultiQueueDemux, SinkKind::MapSet, &val, out);
        }
        return;
    }

    // 4. Detect `queue.push(payload)` / `unshift` / `enqueue` / `add` / `append`:
    if PUSH_METHOD_NAMES.contains(&method)
        && let Some((queue_name, topology)) = resolve_persistent_sink(ctx, receiver, env)
    {
        for arg in &call.arguments {
            let Some(arg_expr) = arg.as_expression() else { continue };
            if let Some(val) = extract_retained_value(ctx.semantic, arg_expr, env, ctx.index, ctx.class_info.as_ref()) {
                record_retention(ctx, call.span, queue_name.clone(), topology, SinkKind::QueuePush, &val, out);
            }
        }
    }
}

fn record_retention(
    ctx: &ExtractCtx<'_>,
    enqueue_span: Span,
    queue_name: String,
    topology: QueueTopology,
    sink_kind: SinkKind,
    val: &ValInfo,
    out: &mut Vec<BufferRetentionIr>,
) {
    let Some(ownership) = val.ownership else { return };
    let enq = ctx.lines.span(enqueue_span.start, enqueue_span.end);
    let enqueue_site = SiteAnchor {
        path: ctx.path.to_string(),
        line: enq.line,
        column: enq.column,
        label: match sink_kind {
            SinkKind::QueuePush => format!("enqueue into `{queue_name}`"),
            SinkKind::MapSet => format!("store into Map `{queue_name}`"),
            SinkKind::ArrayAssign => format!("store into `{queue_name}`"),
        },
        excerpt: snippet_for_span(ctx.text, enqueue_span),
    };

    let view_site = val.view_span.map(|(sp, op)| {
        let s = ctx.lines.span(sp.start, sp.end);
        SiteAnchor {
            path: ctx.path.to_string(),
            line: s.line,
            column: s.column,
            label: op.label().to_string(),
            excerpt: snippet_for_span(ctx.text, sp),
        }
    });

    let copy_site = val.copy_span.map(|(sp, op)| {
        let s = ctx.lines.span(sp.start, sp.end);
        SiteAnchor {
            path: ctx.path.to_string(),
            line: s.line,
            column: s.column,
            label: op.label().to_string(),
            excerpt: snippet_for_span(ctx.text, sp),
        }
    });

    let id_key = format!("{}::{}::{}", ctx.path, ctx.function_name, queue_name);
    out.push(BufferRetentionIr {
        id_key,
        path: ctx.path.to_string(),
        function_name: ctx.function_name.clone(),
        queue_name,
        ownership,
        topology,
        sink_kind,
        buffer_type: val.buffer_type,
        view_site,
        copy_site,
        enqueue_site,
        source_digest: ctx.source_digest.to_string(),
    });
}

// ---------------------------------------------------------------------------
// Expression evaluation (view vs owned copy classification)
// ---------------------------------------------------------------------------

fn extract_retained_value(
    semantic: &Semantic<'_>,
    expr: &Expression<'_>,
    env: &LocalEnv,
    index: &ProgramIndex,
    class_info: Option<&ClassInfo>,
) -> Option<ValInfo> {
    if let Some(val) = eval_expr(semantic, expr, env, index, class_info)
        && val.ownership.is_some()
    {
        return Some(val);
    }
    match unwrap_expr(expr) {
        Expression::ObjectExpression(obj) => {
            let mut copy_candidate: Option<ValInfo> = None;
            for prop in &obj.properties {
                let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
                if let Some(v) = extract_retained_value(semantic, &p.value, env, index, class_info) {
                    if matches!(v.ownership, Some(EnqueueOwnership::ZeroCopyView(_))) {
                        return Some(v);
                    }
                    copy_candidate.get_or_insert(v);
                }
            }
            copy_candidate
        }
        Expression::ArrayExpression(arr) => {
            let mut copy_candidate: Option<ValInfo> = None;
            for elem in &arr.elements {
                if let ArrayExpressionElement::SpreadElement(_) = elem {
                    continue;
                }
                let Some(e) = elem.as_expression() else { continue };
                if let Some(v) = extract_retained_value(semantic, e, env, index, class_info) {
                    if matches!(v.ownership, Some(EnqueueOwnership::ZeroCopyView(_))) {
                        return Some(v);
                    }
                    copy_candidate.get_or_insert(v);
                }
            }
            copy_candidate
        }
        _ => None,
    }
}

fn eval_expr(
    semantic: &Semantic<'_>,
    expr: &Expression<'_>,
    env: &LocalEnv,
    index: &ProgramIndex,
    class_info: Option<&ClassInfo>,
) -> Option<ValInfo> {
    // Check explicit TS type cast first (`x as Buffer` / `x as Uint8Array`).
    if let Expression::TSAsExpression(ts_as) = expr {
        let mut inner = eval_expr(semantic, &ts_as.expression, env, index, class_info)?;
        if let Some(bt) = ts_type_buffer_kind(&ts_as.type_annotation) {
            inner.buffer_type = bt;
        }
        return Some(inner);
    }
    let inner = unwrap_expr(expr);
    match inner {
        Expression::Identifier(_) => {
            let sym = expr_symbol(semantic, inner)?;
            env.vals.get(&sym).cloned()
        }
        Expression::StaticMemberExpression(m) => {
            if m.property.name == "buffer" {
                return Some(ValInfo::plain(BufferType::ArrayBuffer));
            }
            if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_))
                && let Some(ci) = class_info
                && let Some(&bt) = ci.buffer_fields.get(m.property.name.as_str())
            {
                return Some(ValInfo::plain(bt));
            }
            let obj_val = eval_expr(semantic, &m.object, env, index, class_info)?;
            obj_val.compound_fields.get(m.property.name.as_str()).map(|v| (**v).clone())
        }
        Expression::ComputedMemberExpression(m) => {
            if let Expression::NumericLiteral(n) = unwrap_expr(&m.expression) {
                let idx = n.value as usize;
                let obj_val = eval_expr(semantic, &m.object, env, index, class_info)?;
                return obj_val.compound_tuple.get(&idx).map(|v| (**v).clone());
            }
            None
        }
        Expression::NewExpression(ne) => eval_new_expr(semantic, ne, env, index, class_info),
        Expression::CallExpression(call) => eval_call_expr(semantic, call, env, index, class_info),
        Expression::ConditionalExpression(cond) => {
            let a = eval_expr(semantic, &cond.consequent, env, index, class_info);
            let b = eval_expr(semantic, &cond.alternate, env, index, class_info);
            if is_whole_buffer_ownership_guard(&cond.test)
                && let Some(copy_b) = &b
                && matches!(copy_b.ownership, Some(EnqueueOwnership::OwnedCopy(_)))
            {
                return b;
            }
            match (a, b) {
                (Some(va), Some(vb)) => {
                    if matches!(va.ownership, Some(EnqueueOwnership::ZeroCopyView(_))) {
                        Some(va)
                    } else if matches!(vb.ownership, Some(EnqueueOwnership::ZeroCopyView(_))) {
                        Some(vb)
                    } else {
                        Some(va)
                    }
                }
                (Some(v), None) | (None, Some(v)) => Some(v),
                (None, None) => None,
            }
        }
        Expression::LogicalExpression(l) => {
            let a = eval_expr(semantic, &l.left, env, index, class_info);
            let b = eval_expr(semantic, &l.right, env, index, class_info);
            match (a, b) {
                (Some(va), Some(vb)) => {
                    if matches!(va.ownership, Some(EnqueueOwnership::ZeroCopyView(_))) {
                        Some(va)
                    } else {
                        Some(vb)
                    }
                }
                (Some(v), None) | (None, Some(v)) => Some(v),
                (None, None) => None,
            }
        }
        _ => None,
    }
}

fn eval_new_expr(
    semantic: &Semantic<'_>,
    ne: &oxc_ast::ast::NewExpression<'_>,
    env: &LocalEnv,
    index: &ProgramIndex,
    class_info: Option<&ClassInfo>,
) -> Option<ValInfo> {
    let ctor = expr_ident_name(&ne.callee)?;
    if matches!(ctor, "ArrayBuffer" | "SharedArrayBuffer") {
        return Some(ValInfo::plain(BufferType::ArrayBuffer));
    }
    if !TYPED_ARRAY_NAMES.contains(&ctor) {
        return None;
    }

    let first_arg = ne.arguments.first().and_then(Argument::as_expression)?;
    // `new Uint8Array(buf.buffer, offset, len)` or `new Uint8Array(arrayBuffer, ...)` -> ZERO-COPY VIEW!
    if is_array_buffer_expr(semantic, first_arg, env, index, class_info) {
        return Some(ValInfo::view(BufferType::TypedArray, ViewOp::TypedArrayOverArrayBuffer, ne.span));
    }

    // `new Uint8Array(view)` -> OWNED COPY!
    if ne.arguments.len() == 1
        && let Some(arg_val) = eval_expr(semantic, first_arg, env, index, class_info)
        && arg_val.buffer_type != BufferType::ArrayBuffer
    {
        return Some(ValInfo::copy(BufferType::TypedArray, CopyOp::TypedArrayCopyCtor, ne.span, arg_val.view_span));
    }

    // `new Uint8Array(length)` -> fresh owned allocation (may later receive `.set(view)`).
    Some(ValInfo::fresh(BufferType::TypedArray, ne.span))
}

fn eval_call_expr(
    semantic: &Semantic<'_>,
    call: &CallExpression<'_>,
    env: &LocalEnv,
    index: &ProgramIndex,
    class_info: Option<&ClassInfo>,
) -> Option<ValInfo> {
    if let Some((recv, prop)) = member_call_parts(&call.callee) {
        // Static `Buffer.*` calls.
        if expr_ident_name(recv) == Some("Buffer") {
            return eval_buffer_static_call(semantic, prop, call, env, index, class_info);
        }

        // `buf.subarray(...)` -> ALWAYS zero-copy view!
        if prop == "subarray" {
            let recv_bt = eval_expr(semantic, recv, env, index, class_info).map(|v| v.buffer_type).unwrap_or(BufferType::TypedArray);
            let out_bt = if recv_bt == BufferType::NodeBuffer { BufferType::NodeBuffer } else { BufferType::TypedArray };
            return Some(ValInfo::view(out_bt, ViewOp::Subarray, call.span));
        }

        // `buf.slice(...)` -> Node `Buffer.slice` is ZERO-COPY VIEW; `Uint8Array.slice` is OWNED COPY;
        // non-binary (`Array.slice`, `string.slice`) returns `None`!
        if prop == "slice" {
            let recv_val = eval_expr(semantic, recv, env, index, class_info)?;
            return match recv_val.buffer_type {
                BufferType::NodeBuffer => Some(ValInfo::view(BufferType::NodeBuffer, ViewOp::NodeBufferSlice, call.span)),
                BufferType::TypedArray | BufferType::ArrayBuffer => {
                    Some(ValInfo::copy(BufferType::TypedArray, CopyOp::TypedArraySlice, call.span, recv_val.view_span))
                }
                BufferType::UnknownBinary => None,
            };
        }

        // Method helper lookup (`this.ownPayload(v)` / `reader.decodeFrame(chunk)`).
        if let Some(summary) = index.helpers_by_name.get(prop) {
            return apply_helper_summary(semantic, summary, call, env, index, class_info);
        }
        if is_ownership_copy_helper_name(prop) {
            return eval_ownership_helper_fallback(semantic, call, env, index, class_info);
        }
        return None;
    }

    // Free function calls (`structuredClone`, `ownIndexedPayload`, `decodeFrame`, etc.).
    let fn_name = expr_ident_name(&call.callee)?;
    if fn_name == "structuredClone"
        && let Some(arg) = call.arguments.first().and_then(Argument::as_expression)
        && let Some(arg_val) = eval_expr(semantic, arg, env, index, class_info)
    {
        return Some(ValInfo::copy(arg_val.buffer_type, CopyOp::StructuredClone, call.span, arg_val.view_span));
    }
    if let Some(summary) = index.helpers_by_name.get(fn_name) {
        return apply_helper_summary(semantic, summary, call, env, index, class_info);
    }
    if is_ownership_copy_helper_name(fn_name) {
        return eval_ownership_helper_fallback(semantic, call, env, index, class_info);
    }
    None
}

fn eval_buffer_static_call(
    semantic: &Semantic<'_>,
    prop: &str,
    call: &CallExpression<'_>,
    env: &LocalEnv,
    index: &ProgramIndex,
    class_info: Option<&ClassInfo>,
) -> Option<ValInfo> {
    match prop {
        "from" => {
            let arg0 = call.arguments.first().and_then(Argument::as_expression)?;
            if is_array_buffer_expr(semantic, arg0, env, index, class_info) {
                return Some(ValInfo::view(BufferType::NodeBuffer, ViewOp::BufferFromArrayBuffer, call.span));
            }
            if let Some(arg_val) = eval_expr(semantic, arg0, env, index, class_info) {
                return Some(ValInfo::copy(BufferType::NodeBuffer, CopyOp::BufferFromCopy, call.span, arg_val.view_span));
            }
            Some(ValInfo::plain(BufferType::NodeBuffer))
        }
        "alloc" | "allocUnsafe" | "allocUnsafeSlow" => Some(ValInfo::fresh(BufferType::NodeBuffer, call.span)),
        "concat" => {
            // Check if any element inside the concatenated array is a view.
            let mut view_span = None;
            if let Some(arg0) = call.arguments.first().and_then(Argument::as_expression)
                && let Expression::ArrayExpression(arr) = unwrap_expr(arg0)
            {
                for elem in &arr.elements {
                    if let Some(e) = elem.as_expression()
                        && let Some(v) = eval_expr(semantic, e, env, index, class_info)
                        && v.view_span.is_some()
                    {
                        view_span = v.view_span;
                        break;
                    }
                }
            }
            if view_span.is_some() {
                Some(ValInfo::copy(BufferType::NodeBuffer, CopyOp::BufferFromCopy, call.span, view_span))
            } else {
                Some(ValInfo::plain(BufferType::NodeBuffer))
            }
        }
        _ => None,
    }
}

fn apply_helper_summary(
    semantic: &Semantic<'_>,
    summary: &HelperSummary,
    call: &CallExpression<'_>,
    env: &LocalEnv,
    index: &ProgramIndex,
    class_info: Option<&ClassInfo>,
) -> Option<ValInfo> {
    match summary {
        HelperSummary::View { op, buffer_type } => Some(ValInfo::view(*buffer_type, *op, call.span)),
        HelperSummary::ViewFields { fields, tuple_indices } => {
            let mut info = ValInfo::plain(BufferType::TypedArray);
            for (k, &(op, bt)) in fields {
                info.compound_fields.insert(k.clone(), Box::new(ValInfo::view(bt, op, call.span)));
            }
            for (&idx, &(op, bt)) in tuple_indices {
                info.compound_tuple.insert(idx, Box::new(ValInfo::view(bt, op, call.span)));
            }
            Some(info)
        }
        HelperSummary::OwnedCopy { op, buffer_type } => {
            let arg_view = first_arg_view_span(semantic, call, env, index, class_info);
            Some(ValInfo::copy(*buffer_type, *op, call.span, arg_view))
        }
    }
}

fn eval_ownership_helper_fallback(
    semantic: &Semantic<'_>,
    call: &CallExpression<'_>,
    env: &LocalEnv,
    index: &ProgramIndex,
    class_info: Option<&ClassInfo>,
) -> Option<ValInfo> {
    let arg0 = call.arguments.first().and_then(Argument::as_expression)?;
    let arg_val = eval_expr(semantic, arg0, env, index, class_info)?;
    Some(ValInfo::copy(arg_val.buffer_type, CopyOp::HelperCopy, call.span, arg_val.view_span))
}

fn first_arg_view_span(
    semantic: &Semantic<'_>,
    call: &CallExpression<'_>,
    env: &LocalEnv,
    index: &ProgramIndex,
    class_info: Option<&ClassInfo>,
) -> Option<(Span, ViewOp)> {
    for arg in &call.arguments {
        let Some(e) = arg.as_expression() else { continue };
        if let Some(v) = eval_expr(semantic, e, env, index, class_info)
            && v.view_span.is_some()
        {
            return v.view_span;
        }
    }
    None
}

fn is_ownership_copy_helper_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    lower.starts_with("own") || lower.starts_with("copy") || lower.starts_with("clone")
}

fn is_array_buffer_expr(
    semantic: &Semantic<'_>,
    expr: &Expression<'_>,
    env: &LocalEnv,
    index: &ProgramIndex,
    class_info: Option<&ClassInfo>,
) -> bool {
    let inner = unwrap_expr(expr);
    if let Expression::StaticMemberExpression(m) = inner
        && m.property.name == "buffer"
    {
        return true;
    }
    eval_expr(semantic, inner, env, index, class_info).is_some_and(|v| v.buffer_type == BufferType::ArrayBuffer)
}

// ---------------------------------------------------------------------------
// Persistent queue / sink resolution
// ---------------------------------------------------------------------------

fn classify_queue_expr(ctx: &ExtractCtx<'_>, expr: &Expression<'_>, env: &LocalEnv) -> Option<QueueBinding> {
    let inner = unwrap_expr(expr);
    match inner {
        Expression::CallExpression(call) => {
            let (recv, method) = member_call_parts(&call.callee)?;
            // `this.queues.get(index)` / `this.streams.get(index)` / `map.get(id)`
            if method == "get"
                && let Some((base_name, _)) = resolve_persistent_sink(ctx, recv, env)
            {
                return Some(QueueBinding::KeyedDemuxContainer(base_name));
            }
            // `this.getOrCreateStream(index)` / `this.getQueue(id)` when class has a Map field
            if matches!(unwrap_expr(recv), Expression::ThisExpression(_))
                && !call.arguments.is_empty()
                && ctx.class_info.as_ref().is_some_and(|c| !c.map_fields.is_empty())
            {
                return Some(QueueBinding::KeyedDemuxContainer(format!("this.{method}()")));
            }
            None
        }
        Expression::ComputedMemberExpression(m) => {
            let (base_name, _) = resolve_persistent_sink(ctx, &m.object, env)?;
            Some(QueueBinding::KeyedDemuxContainer(base_name))
        }
        Expression::StaticMemberExpression(m) => {
            if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) {
                let prop = m.property.name.as_str();
                if ctx.class_info.as_ref().is_some_and(|c| c.map_fields.contains(prop)) {
                    return Some(QueueBinding::PersistentMap(format!("this.{prop}")));
                }
                return Some(QueueBinding::SingleQueue(format!("this.{prop}")));
            }
            if let Some(sym) = expr_symbol(ctx.semantic, &m.object)
                && let Some(qb) = env.queues.get(&sym)
            {
                return match qb {
                    QueueBinding::KeyedDemuxContainer(base) | QueueBinding::KeyedDemuxQueue(base) => {
                        Some(QueueBinding::KeyedDemuxQueue(format!("{base}.{}", m.property.name)))
                    }
                    QueueBinding::SingleQueue(base) | QueueBinding::PersistentMap(base) => {
                        Some(QueueBinding::SingleQueue(format!("{base}.{}", m.property.name)))
                    }
                    QueueBinding::LocalUnescaped(_) => None,
                };
            }
            None
        }
        Expression::LogicalExpression(l) => classify_queue_expr(ctx, &l.left, env).or_else(|| classify_queue_expr(ctx, &l.right, env)),
        _ => None,
    }
}

/// Resolves whether `expr` refers to a persistent collection sink, returning `(display_name, topology)`.
/// Returns `None` for purely local non-escaping arrays/maps.
fn resolve_persistent_sink(ctx: &ExtractCtx<'_>, expr: &Expression<'_>, env: &LocalEnv) -> Option<(String, QueueTopology)> {
    let inner = unwrap_expr(expr);
    match inner {
        Expression::StaticMemberExpression(m) => {
            if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) {
                let prop = m.property.name.as_str();
                let topo = if ctx.class_info.as_ref().is_some_and(|c| c.map_fields.contains(prop)) {
                    QueueTopology::MultiQueueDemux
                } else {
                    QueueTopology::SingleQueue
                };
                return Some((format!("this.{prop}"), topo));
            }
            // `stream.pending` where `stream` is a KeyedDemuxContainer (`this.streams.get(idx)` or `this.getStream(idx)`)
            if let Some(sym) = expr_symbol(ctx.semantic, &m.object)
                && let Some(qb) = env.queues.get(&sym)
            {
                return match qb {
                    QueueBinding::KeyedDemuxContainer(base) | QueueBinding::KeyedDemuxQueue(base) => {
                        Some((format!("{base}.{}", m.property.name), QueueTopology::MultiQueueDemux))
                    }
                    QueueBinding::SingleQueue(base) | QueueBinding::PersistentMap(base) => {
                        Some((format!("{base}.{}", m.property.name), QueueTopology::SingleQueue))
                    }
                    QueueBinding::LocalUnescaped(_) => None,
                };
            }
            // Chained member on a persistent receiver: e.g. `this.streams.get(idx).pending` or `state.pending`
            let (parent_name, parent_topo) = resolve_persistent_sink(ctx, &m.object, env)?;
            Some((format!("{parent_name}.{}", m.property.name), parent_topo))
        }
        Expression::ComputedMemberExpression(m) => {
            let (parent_name, _) = resolve_persistent_sink(ctx, &m.object, env)?;
            Some((format!("{parent_name}[*]"), QueueTopology::MultiQueueDemux))
        }
        Expression::CallExpression(call) => {
            let (recv, method) = member_call_parts(&call.callee)?;
            if method == "get" {
                let (parent_name, _) = resolve_persistent_sink(ctx, recv, env)?;
                return Some((format!("{parent_name}.get(*)"), QueueTopology::MultiQueueDemux));
            }
            if matches!(unwrap_expr(recv), Expression::ThisExpression(_))
                && !call.arguments.is_empty()
                && ctx.class_info.as_ref().is_some_and(|c| !c.map_fields.is_empty())
            {
                return Some((format!("this.{method}()"), QueueTopology::MultiQueueDemux));
            }
            None
        }
        Expression::Identifier(id) => {
            let sym = expr_symbol(ctx.semantic, inner)?;
            if let Some(qb) = env.queues.get(&sym) {
                return match qb {
                    QueueBinding::KeyedDemuxQueue(name) | QueueBinding::KeyedDemuxContainer(name) => {
                        Some((name.clone(), QueueTopology::MultiQueueDemux))
                    }
                    QueueBinding::PersistentMap(name) => Some((name.clone(), QueueTopology::MultiQueueDemux)),
                    QueueBinding::SingleQueue(name) => Some((name.clone(), QueueTopology::SingleQueue)),
                    QueueBinding::LocalUnescaped(_) => None,
                };
            }
            // Check if symbol is declared outside this function (module-level / outer closure) or is a parameter.
            let decl_id = ctx.semantic.scoping().symbol_declaration(sym);
            let decl_span = ctx.semantic.nodes().kind(decl_id).span();
            let declared_outside = decl_span.start < ctx.fn_span.start || decl_span.end > ctx.fn_span.end;
            if declared_outside {
                let is_map = decl_is_map(ctx.semantic, decl_id);
                let topo = if is_map { QueueTopology::MultiQueueDemux } else { QueueTopology::SingleQueue };
                return Some((id.name.to_string(), topo));
            }
            None
        }
        _ => None,
    }
}

fn decl_is_map(semantic: &Semantic<'_>, decl_id: NodeId) -> bool {
    let AstKind::VariableDeclarator(d) = semantic.nodes().kind(decl_id) else { return false };
    if let Some(ann) = &d.type_annotation
        && ts_type_is_map(&ann.type_annotation)
    {
        return true;
    }
    if let Some(init) = &d.init
        && let Expression::NewExpression(ne) = unwrap_expr(init)
    {
        return expr_ident_name(&ne.callee) == Some("Map");
    }
    false
}

fn is_fresh_local_collection(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::ArrayExpression(_) => true,
        Expression::NewExpression(ne) => matches!(expr_ident_name(&ne.callee), Some("Array" | "Map" | "Set" | "Fifo" | "Queue")),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Simple helper-pass statement stepping
// ---------------------------------------------------------------------------

fn process_declarator_simple(semantic: &Semantic<'_>, decl: &VariableDeclarator<'_>, env: &mut LocalEnv, index: &ProgramIndex) {
    let declared_bt = decl.type_annotation.as_ref().and_then(|a| ts_type_buffer_kind(&a.type_annotation));
    let evaluated = decl.init.as_ref().and_then(|init| eval_expr(semantic, init, env, index, None));
    if let BindingPattern::BindingIdentifier(id) = &decl.id
        && let Some(sym) = id.symbol_id.get()
    {
        if let Some(mut val) = evaluated {
            if let Some(bt) = declared_bt
                && val.buffer_type == BufferType::UnknownBinary
            {
                val.buffer_type = bt;
            }
            env.vals.insert(sym, val);
        } else if let Some(bt) = declared_bt {
            env.vals.insert(sym, ValInfo::plain(bt));
        }
    }
}

fn process_expr_side_effects_simple(semantic: &Semantic<'_>, expr: &Expression<'_>, env: &mut LocalEnv, index: &ProgramIndex) {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            let Some((receiver, method)) = member_call_parts(&call.callee) else { return };
            if method == "set"
                && call.arguments.len() == 1
                && let Some(dst_sym) = expr_symbol(semantic, receiver)
                && env.vals.get(&dst_sym).is_some_and(|v| v.fresh_alloc)
                && let Some(src_expr) = call.arguments.first().and_then(Argument::as_expression)
                && let Some(src_val) = eval_expr(semantic, src_expr, env, index, None)
            {
                let bt = env.vals[&dst_sym].buffer_type;
                env.vals.insert(dst_sym, ValInfo::copy(bt, CopyOp::AllocAndCopy, call.span, src_val.view_span));
            } else if method == "copy"
                && let Some(dst_expr) = call.arguments.first().and_then(Argument::as_expression)
                && let Some(dst_sym) = expr_symbol(semantic, dst_expr)
                && env.vals.get(&dst_sym).is_some_and(|v| v.fresh_alloc)
                && let Some(src_val) = eval_expr(semantic, receiver, env, index, None)
            {
                let bt = env.vals[&dst_sym].buffer_type;
                env.vals.insert(dst_sym, ValInfo::copy(bt, CopyOp::AllocAndCopy, call.span, src_val.view_span));
            }
        }
        Expression::AssignmentExpression(assign) => {
            if let AssignmentTarget::AssignmentTargetIdentifier(id) = &assign.left
                && let Some(sym) = id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id())
                && let Some(val) = eval_expr(semantic, &assign.right, env, index, None)
            {
                env.vals.insert(sym, val);
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Parameter / TypeScript type helpers
// ---------------------------------------------------------------------------

fn bind_param_types(param: &FormalParameter<'_>, env: &mut LocalEnv) {
    if let BindingPattern::BindingIdentifier(id) = &param.pattern
        && let Some(sym) = id.symbol_id.get()
        && let Some(ann) = &param.type_annotation
        && let Some(bt) = ts_type_buffer_kind(&ann.type_annotation)
    {
        env.vals.insert(sym, ValInfo::plain(bt));
    }
}

fn bind_param_queues(param: &FormalParameter<'_>, env: &mut LocalEnv) {
    let BindingPattern::BindingIdentifier(id) = &param.pattern else { return };
    let Some(sym) = id.symbol_id.get() else { return };
    if let Some(ann) = &param.type_annotation {
        if ts_type_is_map(&ann.type_annotation) {
            env.queues.insert(sym, QueueBinding::PersistentMap(id.name.to_string()));
        } else if ts_type_is_queue_like(&ann.type_annotation) {
            env.queues.insert(sym, QueueBinding::SingleQueue(id.name.to_string()));
        }
    } else {
        // Untyped parameter passed to `.push(...)` / `.set(...)` escapes to caller.
        let lower = id.name.to_ascii_lowercase();
        if lower.contains("map") || lower.contains("streams") || lower.contains("queues") {
            env.queues.insert(sym, QueueBinding::PersistentMap(id.name.to_string()));
        } else if lower.contains("queue") || lower.contains("pending") || lower.contains("fifo") || lower.contains("sink") {
            env.queues.insert(sym, QueueBinding::SingleQueue(id.name.to_string()));
        }
    }
}

fn collect_pattern_symbols(pat: &BindingPattern<'_>, out: &mut BTreeSet<SymbolId>) {
    match pat {
        BindingPattern::BindingIdentifier(id) => {
            if let Some(sym) = id.symbol_id.get() {
                out.insert(sym);
            }
        }
        BindingPattern::AssignmentPattern(ap) => collect_pattern_symbols(&ap.left, out),
        BindingPattern::ObjectPattern(obj) => {
            for p in &obj.properties {
                collect_pattern_symbols(&p.value, out);
            }
        }
        BindingPattern::ArrayPattern(arr) => {
            for elem in &arr.elements {
                if let Some(bp) = elem.as_binding_pattern() {
                    collect_pattern_symbols(bp, out);
                }
            }
        }
    }
}

fn ts_type_buffer_kind(ty: &TSType<'_>) -> Option<BufferType> {
    match ty {
        TSType::TSTypeReference(r) => {
            let TSTypeName::IdentifierReference(id) = &r.type_name else { return None };
            let name = id.name.as_str();
            if name == "Buffer" {
                Some(BufferType::NodeBuffer)
            } else if TYPED_ARRAY_NAMES.contains(&name) {
                Some(BufferType::TypedArray)
            } else if matches!(name, "ArrayBuffer" | "SharedArrayBuffer" | "ArrayBufferLike") {
                Some(BufferType::ArrayBuffer)
            } else {
                None
            }
        }
        TSType::TSUnionType(u) => {
            let mut found = None;
            for t in &u.types {
                if let Some(bt) = ts_type_buffer_kind(t) {
                    if bt == BufferType::NodeBuffer {
                        return Some(BufferType::NodeBuffer);
                    }
                    found.get_or_insert(bt);
                }
            }
            found
        }
        TSType::TSParenthesizedType(p) => ts_type_buffer_kind(&p.type_annotation),
        _ => None,
    }
}

fn ts_type_is_map(ty: &TSType<'_>) -> bool {
    match ty {
        TSType::TSTypeReference(r) => matches!(&r.type_name, TSTypeName::IdentifierReference(id) if id.name == "Map"),
        TSType::TSUnionType(u) => u.types.iter().any(ts_type_is_map),
        _ => false,
    }
}

fn ts_type_is_queue_like(ty: &TSType<'_>) -> bool {
    match ty {
        TSType::TSArrayType(_) => true,
        TSType::TSTypeReference(r) => {
            matches!(&r.type_name, TSTypeName::IdentifierReference(id) if matches!(id.name.as_str(), "Array" | "ReadonlyArray" | "Set" | "Fifo" | "Queue" | "Deque"))
        }
        TSType::TSUnionType(u) => u.types.iter().any(ts_type_is_queue_like),
        _ => false,
    }
}

fn buffer_is_buffer_guard(semantic: &Semantic<'_>, expr: &Expression<'_>) -> Option<SymbolId> {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return None };
    let (recv, method) = member_call_parts(&call.callee)?;
    if expr_ident_name(recv) == Some("Buffer") && method == "isBuffer" {
        let arg = call.arguments.first()?.as_expression()?;
        return expr_symbol(semantic, arg);
    }
    None
}

fn stmt_always_terminates(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(_) | Statement::ThrowStatement(_) | Statement::ContinueStatement(_) | Statement::BreakStatement(_) => {
            true
        }
        Statement::BlockStatement(b) => b.body.last().is_some_and(stmt_always_terminates),
        Statement::IfStatement(ifs) => {
            ifs.alternate.as_ref().is_some_and(|alt| stmt_always_terminates(&ifs.consequent) && stmt_always_terminates(alt))
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// AST utilities
// ---------------------------------------------------------------------------

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(a) => expr = &a.expression,
            Expression::TSTypeAssertion(a) => expr = &a.expression,
            Expression::TSNonNullExpression(a) => expr = &a.expression,
            Expression::TSSatisfiesExpression(a) => expr = &a.expression,
            Expression::AwaitExpression(a) => expr = &a.argument,
            _ => return expr,
        }
    }
}

fn member_call_parts<'a>(callee: &'a Expression<'a>) -> Option<(&'a Expression<'a>, &'a str)> {
    match unwrap_expr(callee) {
        Expression::StaticMemberExpression(m) => Some((&m.object, m.property.name.as_str())),
        Expression::ComputedMemberExpression(m) => {
            if let Expression::StringLiteral(s) = unwrap_expr(&m.expression) {
                return Some((&m.object, s.value.as_str()?));
            }
            None
        }
        _ => None,
    }
}

fn expr_ident_name<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => Some(id.name.as_str()),
        _ => None,
    }
}

fn expr_symbol(semantic: &Semantic<'_>, expr: &Expression<'_>) -> Option<SymbolId> {
    let Expression::Identifier(id) = unwrap_expr(expr) else { return None };
    id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id())
}

fn enclosing_class(semantic: &Semantic<'_>, node: NodeId) -> Option<NodeId> {
    let nodes = semantic.nodes();
    nodes.ancestor_ids(node).find(|&id| matches!(nodes.kind(id), AstKind::Class(_)))
}

fn direct_function_name(semantic: &Semantic<'_>, fn_id: NodeId) -> Option<String> {
    let nodes = semantic.nodes();
    if let AstKind::Function(f) = nodes.kind(fn_id)
        && let Some(id) = &f.id
    {
        return Some(id.name.to_string());
    }
    let parent = nodes.parent_id(fn_id);
    if parent == fn_id {
        return None;
    }
    match nodes.kind(parent) {
        AstKind::MethodDefinition(m) => local::key_name(&m.key).map(String::from),
        AstKind::ObjectProperty(p) => local::key_name(&p.key).map(String::from),
        AstKind::ObjectMethodProperty(m) => local::key_name(&m.key).map(String::from),
        AstKind::PropertyDefinition(p) => local::key_name(&p.key).map(String::from),
        AstKind::VariableDeclarator(d) => match &d.id {
            BindingPattern::BindingIdentifier(id) => Some(id.name.to_string()),
            _ => None,
        },
        _ => None,
    }
}

fn format_function_name(semantic: &Semantic<'_>, call_id: NodeId, enclosing_fn: Option<NodeId>) -> String {
    let base = enclosing_fn.map(|fn_id| fingerprint::anchor(semantic, fn_id)).unwrap_or_else(|| fingerprint::anchor(semantic, call_id));
    if let Some(fn_id) = enclosing_fn
        && let Some(direct) = direct_function_name(semantic, fn_id)
        && base != direct
        && !base.ends_with(&format!(".{direct}"))
    {
        if base == crate::finding::MODULE_ANCHOR {
            return direct;
        }
        return format!("{base}.{direct}");
    }
    base
}

fn snippet_for_span(text: &str, span: Span) -> String {
    let start = (span.start as usize).min(text.len());
    let end = (span.end as usize).min(text.len());
    if start >= end {
        return String::new();
    }
    let raw = &text[start..end];
    let collapsed = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if collapsed.chars().count() <= 120 {
        collapsed
    } else {
        let mut s: String = collapsed.chars().take(117).collect();
        s.push_str("...");
        s
    }
}
