//! Front-end AST extractor for `FormData` and `URLSearchParams` codec pairs (`--study fields`).
//! Keeps all parser and semantic inspection inside `src/front/`.

use super::local::{self, LineIndex};
use crate::model::{FileKind, Program};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrayExpressionElement, ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern,
    CallExpression, ClassElement, Expression, ForStatementInit, ForStatementLeft, LogicalOperator, ObjectPropertyKind, Statement, TSType,
    TSTypeName, UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_semantic::{NodeId, Semantic, SemanticBuilder};
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const ENCODER_PROP_NAMES: &[&str] =
    &["toSerializable", "encode", "serialize", "toJSON", "toJson", "pack", "stringify", "replacer", "toWire", "toPlain", "write"];

const DECODER_PROP_NAMES: &[&str] =
    &["fromSerializable", "decode", "deserialize", "fromJSON", "fromJson", "unpack", "parse", "reviver", "fromWire", "fromPlain", "read"];

const GUARD_PROP_NAMES: &[&str] = &["check", "is", "test", "match", "isApplicable", "predicate"];

const KEY_PROP_NAMES: &[&str] = &["key", "tag", "name", "type", "id"];

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ContainerKind {
    FormData,
    UrlSearchParams,
}

impl ContainerKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::FormData => "FormData",
            Self::UrlSearchParams => "URLSearchParams",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum EncoderStrategy {
    LastWriteRecord,
    FirstWriteRecord,
    ArrayPromotionRecord,
    OrderedPairs,
    Unknown,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DecoderStrategy {
    RecordSingleAppend,
    RecordArrayFlattenAppend,
    RecordArrayFlattenSet,
    PairsAppend,
    PairsSet,
    UrlSearchParamsInit,
    Unknown,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CodecSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldsCodecIr {
    pub id_key: String,
    pub name: String,
    pub discriminator: Option<String>,
    pub container: ContainerKind,
    pub path: String,
    pub source_digest: String,
    pub encoder_strategy: EncoderStrategy,
    pub decoder_strategy: DecoderStrategy,
    pub encoder_site: CodecSite,
    pub decoder_site: CodecSite,
    pub guard_site: Option<CodecSite>,
    pub encoder_note: Option<String>,
    pub decoder_note: Option<String>,
    pub filters_string_only: bool,
    pub has_file_or_blob_branch: bool,
}

/// Extracts all candidate `FormData` and `URLSearchParams` encoder/decoder pairs across source files.
pub fn extract_program(program: &Program) -> Vec<FieldsCodecIr> {
    let mut codecs = Vec::new();
    for file in &program.files {
        if file.kind != FileKind::Source {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        if !text.contains("FormData") && !text.contains("URLSearchParams") {
            continue;
        }
        let allocator = Allocator::default();
        let source_type = SourceType::from_path(file.path.as_str()).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
        extract_file(file.path.as_str(), text, &semantic, &mut codecs);
    }
    codecs.sort_by(|a, b| {
        a.path
            .cmp(&b.path)
            .then_with(|| a.encoder_site.line.cmp(&b.encoder_site.line))
            .then_with(|| a.encoder_site.column.cmp(&b.encoder_site.column))
            .then_with(|| a.decoder_site.line.cmp(&b.decoder_site.line))
    });
    codecs.dedup_by(|a, b| {
        a.path == b.path
            && a.encoder_site.line == b.encoder_site.line
            && a.encoder_site.column == b.encoder_site.column
            && a.decoder_site.line == b.decoder_site.line
            && a.decoder_site.column == b.decoder_site.column
    });
    codecs
}

struct ExtractCtx<'a> {
    path: &'a str,
    text: &'a str,
    lines: LineIndex<'a>,
    source_digest: String,
    claimed_spans: BTreeSet<(u32, u32)>,
}

impl<'a> ExtractCtx<'a> {
    fn site(&self, span: Span, label: impl Into<String>) -> CodecSite {
        let loc = self.lines.span(span.start, span.end);
        let raw = self.text.get(span.start as usize..span.end as usize).unwrap_or("");
        CodecSite { path: self.path.to_string(), line: loc.line, column: loc.column, label: label.into(), excerpt: compact_snippet(raw) }
    }

    fn claim(&mut self, span: Span) {
        self.claimed_spans.insert((span.start, span.end));
    }

    fn is_claimed(&self, span: Span) -> bool {
        self.claimed_spans.contains(&(span.start, span.end))
    }
}

#[derive(Clone, Copy)]
enum FnBody<'a> {
    Expr(&'a Expression<'a>),
    Stmts(&'a [Statement<'a>]),
}

#[derive(Clone)]
struct FnView<'a> {
    span: Span,
    param_name: Option<String>,
    param_container: Option<ContainerKind>,
    param_is_pairs_type: bool,
    param_is_record_type: bool,
    body: FnBody<'a>,
    name_hint: Option<String>,
}

fn extract_file(path: &str, text: &str, semantic: &Semantic<'_>, out: &mut Vec<FieldsCodecIr>) {
    let mut ctx = ExtractCtx {
        path,
        text,
        lines: LineIndex::new(text),
        source_digest: format!("xxh3:{:032x}", xxhash_rust::xxh3::xxh3_128(text.as_bytes())),
        claimed_spans: BTreeSet::new(),
    };

    // 1. Positional factory calls such as `createTransformer('formData', check, to, from)`.
    for node in semantic.nodes().iter() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        if let Some(codec) = extract_positional_factory(&mut ctx, semantic, node.id(), call) {
            out.push(codec);
        }
    }

    // 2. Object literal codecs `{ check, toSerializable, fromSerializable }` or `{ encode, decode }`.
    for node in semantic.nodes().iter() {
        let AstKind::ObjectExpression(obj) = node.kind() else { continue };
        if let Some(codec) = extract_object_codec(&mut ctx, semantic, node.id(), obj) {
            out.push(codec);
        }
    }

    // 3. Class method pairs (`class FormDataCodec { encode(...) {} decode(...) {} }`).
    for node in semantic.nodes().iter() {
        let AstKind::Class(class) = node.kind() else { continue };
        if let Some(codec) = extract_class_codec(&mut ctx, class) {
            out.push(codec);
        }
    }

    // 4. Module-level function / const-arrow pairs (including `if (v instanceof FormData)` branches).
    extract_module_pairs(&mut ctx, semantic, out);
}

fn extract_positional_factory<'a>(
    ctx: &mut ExtractCtx<'a>,
    semantic: &Semantic<'a>,
    call_id: NodeId,
    call: &'a CallExpression<'a>,
) -> Option<FieldsCodecIr> {
    if call.arguments.len() < 3 {
        return None;
    }
    let mut discriminator: Option<String> = None;
    let mut guard: Option<(ContainerKind, Span)> = None;
    let mut fns: Vec<FnView<'a>> = Vec::new();

    for arg in &call.arguments {
        let Some(expr) = arg.as_expression() else { continue };
        let inner = expr.get_inner_expression();
        if discriminator.is_none()
            && let Some(lit) = string_literal_value(inner)
        {
            discriminator = Some(lit.to_string());
            continue;
        }
        if let Some(view) = expr_as_fn(inner, None) {
            if guard.is_none()
                && let Some((container, span)) = detect_guard_fn(&view)
            {
                guard = Some((container, span));
                continue;
            }
            fns.push(view);
        }
    }

    let (container, guard_span) = guard?;
    if fns.len() < 2 {
        return None;
    }

    // Find the decoder (constructs `new FormData`/`new URLSearchParams`) and its paired encoder.
    let dec_idx = fns.iter().position(|f| find_container_constructor(f.body, container).is_some())?;
    let enc_idx = (0..fns.len()).find(|&i| i != dec_idx)?;

    let enc = &fns[enc_idx];
    let dec = &fns[dec_idx];
    if ctx.is_claimed(enc.span) || ctx.is_claimed(dec.span) {
        return None;
    }
    ctx.claim(enc.span);
    ctx.claim(dec.span);

    let name = format_factory_name(semantic, call_id, call, discriminator.as_deref(), container);
    Some(build_codec_ir(ctx, name, discriminator, container, enc, dec, Some(guard_span)))
}

fn extract_object_codec<'a>(
    ctx: &mut ExtractCtx<'a>,
    semantic: &Semantic<'a>,
    obj_id: NodeId,
    obj: &'a oxc_ast::ast::ObjectExpression<'a>,
) -> Option<FieldsCodecIr> {
    let mut discriminator: Option<String> = None;
    let mut guard: Option<(ContainerKind, Span)> = None;
    let mut encoder: Option<FnView<'a>> = None;
    let mut decoder: Option<FnView<'a>> = None;

    for prop in &obj.properties {
        let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
        let Some(key) = local::key_name(&p.key) else { continue };
        let val = p.value.get_inner_expression();

        if KEY_PROP_NAMES.contains(&key)
            && discriminator.is_none()
            && let Some(lit) = string_literal_value(val)
        {
            discriminator = Some(lit.to_string());
            continue;
        }

        if let Some(view) = expr_as_fn(val, Some(key.to_string())) {
            if GUARD_PROP_NAMES.contains(&key)
                && let Some((container, span)) = detect_guard_fn(&view)
            {
                guard = Some((container, span));
            } else if ENCODER_PROP_NAMES.contains(&key) && encoder.is_none() {
                encoder = Some(view);
            } else if DECODER_PROP_NAMES.contains(&key) && decoder.is_none() {
                decoder = Some(view);
            }
        }
    }

    let enc = encoder?;
    let dec = decoder?;
    if ctx.is_claimed(enc.span) || ctx.is_claimed(dec.span) {
        return None;
    }

    let container = guard
        .map(|(c, _)| c)
        .or(enc.param_container)
        .or_else(|| detect_any_container_constructor(dec.body))
        .or_else(|| detect_instanceof_in_body(enc.body).map(|(c, _, _)| c))?;

    // Require positive evidence that this codec actually operates on the container.
    let dec_has_ctor = find_container_constructor(dec.body, container).is_some();
    let enc_mentions = guard.is_some()
        || enc.param_container == Some(container)
        || detect_instanceof_in_body(enc.body).is_some_and(|(c, _, _)| c == container);
    if !dec_has_ctor && !enc_mentions {
        return None;
    }

    ctx.claim(enc.span);
    ctx.claim(dec.span);
    let name = format_object_name(semantic, obj_id, discriminator.as_deref(), container);
    let guard_span = guard.map(|(_, s)| s).or_else(|| detect_instanceof_in_body(enc.body).map(|(_, _, s)| s));
    Some(build_codec_ir(ctx, name, discriminator, container, &enc, &dec, guard_span))
}

fn extract_class_codec<'a>(ctx: &mut ExtractCtx<'a>, class: &'a oxc_ast::ast::Class<'a>) -> Option<FieldsCodecIr> {
    let mut encoder: Option<FnView<'a>> = None;
    let mut decoder: Option<FnView<'a>> = None;
    let mut guard: Option<(ContainerKind, Span)> = None;

    for elem in &class.body.body {
        let ClassElement::MethodDefinition(m) = elem else { continue };
        let Some(key) = local::key_name(&m.key) else { continue };
        let Some(view) = function_as_view(&m.value, Some(key.to_string())) else { continue };
        if GUARD_PROP_NAMES.contains(&key)
            && let Some((c, span)) = detect_guard_fn(&view)
        {
            guard = Some((c, span));
        } else if ENCODER_PROP_NAMES.contains(&key) && encoder.is_none() {
            encoder = Some(view);
        } else if DECODER_PROP_NAMES.contains(&key) && decoder.is_none() {
            decoder = Some(view);
        }
    }

    let enc = encoder?;
    let dec = decoder?;
    if ctx.is_claimed(enc.span) || ctx.is_claimed(dec.span) {
        return None;
    }

    let container = guard.map(|(c, _)| c).or(enc.param_container).or_else(|| detect_any_container_constructor(dec.body))?;

    let dec_has_ctor = find_container_constructor(dec.body, container).is_some();
    let enc_mentions = guard.is_some() || enc.param_container == Some(container);
    if !dec_has_ctor && !enc_mentions {
        return None;
    }

    ctx.claim(enc.span);
    ctx.claim(dec.span);
    let class_name = class.id.as_ref().map(|id| id.name.to_string()).unwrap_or_else(|| format!("{}Codec", container.as_str()));
    Some(build_codec_ir(ctx, class_name, None, container, &enc, &dec, guard.map(|(_, s)| s)))
}

struct ModuleEncoder<'a> {
    container: ContainerKind,
    view: FnView<'a>,
    guard_span: Option<Span>,
    name: String,
}

struct ModuleDecoder<'a> {
    container: ContainerKind,
    view: FnView<'a>,
    name: String,
}

fn extract_module_pairs<'a>(ctx: &mut ExtractCtx<'a>, semantic: &Semantic<'a>, out: &mut Vec<FieldsCodecIr>) {
    let mut encoders: Vec<ModuleEncoder<'a>> = Vec::new();
    let mut decoders: Vec<ModuleDecoder<'a>> = Vec::new();

    for node in semantic.nodes().iter() {
        let view_opt: Option<(FnView<'a>, String)> = match node.kind() {
            AstKind::Function(f) => {
                let name = f.id.as_ref().map(|id| id.name.to_string()).unwrap_or_default();
                if name.is_empty() { None } else { function_as_view(f, Some(name.clone())).map(|v| (v, name)) }
            }
            AstKind::VariableDeclarator(d) => {
                let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
                let Some(init) = &d.init else { continue };
                let name = id.name.to_string();
                expr_as_fn(init.get_inner_expression(), Some(name.clone())).map(|v| (v, name))
            }
            _ => None,
        };
        let Some((view, name)) = view_opt else { continue };
        if ctx.is_claimed(view.span) {
            continue;
        }

        // Check for encoder by parameter type or `if (x instanceof FormData)` branch.
        if let Some(container) = view.param_container {
            encoders.push(ModuleEncoder { container, view: view.clone(), guard_span: None, name: name.clone() });
        } else if let Some((container, branch_view, guard_span)) = extract_instanceof_branch(&view) {
            encoders.push(ModuleEncoder { container, view: branch_view, guard_span: Some(guard_span), name: name.clone() });
        }

        // Check for decoder by `new FormData()` or `new URLSearchParams()` construction.
        for container in [ContainerKind::FormData, ContainerKind::UrlSearchParams] {
            if find_container_constructor(view.body, container).is_some() {
                let scoped_view = extract_decoder_branch(&view, container).unwrap_or_else(|| view.clone());
                decoders.push(ModuleDecoder { container, view: scoped_view, name: name.clone() });
            }
        }
    }

    let mut used_decoders = BTreeSet::new();
    for enc in &encoders {
        if ctx.is_claimed(enc.view.span) {
            continue;
        }
        let best_dec = decoders
            .iter()
            .enumerate()
            .filter(|(idx, d)| !used_decoders.contains(idx) && d.container == enc.container && d.view.span != enc.view.span)
            .max_by_key(|(_, d)| pair_affinity(&enc.name, &d.name));

        let Some((dec_idx, dec)) = best_dec else { continue };
        used_decoders.insert(dec_idx);
        ctx.claim(enc.view.span);
        ctx.claim(dec.view.span);

        let codec_name = format!("{} / {}", enc.name, dec.name);
        out.push(build_codec_ir(ctx, codec_name, None, enc.container, &enc.view, &dec.view, enc.guard_span));
    }
}

fn pair_affinity(enc_name: &str, dec_name: &str) -> u8 {
    let e = enc_name.to_ascii_lowercase();
    let d = dec_name.to_ascii_lowercase();
    let pairs = [
        ("encode", "decode"),
        ("serialize", "deserialize"),
        ("toserializable", "fromserializable"),
        ("tojson", "fromjson"),
        ("stringify", "parse"),
        ("pack", "unpack"),
        ("write", "read"),
    ];
    for (ep, dp) in pairs {
        if e.contains(ep) && d.contains(dp) {
            let e_rest = e.replace(ep, "");
            let d_rest = d.replace(dp, "");
            if e_rest == d_rest {
                return 3;
            }
            return 2;
        }
    }
    1
}

fn build_codec_ir<'a>(
    ctx: &ExtractCtx<'a>,
    name: String,
    discriminator: Option<String>,
    container: ContainerKind,
    enc: &FnView<'a>,
    dec: &FnView<'a>,
    guard_span: Option<Span>,
) -> FieldsCodecIr {
    let enc_res = classify_encoder(enc);
    let dec_res = classify_decoder(dec, container);

    let enc_label = match enc_res.strategy {
        EncoderStrategy::LastWriteRecord => "encoder (last-write record overwrite)",
        EncoderStrategy::FirstWriteRecord => "encoder (first-write record drop)",
        EncoderStrategy::ArrayPromotionRecord => "encoder (scalar-to-array promotion)",
        EncoderStrategy::OrderedPairs => "encoder (ordered [key, value] pairs)",
        EncoderStrategy::Unknown => "encoder (opaque / unmodeled)",
    };
    let dec_label = match dec_res.strategy {
        DecoderStrategy::RecordSingleAppend => "decoder (single append per record key)",
        DecoderStrategy::RecordArrayFlattenAppend => "decoder (array-flattening append)",
        DecoderStrategy::RecordArrayFlattenSet => "decoder (array-flattening set — overwrites)",
        DecoderStrategy::PairsAppend => "decoder (ordered pairs append)",
        DecoderStrategy::PairsSet => "decoder (ordered pairs set — overwrites)",
        DecoderStrategy::UrlSearchParamsInit => "decoder (new URLSearchParams init)",
        DecoderStrategy::Unknown => "decoder (opaque / unmodeled)",
    };

    let encoder_site = ctx.site(enc_res.site_span.unwrap_or(enc.span), enc_label);
    let decoder_site = ctx.site(dec_res.site_span.unwrap_or(dec.span), dec_label);
    let guard_site = guard_span.map(|s| ctx.site(s, format!("{} type guard", container.as_str())));

    let id_key = format!("{}:{}:{}", ctx.path, container.as_str(), discriminator.as_deref().unwrap_or(name.as_str()));

    FieldsCodecIr {
        id_key,
        name,
        discriminator,
        container,
        path: ctx.path.to_string(),
        source_digest: ctx.source_digest.clone(),
        encoder_strategy: enc_res.strategy,
        decoder_strategy: dec_res.strategy,
        encoder_site,
        decoder_site,
        guard_site,
        encoder_note: enc_res.note,
        decoder_note: dec_res.note,
        filters_string_only: enc_res.filters_string_only,
        has_file_or_blob_branch: enc_res.has_file_or_blob_branch,
    }
}

// ---------------------------------------------------------------------------
// Encoder classification
// ---------------------------------------------------------------------------

struct EncoderClassification {
    strategy: EncoderStrategy,
    site_span: Option<Span>,
    note: Option<String>,
    filters_string_only: bool,
    has_file_or_blob_branch: bool,
}

fn classify_encoder(view: &FnView<'_>) -> EncoderClassification {
    let Some(param) = view.param_name.as_deref() else {
        return EncoderClassification {
            strategy: EncoderStrategy::Unknown,
            site_span: Some(view.span),
            note: Some("encoder has no named input parameter".to_string()),
            filters_string_only: false,
            has_file_or_blob_branch: false,
        };
    };

    match view.body {
        FnBody::Expr(expr) => classify_encoder_expr(expr, param).unwrap_or(EncoderClassification {
            strategy: EncoderStrategy::Unknown,
            site_span: Some(expr.span()),
            note: Some("opaque encoder expression".to_string()),
            filters_string_only: false,
            has_file_or_blob_branch: false,
        }),
        FnBody::Stmts(stmts) => classify_encoder_stmts(stmts, param, view.span),
    }
}

fn classify_encoder_expr(expr: &Expression<'_>, param: &str) -> Option<EncoderClassification> {
    let inner = expr.get_inner_expression();
    if is_object_from_entries_of(inner, param) {
        return Some(EncoderClassification {
            strategy: EncoderStrategy::LastWriteRecord,
            site_span: Some(inner.span()),
            note: Some("Object.fromEntries collapses repeated keys to last write".to_string()),
            filters_string_only: false,
            has_file_or_blob_branch: false,
        });
    }
    if is_ordered_pairs_expr_of(inner, param) {
        return Some(EncoderClassification {
            strategy: EncoderStrategy::OrderedPairs,
            site_span: Some(inner.span()),
            note: None,
            filters_string_only: false,
            has_file_or_blob_branch: false,
        });
    }
    // Check tagged wrapper objects or tuples such as `{ $type: 'FormData', value: Object.fromEntries(v) }`.
    match inner {
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop
                    && let Some(res) = classify_encoder_expr(&p.value, param)
                {
                    return Some(res);
                }
            }
            None
        }
        Expression::ArrayExpression(arr) => {
            for elem in &arr.elements {
                if let Some(e) = elem.as_expression()
                    && let Some(res) = classify_encoder_expr(e, param)
                {
                    return Some(res);
                }
            }
            None
        }
        _ => None,
    }
}

fn classify_encoder_stmts(stmts: &[Statement<'_>], param: &str, fallback_span: Span) -> EncoderClassification {
    let mut record_vars = BTreeSet::new();
    let mut array_vars = BTreeSet::new();
    let mut param_aliases: BTreeSet<String> = BTreeSet::from([param.to_string()]);
    let mut direct_result: Option<EncoderClassification> = None;

    // Pass 1: track local initializers and direct returns.
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(decl) => {
                collect_encoder_var_inits(decl, &mut record_vars, &mut array_vars, &mut param_aliases, &mut direct_result);
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument
                    && let Some(res) = classify_encoder_expr_with_aliases(arg, &param_aliases)
                {
                    return res;
                }
            }
            _ => {}
        }
    }

    // Pass 2: inspect iteration over `param` (or its aliases).
    let mut summary = LoopWriteSummary::default();
    for stmt in stmts {
        inspect_encoder_stmt(stmt, &param_aliases, &record_vars, &array_vars, &mut summary);
    }

    if summary.found_iteration {
        if summary.has_file_or_blob_branch && !summary.saw_string_path_write {
            return EncoderClassification {
                strategy: EncoderStrategy::Unknown,
                site_span: summary.site_span.or(Some(fallback_span)),
                note: Some("File/Blob-only branch; string entries not serialized".to_string()),
                filters_string_only: summary.filters_string_only,
                has_file_or_blob_branch: true,
            };
        }
        if summary.saw_ordered_pair_push {
            return EncoderClassification {
                strategy: EncoderStrategy::OrderedPairs,
                site_span: summary.site_span.or(Some(fallback_span)),
                note: None,
                filters_string_only: summary.filters_string_only,
                has_file_or_blob_branch: summary.has_file_or_blob_branch,
            };
        }
        if summary.saw_array_promotion {
            return EncoderClassification {
                strategy: EncoderStrategy::ArrayPromotionRecord,
                site_span: summary.site_span.or(Some(fallback_span)),
                note: None,
                filters_string_only: summary.filters_string_only,
                has_file_or_blob_branch: summary.has_file_or_blob_branch,
            };
        }
        if summary.saw_first_write_guarded_write && !summary.saw_unconditional_record_write {
            return EncoderClassification {
                strategy: EncoderStrategy::FirstWriteRecord,
                site_span: summary.site_span.or(Some(fallback_span)),
                note: Some("guards repeated keys and drops later values".to_string()),
                filters_string_only: summary.filters_string_only,
                has_file_or_blob_branch: summary.has_file_or_blob_branch,
            };
        }
        if summary.saw_unconditional_record_write || summary.saw_direct_record_write {
            return EncoderClassification {
                strategy: EncoderStrategy::LastWriteRecord,
                site_span: summary.site_span.or(Some(fallback_span)),
                note: None,
                filters_string_only: summary.filters_string_only,
                has_file_or_blob_branch: summary.has_file_or_blob_branch,
            };
        }
    }

    if let Some(direct) = direct_result {
        return direct;
    }

    EncoderClassification {
        strategy: EncoderStrategy::Unknown,
        site_span: Some(fallback_span),
        note: Some("opaque or unrecognized encoder implementation".to_string()),
        filters_string_only: summary.filters_string_only,
        has_file_or_blob_branch: summary.has_file_or_blob_branch,
    }
}

fn collect_encoder_var_inits(
    decl: &VariableDeclaration<'_>,
    record_vars: &mut BTreeSet<String>,
    array_vars: &mut BTreeSet<String>,
    param_aliases: &mut BTreeSet<String>,
    direct_result: &mut Option<EncoderClassification>,
) {
    for d in &decl.declarations {
        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
        let Some(init) = &d.init else { continue };
        let inner = init.get_inner_expression();
        let name = id.name.to_string();

        if is_empty_record_init(inner) {
            record_vars.insert(name);
        } else if is_empty_array_init(inner) {
            array_vars.insert(name);
        } else if let Some(res) = classify_encoder_expr_with_aliases(inner, param_aliases) {
            if direct_result.is_none() {
                *direct_result = Some(res);
            }
        } else if expr_is_param_or_entries(inner, param_aliases) {
            param_aliases.insert(name);
        }
    }
}

fn classify_encoder_expr_with_aliases(expr: &Expression<'_>, aliases: &BTreeSet<String>) -> Option<EncoderClassification> {
    for alias in aliases {
        if let Some(res) = classify_encoder_expr(expr, alias) {
            return Some(res);
        }
    }
    None
}

#[derive(Default)]
struct LoopWriteSummary {
    found_iteration: bool,
    saw_ordered_pair_push: bool,
    saw_array_promotion: bool,
    saw_first_write_guarded_write: bool,
    saw_unconditional_record_write: bool,
    saw_direct_record_write: bool,
    saw_string_path_write: bool,
    filters_string_only: bool,
    has_file_or_blob_branch: bool,
    site_span: Option<Span>,
}

#[derive(Clone, Default)]
struct GuardFlags {
    in_presence_true: bool,
    in_presence_false: bool,
    in_array_check: bool,
    in_file_blob: bool,
}

struct LoopEnv<'a> {
    record_vars: &'a BTreeSet<String>,
    array_vars: &'a BTreeSet<String>,
    key_var: String,
    val_var: String,
    entry_var: Option<String>,
    /// Local variables bound to `record[key]`, mapping `local_name -> record_name`.
    existing_aliases: BTreeMap<String, String>,
}

fn inspect_encoder_stmt(
    stmt: &Statement<'_>,
    param_aliases: &BTreeSet<String>,
    record_vars: &BTreeSet<String>,
    array_vars: &BTreeSet<String>,
    summary: &mut LoopWriteSummary,
) {
    match stmt {
        Statement::ExpressionStatement(es) => {
            if let Expression::CallExpression(call) = es.expression.get_inner_expression()
                && let Some((recv, "forEach")) = member_call_parts(&call.callee)
                && expr_is_param_or_entries(recv, param_aliases)
                && let Some(cb) = call.arguments.first().and_then(Argument::as_expression)
            {
                inspect_foreach_callback(cb.get_inner_expression(), record_vars, array_vars, summary);
            }
        }
        Statement::ForOfStatement(for_of) => {
            if expr_is_param_or_entries(&for_of.right, param_aliases)
                && let Some((key_var, val_var, entry_var)) = extract_for_of_pair_vars(&for_of.left)
            {
                summary.found_iteration = true;
                let mut env = LoopEnv { record_vars, array_vars, key_var, val_var, entry_var, existing_aliases: BTreeMap::new() };
                walk_encoder_loop_stmt(&for_of.body, &mut env, &GuardFlags::default(), summary);
            }
        }
        Statement::BlockStatement(block) => {
            for s in &block.body {
                inspect_encoder_stmt(s, param_aliases, record_vars, array_vars, summary);
            }
        }
        Statement::IfStatement(ifs) => {
            inspect_encoder_stmt(&ifs.consequent, param_aliases, record_vars, array_vars, summary);
            if let Some(alt) = &ifs.alternate {
                inspect_encoder_stmt(alt, param_aliases, record_vars, array_vars, summary);
            }
        }
        _ => {}
    }
}

fn inspect_foreach_callback(
    cb: &Expression<'_>,
    record_vars: &BTreeSet<String>,
    array_vars: &BTreeSet<String>,
    summary: &mut LoopWriteSummary,
) {
    let (params, body): (&oxc_ast::ast::FormalParameters<'_>, FnBody<'_>) = match cb {
        Expression::ArrowFunctionExpression(a) => {
            let Some(body) = arrow_fn_body(&a.body) else { return };
            (&a.params, body)
        }
        Expression::FunctionExpression(f) => {
            let Some(b) = &f.body else { return };
            (&f.params, FnBody::Stmts(&b.statements))
        }
        _ => return,
    };

    // `FormData.prototype.forEach((value, key) => ...)` passes value first, key second.
    let Some(val_var) = params.items.first().and_then(|p| binding_ident_name(&p.pattern)) else { return };
    let Some(key_var) = params.items.get(1).and_then(|p| binding_ident_name(&p.pattern)) else { return };

    summary.found_iteration = true;
    let mut env = LoopEnv {
        record_vars,
        array_vars,
        key_var: key_var.to_string(),
        val_var: val_var.to_string(),
        entry_var: None,
        existing_aliases: BTreeMap::new(),
    };

    match body {
        FnBody::Expr(expr) => walk_encoder_loop_expr(expr, &env, &GuardFlags::default(), summary),
        FnBody::Stmts(stmts) => walk_encoder_loop_block(stmts, &mut env, &GuardFlags::default(), summary),
    }
}

fn walk_encoder_loop_block(stmts: &[Statement<'_>], env: &mut LoopEnv<'_>, guards: &GuardFlags, summary: &mut LoopWriteSummary) {
    let mut active_guards = guards.clone();
    for stmt in stmts {
        // Track `const [key, value] = entry` when iterating `for (const entry of fd)`.
        if let Statement::VariableDeclaration(decl) = stmt {
            for d in &decl.declarations {
                if let (BindingPattern::ArrayPattern(arr), Some(init)) = (&d.id, &d.init)
                    && let Some(entry_name) = env.entry_var.as_deref()
                    && ident_name(init.get_inner_expression()) == Some(entry_name)
                {
                    if let Some(k) = arr.elements.first().and_then(|e| e.as_binding_pattern()).and_then(binding_ident_name) {
                        env.key_var = k.to_string();
                    }
                    if let Some(v) = arr.elements.get(1).and_then(|e| e.as_binding_pattern()).and_then(binding_ident_name) {
                        env.val_var = v.to_string();
                    }
                }
                if let (BindingPattern::BindingIdentifier(id), Some(init)) = (&d.id, &d.init)
                    && let Some(rec) = is_record_key_read(init.get_inner_expression(), env)
                {
                    env.existing_aliases.insert(id.name.to_string(), rec.to_string());
                }
            }
        }

        // Detect early-exit guards like `if (typeof value !== 'string') return` or `if (key in obj) return`.
        if let Statement::IfStatement(ifs) = stmt
            && ifs.alternate.is_none()
            && is_early_exit(&ifs.consequent)
        {
            if is_non_string_guard(&ifs.test, env) {
                summary.filters_string_only = true;
            }
            if is_file_or_blob_test(&ifs.test, env) {
                summary.has_file_or_blob_branch = true;
            }
            if matches!(classify_presence_test(&ifs.test, env), Some(PresencePolarity::Present)) {
                active_guards.in_presence_false = true;
            }
            continue;
        }

        walk_encoder_loop_stmt(stmt, env, &active_guards, summary);
    }
}

fn walk_encoder_loop_stmt(stmt: &Statement<'_>, env: &mut LoopEnv<'_>, guards: &GuardFlags, summary: &mut LoopWriteSummary) {
    match stmt {
        Statement::BlockStatement(block) => walk_encoder_loop_block(&block.body, env, guards, summary),
        Statement::IfStatement(ifs) => {
            let mut then_g = guards.clone();
            let mut else_g = guards.clone();

            if is_string_guard(&ifs.test, env) || is_non_string_guard(&ifs.test, env) {
                summary.filters_string_only = true;
            }

            if is_file_or_blob_test(&ifs.test, env) {
                summary.has_file_or_blob_branch = true;
                then_g.in_file_blob = true;
            }

            if let Some(pol) = classify_presence_test(&ifs.test, env) {
                match pol {
                    PresencePolarity::Present => {
                        then_g.in_presence_true = true;
                        else_g.in_presence_false = true;
                    }
                    PresencePolarity::Absent => {
                        then_g.in_presence_false = true;
                        else_g.in_presence_true = true;
                    }
                }
            }

            if is_array_check_on_existing(&ifs.test, env) {
                then_g.in_array_check = true;
            }

            walk_encoder_loop_stmt(&ifs.consequent, env, &then_g, summary);
            if let Some(alt) = &ifs.alternate {
                walk_encoder_loop_stmt(alt, env, &else_g, summary);
            }
        }
        Statement::ExpressionStatement(es) => {
            walk_encoder_loop_expr(&es.expression, env, guards, summary);
        }
        Statement::TryStatement(t) => {
            walk_encoder_loop_block(&t.block.body, env, guards, summary);
        }
        _ => {}
    }
}

fn walk_encoder_loop_expr(expr: &Expression<'_>, env: &LoopEnv<'_>, guards: &GuardFlags, summary: &mut LoopWriteSummary) {
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => {
            if let Some((recv, "push")) = member_call_parts(&call.callee) {
                let recv_inner = recv.get_inner_expression();
                // 1. `pairs.push([key, value])` or `pairs.push({ key, value })`
                if let Some(arr_name) = ident_name(recv_inner)
                    && env.array_vars.contains(arr_name)
                    && call.arguments.first().and_then(Argument::as_expression).is_some_and(|a| is_key_val_pair_expr(a, env))
                {
                    summary.saw_ordered_pair_push = true;
                    if !guards.in_file_blob {
                        summary.saw_string_path_write = true;
                    }
                    summary.site_span = Some(call.span);
                    return;
                }
                // 2. `existing.push(value)` or `record[key].push(value)` or `(record[key] ??= []).push(value)`
                let is_existing_push = ident_name(recv_inner).is_some_and(|n| env.existing_aliases.contains_key(n))
                    || is_record_key_read(recv_inner, env).is_some()
                    || is_record_key_bucket_assign(recv_inner, env);
                if is_existing_push && call.arguments.first().and_then(Argument::as_expression).is_some_and(|a| is_val_expr(a, env)) {
                    summary.saw_array_promotion = true;
                    if !guards.in_file_blob {
                        summary.saw_string_path_write = true;
                    }
                    summary.site_span = Some(call.span);
                }
            }
        }
        Expression::AssignmentExpression(assign) => {
            let Some(rec_name) = is_record_key_assign_target(&assign.left, env) else { return };
            let rhs = assign.right.get_inner_expression();

            if assign.operator == AssignmentOperator::LogicalNullish {
                if is_empty_array_init(rhs) {
                    // `(record[key] ??= []).push(value)` handled above; standalone init isn't a value write yet.
                    return;
                }
                if is_val_expr(rhs, env) {
                    summary.saw_first_write_guarded_write = true;
                    if !guards.in_file_blob {
                        summary.saw_string_path_write = true;
                    }
                    summary.site_span.get_or_insert(assign.span);
                    return;
                }
            }

            if assign.operator == AssignmentOperator::Assign {
                // `record[key] = [existing, value]` or `[...existing, value]` or ternary array promotion
                if is_array_promotion_rhs(rhs, rec_name, env) {
                    summary.saw_array_promotion = true;
                    if !guards.in_file_blob {
                        summary.saw_string_path_write = true;
                    }
                    summary.site_span = Some(assign.span);
                    return;
                }

                // `record[key] = value`
                if is_val_expr(rhs, env) {
                    summary.saw_direct_record_write = true;
                    if !guards.in_file_blob {
                        summary.saw_string_path_write = true;
                    }
                    if guards.in_presence_false {
                        summary.saw_first_write_guarded_write = true;
                    } else if !guards.in_presence_true {
                        summary.saw_unconditional_record_write = true;
                    }
                    summary.site_span.get_or_insert(assign.span);
                }
            }
        }
        Expression::LogicalExpression(log) => {
            walk_encoder_loop_expr(&log.left, env, guards, summary);
            walk_encoder_loop_expr(&log.right, env, guards, summary);
        }
        Expression::ConditionalExpression(cond) => {
            let mut then_g = guards.clone();
            let mut else_g = guards.clone();
            if let Some(pol) = classify_presence_test(&cond.test, env) {
                match pol {
                    PresencePolarity::Present => {
                        then_g.in_presence_true = true;
                        else_g.in_presence_false = true;
                    }
                    PresencePolarity::Absent => {
                        then_g.in_presence_false = true;
                        else_g.in_presence_true = true;
                    }
                }
            }
            if is_array_check_on_existing(&cond.test, env) {
                then_g.in_array_check = true;
            }
            walk_encoder_loop_expr(&cond.consequent, env, &then_g, summary);
            walk_encoder_loop_expr(&cond.alternate, env, &else_g, summary);
        }
        Expression::SequenceExpression(seq) => {
            for e in &seq.expressions {
                walk_encoder_loop_expr(e, env, guards, summary);
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Decoder classification
// ---------------------------------------------------------------------------

struct DecoderClassification {
    strategy: DecoderStrategy,
    site_span: Option<Span>,
    note: Option<String>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum MutateOp {
    Append,
    Set,
}

fn classify_decoder(view: &FnView<'_>, container: ContainerKind) -> DecoderClassification {
    let Some(param) = view.param_name.as_deref() else {
        return DecoderClassification {
            strategy: DecoderStrategy::Unknown,
            site_span: Some(view.span),
            note: Some("decoder has no named input parameter".to_string()),
        };
    };

    // Direct `new URLSearchParams(v)` or `new URLSearchParams(v.entries)`.
    if let Some((ctor_span, direct_init)) = find_direct_url_search_params_init(view.body, container, param) {
        let strategy = if view.param_is_pairs_type {
            DecoderStrategy::PairsAppend
        } else if view.param_is_record_type {
            DecoderStrategy::RecordSingleAppend
        } else {
            let _ = direct_init;
            DecoderStrategy::UrlSearchParamsInit
        };
        return DecoderClassification { strategy, site_span: Some(ctor_span), note: None };
    }

    let FnBody::Stmts(stmts) = view.body else {
        return DecoderClassification {
            strategy: DecoderStrategy::Unknown,
            site_span: Some(view.span),
            note: Some("opaque decoder expression".to_string()),
        };
    };

    let Some((fd_var, ctor_span)) = find_constructed_container_var(stmts, container) else {
        return DecoderClassification {
            strategy: DecoderStrategy::Unknown,
            site_span: Some(view.span),
            note: Some(format!("no local `new {}()` binding found", container.as_str())),
        };
    };

    let mut dec_summary = DecoderLoopSummary::default();
    for stmt in stmts {
        inspect_decoder_stmt(stmt, &fd_var, param, &mut dec_summary);
    }

    if dec_summary.saw_record_loop {
        if dec_summary.saw_array_flatten {
            let strategy = match dec_summary.mutate_op {
                Some(MutateOp::Set) => DecoderStrategy::RecordArrayFlattenSet,
                _ => DecoderStrategy::RecordArrayFlattenAppend,
            };
            return DecoderClassification {
                strategy,
                site_span: dec_summary.site_span.or(Some(ctor_span)),
                note: (strategy == DecoderStrategy::RecordArrayFlattenSet)
                    .then(|| "decoder flattens arrays using .set() instead of .append(), overwriting earlier entries".to_string()),
            };
        }
        if dec_summary.mutate_op.is_some() {
            return DecoderClassification {
                strategy: DecoderStrategy::RecordSingleAppend,
                site_span: dec_summary.site_span.or(Some(ctor_span)),
                note: None,
            };
        }
    }

    if dec_summary.saw_pairs_loop
        && let Some(op) = dec_summary.mutate_op
    {
        let strategy = match op {
            MutateOp::Append => DecoderStrategy::PairsAppend,
            MutateOp::Set => DecoderStrategy::PairsSet,
        };
        return DecoderClassification {
            strategy,
            site_span: dec_summary.site_span.or(Some(ctor_span)),
            note: (strategy == DecoderStrategy::PairsSet)
                .then(|| "decoder iterates ordered pairs but calls .set() instead of .append(), overwriting earlier entries".to_string()),
        };
    }

    DecoderClassification {
        strategy: DecoderStrategy::Unknown,
        site_span: Some(ctor_span),
        note: Some("opaque or unrecognized decoder reconstruction".to_string()),
    }
}

#[derive(Default)]
struct DecoderLoopSummary {
    saw_record_loop: bool,
    saw_pairs_loop: bool,
    saw_array_flatten: bool,
    mutate_op: Option<MutateOp>,
    site_span: Option<Span>,
}

fn inspect_decoder_stmt(stmt: &Statement<'_>, fd_var: &str, param: &str, summary: &mut DecoderLoopSummary) {
    match stmt {
        Statement::ExpressionStatement(es) => {
            if let Expression::CallExpression(call) = es.expression.get_inner_expression()
                && let Some((recv, "forEach")) = member_call_parts(&call.callee)
                && let Some(cb) = call.arguments.first().and_then(Argument::as_expression)
            {
                if is_object_entries_or_keys_of(recv, param) {
                    summary.saw_record_loop = true;
                    inspect_decoder_callback(cb.get_inner_expression(), fd_var, true, summary);
                } else if expr_refers_to_param_or_prop(recv, param) {
                    summary.saw_pairs_loop = true;
                    inspect_decoder_callback(cb.get_inner_expression(), fd_var, false, summary);
                }
            }
        }
        Statement::ForOfStatement(for_of) => {
            if is_object_entries_or_keys_of(&for_of.right, param) {
                summary.saw_record_loop = true;
                inspect_decoder_loop_body(&for_of.body, fd_var, true, summary);
            } else if expr_refers_to_param_or_prop(&for_of.right, param) {
                summary.saw_pairs_loop = true;
                inspect_decoder_loop_body(&for_of.body, fd_var, false, summary);
            }
        }
        Statement::ForInStatement(for_in) => {
            if expr_refers_to_param_or_prop(&for_in.right, param) {
                summary.saw_record_loop = true;
                inspect_decoder_loop_body(&for_in.body, fd_var, true, summary);
            }
        }
        Statement::ForStatement(for_stmt) => {
            let references_param = for_stmt.test.as_ref().is_some_and(|t| expr_mentions_ident(t, param))
                || for_stmt.init.as_ref().is_some_and(|i| match i {
                    ForStatementInit::VariableDeclaration(_) => false,
                    _ => false,
                });
            if references_param {
                summary.saw_pairs_loop = true;
                inspect_decoder_loop_body(&for_stmt.body, fd_var, false, summary);
            }
        }
        Statement::BlockStatement(block) => {
            for s in &block.body {
                inspect_decoder_stmt(s, fd_var, param, summary);
            }
        }
        Statement::IfStatement(ifs) => {
            inspect_decoder_stmt(&ifs.consequent, fd_var, param, summary);
            if let Some(alt) = &ifs.alternate {
                inspect_decoder_stmt(alt, fd_var, param, summary);
            }
        }
        _ => {}
    }
}

fn inspect_decoder_callback(cb: &Expression<'_>, fd_var: &str, is_record: bool, summary: &mut DecoderLoopSummary) {
    match cb {
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(b) => {
                for stmt in &b.statements {
                    inspect_decoder_loop_body(stmt, fd_var, is_record, summary);
                }
            }
            other => {
                if let Some(expr) = other.as_expression() {
                    inspect_decoder_expr(expr, fd_var, is_record, summary);
                }
            }
        },
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                for stmt in &body.statements {
                    inspect_decoder_loop_body(stmt, fd_var, is_record, summary);
                }
            }
        }
        _ => {}
    }
}

fn inspect_decoder_loop_body(stmt: &Statement<'_>, fd_var: &str, is_record: bool, summary: &mut DecoderLoopSummary) {
    match stmt {
        Statement::BlockStatement(block) => {
            for s in &block.body {
                inspect_decoder_loop_body(s, fd_var, is_record, summary);
            }
        }
        Statement::IfStatement(ifs) => {
            if is_record && is_array_is_array_call(&ifs.test) {
                summary.saw_array_flatten = true;
            }
            inspect_decoder_loop_body(&ifs.consequent, fd_var, is_record, summary);
            if let Some(alt) = &ifs.alternate {
                inspect_decoder_loop_body(alt, fd_var, is_record, summary);
            }
        }
        Statement::ForOfStatement(for_of) => {
            if is_record {
                summary.saw_array_flatten = true;
            }
            inspect_decoder_loop_body(&for_of.body, fd_var, is_record, summary);
        }
        Statement::ForStatement(for_stmt) => {
            if is_record {
                summary.saw_array_flatten = true;
            }
            inspect_decoder_loop_body(&for_stmt.body, fd_var, is_record, summary);
        }
        Statement::ExpressionStatement(es) => {
            inspect_decoder_expr(&es.expression, fd_var, is_record, summary);
        }
        _ => {}
    }
}

fn inspect_decoder_expr(expr: &Expression<'_>, fd_var: &str, is_record: bool, summary: &mut DecoderLoopSummary) {
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => {
            if let Some((recv, method)) = member_call_parts(&call.callee) {
                if ident_name(recv.get_inner_expression()) == Some(fd_var) {
                    if method == "append" {
                        summary.mutate_op = Some(MutateOp::Append);
                        summary.site_span = Some(call.span);
                    } else if method == "set" && (summary.mutate_op.is_none() || summary.saw_array_flatten) {
                        summary.mutate_op = Some(MutateOp::Set);
                        summary.site_span = Some(call.span);
                    }
                    return;
                }
                if is_record
                    && method == "forEach"
                    && let Some(cb) = call.arguments.first().and_then(Argument::as_expression)
                {
                    summary.saw_array_flatten = true;
                    inspect_decoder_callback(cb.get_inner_expression(), fd_var, is_record, summary);
                }
            }
        }
        Expression::ConditionalExpression(cond) => {
            if is_record && is_array_is_array_call(&cond.test) {
                summary.saw_array_flatten = true;
            }
            inspect_decoder_expr(&cond.consequent, fd_var, is_record, summary);
            inspect_decoder_expr(&cond.alternate, fd_var, is_record, summary);
        }
        Expression::LogicalExpression(log) => {
            inspect_decoder_expr(&log.left, fd_var, is_record, summary);
            inspect_decoder_expr(&log.right, fd_var, is_record, summary);
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// AST predicates and helpers
// ---------------------------------------------------------------------------

fn arrow_fn_body<'a>(body: &'a ArrowFunctionBody<'a>) -> Option<FnBody<'a>> {
    match body {
        ArrowFunctionBody::FunctionBody(b) => Some(FnBody::Stmts(&b.statements)),
        other => other.as_expression().map(FnBody::Expr),
    }
}

fn expr_as_fn<'a>(expr: &'a Expression<'a>, name_hint: Option<String>) -> Option<FnView<'a>> {
    match expr.get_inner_expression() {
        Expression::ArrowFunctionExpression(a) => {
            let (param_name, param_container, param_is_pairs_type, param_is_record_type) = first_param_info(&a.params.items);
            let body = arrow_fn_body(&a.body)?;
            Some(FnView { span: a.span, param_name, param_container, param_is_pairs_type, param_is_record_type, body, name_hint })
        }
        Expression::FunctionExpression(f) => function_as_view(f, name_hint),
        _ => None,
    }
}

fn function_as_view<'a>(f: &'a oxc_ast::ast::Function<'a>, name_hint: Option<String>) -> Option<FnView<'a>> {
    let body = f.body.as_ref()?;
    let (param_name, param_container, param_is_pairs_type, param_is_record_type) = first_param_info(&f.params.items);
    Some(FnView {
        span: f.span,
        param_name,
        param_container,
        param_is_pairs_type,
        param_is_record_type,
        body: FnBody::Stmts(&body.statements),
        name_hint,
    })
}

fn first_param_info(
    items: &oxc_allocator::Vec<'_, oxc_ast::ast::FormalParameter<'_>>,
) -> (Option<String>, Option<ContainerKind>, bool, bool) {
    let Some(first) = items.first() else {
        return (None, None, false, false);
    };
    let name = binding_ident_name(&first.pattern).map(String::from);
    let ty = first.type_annotation.as_ref().map(|a| &a.type_annotation);
    let container = ty.and_then(ts_type_container);
    let is_pairs = ty.is_some_and(ts_type_is_pairs);
    let is_record = ty.is_some_and(ts_type_is_record);
    (name, container, is_pairs, is_record)
}

fn ts_type_container(ty: &TSType<'_>) -> Option<ContainerKind> {
    match ty {
        TSType::TSTypeReference(r) => match &r.type_name {
            TSTypeName::IdentifierReference(id) if id.name == "FormData" => Some(ContainerKind::FormData),
            TSTypeName::IdentifierReference(id) if id.name == "URLSearchParams" => Some(ContainerKind::UrlSearchParams),
            _ => None,
        },
        TSType::TSUnionType(u) => u.types.iter().find_map(ts_type_container),
        _ => None,
    }
}

fn ts_type_is_pairs(ty: &TSType<'_>) -> bool {
    match ty {
        TSType::TSArrayType(arr) => matches!(&arr.element_type, TSType::TSTupleType(_)),
        TSType::TSTypeReference(r) => {
            matches!(&r.type_name, TSTypeName::IdentifierReference(id) if id.name == "Array" || id.name == "ReadonlyArray")
                && r.type_arguments.as_ref().is_some_and(|args| args.params.first().is_some_and(|p| matches!(p, TSType::TSTupleType(_))))
        }
        _ => false,
    }
}

fn ts_type_is_record(ty: &TSType<'_>) -> bool {
    matches!(ty, TSType::TSTypeReference(r) if matches!(&r.type_name, TSTypeName::IdentifierReference(id) if id.name == "Record"))
}

fn detect_guard_fn(view: &FnView<'_>) -> Option<(ContainerKind, Span)> {
    match view.body {
        FnBody::Expr(expr) => detect_instanceof_expr(expr).map(|(c, _, s)| (c, s)),
        FnBody::Stmts(stmts) => {
            if stmts.len() == 1
                && let Statement::ReturnStatement(ret) = &stmts[0]
                && let Some(arg) = &ret.argument
            {
                return detect_instanceof_expr(arg).map(|(c, _, s)| (c, s));
            }
            None
        }
    }
}

fn detect_instanceof_expr(expr: &Expression<'_>) -> Option<(ContainerKind, String, Span)> {
    match expr.get_inner_expression() {
        Expression::BinaryExpression(bin) if bin.operator == BinaryOperator::Instanceof => {
            let lhs = ident_name(bin.left.get_inner_expression())?.to_string();
            let rhs = ident_name(bin.right.get_inner_expression())?;
            let container = match rhs {
                "FormData" => ContainerKind::FormData,
                "URLSearchParams" => ContainerKind::UrlSearchParams,
                _ => return None,
            };
            Some((container, lhs, bin.span))
        }
        Expression::LogicalExpression(log) if log.operator == LogicalOperator::And => {
            detect_instanceof_expr(&log.right).or_else(|| detect_instanceof_expr(&log.left))
        }
        _ => None,
    }
}

fn detect_instanceof_in_body(body: FnBody<'_>) -> Option<(ContainerKind, String, Span)> {
    match body {
        FnBody::Expr(expr) => detect_instanceof_expr(expr),
        FnBody::Stmts(stmts) => stmts.iter().find_map(|s| match s {
            Statement::IfStatement(ifs) => detect_instanceof_expr(&ifs.test),
            Statement::ReturnStatement(ret) => ret.argument.as_ref().and_then(detect_instanceof_expr),
            _ => None,
        }),
    }
}

fn extract_instanceof_branch<'a>(view: &FnView<'a>) -> Option<(ContainerKind, FnView<'a>, Span)> {
    let FnBody::Stmts(stmts) = view.body else { return None };
    for stmt in stmts {
        if let Statement::IfStatement(ifs) = stmt
            && let Some((container, ident, guard_span)) = detect_instanceof_expr(&ifs.test)
        {
            let branch_body = match &ifs.consequent {
                Statement::BlockStatement(b) => FnBody::Stmts(&b.body),
                other => FnBody::Stmts(std::slice::from_ref(other)),
            };
            let branch_view = FnView {
                span: ifs.consequent.span(),
                param_name: Some(ident),
                param_container: Some(container),
                param_is_pairs_type: false,
                param_is_record_type: false,
                body: branch_body,
                name_hint: view.name_hint.clone(),
            };
            return Some((container, branch_view, guard_span));
        }
    }
    None
}

fn extract_decoder_branch<'a>(view: &FnView<'a>, container: ContainerKind) -> Option<FnView<'a>> {
    let FnBody::Stmts(stmts) = view.body else { return None };
    for stmt in stmts {
        if let Statement::IfStatement(ifs) = stmt {
            let branch_body = match &ifs.consequent {
                Statement::BlockStatement(b) => FnBody::Stmts(&b.body),
                other => FnBody::Stmts(std::slice::from_ref(other)),
            };
            if find_container_constructor(branch_body, container).is_some() {
                return Some(FnView {
                    span: ifs.consequent.span(),
                    param_name: view.param_name.clone(),
                    param_container: None,
                    param_is_pairs_type: view.param_is_pairs_type,
                    param_is_record_type: view.param_is_record_type,
                    body: branch_body,
                    name_hint: view.name_hint.clone(),
                });
            }
        }
    }
    None
}

fn detect_any_container_constructor(body: FnBody<'_>) -> Option<ContainerKind> {
    if find_container_constructor(body, ContainerKind::FormData).is_some() {
        Some(ContainerKind::FormData)
    } else if find_container_constructor(body, ContainerKind::UrlSearchParams).is_some() {
        Some(ContainerKind::UrlSearchParams)
    } else {
        None
    }
}

fn find_container_constructor(body: FnBody<'_>, container: ContainerKind) -> Option<Span> {
    match body {
        FnBody::Expr(expr) => expr_has_container_new(expr, container),
        FnBody::Stmts(stmts) => stmts.iter().find_map(|s| stmt_has_container_new(s, container)),
    }
}

fn stmt_has_container_new(stmt: &Statement<'_>, container: ContainerKind) -> Option<Span> {
    match stmt {
        Statement::VariableDeclaration(decl) => {
            decl.declarations.iter().find_map(|d| d.init.as_ref().and_then(|e| expr_has_container_new(e, container)))
        }
        Statement::ReturnStatement(ret) => ret.argument.as_ref().and_then(|e| expr_has_container_new(e, container)),
        Statement::ExpressionStatement(es) => expr_has_container_new(&es.expression, container),
        Statement::BlockStatement(b) => b.body.iter().find_map(|s| stmt_has_container_new(s, container)),
        Statement::IfStatement(ifs) => stmt_has_container_new(&ifs.consequent, container)
            .or_else(|| ifs.alternate.as_ref().and_then(|a| stmt_has_container_new(a, container))),
        _ => None,
    }
}

fn expr_has_container_new(expr: &Expression<'_>, container: ContainerKind) -> Option<Span> {
    match expr.get_inner_expression() {
        Expression::NewExpression(ne) => {
            if ident_name(ne.callee.get_inner_expression()) == Some(container.as_str()) {
                Some(ne.span)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn find_direct_url_search_params_init(body: FnBody<'_>, container: ContainerKind, param: &str) -> Option<(Span, bool)> {
    if container != ContainerKind::UrlSearchParams {
        return None;
    }
    let check_new = |expr: &Expression<'_>| -> Option<(Span, bool)> {
        if let Expression::NewExpression(ne) = expr.get_inner_expression()
            && ident_name(ne.callee.get_inner_expression()) == Some("URLSearchParams")
            && let Some(arg) = ne.arguments.first().and_then(Argument::as_expression)
            && expr_refers_to_param_or_prop(arg, param)
        {
            return Some((ne.span, true));
        }
        None
    };
    match body {
        FnBody::Expr(expr) => check_new(expr),
        FnBody::Stmts(stmts) => stmts.iter().find_map(|s| match s {
            Statement::ReturnStatement(ret) => ret.argument.as_ref().and_then(check_new),
            _ => None,
        }),
    }
}

fn find_constructed_container_var(stmts: &[Statement<'_>], container: ContainerKind) -> Option<(String, Span)> {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(decl) => {
                for d in &decl.declarations {
                    if let (BindingPattern::BindingIdentifier(id), Some(init)) = (&d.id, &d.init)
                        && let Some(span) = expr_has_container_new(init, container)
                    {
                        return Some((id.name.to_string(), span));
                    }
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(found) = find_constructed_container_var(&b.body, container) {
                    return Some(found);
                }
            }
            Statement::IfStatement(ifs) => {
                if let Statement::BlockStatement(b) = &ifs.consequent
                    && let Some(found) = find_constructed_container_var(&b.body, container)
                {
                    return Some(found);
                }
            }
            _ => {}
        }
    }
    None
}

fn is_object_from_entries_of(expr: &Expression<'_>, param: &str) -> bool {
    let Expression::CallExpression(call) = expr.get_inner_expression() else { return false };
    let Some((recv, "fromEntries")) = member_call_parts(&call.callee) else { return false };
    if ident_name(recv.get_inner_expression()) != Some("Object") {
        return false;
    }
    let Some(arg) = call.arguments.first().and_then(Argument::as_expression) else { return false };
    expr_is_single_param_or_entries(arg, param)
}

fn is_ordered_pairs_expr_of(expr: &Expression<'_>, param: &str) -> bool {
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => {
            if let Some((recv, method)) = member_call_parts(&call.callee) {
                if ident_name(recv.get_inner_expression()) == Some("Array") && method == "from" {
                    return call
                        .arguments
                        .first()
                        .and_then(Argument::as_expression)
                        .is_some_and(|a| expr_is_single_param_or_entries(a, param));
                }
                if method == "filter" {
                    return is_ordered_pairs_expr_of(recv, param);
                }
            }
            false
        }
        Expression::ArrayExpression(arr) => {
            arr.elements.len() == 1
                && matches!(
                    &arr.elements[0],
                    ArrayExpressionElement::SpreadElement(sp) if expr_is_single_param_or_entries(&sp.argument, param)
                )
        }
        _ => false,
    }
}

fn expr_is_single_param_or_entries(expr: &Expression<'_>, param: &str) -> bool {
    let inner = expr.get_inner_expression();
    if ident_name(inner) == Some(param) {
        return true;
    }
    if let Expression::CallExpression(call) = inner
        && let Some((recv, "entries")) = member_call_parts(&call.callee)
        && ident_name(recv.get_inner_expression()) == Some(param)
    {
        return true;
    }
    false
}

fn expr_is_param_or_entries(expr: &Expression<'_>, aliases: &BTreeSet<String>) -> bool {
    aliases.iter().any(|a| expr_is_single_param_or_entries(expr, a))
}

fn is_empty_record_init(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::ObjectExpression(obj) => obj.properties.is_empty(),
        Expression::CallExpression(call) => member_call_parts(&call.callee)
            .is_some_and(|(recv, m)| ident_name(recv.get_inner_expression()) == Some("Object") && m == "create"),
        _ => false,
    }
}

fn is_empty_array_init(expr: &Expression<'_>) -> bool {
    matches!(expr.get_inner_expression(), Expression::ArrayExpression(arr) if arr.elements.is_empty())
}

fn extract_for_of_pair_vars(left: &ForStatementLeft<'_>) -> Option<(String, String, Option<String>)> {
    let ForStatementLeft::VariableDeclaration(decl) = left else { return None };
    let first = decl.declarations.first()?;
    match &first.id {
        BindingPattern::ArrayPattern(arr) => {
            let k = arr.elements.first().and_then(|e| e.as_binding_pattern()).and_then(binding_ident_name)?;
            let v = arr.elements.get(1).and_then(|e| e.as_binding_pattern()).and_then(binding_ident_name)?;
            Some((k.to_string(), v.to_string(), None))
        }
        BindingPattern::BindingIdentifier(id) => Some((String::new(), String::new(), Some(id.name.to_string()))),
        _ => None,
    }
}

fn is_key_expr(expr: &Expression<'_>, env: &LoopEnv<'_>) -> bool {
    let inner = expr.get_inner_expression();
    if !env.key_var.is_empty() && ident_name(inner) == Some(env.key_var.as_str()) {
        return true;
    }
    if let Some(entry) = env.entry_var.as_deref()
        && let Expression::ComputedMemberExpression(m) = inner
        && ident_name(m.object.get_inner_expression()) == Some(entry)
        && matches!(m.expression.get_inner_expression(), Expression::NumericLiteral(n) if n.value == 0.0)
    {
        return true;
    }
    false
}

fn is_val_expr(expr: &Expression<'_>, env: &LoopEnv<'_>) -> bool {
    let inner = expr.get_inner_expression();
    if !env.val_var.is_empty() && ident_name(inner) == Some(env.val_var.as_str()) {
        return true;
    }
    if let Some(entry) = env.entry_var.as_deref()
        && let Expression::ComputedMemberExpression(m) = inner
        && ident_name(m.object.get_inner_expression()) == Some(entry)
        && matches!(m.expression.get_inner_expression(), Expression::NumericLiteral(n) if n.value == 1.0)
    {
        return true;
    }
    false
}

fn is_key_val_pair_expr(expr: &Expression<'_>, env: &LoopEnv<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::ArrayExpression(arr) if arr.elements.len() == 2 => {
            arr.elements[0].as_expression().is_some_and(|e| is_key_expr(e, env))
                && arr.elements[1].as_expression().is_some_and(|e| is_val_expr(e, env))
        }
        Expression::ObjectExpression(obj) => {
            let mut has_k = false;
            let mut has_v = false;
            for p in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(prop) = p {
                    if is_key_expr(&prop.value, env) {
                        has_k = true;
                    }
                    if is_val_expr(&prop.value, env) {
                        has_v = true;
                    }
                }
            }
            has_k && has_v
        }
        _ => false,
    }
}

fn is_record_key_read<'a>(expr: &Expression<'_>, env: &'a LoopEnv<'a>) -> Option<&'a str> {
    let Expression::ComputedMemberExpression(m) = expr.get_inner_expression() else { return None };
    let obj_name = ident_name(m.object.get_inner_expression())?;
    if !env.record_vars.contains(obj_name) || !is_key_expr(&m.expression, env) {
        return None;
    }
    env.record_vars.get(obj_name).map(String::as_str)
}

fn is_record_key_assign_target<'a>(target: &AssignmentTarget<'_>, env: &'a LoopEnv<'a>) -> Option<&'a str> {
    let AssignmentTarget::ComputedMemberExpression(m) = target else { return None };
    let obj_name = ident_name(m.object.get_inner_expression())?;
    if !env.record_vars.contains(obj_name) || !is_key_expr(&m.expression, env) {
        return None;
    }
    env.record_vars.get(obj_name).map(String::as_str)
}

fn is_record_key_bucket_assign(expr: &Expression<'_>, env: &LoopEnv<'_>) -> bool {
    if let Expression::AssignmentExpression(assign) = expr.get_inner_expression()
        && matches!(assign.operator, AssignmentOperator::LogicalNullish | AssignmentOperator::LogicalOr)
        && is_record_key_assign_target(&assign.left, env).is_some()
        && is_empty_array_init(&assign.right)
    {
        return true;
    }
    false
}

fn is_existing_ref(expr: &Expression<'_>, rec_name: &str, env: &LoopEnv<'_>) -> bool {
    let inner = expr.get_inner_expression();
    if let Some(name) = ident_name(inner)
        && env.existing_aliases.get(name).is_some_and(|r| r == rec_name)
    {
        return true;
    }
    is_record_key_read(inner, env) == Some(rec_name)
}

fn is_array_promotion_rhs(expr: &Expression<'_>, rec_name: &str, env: &LoopEnv<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::ArrayExpression(arr) => {
            let mut has_val = false;
            let mut has_existing = false;
            for elem in &arr.elements {
                match elem {
                    ArrayExpressionElement::SpreadElement(sp) => {
                        let arg = sp.argument.get_inner_expression();
                        if is_existing_ref(arg, rec_name, env) {
                            has_existing = true;
                        } else if let Expression::LogicalExpression(log) = arg
                            && is_existing_ref(&log.left, rec_name, env)
                        {
                            has_existing = true;
                        }
                    }
                    other => {
                        if let Some(e) = other.as_expression() {
                            if is_val_expr(e, env) {
                                has_val = true;
                            }
                            if is_existing_ref(e, rec_name, env) {
                                has_existing = true;
                            }
                        }
                    }
                }
            }
            has_val && has_existing
        }
        Expression::ConditionalExpression(cond) => {
            is_array_promotion_rhs(&cond.consequent, rec_name, env) || is_array_promotion_rhs(&cond.alternate, rec_name, env)
        }
        _ => false,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PresencePolarity {
    Present,
    Absent,
}

fn classify_presence_test(expr: &Expression<'_>, env: &LoopEnv<'_>) -> Option<PresencePolarity> {
    match expr.get_inner_expression() {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            let inner = u.argument.get_inner_expression();
            if let Some(pol) = classify_presence_test(inner, env) {
                return Some(match pol {
                    PresencePolarity::Present => PresencePolarity::Absent,
                    PresencePolarity::Absent => PresencePolarity::Present,
                });
            }
            if is_any_existing_expr(inner, env) {
                return Some(PresencePolarity::Absent);
            }
            None
        }
        Expression::BinaryExpression(bin) => match bin.operator {
            BinaryOperator::In => {
                let lhs_is_key = is_key_expr(&bin.left, env);
                let rhs_is_rec = ident_name(bin.right.get_inner_expression()).is_some_and(|n| env.record_vars.contains(n));
                (lhs_is_key && rhs_is_rec).then_some(PresencePolarity::Present)
            }
            BinaryOperator::StrictInequality | BinaryOperator::Inequality => {
                let is_ex = (is_any_existing_expr(&bin.left, env) && is_undefined_or_null(&bin.right))
                    || (is_any_existing_expr(&bin.right, env) && is_undefined_or_null(&bin.left));
                is_ex.then_some(PresencePolarity::Present)
            }
            BinaryOperator::StrictEquality | BinaryOperator::Equality => {
                let is_ex = (is_any_existing_expr(&bin.left, env) && is_undefined_or_null(&bin.right))
                    || (is_any_existing_expr(&bin.right, env) && is_undefined_or_null(&bin.left));
                is_ex.then_some(PresencePolarity::Absent)
            }
            _ => None,
        },
        Expression::CallExpression(call) => {
            // `Object.hasOwn(obj, key)` or `Object.prototype.hasOwnProperty.call(obj, key)` or `obj.hasOwnProperty(key)`
            let (recv, method) = member_call_parts(&call.callee)?;
            if method == "hasOwn" && ident_name(recv.get_inner_expression()) == Some("Object") && call.arguments.len() >= 2 {
                let a0 = call.arguments[0].as_expression().and_then(|e| ident_name(e.get_inner_expression()));
                let a1 = call.arguments[1].as_expression();
                if a0.is_some_and(|n| env.record_vars.contains(n)) && a1.is_some_and(|e| is_key_expr(e, env)) {
                    return Some(PresencePolarity::Present);
                }
            }
            if method == "call" && member_call_parts(recv).is_some_and(|(_, m)| m == "hasOwnProperty") && call.arguments.len() >= 2 {
                let a0 = call.arguments[0].as_expression().and_then(|e| ident_name(e.get_inner_expression()));
                let a1 = call.arguments[1].as_expression();
                if a0.is_some_and(|n| env.record_vars.contains(n)) && a1.is_some_and(|e| is_key_expr(e, env)) {
                    return Some(PresencePolarity::Present);
                }
            }
            if method == "hasOwnProperty"
                && ident_name(recv.get_inner_expression()).is_some_and(|n| env.record_vars.contains(n))
                && call.arguments.first().and_then(Argument::as_expression).is_some_and(|e| is_key_expr(e, env))
            {
                return Some(PresencePolarity::Present);
            }
            None
        }
        other => is_any_existing_expr(other, env).then_some(PresencePolarity::Present),
    }
}

fn is_any_existing_expr(expr: &Expression<'_>, env: &LoopEnv<'_>) -> bool {
    let inner = expr.get_inner_expression();
    ident_name(inner).is_some_and(|n| env.existing_aliases.contains_key(n)) || is_record_key_read(inner, env).is_some()
}

fn is_array_check_on_existing(expr: &Expression<'_>, env: &LoopEnv<'_>) -> bool {
    let Expression::CallExpression(call) = expr.get_inner_expression() else { return false };
    let Some((recv, "isArray")) = member_call_parts(&call.callee) else { return false };
    ident_name(recv.get_inner_expression()) == Some("Array")
        && call.arguments.first().and_then(Argument::as_expression).is_some_and(|a| is_any_existing_expr(a, env))
}

fn is_array_is_array_call(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => {
            member_call_parts(&call.callee).is_some_and(|(r, m)| ident_name(r.get_inner_expression()) == Some("Array") && m == "isArray")
        }
        Expression::BinaryExpression(bin) if bin.operator == BinaryOperator::Instanceof => {
            ident_name(bin.right.get_inner_expression()) == Some("Array")
        }
        _ => false,
    }
}

fn is_string_guard(expr: &Expression<'_>, env: &LoopEnv<'_>) -> bool {
    let Expression::BinaryExpression(bin) = expr.get_inner_expression() else { return false };
    matches!(bin.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) && is_typeof_val_string(&bin.left, &bin.right, env)
}

fn is_non_string_guard(expr: &Expression<'_>, env: &LoopEnv<'_>) -> bool {
    let Expression::BinaryExpression(bin) = expr.get_inner_expression() else { return false };
    matches!(bin.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality)
        && is_typeof_val_string(&bin.left, &bin.right, env)
}

fn is_typeof_val_string(lhs: &Expression<'_>, rhs: &Expression<'_>, env: &LoopEnv<'_>) -> bool {
    let check = |a: &Expression<'_>, b: &Expression<'_>| {
        matches!(a.get_inner_expression(), Expression::UnaryExpression(u) if u.operator == UnaryOperator::Typeof && is_val_expr(&u.argument, env))
            && string_literal_value(b) == Some("string")
    };
    check(lhs, rhs) || check(rhs, lhs)
}

fn is_file_or_blob_test(expr: &Expression<'_>, env: &LoopEnv<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::BinaryExpression(bin) if bin.operator == BinaryOperator::Instanceof => {
            is_val_expr(&bin.left, env) && matches!(ident_name(bin.right.get_inner_expression()), Some("File" | "Blob"))
        }
        Expression::LogicalExpression(log) => is_file_or_blob_test(&log.left, env) || is_file_or_blob_test(&log.right, env),
        _ => false,
    }
}

fn is_early_exit(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(_) | Statement::ContinueStatement(_) => true,
        Statement::BlockStatement(b) => b.body.len() == 1 && is_early_exit(&b.body[0]),
        _ => false,
    }
}

fn is_undefined_or_null(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::NullLiteral(_) => true,
        Expression::Identifier(id) => id.name == "undefined",
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Void => true,
        _ => false,
    }
}

fn is_object_entries_or_keys_of(expr: &Expression<'_>, param: &str) -> bool {
    let Expression::CallExpression(call) = expr.get_inner_expression() else { return false };
    let Some((recv, method)) = member_call_parts(&call.callee) else { return false };
    if ident_name(recv.get_inner_expression()) != Some("Object") || !matches!(method, "entries" | "keys") {
        return false;
    }
    call.arguments.first().and_then(Argument::as_expression).is_some_and(|a| expr_refers_to_param_or_prop(a, param))
}

fn expr_refers_to_param_or_prop(expr: &Expression<'_>, param: &str) -> bool {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => id.name == param,
        Expression::StaticMemberExpression(m) => expr_refers_to_param_or_prop(&m.object, param),
        Expression::ComputedMemberExpression(m) => expr_refers_to_param_or_prop(&m.object, param),
        _ => false,
    }
}

fn expr_mentions_ident(expr: &Expression<'_>, name: &str) -> bool {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => id.name == name,
        Expression::BinaryExpression(b) => expr_mentions_ident(&b.left, name) || expr_mentions_ident(&b.right, name),
        Expression::StaticMemberExpression(m) => expr_mentions_ident(&m.object, name),
        Expression::ComputedMemberExpression(m) => expr_mentions_ident(&m.object, name) || expr_mentions_ident(&m.expression, name),
        _ => false,
    }
}

fn format_factory_name(
    semantic: &Semantic<'_>,
    call_id: NodeId,
    call: &CallExpression<'_>,
    discriminator: Option<&str>,
    container: ContainerKind,
) -> String {
    let callee_name = match call.callee.get_inner_expression() {
        Expression::Identifier(id) => Some(id.name.to_string()),
        Expression::StaticMemberExpression(m) => Some(m.property.name.to_string()),
        _ => None,
    };
    let parent = semantic.nodes().parent_id(call_id);
    let var_name = match semantic.nodes().kind(parent) {
        AstKind::VariableDeclarator(d) => binding_ident_name(&d.id).map(String::from),
        AstKind::ObjectProperty(p) => local::key_name(&p.key).map(String::from),
        _ => None,
    };
    if let Some(vn) = var_name {
        return vn;
    }
    match (callee_name, discriminator) {
        (Some(c), Some(d)) => format!("{c}('{d}')"),
        (Some(c), None) => format!("{c}({})", container.as_str()),
        (None, Some(d)) => format!("{} ('{d}')", container.as_str()),
        (None, None) => format!("{} codec", container.as_str()),
    }
}

fn format_object_name(semantic: &Semantic<'_>, obj_id: NodeId, discriminator: Option<&str>, container: ContainerKind) -> String {
    let parent = semantic.nodes().parent_id(obj_id);
    let binding = match semantic.nodes().kind(parent) {
        AstKind::VariableDeclarator(d) => binding_ident_name(&d.id).map(String::from),
        AstKind::ObjectProperty(p) => local::key_name(&p.key).map(String::from),
        AstKind::CallExpression(c) => match c.callee.get_inner_expression() {
            Expression::Identifier(id) => Some(id.name.to_string()),
            _ => None,
        },
        _ => None,
    };
    match (binding, discriminator) {
        (Some(b), Some(d)) => format!("{b} ('{d}')"),
        (Some(b), None) => b,
        (None, Some(d)) => format!("{} ('{d}')", container.as_str()),
        (None, None) => format!("{} codec", container.as_str()),
    }
}

fn member_call_parts<'a>(callee: &'a Expression<'a>) -> Option<(&'a Expression<'a>, &'a str)> {
    match callee.get_inner_expression() {
        Expression::StaticMemberExpression(m) => Some((&m.object, m.property.name.as_str())),
        Expression::ComputedMemberExpression(m) => Some((&m.object, string_literal_value(&m.expression)?)),
        _ => None,
    }
}

fn ident_name<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => Some(id.name.as_str()),
        _ => None,
    }
}

fn binding_ident_name<'a>(pat: &'a BindingPattern<'a>) -> Option<&'a str> {
    match pat {
        BindingPattern::BindingIdentifier(id) => Some(id.name.as_str()),
        BindingPattern::AssignmentPattern(ap) => binding_ident_name(&ap.left),
        _ => None,
    }
}

fn string_literal_value<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match expr.get_inner_expression() {
        Expression::StringLiteral(s) => s.value.as_str(),
        _ => None,
    }
}

fn compact_snippet(raw: &str) -> String {
    let collapsed = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if collapsed.chars().count() <= 120 {
        collapsed
    } else {
        let mut s: String = collapsed.chars().take(117).collect();
        s.push_str("...");
        s
    }
}
