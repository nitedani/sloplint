//! Front-end AST extractor for chunked UTF-8 byte-decoding sites (`--study chunks`).
//! Keeps all parser and semantic inspection inside `src/front/`.

use super::fingerprint;
use super::local::{self, LineIndex};
use crate::model::{FileKind, Program};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, ClassElement, Expression,
    NewExpression, ObjectPropertyKind, TSType, TSTypeName,
};
use oxc_parser::Parser;
use oxc_semantic::{NodeId, Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, SourceType, Span};

const INCREMENTAL_METHOD_NAMES: &[&str] = &[
    "write",
    "_write",
    "transform",
    "_transform",
    "ondata",
    "handledata",
    "onchunk",
    "handlechunk",
    "pushchunk",
    "feed",
    "pull",
    "readchunk",
    "poll",
    "drain",
    "consumechunk",
    "processchunk",
];

const STREAM_CONSTRUCTORS: &[&str] = &["Writable", "Transform", "Duplex", "WritableStream", "TransformStream"];

const WHOLE_INPUT_CALLEES: &[&str] = &["readFileSync", "readFile", "arrayBuffer", "bytes"];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DecodeKind {
    BufferToString,
    FreshTextDecoder,
    StatelessTextDecoder,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChunkReaderSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub function_name: String,
    pub decode_snippet: String,
    pub decode_kind: DecodeKind,
    pub has_line_split: bool,
    pub expects_json: bool,
    pub has_persistent_decoder: bool,
    pub source_digest: String,
}

/// Extracts all candidate chunked UTF-8 decoder sites across production source files in `program`.
pub fn extract_program(program: &Program) -> Vec<ChunkReaderSite> {
    let mut sites = Vec::new();
    for file in &program.files {
        if file.kind != FileKind::Source {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        if !text.contains("toString") && !text.contains("TextDecoder") {
            continue;
        }
        let allocator = Allocator::default();
        let source_type = SourceType::from_path(file.path.as_str()).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
        extract_file(file.path.as_str(), text, &semantic, &mut sites);
    }
    sites.sort_by(|a, b| a.path.cmp(&b.path).then_with(|| a.line.cmp(&b.line)).then_with(|| a.column.cmp(&b.column)));
    sites.dedup_by(|a, b| a.path == b.path && a.line == b.line && a.column == b.column);
    sites
}

fn extract_file(path: &str, text: &str, semantic: &Semantic<'_>, out: &mut Vec<ChunkReaderSite>) {
    let lines = LineIndex::new(text);
    let source_digest = format!("xxh3:{:032x}", xxhash_rust::xxh3::xxh3_128(text.as_bytes()));
    let nodes = semantic.nodes();

    for node in nodes.iter() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let call_id = node.id();
        let enclosing_fn = enclosing_function(semantic, call_id);
        let loop_ancestor = enclosing_loop(semantic, call_id, enclosing_fn);

        let Some(candidate) = classify_decode_call(semantic, call, enclosing_fn, loop_ancestor) else {
            continue;
        };

        let ctx = analyze_chunk_context(semantic, call_id, enclosing_fn, loop_ancestor);
        let accepted = if ctx.in_explicit_stream {
            ctx.is_accumulated || ctx.has_line_split || ctx.expects_json || ctx.is_streamed_out
        } else if ctx.in_loop || ctx.in_incremental_method {
            ctx.is_accumulated || ctx.has_line_split || ctx.expects_json
        } else {
            false
        };
        if !accepted {
            continue;
        }

        let has_persistent_decoder = candidate.has_persistent_decoder || ctx.uses_string_decoder;
        let span = lines.span(call.span.start, call.span.end);
        let function_name = format_function_name(semantic, call_id, enclosing_fn);
        let decode_snippet = compact_snippet(&text[call.span.start as usize..call.span.end as usize]);

        out.push(ChunkReaderSite {
            path: path.to_string(),
            line: span.line,
            column: span.column,
            function_name,
            decode_snippet,
            decode_kind: candidate.kind,
            has_line_split: ctx.has_line_split,
            expects_json: ctx.expects_json,
            has_persistent_decoder,
            source_digest: source_digest.clone(),
        });
    }
}

struct DecodeCandidate {
    kind: DecodeKind,
    has_persistent_decoder: bool,
}

fn classify_decode_call(
    semantic: &Semantic<'_>,
    call: &CallExpression<'_>,
    enclosing_fn: Option<NodeId>,
    loop_ancestor: Option<NodeId>,
) -> Option<DecodeCandidate> {
    let (receiver, prop_name) = member_call_parts(&call.callee)?;

    if prop_name == "toString" {
        let is_utf8 = match call.arguments.first() {
            Some(arg) => arg.as_expression().and_then(string_literal_value).is_some_and(is_utf8_encoding),
            None => is_known_buffer_expr(semantic, receiver),
        };
        if !is_utf8 || is_whole_input_source(semantic, receiver) {
            return None;
        }
        return Some(DecodeCandidate { kind: DecodeKind::BufferToString, has_persistent_decoder: false });
    }

    if prop_name == "decode" {
        let first_arg = call.arguments.first()?.as_expression()?;
        if is_whole_input_source(semantic, first_arg) {
            return None;
        }
        let inner_recv = receiver.get_inner_expression();
        if let Expression::NewExpression(ne) = inner_recv {
            if is_utf8_text_decoder_new(ne) {
                return Some(DecodeCandidate { kind: DecodeKind::FreshTextDecoder, has_persistent_decoder: false });
            }
            return None;
        }

        let decoder_info = resolve_text_decoder(semantic, inner_recv, enclosing_fn, loop_ancestor)?;
        let stream_true = call.arguments.get(1).and_then(Argument::as_expression).is_some_and(has_stream_true_option);
        if decoder_info.persistent && stream_true {
            return Some(DecodeCandidate { kind: DecodeKind::StatelessTextDecoder, has_persistent_decoder: true });
        }
        let kind = if decoder_info.persistent { DecodeKind::StatelessTextDecoder } else { DecodeKind::FreshTextDecoder };
        return Some(DecodeCandidate { kind, has_persistent_decoder: false });
    }

    None
}

struct TextDecoderBinding {
    persistent: bool,
}

fn resolve_text_decoder(
    semantic: &Semantic<'_>,
    expr: &Expression<'_>,
    enclosing_fn: Option<NodeId>,
    loop_ancestor: Option<NodeId>,
) -> Option<TextDecoderBinding> {
    let boundary = loop_ancestor.or(enclosing_fn);
    let boundary_span = boundary.map(|id| semantic.nodes().kind(id).span());

    match expr.get_inner_expression() {
        Expression::Identifier(id) => {
            let sym = id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id())?;
            let decl_id = semantic.scoping().symbol_declaration(sym);
            let is_td = match semantic.nodes().kind(decl_id) {
                AstKind::VariableDeclarator(d) => {
                    d.init.as_ref().is_some_and(|e| matches_utf8_text_decoder_init(e))
                        || d.type_annotation.as_ref().is_some_and(|ann| is_named_ts_type(&ann.type_annotation, "TextDecoder"))
                }
                AstKind::FormalParameter(p) => {
                    p.type_annotation.as_ref().is_some_and(|ann| is_named_ts_type(&ann.type_annotation, "TextDecoder"))
                }
                _ => false,
            };
            if !is_td {
                return None;
            }
            let decl_span = semantic.nodes().kind(decl_id).span();
            let inside_boundary = boundary_span.is_some_and(|b| b.contains_inclusive(decl_span));
            Some(TextDecoderBinding { persistent: !inside_boundary })
        }
        Expression::StaticMemberExpression(m) if matches!(m.object.get_inner_expression(), Expression::ThisExpression(_)) => {
            let prop_name = m.property.name.as_str();
            let class_id = enclosing_fn.and_then(|id| enclosing_class(semantic, id))?;
            if !class_has_utf8_text_decoder_prop(semantic, class_id, prop_name) {
                return None;
            }
            let recreated_in_boundary = boundary_span.is_some_and(|b| prop_reassigned_in_span(semantic, prop_name, b));
            Some(TextDecoderBinding { persistent: !recreated_in_boundary })
        }
        _ => None,
    }
}

fn class_has_utf8_text_decoder_prop(semantic: &Semantic<'_>, class_id: NodeId, prop_name: &str) -> bool {
    let AstKind::Class(class) = semantic.nodes().kind(class_id) else { return false };
    for elem in &class.body.body {
        if let ClassElement::PropertyDefinition(p) = elem
            && local::key_name(&p.key) == Some(prop_name)
            && (p.value.as_ref().is_some_and(|e| matches_utf8_text_decoder_init(e))
                || p.type_annotation.as_ref().is_some_and(|ann| is_named_ts_type(&ann.type_annotation, "TextDecoder")))
        {
            return true;
        }
    }
    // Also check `this.<prop> = new TextDecoder(...)` anywhere inside the class (e.g. constructor).
    let class_span = class.span;
    for node in semantic.nodes().iter() {
        let AstKind::AssignmentExpression(assign) = node.kind() else { continue };
        if !class_span.contains_inclusive(assign.span) {
            continue;
        }
        if assign_target_this_prop(&assign.left) == Some(prop_name) && matches_utf8_text_decoder_init(&assign.right) {
            return true;
        }
    }
    false
}

fn prop_reassigned_in_span(semantic: &Semantic<'_>, prop_name: &str, span: Span) -> bool {
    for node in semantic.nodes().iter() {
        let AstKind::AssignmentExpression(assign) = node.kind() else { continue };
        if span.contains_inclusive(assign.span)
            && assign_target_this_prop(&assign.left) == Some(prop_name)
            && matches_utf8_text_decoder_init(&assign.right)
        {
            return true;
        }
    }
    false
}

fn matches_utf8_text_decoder_init(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::NewExpression(ne) => is_utf8_text_decoder_new(ne),
        _ => false,
    }
}

fn is_utf8_text_decoder_new(ne: &NewExpression<'_>) -> bool {
    let is_td = match ne.callee.get_inner_expression() {
        Expression::Identifier(id) => id.name == "TextDecoder",
        Expression::StaticMemberExpression(m) => {
            m.property.name == "TextDecoder"
                && matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name == "globalThis")
        }
        _ => false,
    };
    if !is_td {
        return false;
    }
    match ne.arguments.first() {
        None => true,
        Some(arg) => match arg.as_expression() {
            Some(expr) if expr.is_undefined() => true,
            Some(expr) => string_literal_value(expr).is_some_and(is_utf8_encoding),
            None => false,
        },
    }
}

fn has_stream_true_option(expr: &Expression<'_>) -> bool {
    let Expression::ObjectExpression(obj) = expr.get_inner_expression() else { return false };
    obj.properties.iter().any(|prop| match prop {
        ObjectPropertyKind::ObjectProperty(p) => {
            local::key_name(&p.key) == Some("stream") && matches!(p.value.get_inner_expression(), Expression::BooleanLiteral(b) if b.value)
        }
        _ => false,
    })
}

fn is_utf8_encoding(value: &str) -> bool {
    matches!(value.to_ascii_lowercase().as_str(), "utf8" | "utf-8" | "unicode-1-1-utf-8")
}

fn is_known_buffer_expr(semantic: &Semantic<'_>, expr: &Expression<'_>) -> bool {
    let inner = expr.get_inner_expression();
    match inner {
        Expression::CallExpression(call) => {
            if let Some((obj, prop)) = member_call_parts(&call.callee) {
                if prop == "from" || prop == "alloc" || prop == "allocUnsafe" {
                    return matches!(obj.get_inner_expression(), Expression::Identifier(id) if id.name == "Buffer");
                }
                if prop == "subarray" || prop == "slice" {
                    return is_known_buffer_expr(semantic, obj);
                }
            }
            false
        }
        Expression::Identifier(id) => {
            let Some(sym) = id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id()) else {
                return false;
            };
            match semantic.nodes().kind(semantic.scoping().symbol_declaration(sym)) {
                AstKind::VariableDeclarator(d) => {
                    d.init.as_ref().is_some_and(|e| is_known_buffer_expr(semantic, e))
                        || d.type_annotation.as_ref().is_some_and(|ann| is_named_ts_type(&ann.type_annotation, "Buffer"))
                }
                AstKind::FormalParameter(p) => {
                    p.type_annotation.as_ref().is_some_and(|ann| is_named_ts_type(&ann.type_annotation, "Buffer"))
                }
                _ => false,
            }
        }
        _ => false,
    }
}

fn is_whole_input_source(semantic: &Semantic<'_>, expr: &Expression<'_>) -> bool {
    is_whole_input_source_depth(semantic, expr, 0)
}

fn is_whole_input_source_depth(semantic: &Semantic<'_>, expr: &Expression<'_>, depth: u8) -> bool {
    if depth > 4 {
        return false;
    }
    let inner = match expr.get_inner_expression() {
        Expression::AwaitExpression(a) => a.argument.get_inner_expression(),
        other => other,
    };
    match inner {
        Expression::CallExpression(call) => {
            if let Some((obj, prop)) = member_call_parts(&call.callee) {
                if prop == "concat" && matches!(obj.get_inner_expression(), Expression::Identifier(id) if id.name == "Buffer") {
                    return true;
                }
                if WHOLE_INPUT_CALLEES.contains(&prop) {
                    return true;
                }
                if prop == "from" && matches!(obj.get_inner_expression(), Expression::Identifier(id) if id.name == "Buffer") {
                    let Some(first) = call.arguments.first().and_then(Argument::as_expression) else {
                        return false;
                    };
                    if matches!(first.get_inner_expression(), Expression::StringLiteral(_) | Expression::TemplateLiteral(_)) {
                        return true;
                    }
                    return is_whole_input_source_depth(semantic, first, depth + 1);
                }
                if prop == "subarray" || prop == "slice" {
                    return is_whole_input_source_depth(semantic, obj, depth + 1);
                }
            } else if let Expression::Identifier(id) = call.callee.get_inner_expression()
                && WHOLE_INPUT_CALLEES.contains(&id.name.as_str())
            {
                return true;
            }
            false
        }
        Expression::NewExpression(ne) => {
            if matches!(ne.callee.get_inner_expression(), Expression::Identifier(id) if id.name == "Uint8Array")
                && let Some(first) = ne.arguments.first().and_then(Argument::as_expression)
            {
                return is_whole_input_source_depth(semantic, first, depth + 1);
            }
            false
        }
        Expression::Identifier(id) => {
            let Some(sym) = id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id()) else {
                return false;
            };
            let AstKind::VariableDeclarator(d) = semantic.nodes().kind(semantic.scoping().symbol_declaration(sym)) else {
                return false;
            };
            d.init.as_ref().is_some_and(|init| is_whole_input_source_depth(semantic, init, depth + 1))
        }
        _ => false,
    }
}

struct ChunkContext {
    in_loop: bool,
    in_explicit_stream: bool,
    in_incremental_method: bool,
    is_accumulated: bool,
    is_streamed_out: bool,
    has_line_split: bool,
    expects_json: bool,
    uses_string_decoder: bool,
}

#[derive(Clone, Debug)]
enum BufferTarget {
    Local(SymbolId),
    ThisProp(String),
}

#[derive(Default)]
struct ConsumerState {
    is_accumulated: bool,
    is_streamed_out: bool,
    has_line_split: bool,
    expects_json: bool,
    buffer_targets: Vec<BufferTarget>,
    local_aliases: Vec<SymbolId>,
}

fn analyze_chunk_context(
    semantic: &Semantic<'_>,
    call_id: NodeId,
    enclosing_fn: Option<NodeId>,
    loop_ancestor: Option<NodeId>,
) -> ChunkContext {
    let in_loop = loop_ancestor.is_some();
    let in_explicit_stream = enclosing_fn.is_some_and(|fn_id| is_explicit_stream_callback(semantic, fn_id));
    let fn_name = enclosing_fn.and_then(|fn_id| direct_function_name(semantic, fn_id));
    let has_incremental_name = fn_name.as_deref().is_some_and(|n| INCREMENTAL_METHOD_NAMES.contains(&n.to_ascii_lowercase().as_str()));

    let scope_span = enclosing_fn.map(|id| semantic.nodes().kind(id).span());
    let has_incremental_read = scope_span.is_some_and(|s| has_incremental_read_in_span(semantic, s));
    let in_incremental_method = has_incremental_name || has_incremental_read;

    let mut state = ConsumerState::default();
    classify_expr_consumer(semantic, call_id, &mut state, true);

    // Follow one hop through local aliases like `const text = chunk.toString('utf8')`.
    let aliases = std::mem::take(&mut state.local_aliases);
    for alias in aliases {
        for reference in semantic.scoping().get_resolved_references(alias) {
            if !reference.is_read() {
                continue;
            }
            let ref_node = reference.node_id();
            if scope_span.is_some_and(|s| !s.contains_inclusive(semantic.nodes().kind(ref_node).span())) {
                continue;
            }
            classify_expr_consumer(semantic, ref_node, &mut state, false);
        }
    }

    if let Some(span) = scope_span {
        scan_scope_signals(semantic, span, &mut state.has_line_split, &mut state.expects_json);
    }

    // If decoded text accumulates into an outer variable (e.g. `on('data')` + `on('end')`) or
    // `this.<prop>`, check the parent function or enclosing class for line splitting / `JSON.parse`.
    if !state.expects_json && !state.buffer_targets.is_empty() {
        check_target_downstream(semantic, enclosing_fn, &state.buffer_targets, &mut state.has_line_split, &mut state.expects_json);
    }

    let uses_string_decoder = scope_span.is_some_and(|span| uses_string_decoder_in_span(semantic, span));

    ChunkContext {
        in_loop,
        in_explicit_stream,
        in_incremental_method,
        is_accumulated: state.is_accumulated,
        is_streamed_out: state.is_streamed_out,
        has_line_split: state.has_line_split,
        expects_json: state.expects_json,
        uses_string_decoder,
    }
}

fn classify_expr_consumer(semantic: &Semantic<'_>, mut expr_node: NodeId, state: &mut ConsumerState, collect_aliases: bool) {
    let nodes = semantic.nodes();
    loop {
        let parent_id = nodes.parent_id(expr_node);
        if parent_id == expr_node {
            return;
        }
        match nodes.kind(parent_id) {
            AstKind::ParenthesizedExpression(_)
            | AstKind::ConditionalExpression(_)
            | AstKind::LogicalExpression(_)
            | AstKind::TSAsExpression(_)
            | AstKind::TSSatisfiesExpression(_)
            | AstKind::TSNonNullExpression(_)
            | AstKind::TemplateLiteral(_) => {
                expr_node = parent_id;
            }
            AstKind::BinaryExpression(bin) if bin.operator == BinaryOperator::Addition => {
                state.is_accumulated = true;
                expr_node = parent_id;
            }
            AstKind::AssignmentExpression(assign) => {
                if assign.operator == AssignmentOperator::Addition {
                    state.is_accumulated = true;
                    if let Some(target) = assignment_buffer_target(semantic, &assign.left) {
                        state.buffer_targets.push(target);
                    }
                } else if assign.operator == AssignmentOperator::Assign {
                    if let Some(target) = assignment_buffer_target(semantic, &assign.left) {
                        state.buffer_targets.push(target);
                    }
                    if collect_aliases && let Some(sym) = assign_ident_symbol(semantic, &assign.left) {
                        state.local_aliases.push(sym);
                    }
                }
                return;
            }
            AstKind::VariableDeclarator(decl) => {
                if collect_aliases
                    && let BindingPattern::BindingIdentifier(id) = &decl.id
                    && let Some(sym) = id.symbol_id.get()
                {
                    state.local_aliases.push(sym);
                }
                return;
            }
            AstKind::StaticMemberExpression(member) => {
                let prop = member.property.name.as_str();
                if prop == "split" || prop == "indexOf" {
                    let grand = nodes.parent_id(parent_id);
                    if let AstKind::CallExpression(call) = nodes.kind(grand)
                        && is_newline_split_or_search(call)
                    {
                        state.has_line_split = true;
                    }
                } else if prop == "trim" || prop == "trimEnd" || prop == "replace" {
                    let grand = nodes.parent_id(parent_id);
                    if matches!(nodes.kind(grand), AstKind::CallExpression(_)) {
                        expr_node = grand;
                        continue;
                    }
                }
                return;
            }
            AstKind::CallExpression(call) => {
                if let Some((obj, prop)) = member_call_parts(&call.callee) {
                    if prop == "push" || prop == "concat" {
                        state.is_accumulated = true;
                        if let Some(target) = expr_buffer_target(semantic, obj) {
                            state.buffer_targets.push(target);
                        }
                    } else if prop == "parse" && matches!(obj.get_inner_expression(), Expression::Identifier(id) if id.name == "JSON") {
                        state.expects_json = true;
                    } else {
                        state.is_streamed_out = true;
                    }
                } else {
                    state.is_streamed_out = true;
                }
                return;
            }
            AstKind::ReturnStatement(_) | AstKind::ArrowFunctionExpression(_) | AstKind::YieldExpression(_) => {
                state.is_streamed_out = true;
                return;
            }
            _ => return,
        }
    }
}

fn scan_scope_signals(semantic: &Semantic<'_>, scope_span: Span, has_line_split: &mut bool, expects_json: &mut bool) {
    for node in semantic.nodes().iter() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        if !scope_span.contains_inclusive(call.span) {
            continue;
        }
        let Some((obj, prop)) = member_call_parts(&call.callee) else { continue };
        if (prop == "split" || prop == "indexOf") && is_newline_split_or_search(call) {
            *has_line_split = true;
        } else if prop == "parse" && matches!(obj.get_inner_expression(), Expression::Identifier(id) if id.name == "JSON") {
            *expects_json = true;
        }
    }
}

fn check_target_downstream(
    semantic: &Semantic<'_>,
    enclosing_fn: Option<NodeId>,
    targets: &[BufferTarget],
    has_line_split: &mut bool,
    expects_json: &mut bool,
) {
    let parent_scope_span = enclosing_fn.and_then(|fn_id| {
        enclosing_class(semantic, fn_id).or_else(|| enclosing_function(semantic, fn_id)).map(|id| semantic.nodes().kind(id).span())
    });
    let Some(span) = parent_scope_span else { return };

    let mut downstream = ConsumerState::default();
    for target in targets {
        match target {
            BufferTarget::Local(sym) => {
                for reference in semantic.scoping().get_resolved_references(*sym) {
                    if reference.is_read() && span.contains_inclusive(semantic.nodes().kind(reference.node_id()).span()) {
                        classify_expr_consumer(semantic, reference.node_id(), &mut downstream, false);
                    }
                }
            }
            BufferTarget::ThisProp(prop) => {
                for node in semantic.nodes().iter() {
                    let AstKind::StaticMemberExpression(m) = node.kind() else { continue };
                    if span.contains_inclusive(m.span)
                        && m.property.name.as_str() == prop
                        && matches!(m.object.get_inner_expression(), Expression::ThisExpression(_))
                    {
                        classify_expr_consumer(semantic, node.id(), &mut downstream, false);
                    }
                }
            }
        }
    }
    *has_line_split |= downstream.has_line_split;
    *expects_json |= downstream.expects_json;
}

fn is_explicit_stream_callback(semantic: &Semantic<'_>, fn_id: NodeId) -> bool {
    let nodes = semantic.nodes();
    let parent_id = nodes.parent_id(fn_id);
    if parent_id == fn_id {
        return false;
    }
    match nodes.kind(parent_id) {
        AstKind::CallExpression(call) => {
            if let Some((_, prop)) = member_call_parts(&call.callee)
                && matches!(prop, "on" | "addListener" | "once")
                && call.arguments.first().and_then(Argument::as_expression).and_then(string_literal_value) == Some("data")
            {
                return true;
            }
            false
        }
        AstKind::ObjectProperty(p) => {
            let Some(name) = local::key_name(&p.key) else { return false };
            matches!(name, "write" | "_write" | "transform" | "_transform") && object_in_stream_ctor(semantic, parent_id)
        }
        AstKind::ObjectMethodProperty(m) => {
            let Some(name) = local::key_name(&m.key) else { return false };
            matches!(name, "write" | "_write" | "transform" | "_transform") && object_in_stream_ctor(semantic, parent_id)
        }
        AstKind::MethodDefinition(m) => {
            let Some(name) = local::key_name(&m.key) else { return false };
            matches!(name, "write" | "_write" | "transform" | "_transform")
                && enclosing_class(semantic, fn_id).is_some_and(|cid| class_extends_stream(semantic, cid))
        }
        _ => false,
    }
}

fn object_in_stream_ctor(semantic: &Semantic<'_>, prop_id: NodeId) -> bool {
    let nodes = semantic.nodes();
    for anc in nodes.ancestor_ids(prop_id).take(4) {
        if let AstKind::NewExpression(ne) = nodes.kind(anc)
            && let Some(name) = local::callee_name(&ne.callee)
            && STREAM_CONSTRUCTORS.contains(&name)
        {
            return true;
        }
    }
    false
}

fn class_extends_stream(semantic: &Semantic<'_>, class_id: NodeId) -> bool {
    let AstKind::Class(class) = semantic.nodes().kind(class_id) else { return false };
    class.heritage.as_ref().and_then(|h| local::callee_name(&h.expression)).is_some_and(|name| STREAM_CONSTRUCTORS.contains(&name))
}

fn has_incremental_read_in_span(semantic: &Semantic<'_>, span: Span) -> bool {
    for node in semantic.nodes().iter() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        if !span.contains_inclusive(call.span) {
            continue;
        }
        let Some((_, prop)) = member_call_parts(&call.callee) else { continue };
        if (prop == "read" && (call.arguments.is_empty() || call.arguments.len() >= 2)) || (prop == "readSync" && call.arguments.len() >= 2)
        {
            return true;
        }
    }
    false
}

fn uses_string_decoder_in_span(semantic: &Semantic<'_>, span: Span) -> bool {
    for node in semantic.nodes().iter() {
        let AstKind::NewExpression(ne) = node.kind() else { continue };
        if span.contains_inclusive(ne.span) && local::callee_name(&ne.callee) == Some("StringDecoder") {
            return true;
        }
    }
    false
}

fn is_newline_split_or_search(call: &CallExpression<'_>) -> bool {
    let Some(first) = call.arguments.first().and_then(Argument::as_expression) else {
        return false;
    };
    match first.get_inner_expression() {
        Expression::StringLiteral(s) => s.value.as_str().is_some_and(|v| v.contains('\n') || v.contains('\r')),
        Expression::RegExpLiteral(r) => {
            let pat = r.regex.pattern.text.as_str();
            pat.contains("\\n") || pat.contains("\\r")
        }
        _ => false,
    }
}

fn enclosing_function(semantic: &Semantic<'_>, node: NodeId) -> Option<NodeId> {
    let nodes = semantic.nodes();
    nodes.ancestor_ids(node).find(|&id| matches!(nodes.kind(id), AstKind::Function(_) | AstKind::ArrowFunctionExpression(_)))
}

fn enclosing_loop(semantic: &Semantic<'_>, node: NodeId, stop_at: Option<NodeId>) -> Option<NodeId> {
    let nodes = semantic.nodes();
    for id in nodes.ancestor_ids(node) {
        if Some(id) == stop_at {
            break;
        }
        if matches!(
            nodes.kind(id),
            AstKind::ForStatement(_)
                | AstKind::ForInStatement(_)
                | AstKind::ForOfStatement(_)
                | AstKind::WhileStatement(_)
                | AstKind::DoWhileStatement(_)
        ) {
            return Some(id);
        }
    }
    None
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

fn member_call_parts<'a>(callee: &'a Expression<'a>) -> Option<(&'a Expression<'a>, &'a str)> {
    match callee.get_inner_expression() {
        Expression::StaticMemberExpression(m) => Some((&m.object, m.property.name.as_str())),
        Expression::ComputedMemberExpression(m) => {
            let prop = string_literal_value(&m.expression)?;
            Some((&m.object, prop))
        }
        _ => None,
    }
}

fn string_literal_value<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match expr.get_inner_expression() {
        Expression::StringLiteral(s) => s.value.as_str(),
        _ => None,
    }
}

fn is_named_ts_type(ty: &TSType<'_>, name: &str) -> bool {
    match ty {
        TSType::TSTypeReference(r) => matches!(&r.type_name, TSTypeName::IdentifierReference(id) if id.name == name),
        TSType::TSUnionType(u) => u.types.iter().any(|t| is_named_ts_type(t, name)),
        _ => false,
    }
}

fn assign_ident_symbol(semantic: &Semantic<'_>, target: &AssignmentTarget<'_>) -> Option<SymbolId> {
    let AssignmentTarget::AssignmentTargetIdentifier(id) = target else { return None };
    id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id())
}

fn assign_target_this_prop<'a>(target: &'a AssignmentTarget<'a>) -> Option<&'a str> {
    let AssignmentTarget::StaticMemberExpression(m) = target else { return None };
    matches!(m.object.get_inner_expression(), Expression::ThisExpression(_)).then_some(m.property.name.as_str())
}

fn assignment_buffer_target(semantic: &Semantic<'_>, target: &AssignmentTarget<'_>) -> Option<BufferTarget> {
    if let Some(sym) = assign_ident_symbol(semantic, target) {
        return Some(BufferTarget::Local(sym));
    }
    assign_target_this_prop(target).map(|prop| BufferTarget::ThisProp(prop.to_string()))
}

fn expr_buffer_target(semantic: &Semantic<'_>, expr: &Expression<'_>) -> Option<BufferTarget> {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => {
            id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id()).map(BufferTarget::Local)
        }
        Expression::StaticMemberExpression(m) if matches!(m.object.get_inner_expression(), Expression::ThisExpression(_)) => {
            Some(BufferTarget::ThisProp(m.property.name.to_string()))
        }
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
