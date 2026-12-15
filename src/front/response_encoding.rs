//! Front-end Oxc extractor for conditional HTTP response-body encoding sites
//! (`repeated-response-encoding`).
//!
//! Extracts pass-through response adapters branching between binary encoding (`arrayBuffer()`)
//! and UTF-8 text decoding (`res.text()` vs `new TextDecoder('utf-8', { ignoreBOM })`),
//! header-read order/conditionality, and non-stateful media/encoding regexes, while cleanly
//! abstaining on non-UTF-8 decoders, reused decoders, stateful `g`/`y` regexes, shadowed
//! intrinsics, or reflection hazards.

use super::extract::ImportBindings;
use super::index_policy::{is_global_ident, unwrap_parens};
use super::local::{Cx, LineIndex};
use crate::model::{
    BomCheckResult, EncoderBranchForm, FileKind, MAX_RESPONSE_ENCODING_HANDLERS, RegexSpec, ResponseEncodingFacts, ResponseEncodingSite,
    SharedRegexUse, TextDecodeMode, normalize_utf8_label, prove_utf8_bom_preservation,
};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    AssignmentTarget, BinaryOperator, Expression, LogicalOperator, ObjectPropertyKind, PropertyKey, Statement, UnaryOperator,
    VariableDeclarationKind,
};
use oxc_semantic::{NodeId, Semantic, SymbolId};
use oxc_span::GetSpan;
use std::collections::{BTreeMap, BTreeSet};

pub fn extract(cx: &Cx, bindings: &ImportBindings) -> ResponseEncodingFacts {
    if cx.kind != FileKind::Source {
        return ResponseEncodingFacts::default();
    }
    let has_hazard = detect_hazard(cx.semantic);
    if has_hazard {
        return ResponseEncodingFacts {
            sites: Vec::new(),
            namespace_enumerated_imports: collect_enumerated_namespaces(cx, bindings),
            has_hazard: true,
            blocked_sites: 0,
        };
    }
    let (sites, blocked_sites) = extract_sites_from_ast(cx.semantic, cx.text(), Some(bindings));
    ResponseEncodingFacts {
        sites,
        namespace_enumerated_imports: collect_enumerated_namespaces(cx, bindings),
        has_hazard: false,
        blocked_sites,
    }
}

/// Extract all conditional HTTP response-body encoding sites from a parsed file and compute
/// exact bounded UTF-8 BOM preservation proofs (`3,906` words per site).
///
/// Used both during normal file extraction and by the independent symbolic trace verifier
/// when re-parsing original and rewritten bytes from scratch.
pub(crate) fn extract_sites_from_ast(
    semantic: &Semantic<'_>,
    source: &str,
    bindings: Option<&ImportBindings>,
) -> (Vec<ResponseEncodingSite>, usize) {
    if detect_hazard(semantic) {
        return (Vec::new(), 0);
    }

    let line_index = LineIndex::new(source);
    let file_regexes = extract_media_regexes(semantic);
    let buffered_reads = collect_buffered_array_buffer_reads(semantic, source);
    let local_decoders = collect_local_nullable_decoders(semantic, source);
    let mut sites: Vec<ResponseEncodingSite> = Vec::new();
    let mut blocked_sites = 0usize;
    let mut consumed_spans: Vec<(u32, u32)> = Vec::new();
    let mut bom_cache: BTreeMap<TextDecodeMode, BomCheckResult> = BTreeMap::new();

    // Pass 1: Local nullable-decoder selector sites (`const d = cond ? null : new TextDecoder(...)`
    // followed by `d ? d.decode(await res.arrayBuffer()) : binFn(await res.arrayBuffer())`).
    for node in semantic.nodes().iter() {
        let AstKind::ConditionalExpression(cond) = node.kind() else { continue };
        let Some((fn_span, fn_name)) = enclosing_async_fn(semantic, node.id(), source) else { continue };
        let cond_span = (cond.span.start, cond.span.end);
        if is_contained_in_any(cond_span, &consumed_spans) {
            continue;
        }
        if let Some(site) = match_local_nullable_decoder_ternary(
            cond,
            node.id(),
            fn_span,
            &fn_name,
            semantic,
            source,
            &line_index,
            &local_decoders,
            &buffered_reads,
            &file_regexes,
            bindings,
            &mut bom_cache,
        ) {
            consumed_spans.push(site.rewrite_span);
            sites.push(site);
        }
    }

    // Pass 2: Direct ternary sites (`cond ? binFn(await res.arrayBuffer()) : textDecode(...)`).
    for node in semantic.nodes().iter() {
        let AstKind::ConditionalExpression(cond) = node.kind() else { continue };
        let Some((fn_span, fn_name)) = enclosing_async_fn(semantic, node.id(), source) else { continue };
        let cond_span = (cond.span.start, cond.span.end);
        if is_contained_in_any(cond_span, &consumed_spans) {
            continue;
        }
        match match_direct_ternary(
            cond,
            node.id(),
            fn_span,
            &fn_name,
            semantic,
            source,
            &line_index,
            &buffered_reads,
            &file_regexes,
            bindings,
            &mut bom_cache,
        ) {
            MatchOutcome::Matched(site) => {
                consumed_spans.push(site.rewrite_span);
                sites.push(*site);
            }
            MatchOutcome::Blocked => {
                blocked_sites += 1;
            }
            MatchOutcome::None => {}
        }
    }

    // Pass 3: `if (cond) { target = binFn(...) } else { target = textDecode(...) }`.
    for node in semantic.nodes().iter() {
        let AstKind::IfStatement(ifs) = node.kind() else { continue };
        let Some((fn_span, fn_name)) = enclosing_async_fn(semantic, node.id(), source) else { continue };
        let if_span = (ifs.span.start, ifs.span.end);
        if is_contained_in_any(if_span, &consumed_spans) {
            continue;
        }
        match match_if_else_assign(
            ifs,
            fn_span,
            &fn_name,
            semantic,
            source,
            &line_index,
            &buffered_reads,
            &file_regexes,
            bindings,
            &mut bom_cache,
        ) {
            MatchOutcome::Matched(site) => {
                consumed_spans.push(site.rewrite_span);
                sites.push(*site);
            }
            MatchOutcome::Blocked => {
                blocked_sites += 1;
            }
            MatchOutcome::None => {}
        }
    }

    sites.sort_by_key(|s| (s.rewrite_span.0, s.rewrite_span.1, s.span.start));
    sites.truncate(MAX_RESPONSE_ENCODING_HANDLERS);
    (sites, blocked_sites)
}

enum MatchOutcome {
    Matched(Box<ResponseEncodingSite>),
    Blocked,
    None,
}

/// Detect shadowed intrinsics, prototype mutations, `eval`/`with`, stateful `g`/`y` media regexes,
/// reused module/class `TextDecoder` instances, or function-source reflection hazards.
pub(crate) fn detect_hazard(semantic: &Semantic<'_>) -> bool {
    let scoping = semantic.scoping();
    if scoping.symbol_ids().any(|sym| matches!(scoping.symbol_name(sym), "TextDecoder" | "Response" | "RegExp" | "Function")) {
        return true;
    }

    for node in semantic.nodes().iter() {
        match node.kind() {
            AstKind::WithStatement(_) => return true,
            AstKind::CallExpression(call) => {
                if let Expression::Identifier(id) = unwrap_parens(&call.callee)
                    && id.name.as_str() == "eval"
                {
                    return true;
                }
                if let Expression::StaticMemberExpression(mem) = unwrap_parens(&call.callee)
                    && !mem.optional
                {
                    let prop = mem.property.name.as_str();
                    if prop == "defineProperty"
                        && is_global_ident(&mem.object, "Object", semantic)
                        && let Some(first) = call.arguments.first().and_then(|a| a.as_expression())
                        && is_protected_intrinsic_or_proto(first, semantic)
                    {
                        return true;
                    }
                    // Function.prototype.toString or `<localFn>.toString()` reflection.
                    if prop == "toString" && is_function_reflection(&mem.object, semantic) {
                        return true;
                    }
                    // Stateful regex (`g` or `y` flags) used in `.test(...)`.
                    if prop == "test" && expr_is_stateful_regex(&mem.object, semantic) {
                        return true;
                    }
                }
            }
            AstKind::AssignmentExpression(assign) => {
                if let Some(mem) = assign.left.as_simple_assignment_target().and_then(|t| t.as_member_expression())
                    && is_protected_intrinsic_or_proto(mem.object().get_inner_expression(), semantic)
                {
                    return true;
                }
            }
            AstKind::NewExpression(ne) => {
                // Reused module-level or class-level `new TextDecoder(...)` across requests.
                if is_global_ident(&ne.callee, "TextDecoder", semantic) && !is_inside_function(semantic, node.id()) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn is_protected_intrinsic_or_proto(expr: &Expression<'_>, semantic: &Semantic<'_>) -> bool {
    let inner = unwrap_parens(expr);
    if ["TextDecoder", "Response", "RegExp", "Function"].iter().any(|name| is_global_ident(inner, name, semantic)) {
        return true;
    }
    if let Expression::StaticMemberExpression(m) = inner
        && m.property.name.as_str() == "prototype"
    {
        return ["TextDecoder", "Response", "RegExp", "Function"].iter().any(|name| is_global_ident(&m.object, name, semantic));
    }
    false
}

fn is_function_reflection(obj: &Expression<'_>, semantic: &Semantic<'_>) -> bool {
    let inner = unwrap_parens(obj);
    if let Expression::StaticMemberExpression(m) = inner
        && m.property.name.as_str() == "prototype"
        && is_global_ident(&m.object, "Function", semantic)
    {
        return true;
    }
    if let Expression::Identifier(id) = inner
        && let Some(rid) = id.reference_id.get()
        && let Some(sym) = semantic.scoping().get_reference(rid).symbol_id()
    {
        let decl = semantic.scoping().symbol_declaration(sym);
        return match semantic.nodes().kind(decl) {
            AstKind::Function(_) => true,
            AstKind::VariableDeclarator(vd) => matches!(
                vd.init.as_ref().map(unwrap_parens),
                Some(Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
            ),
            _ => false,
        };
    }
    false
}

fn expr_is_stateful_regex(expr: &Expression<'_>, semantic: &Semantic<'_>) -> bool {
    match unwrap_parens(expr) {
        Expression::RegExpLiteral(re) => {
            let flags = re.regex.flags.to_string();
            flags.contains('g') || flags.contains('y')
        }
        Expression::NewExpression(ne) if is_global_ident(&ne.callee, "RegExp", semantic) => ne
            .arguments
            .get(1)
            .and_then(|a| a.as_expression())
            .and_then(const_string_literal)
            .is_some_and(|flags| flags.contains('g') || flags.contains('y')),
        Expression::Identifier(id) => {
            let Some(rid) = id.reference_id.get() else { return false };
            let Some(sym) = semantic.scoping().get_reference(rid).symbol_id() else { return false };
            let decl = semantic.scoping().symbol_declaration(sym);
            let AstKind::VariableDeclarator(vd) = semantic.nodes().kind(decl) else { return false };
            vd.init.as_ref().is_some_and(|init| expr_is_stateful_regex(init, semantic))
        }
        _ => false,
    }
}

fn is_inside_function(semantic: &Semantic<'_>, mut node_id: NodeId) -> bool {
    let nodes = semantic.nodes();
    loop {
        let parent = nodes.parent_node(node_id);
        if parent.id() == node_id {
            return false;
        }
        if matches!(parent.kind(), AstKind::Function(_) | AstKind::ArrowFunctionExpression(_)) {
            return true;
        }
        node_id = parent.id();
    }
}

/// Evaluate a pure constant boolean expression (`true`, `false`, `!false`, `!!true`, `&&`, `||`).
pub(crate) fn eval_const_bool(expr: &Expression<'_>) -> Option<bool> {
    match unwrap_parens(expr) {
        Expression::BooleanLiteral(b) => Some(b.value),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => eval_const_bool(&u.argument).map(|v| !v),
        Expression::LogicalExpression(l) => match l.operator {
            LogicalOperator::And => Some(eval_const_bool(&l.left)? && eval_const_bool(&l.right)?),
            LogicalOperator::Or => Some(eval_const_bool(&l.left)? || eval_const_bool(&l.right)?),
            _ => None,
        },
        Expression::BinaryExpression(b) => match b.operator {
            BinaryOperator::StrictEquality | BinaryOperator::Equality => Some(eval_const_bool(&b.left)? == eval_const_bool(&b.right)?),
            BinaryOperator::StrictInequality | BinaryOperator::Inequality => Some(eval_const_bool(&b.left)? != eval_const_bool(&b.right)?),
            _ => None,
        },
        Expression::TSAsExpression(t) => eval_const_bool(&t.expression),
        Expression::TSSatisfiesExpression(t) => eval_const_bool(&t.expression),
        Expression::TSNonNullExpression(t) => eval_const_bool(&t.expression),
        _ => None,
    }
}

fn const_string_literal(expr: &Expression<'_>) -> Option<String> {
    match unwrap_parens(expr) {
        Expression::StringLiteral(s) => s.value.as_str().map(str::to_owned),
        Expression::TemplateLiteral(t) if t.expressions.is_empty() => t.quasis.first()?.value.cooked.as_ref()?.as_str().map(str::to_owned),
        _ => None,
    }
}

/// Parse `new TextDecoder(label?, opts?)`, returning `Some((utf8_label, ignore_bom))` for UTF-8
/// decoders and `None` for non-UTF-8 labels, dynamic labels, or unsupported options.
pub(crate) fn parse_text_decoder_new(expr: &Expression<'_>, semantic: &Semantic<'_>) -> Option<(&'static str, bool)> {
    let Expression::NewExpression(ne) = unwrap_parens(expr) else { return None };
    if !is_global_ident(&ne.callee, "TextDecoder", semantic) || ne.arguments.len() > 2 {
        return None;
    }

    let label = match ne.arguments.first() {
        None => "utf-8",
        Some(arg) => {
            let e = arg.as_expression()?;
            if matches!(unwrap_parens(e), Expression::Identifier(id) if id.name.as_str() == "undefined") {
                "utf-8"
            } else {
                let raw = const_string_literal(e)?;
                normalize_utf8_label(&raw)?
            }
        }
    };

    let mut ignore_bom = false;
    if let Some(opt_arg) = ne.arguments.get(1) {
        let opt_expr = opt_arg.as_expression()?;
        if !matches!(unwrap_parens(opt_expr), Expression::Identifier(id) if id.name.as_str() == "undefined") {
            let Expression::ObjectExpression(obj) = unwrap_parens(opt_expr) else { return None };
            for prop in &obj.properties {
                let ObjectPropertyKind::ObjectProperty(p) = prop else { return None };
                let key = property_key_name(&p.key)?;
                match key.as_str() {
                    "ignoreBOM" => {
                        ignore_bom = eval_const_bool(&p.value)?;
                    }
                    "fatal" => {
                        let _ = eval_const_bool(&p.value)?;
                    }
                    _ => return None,
                }
            }
        }
    }

    Some((label, ignore_bom))
}

fn property_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_owned),
        _ => None,
    }
}

/// Extract `res` from `await <res>.arrayBuffer()`.
pub(crate) fn match_await_array_buffer(expr: &Expression<'_>, source: &str) -> Option<String> {
    let Expression::AwaitExpression(aw) = unwrap_parens(expr) else { return None };
    let Expression::CallExpression(call) = unwrap_parens(&aw.argument) else { return None };
    if call.optional || !call.arguments.is_empty() {
        return None;
    }
    let Expression::StaticMemberExpression(mem) = unwrap_parens(&call.callee) else { return None };
    if mem.optional || mem.property.name.as_str() != "arrayBuffer" {
        return None;
    }
    let sp = unwrap_parens(&mem.object).span();
    source.get(sp.start as usize..sp.end as usize).map(|s| s.trim().to_string())
}

/// Extract `res` from `await <res>.text()`.
fn match_await_fetch_text(expr: &Expression<'_>, source: &str) -> Option<String> {
    let Expression::AwaitExpression(aw) = unwrap_parens(expr) else { return None };
    let Expression::CallExpression(call) = unwrap_parens(&aw.argument) else { return None };
    if call.optional || !call.arguments.is_empty() {
        return None;
    }
    let Expression::StaticMemberExpression(mem) = unwrap_parens(&call.callee) else { return None };
    if mem.optional || mem.property.name.as_str() != "text" {
        return None;
    }
    let sp = unwrap_parens(&mem.object).span();
    source.get(sp.start as usize..sp.end as usize).map(|s| s.trim().to_string())
}

struct BufferedRead {
    ident: String,
    res_source: String,
}

fn collect_buffered_array_buffer_reads(semantic: &Semantic<'_>, source: &str) -> BTreeMap<SymbolId, BufferedRead> {
    let mut out = BTreeMap::new();
    let scoping = semantic.scoping();
    for node in semantic.nodes().iter() {
        let AstKind::VariableDeclarator(vd) = node.kind() else { continue };
        let parent = semantic.nodes().parent_node(node.id());
        let AstKind::VariableDeclaration(var_decl) = parent.kind() else { continue };
        if var_decl.kind != VariableDeclarationKind::Const || var_decl.declare {
            continue;
        }
        let Some(bid) = vd.id.get_binding_identifier() else { continue };
        let Some(sym) = bid.symbol_id.get() else { continue };
        if scoping.get_resolved_references(sym).any(|r| r.is_write()) {
            continue;
        }
        let Some(init) = vd.init.as_ref() else { continue };
        if let Some(res_source) = match_await_array_buffer(init, source) {
            out.insert(sym, BufferedRead { ident: bid.name.to_string(), res_source });
        }
    }
    out
}

struct LocalNullableDecoder {
    decl_stmt_span: (u32, u32),
    condition_source: String,
    inverted: bool,
    label: &'static str,
    ignore_bom: bool,
}

fn collect_local_nullable_decoders(semantic: &Semantic<'_>, source: &str) -> BTreeMap<SymbolId, LocalNullableDecoder> {
    let mut out = BTreeMap::new();
    let scoping = semantic.scoping();
    let nodes = semantic.nodes();
    for node in nodes.iter() {
        let AstKind::VariableDeclarator(vd) = node.kind() else { continue };
        let var_node = nodes.parent_node(node.id());
        let AstKind::VariableDeclaration(var_decl) = var_node.kind() else { continue };
        if var_decl.kind != VariableDeclarationKind::Const || var_decl.declare || var_decl.declarations.len() != 1 {
            continue;
        }
        let Some(bid) = vd.id.get_binding_identifier() else { continue };
        let Some(sym) = bid.symbol_id.get() else { continue };
        if scoping.get_resolved_references(sym).any(|r| r.is_write()) {
            continue;
        }
        let Some(init) = vd.init.as_ref() else { continue };
        let Expression::ConditionalExpression(cond) = unwrap_parens(init) else { continue };

        let (inverted, label, ignore_bom) = if matches!(unwrap_parens(&cond.consequent), Expression::NullLiteral(_))
            && let Some((lbl, ib)) = parse_text_decoder_new(&cond.alternate, semantic)
        {
            (false, lbl, ib)
        } else if matches!(unwrap_parens(&cond.alternate), Expression::NullLiteral(_))
            && let Some((lbl, ib)) = parse_text_decoder_new(&cond.consequent, semantic)
        {
            (true, lbl, ib)
        } else {
            continue;
        };

        let test_sp = cond.test.span();
        let Some(condition_source) = source.get(test_sp.start as usize..test_sp.end as usize).map(|s| s.trim().to_string()) else {
            continue;
        };
        out.insert(
            sym,
            LocalNullableDecoder {
                decl_stmt_span: (var_decl.span.start, var_decl.span.end),
                condition_source,
                inverted,
                label,
                ignore_bom,
            },
        );
    }
    out
}

enum TextBranchMatch {
    Matched {
        res_source: String,
        buffer_ident: Option<String>,
        buffer_expr_source: String,
        decode_mode: TextDecodeMode,
        decoder_label: String,
    },
    Blocked,
    None,
}

fn match_text_decode_branch(
    expr: &Expression<'_>,
    semantic: &Semantic<'_>,
    source: &str,
    buffered: &BTreeMap<SymbolId, BufferedRead>,
) -> TextBranchMatch {
    if let Some(res_src) = match_await_fetch_text(expr, source) {
        return TextBranchMatch::Matched {
            buffer_expr_source: format!("await {res_src}.arrayBuffer()"),
            res_source: res_src,
            buffer_ident: None,
            decode_mode: TextDecodeMode::FetchText,
            decoder_label: "utf-8".to_string(),
        };
    }

    let Expression::CallExpression(call) = unwrap_parens(expr) else {
        return TextBranchMatch::None;
    };
    if call.optional || call.arguments.is_empty() || call.arguments.len() > 2 {
        return TextBranchMatch::None;
    }
    let Expression::StaticMemberExpression(mem) = unwrap_parens(&call.callee) else {
        return TextBranchMatch::None;
    };
    if mem.optional || mem.property.name.as_str() != "decode" {
        return TextBranchMatch::None;
    }

    // Reject streaming decode (`{ stream: true }`) or unknown decode options.
    if let Some(opt) = call.arguments.get(1) {
        let Some(opt_expr) = opt.as_expression() else { return TextBranchMatch::Blocked };
        if !matches!(unwrap_parens(opt_expr), Expression::Identifier(id) if id.name.as_str() == "undefined") {
            let Expression::ObjectExpression(obj) = unwrap_parens(opt_expr) else { return TextBranchMatch::Blocked };
            for prop in &obj.properties {
                let ObjectPropertyKind::ObjectProperty(p) = prop else { return TextBranchMatch::Blocked };
                if property_key_name(&p.key).as_deref() == Some("stream") && eval_const_bool(&p.value) != Some(false) {
                    return TextBranchMatch::Blocked;
                }
            }
        }
    }

    // Must construct a fresh TextDecoder here (reused decoder or non-UTF-8 label -> Blocked).
    let Expression::NewExpression(ne) = unwrap_parens(&mem.object) else {
        return TextBranchMatch::None;
    };
    if !is_global_ident(&ne.callee, "TextDecoder", semantic) {
        return TextBranchMatch::None;
    }
    let Some((label, ignore_bom)) = parse_text_decoder_new(&mem.object, semantic) else {
        return TextBranchMatch::Blocked;
    };

    let Some(arg_expr) = call.arguments[0].as_expression() else {
        return TextBranchMatch::None;
    };
    if let Some(res_src) = match_await_array_buffer(arg_expr, source) {
        let arg_sp = arg_expr.span();
        let buf_src = source.get(arg_sp.start as usize..arg_sp.end as usize).map_or_else(String::new, |s| s.trim().to_string());
        return TextBranchMatch::Matched {
            res_source: res_src,
            buffer_ident: None,
            buffer_expr_source: buf_src,
            decode_mode: TextDecodeMode::TextDecoder { ignore_bom },
            decoder_label: label.to_string(),
        };
    }
    if let Expression::Identifier(id) = unwrap_parens(arg_expr)
        && let Some(rid) = id.reference_id.get()
        && let Some(sym) = semantic.scoping().get_reference(rid).symbol_id()
        && let Some(buf) = buffered.get(&sym)
    {
        return TextBranchMatch::Matched {
            res_source: buf.res_source.clone(),
            buffer_ident: Some(buf.ident.clone()),
            buffer_expr_source: buf.ident.clone(),
            decode_mode: TextDecodeMode::TextDecoder { ignore_bom },
            decoder_label: label.to_string(),
        };
    }

    TextBranchMatch::None
}

struct BinaryBranchMatch {
    callee_source: String,
    res_source: String,
    buffer_ident: Option<String>,
    buffer_expr_source: String,
}

fn match_binary_encode_branch(
    expr: &Expression<'_>,
    semantic: &Semantic<'_>,
    source: &str,
    buffered: &BTreeMap<SymbolId, BufferedRead>,
) -> Option<BinaryBranchMatch> {
    let Expression::CallExpression(call) = unwrap_parens(expr) else { return None };
    if call.optional || call.arguments.len() != 1 || call.type_arguments.is_some() {
        return None;
    }
    // Never confuse a TextDecoder.decode call with a binary encoder.
    if let Expression::StaticMemberExpression(mem) = unwrap_parens(&call.callee)
        && mem.property.name.as_str() == "decode"
    {
        return None;
    }
    let arg_expr = call.arguments[0].as_expression()?;
    let callee_sp = unwrap_parens(&call.callee).span();
    let callee_source = source.get(callee_sp.start as usize..callee_sp.end as usize)?.trim().to_string();

    if let Some(res_source) = match_await_array_buffer(arg_expr, source) {
        let arg_sp = arg_expr.span();
        let buffer_expr_source = source.get(arg_sp.start as usize..arg_sp.end as usize)?.trim().to_string();
        return Some(BinaryBranchMatch { callee_source, res_source, buffer_ident: None, buffer_expr_source });
    }
    if let Expression::Identifier(id) = unwrap_parens(arg_expr)
        && let Some(rid) = id.reference_id.get()
        && let Some(sym) = semantic.scoping().get_reference(rid).symbol_id()
        && let Some(buf) = buffered.get(&sym)
    {
        return Some(BinaryBranchMatch {
            callee_source,
            res_source: buf.res_source.clone(),
            buffer_ident: Some(buf.ident.clone()),
            buffer_expr_source: buf.ident.clone(),
        });
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn match_local_nullable_decoder_ternary(
    cond: &oxc_ast::ast::ConditionalExpression<'_>,
    node_id: NodeId,
    fn_span: (u32, u32),
    fn_name: &str,
    semantic: &Semantic<'_>,
    source: &str,
    line_index: &LineIndex,
    local_decoders: &BTreeMap<SymbolId, LocalNullableDecoder>,
    buffered: &BTreeMap<SymbolId, BufferedRead>,
    file_regexes: &[SharedRegexUse],
    bindings: Option<&ImportBindings>,
    bom_cache: &mut BTreeMap<TextDecodeMode, BomCheckResult>,
) -> Option<ResponseEncodingSite> {
    let Expression::Identifier(test_id) = unwrap_parens(&cond.test) else { return None };
    let rid = test_id.reference_id.get()?;
    let sym = semantic.scoping().get_reference(rid).symbol_id()?;
    let decl = local_decoders.get(&sym)?;

    // Expect `decoder ? decoder.decode(buf) : binFn(buf)`
    let Expression::CallExpression(dec_call) = unwrap_parens(&cond.consequent) else { return None };
    if dec_call.optional || dec_call.arguments.len() != 1 {
        return None;
    }
    let Expression::StaticMemberExpression(dec_mem) = unwrap_parens(&dec_call.callee) else { return None };
    if dec_mem.optional || dec_mem.property.name.as_str() != "decode" {
        return None;
    }
    let Expression::Identifier(dec_obj) = unwrap_parens(&dec_mem.object) else { return None };
    let dec_obj_sym = semantic.scoping().get_reference(dec_obj.reference_id.get()?).symbol_id()?;
    if dec_obj_sym != sym {
        return None;
    }
    let dec_arg = dec_call.arguments[0].as_expression()?;
    let bin = match_binary_encode_branch(&cond.alternate, semantic, source, buffered)?;

    let (res_src, buf_ident, buf_expr) = if let Some(r) = match_await_array_buffer(dec_arg, source) {
        let sp = dec_arg.span();
        (r, None, source.get(sp.start as usize..sp.end as usize)?.trim().to_string())
    } else if let Expression::Identifier(id) = unwrap_parens(dec_arg)
        && let Some(b_sym) = id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id())
        && let Some(b) = buffered.get(&b_sym)
    {
        (b.res_source.clone(), Some(b.ident.clone()), b.ident.clone())
    } else {
        return None;
    };

    if res_src != bin.res_source || buf_ident != bin.buffer_ident {
        return None;
    }

    let stmt_span = enclosing_statement_span(semantic, node_id)?;
    let rewrite_span = (decl.decl_stmt_span.0, stmt_span.1);
    let decode_mode = TextDecodeMode::TextDecoder { ignore_bom: decl.ignore_bom };
    let bom_check = cached_bom(bom_cache, decode_mode);
    let header_reads = extract_header_reads_in_fn(semantic, source, fn_span, &res_src);
    let proof_imports = collect_proof_imports_in_span(semantic, rewrite_span, bindings);
    let form = match buf_ident {
        Some(buffer_ident) => EncoderBranchForm::TernaryBuffered { buffer_ident, inverted: decl.inverted, stmt_span },
        None => EncoderBranchForm::TernaryInlineAwait { inverted: decl.inverted, stmt_span },
    };

    Some(ResponseEncodingSite {
        span: line_index.span(cond.span.start, cond.span.end),
        rewrite_span,
        fn_span,
        fn_name: fn_name.to_string(),
        condition_source: decl.condition_source.clone(),
        binary_encoder_source: bin.callee_source,
        response_source: res_src,
        buffer_expr_source: buf_expr,
        decode_mode,
        decoder_label: decl.label.to_string(),
        form,
        uses_local_selector: true,
        header_reads,
        regexes: file_regexes.to_vec(),
        proof_imports,
        bom_check,
    })
}

#[allow(clippy::too_many_arguments)]
fn match_direct_ternary(
    cond: &oxc_ast::ast::ConditionalExpression<'_>,
    node_id: NodeId,
    fn_span: (u32, u32),
    fn_name: &str,
    semantic: &Semantic<'_>,
    source: &str,
    line_index: &LineIndex,
    buffered: &BTreeMap<SymbolId, BufferedRead>,
    file_regexes: &[SharedRegexUse],
    bindings: Option<&ImportBindings>,
    bom_cache: &mut BTreeMap<TextDecodeMode, BomCheckResult>,
) -> MatchOutcome {
    let (inverted, bin, text_match) = if let Some(b) = match_binary_encode_branch(&cond.consequent, semantic, source, buffered) {
        (false, b, match_text_decode_branch(&cond.alternate, semantic, source, buffered))
    } else if let Some(b) = match_binary_encode_branch(&cond.alternate, semantic, source, buffered) {
        (true, b, match_text_decode_branch(&cond.consequent, semantic, source, buffered))
    } else {
        return MatchOutcome::None;
    };

    let (res_source, buffer_ident, buffer_expr_source, decode_mode, decoder_label) = match text_match {
        TextBranchMatch::Matched { res_source, buffer_ident, buffer_expr_source, decode_mode, decoder_label } => {
            (res_source, buffer_ident, buffer_expr_source, decode_mode, decoder_label)
        }
        TextBranchMatch::Blocked => return MatchOutcome::Blocked,
        TextBranchMatch::None => return MatchOutcome::None,
    };

    if res_source != bin.res_source || buffer_ident != bin.buffer_ident {
        return MatchOutcome::None;
    }

    let test_sp = cond.test.span();
    let Some(condition_source) = source.get(test_sp.start as usize..test_sp.end as usize).map(|s| s.trim().to_string()) else {
        return MatchOutcome::None;
    };
    let Some(stmt_span) = enclosing_statement_span(semantic, node_id) else {
        return MatchOutcome::None;
    };

    let rewrite_span = (cond.span.start, cond.span.end);
    let bom_check = cached_bom(bom_cache, decode_mode);
    let header_reads = extract_header_reads_in_fn(semantic, source, fn_span, &res_source);
    let proof_imports = collect_proof_imports_in_span(semantic, rewrite_span, bindings);
    let form = match buffer_ident {
        Some(buf) => EncoderBranchForm::TernaryBuffered { buffer_ident: buf, inverted, stmt_span },
        None => EncoderBranchForm::TernaryInlineAwait { inverted, stmt_span },
    };

    MatchOutcome::Matched(Box::new(ResponseEncodingSite {
        span: line_index.span(rewrite_span.0, rewrite_span.1),
        rewrite_span,
        fn_span,
        fn_name: fn_name.to_string(),
        condition_source,
        binary_encoder_source: bin.callee_source,
        response_source: res_source,
        buffer_expr_source: if buffer_expr_source.is_empty() { bin.buffer_expr_source } else { buffer_expr_source },
        decode_mode,
        decoder_label,
        form,
        uses_local_selector: false,
        header_reads,
        regexes: file_regexes.to_vec(),
        proof_imports,
        bom_check,
    }))
}

#[allow(clippy::too_many_arguments)]
fn match_if_else_assign(
    ifs: &oxc_ast::ast::IfStatement<'_>,
    fn_span: (u32, u32),
    fn_name: &str,
    semantic: &Semantic<'_>,
    source: &str,
    line_index: &LineIndex,
    buffered: &BTreeMap<SymbolId, BufferedRead>,
    file_regexes: &[SharedRegexUse],
    bindings: Option<&ImportBindings>,
    bom_cache: &mut BTreeMap<TextDecodeMode, BomCheckResult>,
) -> MatchOutcome {
    let Some(alt) = ifs.alternate.as_ref() else { return MatchOutcome::None };
    let Some((t_name, t_rhs)) = single_ident_assignment(&ifs.consequent) else { return MatchOutcome::None };
    let Some((e_name, e_rhs)) = single_ident_assignment(alt) else { return MatchOutcome::None };
    if t_name != e_name {
        return MatchOutcome::None;
    }

    let (inverted, bin, text_match) = if let Some(b) = match_binary_encode_branch(t_rhs, semantic, source, buffered) {
        (false, b, match_text_decode_branch(e_rhs, semantic, source, buffered))
    } else if let Some(b) = match_binary_encode_branch(e_rhs, semantic, source, buffered) {
        (true, b, match_text_decode_branch(t_rhs, semantic, source, buffered))
    } else {
        return MatchOutcome::None;
    };

    let (res_source, buffer_ident, buffer_expr_source, decode_mode, decoder_label) = match text_match {
        TextBranchMatch::Matched { res_source, buffer_ident, buffer_expr_source, decode_mode, decoder_label } => {
            (res_source, buffer_ident, buffer_expr_source, decode_mode, decoder_label)
        }
        TextBranchMatch::Blocked => return MatchOutcome::Blocked,
        TextBranchMatch::None => return MatchOutcome::None,
    };

    if res_source != bin.res_source || buffer_ident != bin.buffer_ident {
        return MatchOutcome::None;
    }

    let test_sp = ifs.test.span();
    let Some(condition_source) = source.get(test_sp.start as usize..test_sp.end as usize).map(|s| s.trim().to_string()) else {
        return MatchOutcome::None;
    };
    let rewrite_span = (ifs.span.start, ifs.span.end);
    let bom_check = cached_bom(bom_cache, decode_mode);
    let header_reads = extract_header_reads_in_fn(semantic, source, fn_span, &res_source);
    let proof_imports = collect_proof_imports_in_span(semantic, rewrite_span, bindings);

    MatchOutcome::Matched(Box::new(ResponseEncodingSite {
        span: line_index.span(rewrite_span.0, rewrite_span.1),
        rewrite_span,
        fn_span,
        fn_name: fn_name.to_string(),
        condition_source,
        binary_encoder_source: bin.callee_source,
        response_source: res_source,
        buffer_expr_source: if buffer_expr_source.is_empty() { bin.buffer_expr_source } else { buffer_expr_source },
        decode_mode,
        decoder_label,
        form: EncoderBranchForm::IfElseAssign { target_ident: t_name, inverted },
        uses_local_selector: false,
        header_reads,
        regexes: file_regexes.to_vec(),
        proof_imports,
        bom_check,
    }))
}

fn single_ident_assignment<'a>(stmt: &'a Statement<'a>) -> Option<(String, &'a Expression<'a>)> {
    let inner = match stmt {
        Statement::BlockStatement(b) if b.body.len() == 1 => &b.body[0],
        other => other,
    };
    let Statement::ExpressionStatement(es) = inner else { return None };
    let Expression::AssignmentExpression(assign) = unwrap_parens(&es.expression) else { return None };
    if assign.operator != oxc_ast::ast::AssignmentOperator::Assign {
        return None;
    }
    let AssignmentTarget::AssignmentTargetIdentifier(id) = &assign.left else { return None };
    Some((id.name.to_string(), &assign.right))
}

fn cached_bom(cache: &mut BTreeMap<TextDecodeMode, BomCheckResult>, mode: TextDecodeMode) -> BomCheckResult {
    cache.entry(mode).or_insert_with(|| prove_utf8_bom_preservation(mode)).clone()
}

/// Extract ordered response header reads (`<res>.headers.get('<name>')`) inside `fn_span`,
/// tagging each as `unconditional:<header>` or `conditional:<header>`.
pub(crate) fn extract_header_reads_in_fn(semantic: &Semantic<'_>, source: &str, fn_span: (u32, u32), res_source: &str) -> Vec<String> {
    let mut reads: Vec<(u32, String)> = Vec::new();
    let nodes = semantic.nodes();
    for node in nodes.iter() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let sp = call.span;
        if sp.start < fn_span.0 || sp.end > fn_span.1 || call.optional || call.arguments.len() != 1 {
            continue;
        }
        let Expression::StaticMemberExpression(get_mem) = unwrap_parens(&call.callee) else { continue };
        if get_mem.optional || get_mem.property.name.as_str() != "get" {
            continue;
        }
        let Expression::StaticMemberExpression(hdr_mem) = unwrap_parens(&get_mem.object) else { continue };
        if hdr_mem.optional || hdr_mem.property.name.as_str() != "headers" {
            continue;
        }
        let obj_sp = unwrap_parens(&hdr_mem.object).span();
        if source.get(obj_sp.start as usize..obj_sp.end as usize).map(str::trim) != Some(res_source) {
            continue;
        }
        let Some(arg) = call.arguments[0].as_expression() else { continue };
        let Some(header_name) = const_string_literal(arg) else { continue };
        let is_conditional = is_under_branch_within_fn(semantic, node.id(), fn_span);
        let tag = if is_conditional { "conditional" } else { "unconditional" };
        reads.push((sp.start, format!("{tag}:{}", header_name.to_ascii_lowercase())));
    }
    reads.sort_by_key(|(pos, _)| *pos);
    reads.into_iter().map(|(_, label)| label).collect()
}

fn is_under_branch_within_fn(semantic: &Semantic<'_>, mut node_id: NodeId, fn_span: (u32, u32)) -> bool {
    let nodes = semantic.nodes();
    loop {
        let parent = nodes.parent_node(node_id);
        if parent.id() == node_id {
            return false;
        }
        let sp = parent.kind().span();
        if sp.start < fn_span.0 || sp.end > fn_span.1 {
            return false;
        }
        if matches!(
            parent.kind(),
            AstKind::IfStatement(_) | AstKind::ConditionalExpression(_) | AstKind::LogicalExpression(_) | AstKind::SwitchCase(_)
        ) {
            return true;
        }
        node_id = parent.id();
    }
}

/// Extract non-stateful media/encoding regexes used via `.test(...)` in this file.
pub(crate) fn extract_media_regexes(semantic: &Semantic<'_>) -> Vec<SharedRegexUse> {
    let mut out = Vec::new();
    let mut seen_spans: BTreeSet<(u32, u32)> = BTreeSet::new();
    let nodes = semantic.nodes();
    let scoping = semantic.scoping();

    // 1. Top-level non-exported `const NAME = /.../` whose every value reference is `NAME.test(...)`.
    for node in nodes.iter() {
        let AstKind::VariableDeclarator(vd) = node.kind() else { continue };
        let var_node = nodes.parent_node(node.id());
        let AstKind::VariableDeclaration(var_decl) = var_node.kind() else { continue };
        if var_decl.kind != VariableDeclarationKind::Const || var_decl.declare || var_decl.declarations.len() != 1 {
            continue;
        }
        let grand = nodes.parent_node(var_node.id());
        if !matches!(grand.kind(), AstKind::Program(_)) {
            continue;
        }
        let Some(bid) = vd.id.get_binding_identifier() else { continue };
        let Some(sym) = bid.symbol_id.get() else { continue };
        let Some(init) = vd.init.as_ref() else { continue };
        let Expression::RegExpLiteral(re) = unwrap_parens(init) else { continue };
        let spec = RegexSpec { pattern: re.regex.pattern.text.to_string(), flags: re.regex.flags.to_string() };
        if spec.is_stateful() {
            continue;
        }
        let refs: Vec<_> = scoping.get_resolved_references(sym).collect();
        if refs.is_empty() || refs.iter().any(|r| r.is_write() || r.is_type()) {
            continue;
        }
        let all_test_calls = refs.iter().all(|r| is_regex_test_receiver(semantic, r.node_id()));
        if !all_test_calls {
            continue;
        }
        let lit_span = (re.span.start, re.span.end);
        if seen_spans.insert(lit_span) {
            out.push(SharedRegexUse {
                spec,
                literal_span: lit_span,
                local_const: Some((bid.name.to_string(), (var_decl.span.start, var_decl.span.end))),
            });
        }
    }

    // 2. Inline `/.../.test(...)` literals inside functions.
    for node in nodes.iter() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        if call.optional || call.arguments.len() != 1 {
            continue;
        }
        let Expression::StaticMemberExpression(mem) = unwrap_parens(&call.callee) else { continue };
        if mem.optional || mem.property.name.as_str() != "test" {
            continue;
        }
        let Expression::RegExpLiteral(re) = unwrap_parens(&mem.object) else { continue };
        let spec = RegexSpec { pattern: re.regex.pattern.text.to_string(), flags: re.regex.flags.to_string() };
        if spec.is_stateful() {
            continue;
        }
        let lit_span = (re.span.start, re.span.end);
        if seen_spans.insert(lit_span) {
            out.push(SharedRegexUse { spec, literal_span: lit_span, local_const: None });
        }
    }

    out.sort_by_key(|r| (r.literal_span.0, r.literal_span.1));
    out
}

fn is_regex_test_receiver(semantic: &Semantic<'_>, ref_node_id: NodeId) -> bool {
    let nodes = semantic.nodes();
    let ref_span = nodes.get_node(ref_node_id).span();
    let parent = nodes.parent_node(ref_node_id);
    let AstKind::StaticMemberExpression(mem) = parent.kind() else { return false };
    if mem.optional || mem.property.name.as_str() != "test" || mem.object.span() != ref_span {
        return false;
    }
    let grand = nodes.parent_node(parent.id());
    matches!(grand.kind(), AstKind::CallExpression(call) if !call.optional && call.callee.span() == mem.span && call.arguments.len() == 1)
}

fn enclosing_async_fn(semantic: &Semantic<'_>, mut node_id: NodeId, source: &str) -> Option<((u32, u32), String)> {
    let nodes = semantic.nodes();
    loop {
        let parent = nodes.parent_node(node_id);
        if parent.id() == node_id {
            return None;
        }
        match parent.kind() {
            AstKind::Function(f) => {
                if !f.r#async {
                    return None;
                }
                let name = f.id.as_ref().map(|id| id.name.to_string()).unwrap_or_else(|| {
                    if let AstKind::VariableDeclarator(vd) = nodes.parent_node(parent.id()).kind()
                        && let Some(bid) = vd.id.get_binding_identifier()
                    {
                        return bid.name.to_string();
                    }
                    "<anonymous>".to_string()
                });
                return Some(((f.span.start, f.span.end), name));
            }
            AstKind::ArrowFunctionExpression(a) => {
                if !a.r#async {
                    return None;
                }
                let name = match nodes.parent_node(parent.id()).kind() {
                    AstKind::VariableDeclarator(vd) => {
                        vd.id.get_binding_identifier().map_or_else(|| "<anonymous>".to_string(), |b| b.name.to_string())
                    }
                    AstKind::ObjectProperty(p) => property_key_name(&p.key).unwrap_or_else(|| "<anonymous>".to_string()),
                    _ => {
                        let _ = source;
                        "<anonymous>".to_string()
                    }
                };
                return Some(((a.span.start, a.span.end), name));
            }
            _ => node_id = parent.id(),
        }
    }
}

fn enclosing_statement_span(semantic: &Semantic<'_>, mut node_id: NodeId) -> Option<(u32, u32)> {
    let nodes = semantic.nodes();
    loop {
        let parent = nodes.parent_node(node_id);
        if parent.id() == node_id {
            return None;
        }
        match parent.kind() {
            AstKind::VariableDeclaration(v) => return Some((v.span.start, v.span.end)),
            AstKind::ExpressionStatement(e) => return Some((e.span.start, e.span.end)),
            AstKind::ReturnStatement(r) => return Some((r.span.start, r.span.end)),
            AstKind::Function(_) | AstKind::ArrowFunctionExpression(_) => return None,
            _ => node_id = parent.id(),
        }
    }
}

fn is_contained_in_any(span: (u32, u32), outer: &[(u32, u32)]) -> bool {
    outer.iter().any(|&(s, e)| span.0 >= s && span.1 <= e)
}

fn collect_proof_imports_in_span(semantic: &Semantic<'_>, span: (u32, u32), bindings: Option<&ImportBindings>) -> Vec<usize> {
    let Some(bindings) = bindings else { return Vec::new() };
    let mut out = BTreeSet::new();
    let scoping = semantic.scoping();
    for node in semantic.nodes().iter() {
        let AstKind::IdentifierReference(id) = node.kind() else { continue };
        let sp = id.span;
        if sp.start < span.0 || sp.end > span.1 {
            continue;
        }
        if let Some(rid) = id.reference_id.get()
            && let Some(sym) = scoping.get_reference(rid).symbol_id()
            && let Some(&(imp_idx, _)) = bindings.get(&sym)
        {
            out.insert(imp_idx);
        }
    }
    out.into_iter().collect()
}

fn collect_enumerated_namespaces(cx: &Cx, bindings: &ImportBindings) -> Vec<usize> {
    let mut out = BTreeSet::new();
    let scoping = cx.semantic.scoping();
    for (&sym, &(imp_idx, ref imported_name)) in bindings {
        if imported_name != "*" {
            continue;
        }
        for r in scoping.get_resolved_references(sym) {
            if r.is_type() {
                continue;
            }
            let (_, parent_kind) = cx.parent(r.node_id());
            if !matches!(parent_kind, AstKind::StaticMemberExpression(_)) {
                out.insert(imp_idx);
            }
        }
    }
    out.into_iter().collect()
}
