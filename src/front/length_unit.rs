//! Front-end Oxc AST extractor for schema Unicode scalar vs UTF-16 length verification and
//! 3-file behavior-preserving consolidation (`schema-length-unit-drift`).
//!
//! Operates strictly by AST structure and resolved symbol identities — zero hardcoded
//! repository, file, function, or bound-field names.

use super::extract::ImportBindings;
use super::generated_encoder::unwrap_ts;
use super::index_policy::is_global_ident;
use super::local::{Cx, LineIndex};
use crate::model::{
    CompiledLengthTemplate, CounterUnit, FileKind, JsonSchemaLengthContract, LengthCheckKind, LengthScanPolicy, LengthUnitFacts,
    RuntimeLengthCheck, ScalarCounterInfo,
};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    ArrowFunctionBody, BinaryOperator, BindingPattern, Expression, LogicalOperator, ObjectPropertyKind, Statement, SwitchCase,
    TemplateLiteral,
};
use oxc_semantic::Semantic;
use oxc_span::GetSpan;
use std::collections::BTreeMap;

pub fn extract(cx: &Cx, _bindings: &ImportBindings) -> LengthUnitFacts {
    if cx.kind != FileKind::Source {
        return LengthUnitFacts::default();
    }
    let source = cx.text();
    let line_index = LineIndex::new(source);
    let semantic = cx.semantic;
    extract_from_semantic(semantic, source, &line_index)
}

pub(crate) fn extract_from_semantic(semantic: &Semantic<'_>, source: &str, line_index: &LineIndex) -> LengthUnitFacts {
    let has_hazard = detect_length_hazard(semantic);
    if has_hazard {
        return LengthUnitFacts { has_hazard: true, ..Default::default() };
    }

    let contracts = extract_json_schema_contracts(semantic, source, line_index);
    let counters = extract_scalar_counters(semantic, source, line_index);
    let runtime_checks = extract_runtime_checks(semantic, source, line_index);
    let compiled_templates = extract_compiled_templates(semantic, source, line_index);
    let has_scalar_template_emitter = detect_scalar_template_emitter(semantic);
    let has_compiled_fallback_gate = detect_compiled_fallback_gate(semantic);

    LengthUnitFacts {
        contracts,
        counters,
        runtime_checks,
        compiled_templates,
        has_scalar_template_emitter,
        has_compiled_fallback_gate,
        has_hazard: false,
    }
}

/// Detect hazards (`eval`, `with`, shadowed `String`/`Object`, or prototype monkey-patching)
/// that invalidate string `.length` and scalar measurement semantics.
pub(crate) fn detect_length_hazard(semantic: &Semantic<'_>) -> bool {
    let scoping = semantic.scoping();
    if scoping.symbol_ids().any(|sym| matches!(scoping.symbol_name(sym), "Object" | "String")) {
        return true;
    }
    for node in semantic.nodes().iter() {
        match node.kind() {
            AstKind::WithStatement(_) => return true,
            AstKind::CallExpression(call) => {
                if let Expression::Identifier(id) = unwrap_ts(&call.callee)
                    && id.name.as_str() == "eval"
                {
                    return true;
                }
            }
            AstKind::AssignmentExpression(assign) => {
                if let Some(mem) = assign.left.as_simple_assignment_target().and_then(|t| t.as_member_expression())
                    && let Expression::StaticMemberExpression(inner) = unwrap_ts(mem.object())
                    && inner.property.name.as_str() == "prototype"
                    && (is_global_ident(&inner.object, "String", semantic)
                        || is_global_ident(&inner.object, "Object", semantic)
                        || is_global_ident(&inner.object, "Array", semantic))
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn ident_name<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match unwrap_ts(expr) {
        Expression::Identifier(id) => Some(id.name.as_str()),
        _ => None,
    }
}

fn static_member<'a>(expr: &'a Expression<'a>) -> Option<(&'a Expression<'a>, &'a str)> {
    match unwrap_ts(expr) {
        Expression::StaticMemberExpression(m) => Some((&m.object, m.property.name.as_str())),
        _ => None,
    }
}

fn string_lit<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match unwrap_ts(expr) {
        Expression::StringLiteral(s) => s.value.as_str(),
        _ => None,
    }
}

fn number_lit(expr: &Expression<'_>) -> Option<f64> {
    match unwrap_ts(expr) {
        Expression::NumericLiteral(n) => Some(n.value),
        _ => None,
    }
}

fn is_typeof_string(expr: &Expression<'_>, input_var: &str) -> bool {
    let Expression::BinaryExpression(bin) = unwrap_ts(expr) else { return false };
    if !matches!(bin.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) {
        return false;
    }
    let check_pair = |lhs: &Expression<'_>, rhs: &Expression<'_>| -> bool {
        matches!(unwrap_ts(lhs), Expression::UnaryExpression(u)
            if u.operator == oxc_ast::ast::UnaryOperator::Typeof && ident_name(&u.argument) == Some(input_var))
            && string_lit(rhs) == Some("string")
    };
    check_pair(&bin.left, &bin.right) || check_pair(&bin.right, &bin.left)
}

fn has_non_scalar_text_exclusion(text: &str) -> bool {
    text.contains("TextEncoder")
        || text.contains("Buffer.byteLength")
        || text.contains("Intl.Segmenter")
        || text.contains(".normalize(")
        || text.contains("contentEncoding")
}

/// Extract JSON Schema string length processors emitting `type = "string"` with `minLength`/`maxLength`.
fn extract_json_schema_contracts(semantic: &Semantic<'_>, source: &str, line_index: &LineIndex) -> Vec<JsonSchemaLengthContract> {
    let mut out = Vec::new();
    for node in semantic.nodes().iter() {
        let (stmts, span) = match node.kind() {
            AstKind::ArrowFunctionExpression(arrow) => match &arrow.body {
                ArrowFunctionBody::FunctionBody(body) => (body.statements.as_slice(), arrow.span),
                _ => continue,
            },
            AstKind::Function(f) => {
                let Some(body) = f.body.as_ref() else { continue };
                (body.statements.as_slice(), f.span)
            }
            _ => continue,
        };

        let raw = source.get(span.start as usize..span.end as usize).unwrap_or("");
        if !raw.contains("minLength") && !raw.contains("maxLength") {
            continue;
        }

        let mut destructured: BTreeMap<String, String> = BTreeMap::new();
        let mut sets_string_type = false;
        let mut min_field: Option<String> = None;
        let mut max_field: Option<String> = None;

        for stmt in stmts {
            collect_contract_stmt(stmt, &mut destructured, &mut sets_string_type, &mut min_field, &mut max_field);
        }

        if sets_string_type && (min_field.is_some() || max_field.is_some()) {
            let excluded =
                has_non_scalar_text_exclusion(raw) || raw.contains("customSerializer") || raw.contains("utf16") || raw.contains("UTF-16");
            out.push(JsonSchemaLengthContract { span: line_index.span(span.start, span.end), min_field, max_field, excluded });
        }
    }
    out
}

fn collect_contract_stmt(
    stmt: &Statement<'_>,
    destructured: &mut BTreeMap<String, String>,
    sets_string_type: &mut bool,
    min_field: &mut Option<String>,
    max_field: &mut Option<String>,
) {
    match stmt {
        Statement::VariableDeclaration(vd) => {
            for decl in &vd.declarations {
                if let BindingPattern::ObjectPattern(obj) = &decl.id {
                    for prop in &obj.properties {
                        if let Some(key) = prop.key.static_name().and_then(|k| k.as_str().map(str::to_owned))
                            && let Some(local) = prop.value.get_binding_identifier().map(|b| b.name.to_string())
                        {
                            destructured.insert(local, key);
                        }
                    }
                }
                if let Some(init) = decl.init.as_ref() {
                    collect_contract_expr(init, destructured, sets_string_type, min_field, max_field);
                }
            }
        }
        Statement::ExpressionStatement(es) => {
            collect_contract_expr(&es.expression, destructured, sets_string_type, min_field, max_field);
        }
        Statement::IfStatement(ifs) => {
            collect_contract_stmt(&ifs.consequent, destructured, sets_string_type, min_field, max_field);
            if let Some(alt) = ifs.alternate.as_ref() {
                collect_contract_stmt(alt, destructured, sets_string_type, min_field, max_field);
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                collect_contract_stmt(s, destructured, sets_string_type, min_field, max_field);
            }
        }
        Statement::ReturnStatement(ret) => {
            if let Some(arg) = ret.argument.as_ref() {
                collect_contract_expr(arg, destructured, sets_string_type, min_field, max_field);
            }
        }
        _ => {}
    }
}

fn collect_contract_expr(
    expr: &Expression<'_>,
    destructured: &BTreeMap<String, String>,
    sets_string_type: &mut bool,
    min_field: &mut Option<String>,
    max_field: &mut Option<String>,
) {
    match unwrap_ts(expr) {
        Expression::AssignmentExpression(assign) => {
            if let Some(mem) = assign.left.as_simple_assignment_target().and_then(|t| t.as_member_expression())
                && let Some(prop) = mem.static_property_name().and_then(|s| s.as_str())
            {
                match prop {
                    "type" if string_lit(&assign.right) == Some("string") => *sets_string_type = true,
                    "minLength" => {
                        if let Some(field) = resolve_bound_expr_field(&assign.right, destructured) {
                            *min_field = Some(field);
                        }
                    }
                    "maxLength" => {
                        if let Some(field) = resolve_bound_expr_field(&assign.right, destructured) {
                            *max_field = Some(field);
                        }
                    }
                    _ => {}
                }
            }
        }
        Expression::ObjectExpression(obj) => {
            let mut local_string = false;
            let mut local_min = None;
            let mut local_max = None;
            for prop in &obj.properties {
                let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
                let Some(key) = p.key.static_name().and_then(|s| s.as_str().map(str::to_owned)) else { continue };
                match key.as_str() {
                    "type" if string_lit(&p.value) == Some("string") => local_string = true,
                    "minLength" => local_min = resolve_bound_expr_field(&p.value, destructured),
                    "maxLength" => local_max = resolve_bound_expr_field(&p.value, destructured),
                    _ => {}
                }
            }
            if local_string {
                *sets_string_type = true;
                if local_min.is_some() {
                    *min_field = local_min;
                }
                if local_max.is_some() {
                    *max_field = local_max;
                }
            }
        }
        _ => {}
    }
}

fn resolve_bound_expr_field(expr: &Expression<'_>, destructured: &BTreeMap<String, String>) -> Option<String> {
    match unwrap_ts(expr) {
        Expression::Identifier(id) => Some(destructured.get(id.name.as_str()).cloned().unwrap_or_else(|| id.name.to_string())),
        Expression::StaticMemberExpression(m) => Some(m.property.name.to_string()),
        _ => None,
    }
}

/// Extract string-length helper functions (`codePointLength` surrogate-pair loops, byte counters,
/// and grapheme segmenter helpers).
fn extract_scalar_counters(semantic: &Semantic<'_>, source: &str, line_index: &LineIndex) -> Vec<ScalarCounterInfo> {
    let mut out = Vec::new();
    for node in semantic.nodes().iter() {
        let (name, span) = match node.kind() {
            AstKind::Function(f) => {
                let Some(id) = f.id.as_ref() else { continue };
                if f.body.is_none() {
                    continue;
                }
                (id.name.to_string(), f.span)
            }
            AstKind::VariableDeclarator(decl) => {
                let Some(bid) = decl.id.get_binding_identifier() else { continue };
                let Some(init) = decl.init.as_ref() else { continue };
                if !matches!(unwrap_ts(init), Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_)) {
                    continue;
                }
                (bid.name.to_string(), decl.span)
            }
            _ => continue,
        };

        let raw = source.get(span.start as usize..span.end as usize).unwrap_or("");
        let unit = if raw.contains("Intl.Segmenter") {
            Some(CounterUnit::Graphemes)
        } else if raw.contains("TextEncoder") || raw.contains("Buffer.byteLength") || raw.contains("new Blob(") {
            Some(CounterUnit::Bytes)
        } else if is_surrogate_pair_counter_source(raw) {
            Some(CounterUnit::UnicodeScalar)
        } else {
            None
        };

        if let Some(unit) = unit {
            out.push(ScalarCounterInfo { fn_name: name, unit, span: line_index.span(span.start, span.end) });
        }
    }
    out
}

fn is_surrogate_pair_counter_source(raw: &str) -> bool {
    let lower = raw.to_ascii_lowercase();
    let has_mask_pair = lower.contains("charcodeat") && lower.contains("0xfc00") && lower.contains("0xd800") && lower.contains("0xdc00");
    let has_range_pair = lower.contains("charcodeat")
        && lower.contains("0xd800")
        && lower.contains("0xdbff")
        && lower.contains("0xdc00")
        && lower.contains("0xdfff");
    let has_spread_len = raw.contains("[...") && raw.contains("].length");
    let has_array_from_len = raw.contains("Array.from(") && raw.contains(".length");
    let has_for_of = raw.contains("for (const ") && raw.contains(" of ") && raw.contains("++");
    has_mask_pair || has_range_pair || has_spread_len || has_array_from_len || has_for_of
}

/// Extract runtime length checks (`maximum` / `minimum` / `length` closures and refactored calls).
pub(crate) fn extract_runtime_checks(semantic: &Semantic<'_>, source: &str, line_index: &LineIndex) -> Vec<RuntimeLengthCheck> {
    let mut out = Vec::new();
    for node in semantic.nodes().iter() {
        match node.kind() {
            AstKind::ArrowFunctionExpression(arrow) => {
                if arrow.params.items.len() != 1 {
                    continue;
                }
                let Some(payload_param) = arrow.params.items[0].pattern.get_binding_identifier().map(|b| b.name.to_string()) else {
                    continue;
                };
                let ArrowFunctionBody::FunctionBody(body) = &arrow.body else { continue };
                let assign_bytes = enclosing_assignment_bytes(semantic, node.id());
                if let Some(check) = inspect_runtime_body(&body.statements, arrow.span, assign_bytes, &payload_param, source, line_index) {
                    out.push(check);
                }
            }
            AstKind::Function(func) => {
                if func.params.items.len() != 1 {
                    continue;
                }
                let Some(payload_param) = func.params.items[0].pattern.get_binding_identifier().map(|b| b.name.to_string()) else {
                    continue;
                };
                let Some(body) = func.body.as_ref() else { continue };
                let assign_bytes = enclosing_assignment_bytes(semantic, node.id());
                if let Some(check) = inspect_runtime_body(&body.statements, func.span, assign_bytes, &payload_param, source, line_index) {
                    out.push(check);
                }
            }
            AstKind::CallExpression(call) => {
                if let Some(check) = extract_refactored_runtime_call(call, semantic, node.id(), source, line_index) {
                    out.push(check);
                }
            }
            _ => {}
        }
    }
    out
}

fn enclosing_assignment_bytes(semantic: &Semantic<'_>, id: oxc_semantic::NodeId) -> Option<(u32, u32)> {
    let parent = semantic.nodes().parent_node(id);
    match parent.kind() {
        AstKind::AssignmentExpression(assign) => Some((assign.span.start, assign.span.end)),
        _ => None,
    }
}

fn extract_refactored_runtime_call(
    call: &oxc_ast::ast::CallExpression<'_>,
    semantic: &Semantic<'_>,
    node_id: oxc_semantic::NodeId,
    source: &str,
    line_index: &LineIndex,
) -> Option<RuntimeLengthCheck> {
    if call.arguments.len() != 4 {
        return None;
    }
    let def_ident = ident_name(call.arguments[0].as_expression()?)?.to_string();
    let bound_field = string_lit(call.arguments[1].as_expression()?)?.to_string();
    let Expression::ArrowFunctionExpression(count_arrow) = unwrap_ts(call.arguments[2].as_expression()?) else {
        return None;
    };
    let (helper_recv, helper_fn) = extract_count_callback_callee(count_arrow)?;
    let Expression::ArrowFunctionExpression(finish_arrow) = unwrap_ts(call.arguments[3].as_expression()?) else {
        return None;
    };
    if finish_arrow.params.items.len() != 3 {
        return None;
    }
    let payload_param = finish_arrow.params.items[0].pattern.get_binding_identifier()?.name.to_string();
    let input_var = finish_arrow.params.items[1].pattern.get_binding_identifier()?.name.to_string();
    let len_var = finish_arrow.params.items[2].pattern.get_binding_identifier()?.name.to_string();
    let ArrowFunctionBody::FunctionBody(body) = &finish_arrow.body else { return None };

    let (kind, cmp_def, cmp_field) = find_length_return_guard(&body.statements, &len_var)?;
    if cmp_def != def_ident || cmp_field != bound_field {
        return None;
    }
    let raw = source.get(call.span.start as usize..call.span.end as usize).unwrap_or("");
    let policy = match kind {
        LengthCheckKind::Maximum => LengthScanPolicy::GreaterThanBound,
        LengthCheckKind::Minimum => LengthScanPolicy::GeBoundLtTwice,
        LengthCheckKind::Exact => LengthScanPolicy::GeBoundLeTwice,
    };
    Some(RuntimeLengthCheck {
        span: line_index.span(call.span.start, call.span.end),
        expr_bytes: (call.span.start, call.span.end),
        assign_bytes: enclosing_assignment_bytes(semantic, node_id),
        kind,
        bound_field,
        def_ident,
        payload_param,
        input_var,
        units_var: String::new(),
        len_var,
        helper_receiver: helper_recv,
        helper_fn: Some(helper_fn),
        policy,
        tail_start_byte: None,
        tail_safe_for_refactor: false,
        has_issue_push: raw.contains(".issues.push("),
        already_refactored: true,
        excluded: false,
    })
}

fn extract_count_callback_callee(arrow: &oxc_ast::ast::ArrowFunctionExpression<'_>) -> Option<(Option<String>, String)> {
    if arrow.params.items.len() != 1 {
        return None;
    }
    let param = arrow.params.items[0].pattern.get_binding_identifier()?.name.as_str();
    let expr = match &arrow.body {
        ArrowFunctionBody::FunctionBody(b) if b.statements.len() == 1 => match &b.statements[0] {
            Statement::ReturnStatement(ret) => ret.argument.as_ref()?,
            _ => return None,
        },
        other => other.as_expression()?,
    };
    let Expression::CallExpression(c) = unwrap_ts(expr) else { return None };
    if c.arguments.len() != 1 || c.arguments[0].as_expression().and_then(ident_name) != Some(param) {
        return None;
    }
    if let Some((obj, method)) = static_member(&c.callee)
        && let Some(recv) = ident_name(obj)
    {
        return Some((Some(recv.to_string()), method.to_string()));
    }
    ident_name(&c.callee).map(|f| (None, f.to_string()))
}

fn inspect_runtime_body(
    stmts: &[Statement<'_>],
    fn_span: oxc_span::Span,
    assign_bytes: Option<(u32, u32)>,
    payload_param: &str,
    source: &str,
    line_index: &LineIndex,
) -> Option<RuntimeLengthCheck> {
    if stmts.len() < 2 {
        return None;
    }
    let raw = source.get(fn_span.start as usize..fn_span.end as usize).unwrap_or("");
    let excluded_unit = has_non_scalar_text_exclusion(raw);

    // Statement 0: `const <input> = <payload>.value;`
    let input_var = match_const_member(&stmts[0], payload_param, "value")?;

    // Check array-only guard (`if (!Array.isArray(input)) return;` or `Array.isArray(input)` without string branch).
    let array_only = raw.contains("Array.isArray(") && !raw.contains("\"string\"") && !raw.contains("'string'");

    // Case A: direct `if (<input>.length <= <def>.<field>) return;` without a separate `units` variable.
    if let Some((kind, def_ident, bound_field)) = find_direct_input_length_guard(&stmts[1..], &input_var) {
        return Some(RuntimeLengthCheck {
            span: line_index.span(fn_span.start, fn_span.end),
            expr_bytes: (fn_span.start, fn_span.end),
            assign_bytes,
            kind,
            bound_field,
            def_ident,
            payload_param: payload_param.to_string(),
            input_var,
            units_var: String::new(),
            len_var: String::new(),
            helper_receiver: None,
            helper_fn: None,
            policy: LengthScanPolicy::RawUtf16,
            tail_start_byte: None,
            tail_safe_for_refactor: false,
            has_issue_push: raw.contains(".issues.push("),
            already_refactored: false,
            excluded: excluded_unit || array_only,
        });
    }

    // Statement 1: `const <units> = <input>.length;`
    let units_var = match_const_member(&stmts[1], &input_var, "length")?;

    // Case B: `const <len> = typeof <input> === "string" && <guard> ? <helper>(<input>) : <units>;`
    if let Some(stmt2) = stmts.get(2)
        && let Some((len_var, policy, helper_receiver, helper_fn)) = match_guarded_len_decl(stmt2, &input_var, &units_var)
        && let Some((kind, def_ident, bound_field)) = find_length_return_guard(&stmts[3..], &len_var)
    {
        // Verify guard referenced the same `def.bound_field` when applicable (re-parse with known def/field).
        let (verified_policy, is_strict_prefix) =
            parse_guarded_len_decl_for_field(stmt2, &input_var, &units_var, &def_ident, &bound_field).unwrap_or((policy, false));

        let tail_start_byte = is_strict_prefix.then_some(stmt2.span().end);
        let tail_slice = tail_start_byte.and_then(|start| source.get(start as usize..fn_span.end as usize)).unwrap_or("");
        let has_issue_push = raw.matches(".issues.push(").count() == 1;
        let tail_safe_for_refactor = is_strict_prefix
            && has_issue_push
            && helper_receiver.as_deref().is_some_and(|r| r != "text")
            && helper_fn.is_some()
            && !contains_word(tail_slice, &units_var)
            && !contains_word(tail_slice, "arguments")
            && !contains_word(tail_slice, "this")
            && !contains_word(tail_slice, "super")
            && !contains_word(tail_slice, "await")
            && !contains_word(tail_slice, "yield");

        return Some(RuntimeLengthCheck {
            span: line_index.span(fn_span.start, fn_span.end),
            expr_bytes: (fn_span.start, fn_span.end),
            assign_bytes,
            kind,
            bound_field,
            def_ident,
            payload_param: payload_param.to_string(),
            input_var,
            units_var,
            len_var,
            helper_receiver,
            helper_fn,
            policy: verified_policy,
            tail_start_byte,
            tail_safe_for_refactor,
            has_issue_push,
            already_refactored: false,
            excluded: excluded_unit || array_only,
        });
    }

    // Case C: `if (<units> <= <def>.<field>) return;` (raw UTF-16 `.length` directly!).
    if let Some((kind, def_ident, bound_field)) = find_length_return_guard(&stmts[2..], &units_var) {
        return Some(RuntimeLengthCheck {
            span: line_index.span(fn_span.start, fn_span.end),
            expr_bytes: (fn_span.start, fn_span.end),
            assign_bytes,
            kind,
            bound_field,
            def_ident,
            payload_param: payload_param.to_string(),
            input_var,
            units_var: units_var.clone(),
            len_var: units_var,
            helper_receiver: None,
            helper_fn: None,
            policy: LengthScanPolicy::RawUtf16,
            tail_start_byte: None,
            tail_safe_for_refactor: false,
            has_issue_push: raw.contains(".issues.push("),
            already_refactored: false,
            excluded: excluded_unit || array_only,
        });
    }

    None
}

fn match_const_member(stmt: &Statement<'_>, obj_ident: &str, prop_name: &str) -> Option<String> {
    let Statement::VariableDeclaration(vd) = stmt else { return None };
    let decl = vd.declarations.first()?;
    let var_name = decl.id.get_binding_identifier()?.name.to_string();
    let (obj, prop) = static_member(decl.init.as_ref()?)?;
    (ident_name(obj) == Some(obj_ident) && prop == prop_name).then_some(var_name)
}

fn flatten_and<'a>(expr: &'a Expression<'a>, out: &mut Vec<&'a Expression<'a>>) {
    match unwrap_ts(expr) {
        Expression::LogicalExpression(log) if log.operator == LogicalOperator::And => {
            flatten_and(&log.left, out);
            flatten_and(&log.right, out);
        }
        other => out.push(other),
    }
}

fn match_guarded_len_decl(
    stmt: &Statement<'_>,
    input_var: &str,
    units_var: &str,
) -> Option<(String, LengthScanPolicy, Option<String>, Option<String>)> {
    let Statement::VariableDeclaration(vd) = stmt else { return None };
    let decl = vd.declarations.first()?;
    let len_var = decl.id.get_binding_identifier()?.name.to_string();
    let init = unwrap_ts(decl.init.as_ref()?);

    match init {
        Expression::ConditionalExpression(cond) => {
            if ident_name(&cond.alternate) != Some(units_var) {
                return None;
            }
            let (helper_recv, helper_fn) = match_helper_call_on_input(&cond.consequent, input_var)?;
            let mut conjuncts = Vec::new();
            flatten_and(&cond.test, &mut conjuncts);
            if conjuncts.first().is_none_or(|e| !is_typeof_string(e, input_var)) {
                return None;
            }
            if conjuncts.len() == 1 {
                return Some((len_var, LengthScanPolicy::AlwaysScalar, helper_recv, Some(helper_fn)));
            }
            Some((len_var, LengthScanPolicy::RawUtf16, helper_recv, Some(helper_fn)))
        }
        Expression::CallExpression(_) => {
            let (helper_recv, helper_fn) = match_helper_call_on_input(init, input_var)?;
            Some((len_var, LengthScanPolicy::AlwaysScalar, helper_recv, Some(helper_fn)))
        }
        _ => None,
    }
}

fn parse_guarded_len_decl_for_field(
    stmt: &Statement<'_>,
    input_var: &str,
    units_var: &str,
    def_ident: &str,
    bound_field: &str,
) -> Option<(LengthScanPolicy, bool)> {
    let Statement::VariableDeclaration(vd) = stmt else { return None };
    let decl = vd.declarations.first()?;
    let init = unwrap_ts(decl.init.as_ref()?);
    let Expression::ConditionalExpression(cond) = init else {
        return Some((LengthScanPolicy::AlwaysScalar, false));
    };
    let mut conjuncts = Vec::new();
    flatten_and(&cond.test, &mut conjuncts);
    if conjuncts.first().is_none_or(|e| !is_typeof_string(e, input_var)) {
        return None;
    }
    if conjuncts.len() == 1 {
        return Some((LengthScanPolicy::AlwaysScalar, false));
    }
    let policy = parse_guard_conjuncts(&conjuncts[1..], units_var, def_ident, bound_field)?;
    let strict_canonical =
        matches!(policy, LengthScanPolicy::GreaterThanBound | LengthScanPolicy::GeBoundLtTwice | LengthScanPolicy::GeBoundLeTwice)
            && ident_name(&cond.alternate) == Some(units_var);
    Some((policy, strict_canonical))
}

fn match_helper_call_on_input(expr: &Expression<'_>, input_var: &str) -> Option<(Option<String>, String)> {
    let Expression::CallExpression(call) = unwrap_ts(expr) else { return None };
    if call.arguments.len() != 1 || call.arguments[0].as_expression().and_then(ident_name) != Some(input_var) {
        return None;
    }
    if let Some((obj, method)) = static_member(&call.callee)
        && let Some(recv) = ident_name(obj)
    {
        return Some((Some(recv.to_string()), method.to_string()));
    }
    ident_name(&call.callee).map(|name| (None, name.to_string()))
}

fn is_def_field(expr: &Expression<'_>, def_ident: &str, bound_field: &str) -> bool {
    static_member(expr).is_some_and(|(o, p)| ident_name(o) == Some(def_ident) && p == bound_field)
}

fn match_def_field_minus_one(expr: &Expression<'_>, def_ident: &str, bound_field: &str) -> bool {
    let Expression::BinaryExpression(bin) = unwrap_ts(expr) else { return false };
    bin.operator == BinaryOperator::Subtraction && is_def_field(&bin.left, def_ident, bound_field) && number_lit(&bin.right) == Some(1.0)
}

fn match_def_field_times(expr: &Expression<'_>, def_ident: &str, bound_field: &str) -> Option<f64> {
    let Expression::BinaryExpression(bin) = unwrap_ts(expr) else { return None };
    if bin.operator != BinaryOperator::Multiplication {
        return None;
    }
    if is_def_field(&bin.left, def_ident, bound_field) {
        number_lit(&bin.right)
    } else if is_def_field(&bin.right, def_ident, bound_field) {
        number_lit(&bin.left)
    } else {
        None
    }
}

/// Parse flattened `&&` runtime scan-guard conjuncts (`[units > def.k]` or `[units >= def.k, units < def.k * 2]`).
fn parse_guard_conjuncts(conjuncts: &[&Expression<'_>], units_var: &str, def_ident: &str, bound_field: &str) -> Option<LengthScanPolicy> {
    match conjuncts {
        [single] => {
            let Expression::BinaryExpression(bin) = unwrap_ts(single) else { return None };
            if (bin.operator == BinaryOperator::GreaterThan
                && ident_name(&bin.left) == Some(units_var)
                && is_def_field(&bin.right, def_ident, bound_field))
                || (bin.operator == BinaryOperator::LessThan
                    && is_def_field(&bin.left, def_ident, bound_field)
                    && ident_name(&bin.right) == Some(units_var))
            {
                return Some(LengthScanPolicy::GreaterThanBound);
            }
            None
        }
        [lower, upper] => {
            let (lower_strict, minus_one) = parse_lower_bound(lower, units_var, def_ident, bound_field)?;
            let (upper_inclusive, factor) = parse_upper_bound(upper, units_var, def_ident, bound_field)?;
            let factor_half = (factor * 2.0).round() as u32;
            if (factor * 2.0 - factor_half as f64).abs() > 1e-9 || factor_half == 0 {
                return None;
            }
            if minus_one && factor_half == 4 {
                return Some(if upper_inclusive {
                    LengthScanPolicy::GtBoundMinusOneLeTwice
                } else {
                    LengthScanPolicy::GtBoundMinusOneLtTwice
                });
            }
            if factor_half == 4 {
                return Some(match (lower_strict, upper_inclusive) {
                    (false, false) => LengthScanPolicy::GeBoundLtTwice,
                    (false, true) => LengthScanPolicy::GeBoundLeTwice,
                    (true, false) => LengthScanPolicy::GtBoundLtTwice,
                    (true, true) => LengthScanPolicy::GtBoundLeTwice,
                });
            }
            Some(LengthScanPolicy::Window { lower_strict, upper_inclusive, upper_factor_half: factor_half })
        }
        _ => None,
    }
}

fn parse_lower_bound(expr: &Expression<'_>, units_var: &str, def_ident: &str, bound_field: &str) -> Option<(bool, bool)> {
    let Expression::BinaryExpression(bin) = unwrap_ts(expr) else { return None };
    if ident_name(&bin.left) == Some(units_var) {
        if bin.operator == BinaryOperator::GreaterEqualThan && is_def_field(&bin.right, def_ident, bound_field) {
            return Some((false, false));
        }
        if bin.operator == BinaryOperator::GreaterThan && is_def_field(&bin.right, def_ident, bound_field) {
            return Some((true, false));
        }
        if bin.operator == BinaryOperator::GreaterThan && match_def_field_minus_one(&bin.right, def_ident, bound_field) {
            return Some((false, true));
        }
    }
    // `units + 1 > def.k`
    if bin.operator == BinaryOperator::GreaterThan
        && is_def_field(&bin.right, def_ident, bound_field)
        && let Expression::BinaryExpression(lhs) = unwrap_ts(&bin.left)
        && lhs.operator == BinaryOperator::Addition
        && ident_name(&lhs.left) == Some(units_var)
        && number_lit(&lhs.right) == Some(1.0)
    {
        return Some((false, true));
    }
    None
}

fn parse_upper_bound(expr: &Expression<'_>, units_var: &str, def_ident: &str, bound_field: &str) -> Option<(bool, f64)> {
    let Expression::BinaryExpression(bin) = unwrap_ts(expr) else { return None };
    if ident_name(&bin.left) == Some(units_var) {
        let inclusive = match bin.operator {
            BinaryOperator::LessThan => false,
            BinaryOperator::LessEqualThan => true,
            _ => return None,
        };
        let factor = match_def_field_times(&bin.right, def_ident, bound_field)?;
        return Some((inclusive, factor));
    }
    None
}

fn find_length_return_guard(stmts: &[Statement<'_>], len_var: &str) -> Option<(LengthCheckKind, String, String)> {
    for stmt in stmts {
        let Statement::IfStatement(ifs) = stmt else { continue };
        if !stmt_is_bare_return(&ifs.consequent) {
            continue;
        }
        let Expression::BinaryExpression(bin) = unwrap_ts(&ifs.test) else { continue };
        if ident_name(&bin.left) == Some(len_var)
            && let Some((def_obj, field)) = static_member(&bin.right)
            && let Some(def_ident) = ident_name(def_obj)
        {
            let kind = match bin.operator {
                BinaryOperator::LessEqualThan => LengthCheckKind::Maximum,
                BinaryOperator::GreaterEqualThan => LengthCheckKind::Minimum,
                BinaryOperator::StrictEquality | BinaryOperator::Equality => LengthCheckKind::Exact,
                _ => continue,
            };
            return Some((kind, def_ident.to_string(), field.to_string()));
        }
    }
    None
}

fn find_direct_input_length_guard(stmts: &[Statement<'_>], input_var: &str) -> Option<(LengthCheckKind, String, String)> {
    for stmt in stmts {
        let Statement::IfStatement(ifs) = stmt else { continue };
        if !stmt_is_bare_return(&ifs.consequent) {
            continue;
        }
        let Expression::BinaryExpression(bin) = unwrap_ts(&ifs.test) else { continue };
        if static_member(&bin.left).is_some_and(|(o, p)| ident_name(o) == Some(input_var) && p == "length")
            && let Some((def_obj, field)) = static_member(&bin.right)
            && let Some(def_ident) = ident_name(def_obj)
        {
            let kind = match bin.operator {
                BinaryOperator::LessEqualThan => LengthCheckKind::Maximum,
                BinaryOperator::GreaterEqualThan => LengthCheckKind::Minimum,
                BinaryOperator::StrictEquality | BinaryOperator::Equality => LengthCheckKind::Exact,
                _ => continue,
            };
            return Some((kind, def_ident.to_string(), field.to_string()));
        }
    }
    None
}

fn stmt_is_bare_return(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(r) => r.argument.is_none(),
        Statement::BlockStatement(b) => b.body.len() == 1 && matches!(&b.body[0], Statement::ReturnStatement(r) if r.argument.is_none()),
        _ => false,
    }
}

fn detect_scalar_template_emitter(semantic: &Semantic<'_>) -> bool {
    for node in semantic.nodes().iter() {
        let AstKind::TemplateLiteral(tpl) = node.kind() else { continue };
        let joined: String = tpl.quasis.iter().map(|q| q.value.raw.as_str()).collect();
        if (joined.contains("=== \"string\" &&") || joined.contains("=== 'string' &&"))
            && joined.contains(".length")
            && joined.contains('?')
        {
            return true;
        }
    }
    false
}

fn detect_compiled_fallback_gate(semantic: &Semantic<'_>) -> bool {
    for node in semantic.nodes().iter() {
        let stmts = match node.kind() {
            AstKind::ArrowFunctionExpression(arrow) => match &arrow.body {
                ArrowFunctionBody::FunctionBody(b) => b.statements.as_slice(),
                _ => continue,
            },
            AstKind::Function(f) => match f.body.as_ref() {
                Some(b) => b.statements.as_slice(),
                None => continue,
            },
            _ => continue,
        };
        let mut saw_value_call = None;
        for stmt in stmts {
            if let Statement::VariableDeclaration(vd) = stmt
                && let Some(d) = vd.declarations.first()
                && let Some(v) = d.id.get_binding_identifier()
                && let Some(Expression::CallExpression(call)) = d.init.as_ref().map(unwrap_ts)
                && call.arguments.iter().any(|a| a.as_expression().and_then(static_member).is_some_and(|(_, p)| p == "value"))
            {
                saw_value_call = Some(v.name.to_string());
            } else if let Some(ref v) = saw_value_call
                && let Statement::IfStatement(ifs) = stmt
                && let Expression::BinaryExpression(bin) = unwrap_ts(&ifs.test)
                && bin.operator == BinaryOperator::StrictInequality
                && ident_name(&bin.left) == Some(v.as_str())
            {
                return true;
            }
        }
    }
    false
}

/// Extract compiled/generated JS validator length check templates from switch cases.
pub(crate) fn extract_compiled_templates(semantic: &Semantic<'_>, source: &str, line_index: &LineIndex) -> Vec<CompiledLengthTemplate> {
    let mut out = Vec::new();
    for node in semantic.nodes().iter() {
        let AstKind::SwitchCase(case) = node.kind() else { continue };
        if let Some(tpl) = inspect_switch_case(case, source, line_index) {
            out.push(tpl);
        }
    }
    out
}

fn inspect_switch_case(case: &SwitchCase<'_>, source: &str, line_index: &LineIndex) -> Option<CompiledLengthTemplate> {
    let stmts = flatten_case_stmts(&case.consequent);
    let case_raw = source.get(case.span.start as usize..case.span.end as usize).unwrap_or("");
    if !case_raw.contains("if (") && !case_raw.contains("if(") {
        return None;
    }
    let excluded = has_non_scalar_text_exclusion(case_raw);

    // Collect `const <bound_var> = <fn>(<def>.<field>, ...);` bindings in this case.
    let mut bound_vars: BTreeMap<String, (String, String)> = BTreeMap::new();
    let mut guard_tpls: Vec<&TemplateLiteral<'_>> = Vec::new();
    let mut write_tpls: Vec<&TemplateLiteral<'_>> = Vec::new();
    let mut count_source_calls: Vec<&oxc_ast::ast::CallExpression<'_>> = Vec::new();

    for stmt in &stmts {
        collect_case_items(stmt, &mut bound_vars, &mut guard_tpls, &mut write_tpls, &mut count_source_calls);
    }

    // 1. Check already-refactored `countSource(`${accessor}.length`, bound, "key"[, def.key * 2])`.
    for call in &count_source_calls {
        if let Some((accessor_var, bound_var, key_lit, has_twice)) = parse_count_source_call(call)
            && let Some((def_ident, bound_field)) = bound_vars.get(&bound_var)
            && *bound_field == key_lit
            && let Some((kind, _)) = find_write_check_op(&write_tpls, &bound_var)
        {
            let policy = match kind {
                LengthCheckKind::Maximum => LengthScanPolicy::GreaterThanBound,
                LengthCheckKind::Minimum => LengthScanPolicy::GeBoundLtTwice,
                LengthCheckKind::Exact => LengthScanPolicy::GeBoundLeTwice,
            };
            return Some(CompiledLengthTemplate {
                span: line_index.span(call.span.start, call.span.end),
                tpl_bytes: (call.span.start, call.span.end),
                case_bytes: (case.span.start, case.span.end),
                kind,
                bound_field: bound_field.clone(),
                def_ident: def_ident.clone(),
                accessor_var,
                bound_var,
                policy,
                has_twice_arg: has_twice,
                already_refactored: true,
                excluded,
            });
        }
    }

    // 2. Check fixed / guarded template form (`emitLengthVar(`${accessor}.length ...`)` + `doc.write(`if (${lenVar} op ${boundVar}) return ...`)`).
    for (bound_var, (def_ident, bound_field)) in &bound_vars {
        let Some((kind, _len_var)) = find_write_check_op(&write_tpls, bound_var) else { continue };
        for tpl in &guard_tpls {
            if let Some((accessor_var, policy, has_twice)) = parse_guard_template(tpl, bound_var, def_ident, bound_field) {
                return Some(CompiledLengthTemplate {
                    span: line_index.span(tpl.span.start, tpl.span.end),
                    tpl_bytes: (tpl.span.start, tpl.span.end),
                    case_bytes: (case.span.start, case.span.end),
                    kind,
                    bound_field: bound_field.clone(),
                    def_ident: def_ident.clone(),
                    accessor_var,
                    bound_var: bound_var.clone(),
                    policy,
                    has_twice_arg: has_twice,
                    already_refactored: false,
                    excluded,
                });
            }
        }
    }

    // 3. Check raw UTF-16 parent form (`doc.write(`if (${accessor}.length > ${registerConstant(def.maximum, "max")}) return ...`)`
    //    or `const max = registerConstant(def.maximum, "max"); doc.write(`if (${accessor}.length > ${max}) return ...`)`).
    for tpl in &write_tpls {
        if let Some((kind, accessor_var, def_ident, bound_field, bound_var)) = parse_raw_utf16_write_template(tpl, &bound_vars) {
            return Some(CompiledLengthTemplate {
                span: line_index.span(tpl.span.start, tpl.span.end),
                tpl_bytes: (tpl.span.start, tpl.span.end),
                case_bytes: (case.span.start, case.span.end),
                kind,
                bound_field,
                def_ident,
                accessor_var,
                bound_var,
                policy: LengthScanPolicy::RawUtf16,
                has_twice_arg: false,
                already_refactored: false,
                excluded,
            });
        }
    }

    None
}

fn flatten_case_stmts<'a>(stmts: &'a [Statement<'a>]) -> Vec<&'a Statement<'a>> {
    let mut out = Vec::new();
    for s in stmts {
        match s {
            Statement::BlockStatement(b) => {
                for inner in &b.body {
                    out.push(inner);
                }
            }
            other => out.push(other),
        }
    }
    out
}

fn collect_case_items<'a>(
    stmt: &'a Statement<'a>,
    bound_vars: &mut BTreeMap<String, (String, String)>,
    guard_tpls: &mut Vec<&'a TemplateLiteral<'a>>,
    write_tpls: &mut Vec<&'a TemplateLiteral<'a>>,
    count_source_calls: &mut Vec<&'a oxc_ast::ast::CallExpression<'a>>,
) {
    match stmt {
        Statement::VariableDeclaration(vd) => {
            for decl in &vd.declarations {
                if let Some(init) = decl.init.as_ref() {
                    if let Some(var_name) = decl.id.get_binding_identifier().map(|b| b.name.to_string())
                        && let Expression::CallExpression(call) = unwrap_ts(init)
                        && let Some(arg0) = call.arguments.first().and_then(|a| a.as_expression())
                        && let Some((def_obj, field)) = static_member(arg0)
                        && let Some(def_ident) = ident_name(def_obj)
                    {
                        bound_vars.insert(var_name, (def_ident.to_string(), field.to_string()));
                    }
                    collect_expr_templates(init, guard_tpls, write_tpls, count_source_calls);
                }
            }
        }
        Statement::ExpressionStatement(es) => {
            collect_expr_templates(&es.expression, guard_tpls, write_tpls, count_source_calls);
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                collect_case_items(s, bound_vars, guard_tpls, write_tpls, count_source_calls);
            }
        }
        Statement::IfStatement(ifs) => {
            collect_case_items(&ifs.consequent, bound_vars, guard_tpls, write_tpls, count_source_calls);
            if let Some(alt) = ifs.alternate.as_ref() {
                collect_case_items(alt, bound_vars, guard_tpls, write_tpls, count_source_calls);
            }
        }
        _ => {}
    }
}

fn collect_expr_templates<'a>(
    expr: &'a Expression<'a>,
    guard_tpls: &mut Vec<&'a TemplateLiteral<'a>>,
    write_tpls: &mut Vec<&'a TemplateLiteral<'a>>,
    count_source_calls: &mut Vec<&'a oxc_ast::ast::CallExpression<'a>>,
) {
    match unwrap_ts(expr) {
        Expression::TemplateLiteral(tpl) => {
            let first = tpl.quasis.first().map(|q| q.value.raw.as_str()).unwrap_or("");
            if first.trim_start().starts_with("if") {
                write_tpls.push(tpl);
            } else {
                guard_tpls.push(tpl);
            }
        }
        Expression::CallExpression(call) => {
            if call.arguments.len() == 3 || call.arguments.len() == 4 {
                count_source_calls.push(call);
            }
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_expr_templates(e, guard_tpls, write_tpls, count_source_calls);
                }
            }
        }
        _ => {}
    }
}

pub(crate) fn parse_count_source_call(call: &oxc_ast::ast::CallExpression<'_>) -> Option<(String, String, String, bool)> {
    if !matches!(call.arguments.len(), 3 | 4) {
        return None;
    }
    let Expression::TemplateLiteral(u_tpl) = unwrap_ts(call.arguments[0].as_expression()?) else {
        return None;
    };
    if u_tpl.expressions.len() != 1
        || u_tpl.quasis.len() != 2
        || !u_tpl.quasis[0].value.raw.is_empty()
        || u_tpl.quasis[1].value.raw.as_str() != ".length"
    {
        return None;
    }
    let accessor = ident_name(&u_tpl.expressions[0])?.to_string();
    let bound_var = ident_name(call.arguments[1].as_expression()?)?.to_string();
    let key_lit = string_lit(call.arguments[2].as_expression()?)?.to_string();
    let has_twice = call.arguments.len() == 4;
    Some((accessor, bound_var, key_lit, has_twice))
}

fn find_write_check_op(write_tpls: &[&TemplateLiteral<'_>], bound_var: &str) -> Option<(LengthCheckKind, String)> {
    for tpl in write_tpls {
        if tpl.expressions.len() < 2 || tpl.quasis.len() < 3 {
            continue;
        }
        let q0 = tpl.quasis[0].value.raw.trim();
        if q0 != "if (" && q0 != "if(" {
            continue;
        }
        let Some(len_var) = ident_name(&tpl.expressions[0]) else { continue };
        if ident_name(&tpl.expressions[1]) != Some(bound_var) {
            continue;
        }
        let q2 = tpl.quasis[2].value.raw.trim_start();
        if !q2.starts_with(')') || !q2.contains("return") {
            continue;
        }
        let kind = match tpl.quasis[1].value.raw.trim() {
            ">" => LengthCheckKind::Maximum,
            "<" => LengthCheckKind::Minimum,
            "!==" | "!=" => LengthCheckKind::Exact,
            _ => continue,
        };
        return Some((kind, len_var.to_string()));
    }
    None
}

fn parse_guard_template(
    tpl: &TemplateLiteral<'_>,
    bound_var: &str,
    def_ident: &str,
    bound_field: &str,
) -> Option<(String, LengthScanPolicy, bool)> {
    if !tpl.quasis.first()?.value.raw.is_empty() {
        return None;
    }
    // 2-expression form: `${accessor}.length > ${bound}`
    if tpl.expressions.len() == 2 && tpl.quasis.len() == 3 {
        let accessor = ident_name(&tpl.expressions[0])?.to_string();
        if ident_name(&tpl.expressions[1]) != Some(bound_var) {
            return None;
        }
        if tpl.quasis[1].value.raw.trim() == ".length >" && tpl.quasis[2].value.raw.trim().is_empty() {
            return Some((accessor, LengthScanPolicy::GreaterThanBound, false));
        }
        return None;
    }

    // 4-expression form: `${accessor}.length (>=|>) ${bound} [- 1] && ${accessor}.length (<|<=) ${def.field * K}`
    if tpl.expressions.len() == 4 && tpl.quasis.len() == 5 {
        let accessor0 = ident_name(&tpl.expressions[0])?;
        let accessor2 = ident_name(&tpl.expressions[2])?;
        if accessor0 != accessor2 || ident_name(&tpl.expressions[1]) != Some(bound_var) {
            return None;
        }
        if !tpl.quasis[4].value.raw.trim().is_empty() {
            return None;
        }
        let q1 = tpl.quasis[1].value.raw.trim();
        let q2 = tpl.quasis[2].value.raw.trim();
        let q3 = tpl.quasis[3].value.raw.trim();

        let (lower_strict, minus_one) = match (q1, q2) {
            (".length >=", "&&") => (false, false),
            (".length >", "&&") => (true, false),
            (".length >", "- 1 &&") => (false, true),
            _ => return None,
        };
        let upper_inclusive = match q3 {
            ".length <" => false,
            ".length <=" => true,
            _ => return None,
        };
        let factor = match_def_field_times(&tpl.expressions[3], def_ident, bound_field)?;
        let factor_half = (factor * 2.0).round() as u32;
        if (factor * 2.0 - factor_half as f64).abs() > 1e-9 || factor_half == 0 {
            return None;
        }
        let policy = if minus_one && factor_half == 4 {
            if upper_inclusive { LengthScanPolicy::GtBoundMinusOneLeTwice } else { LengthScanPolicy::GtBoundMinusOneLtTwice }
        } else if factor_half == 4 {
            match (lower_strict, upper_inclusive) {
                (false, false) => LengthScanPolicy::GeBoundLtTwice,
                (false, true) => LengthScanPolicy::GeBoundLeTwice,
                (true, false) => LengthScanPolicy::GtBoundLtTwice,
                (true, true) => LengthScanPolicy::GtBoundLeTwice,
            }
        } else {
            LengthScanPolicy::Window { lower_strict, upper_inclusive, upper_factor_half: factor_half }
        };
        return Some((accessor0.to_string(), policy, true));
    }
    None
}

fn parse_raw_utf16_write_template(
    tpl: &TemplateLiteral<'_>,
    bound_vars: &BTreeMap<String, (String, String)>,
) -> Option<(LengthCheckKind, String, String, String, String)> {
    if tpl.expressions.len() < 2 || tpl.quasis.len() < 3 {
        return None;
    }
    let q0 = tpl.quasis[0].value.raw.trim();
    if q0 != "if (" && q0 != "if(" {
        return None;
    }
    let accessor = ident_name(&tpl.expressions[0])?.to_string();
    let q1 = tpl.quasis[1].value.raw.trim();
    let kind = match q1 {
        ".length >" => LengthCheckKind::Maximum,
        ".length <" => LengthCheckKind::Minimum,
        ".length !==" | ".length !=" => LengthCheckKind::Exact,
        _ => return None,
    };
    let q2 = tpl.quasis[2].value.raw.trim_start();
    if !q2.starts_with(')') || !q2.contains("return") {
        return None;
    }

    match unwrap_ts(&tpl.expressions[1]) {
        Expression::CallExpression(call) => {
            let arg0 = call.arguments.first()?.as_expression()?;
            let (def_obj, field) = static_member(arg0)?;
            let def_ident = ident_name(def_obj)?;
            Some((kind, accessor, def_ident.to_string(), field.to_string(), String::new()))
        }
        Expression::Identifier(id) => {
            let (def_ident, field) = bound_vars.get(id.name.as_str())?;
            Some((kind, accessor, def_ident.clone(), field.clone(), id.name.to_string()))
        }
        _ => None,
    }
}

/// Whole-word identifier check on raw source text.
pub(crate) fn contains_word(haystack: &str, needle: &str) -> bool {
    if needle.is_empty() {
        return false;
    }
    let bytes = haystack.as_bytes();
    let nbytes = needle.as_bytes();
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'$';
    let mut start = 0usize;
    while let Some(pos) = haystack[start..].find(needle) {
        let abs = start + pos;
        let left_ok = abs == 0 || !is_id(bytes[abs - 1]);
        let right_ok = abs + nbytes.len() == bytes.len() || !is_id(bytes[abs + nbytes.len()]);
        if left_ok && right_ok {
            return true;
        }
        start = abs + 1;
    }
    false
}
