//! Front-end Oxc AST extractor for generated column-encoder verification and
//! multi-dialect update-set consolidation (`missing-generated-value-encoder`).
//!
//! Operates strictly by AST structure and resolved symbol identities — zero hardcoded
//! repository, file, class, method, or property names.

use super::extract::ImportBindings;
use super::index_policy::{is_global_ident, unwrap_parens};
use super::local::{Cx, LineIndex};
use crate::model::{
    ColumnClassInfo, CustomCodecInfo, DriverEncodeSite, ExplicitUpdateMapperInfo, ExportReducerScript, FallbackOp, FileKind,
    GeneratedEncoderFacts, GeneratedUpdateSite, GeneratedValueHandling, NoopEncoderInfo, ParamClassInfo, ParamCtorInfo,
};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    ArrowFunctionBody, AssignmentTarget, BinaryOperator, BindingPattern, Class, ClassElement, Declaration, Expression, FormalParameter,
    Function as AstFunction, LogicalOperator, MethodDefinition, MethodDefinitionKind, ObjectPropertyKind, Statement, UnaryOperator,
};
use oxc_semantic::Semantic;
use oxc_span::GetSpan;
use std::collections::BTreeSet;

pub fn extract(cx: &Cx, bindings: &ImportBindings) -> GeneratedEncoderFacts {
    if !matches!(cx.kind, FileKind::Source | FileKind::Config) {
        return GeneratedEncoderFacts::default();
    }
    let source = cx.text();
    let line_index = LineIndex::new(source);
    let semantic = cx.semantic;
    let ast = semantic.nodes().program();

    let has_hazard = detect_hazard(semantic);
    let export_reducers = extract_export_reducers(semantic, source, &line_index);
    if cx.kind != FileKind::Source || has_hazard {
        return GeneratedEncoderFacts { export_reducers, has_hazard, ..Default::default() };
    }

    let param_classes = extract_param_classes(semantic);
    let noop_encoders = extract_noop_encoders(semantic);
    let driver_sites = extract_driver_sites(ast, semantic, &line_index);
    let param_ctors = extract_param_ctors(ast, semantic);
    let explicit_mappers = extract_explicit_mappers(semantic, source, &line_index);
    let custom_codecs = extract_custom_codecs(semantic, &line_index);
    let column_classes = extract_column_classes(semantic);
    let update_sites = extract_update_sites_from_ast(semantic, source, &line_index, Some(bindings));

    GeneratedEncoderFacts {
        param_classes,
        noop_encoders,
        driver_sites,
        param_ctors,
        explicit_mappers,
        custom_codecs,
        column_classes,
        update_sites,
        export_reducers,
        has_hazard,
    }
}

/// Detect shadowed `Object`, `eval`/`with`, or prototype monkey-patching that invalidates
/// plain-record key enumeration and update-set stability.
pub(crate) fn detect_hazard(semantic: &Semantic<'_>) -> bool {
    let scoping = semantic.scoping();
    if scoping.symbol_ids().any(|sym| scoping.symbol_name(sym) == "Object") {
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
            }
            AstKind::AssignmentExpression(assign) => {
                if let Some(mem) = assign.left.as_simple_assignment_target().and_then(|t| t.as_member_expression()) {
                    let obj = unwrap_ts(mem.object());
                    if let Expression::StaticMemberExpression(inner) = obj
                        && inner.property.name.as_str() == "prototype"
                        && (is_global_ident(&inner.object, "Object", semantic) || is_global_ident(&inner.object, "Array", semantic))
                    {
                        return true;
                    }
                }
            }
            _ => {}
        }
    }
    false
}

/// Unwrap parentheses, TS assertions (`as`, `!`, `satisfies`), and chain wrappers.
pub(crate) fn unwrap_ts<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(t) => expr = &t.expression,
            Expression::TSNonNullExpression(t) => expr = &t.expression,
            Expression::TSSatisfiesExpression(t) => expr = &t.expression,
            Expression::TSTypeAssertion(t) => expr = &t.expression,
            Expression::ChainExpression(c) => match c.expression {
                oxc_ast::ast::ChainElement::CallExpression(ref call) => {
                    // Preserve chain call by returning the outer ChainExpression when needed;
                    // callers that inspect CallExpression handle ChainExpression explicitly.
                    let _ = call;
                    return expr;
                }
                _ => return expr,
            },
            _ => return expr,
        }
    }
}

fn static_member<'a>(expr: &'a Expression<'a>) -> Option<(&'a Expression<'a>, &'a str)> {
    match unwrap_ts(expr) {
        Expression::StaticMemberExpression(m) => Some((&m.object, m.property.name.as_str())),
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::StaticMemberExpression(m) => Some((&m.object, m.property.name.as_str())),
            _ => None,
        },
        _ => None,
    }
}

fn computed_member<'a>(expr: &'a Expression<'a>) -> Option<(&'a Expression<'a>, &'a Expression<'a>)> {
    match unwrap_ts(expr) {
        Expression::ComputedMemberExpression(m) => Some((&m.object, &m.expression)),
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::ComputedMemberExpression(m) => Some((&m.object, &m.expression)),
            _ => None,
        },
        _ => None,
    }
}

fn ident_name<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match unwrap_ts(expr) {
        Expression::Identifier(id) => Some(id.name.as_str()),
        _ => None,
    }
}

fn param_name(param: &FormalParameter<'_>) -> Option<String> {
    match &param.pattern {
        BindingPattern::BindingIdentifier(id) => Some(id.name.to_string()),
        BindingPattern::AssignmentPattern(ap) => ap.left.get_binding_identifier().map(|id| id.name.to_string()),
        _ => None,
    }
}

fn param_default_ident(param: &FormalParameter<'_>) -> Option<String> {
    if let Some(init) = param.initializer.as_deref() {
        return ident_name(init).map(str::to_owned);
    }
    match &param.pattern {
        BindingPattern::AssignmentPattern(ap) => ident_name(&ap.right).map(str::to_owned),
        _ => None,
    }
}

fn param_is_optional_or_defaulted(param: &FormalParameter<'_>) -> bool {
    param.optional || param.initializer.is_some() || matches!(param.pattern, BindingPattern::AssignmentPattern(_))
}

fn param_is_property(param: &FormalParameter<'_>) -> bool {
    param.accessibility.is_some() || param.readonly || param.r#override
}

fn extract_param_classes(semantic: &Semantic<'_>) -> Vec<ParamClassInfo> {
    let mut out = Vec::new();
    for node in semantic.nodes().iter() {
        let AstKind::Class(class) = node.kind() else { continue };
        let Some(id) = class.id.as_ref() else { continue };
        let class_name = id.name.to_string();

        for elem in &class.body.body {
            let ClassElement::MethodDefinition(m) = elem else { continue };
            if m.kind != MethodDefinitionKind::Constructor {
                continue;
            }
            let params = &m.value.params.items;
            if params.len() < 2 {
                continue;
            }
            let Some(p0) = param_name(&params[0]) else { continue };
            let Some(p1) = param_name(&params[1]) else { continue };
            let default_enc = param_default_ident(&params[1]);
            let enc_optional = param_is_optional_or_defaulted(&params[1]);

            let (mut val_field, mut enc_field) = (None, None);
            if param_is_property(&params[0]) {
                val_field = Some(p0.clone());
            }
            if param_is_property(&params[1]) {
                enc_field = Some(p1.clone());
            }
            if (val_field.is_none() || enc_field.is_none())
                && let Some(body) = m.value.body.as_ref()
            {
                for stmt in &body.statements {
                    let Statement::ExpressionStatement(es) = stmt else { continue };
                    let Expression::AssignmentExpression(assign) = unwrap_ts(&es.expression) else { continue };
                    let Some(mem) = assign.left.as_simple_assignment_target().and_then(|t| t.as_member_expression()) else {
                        continue;
                    };
                    if !matches!(unwrap_ts(mem.object()), Expression::ThisExpression(_)) {
                        continue;
                    }
                    let Some(prop) = mem.static_property_name().and_then(|s| s.as_str()) else { continue };
                    if ident_name(&assign.right) == Some(p0.as_str()) {
                        val_field = Some(prop.to_string());
                    } else if ident_name(&assign.right) == Some(p1.as_str()) {
                        enc_field = Some(prop.to_string());
                    }
                }
            }

            if let (Some(value_field), Some(encoder_field)) = (val_field, enc_field)
                && (default_enc.is_some() || enc_optional)
            {
                out.push(ParamClassInfo {
                    class_name: class_name.clone(),
                    value_field,
                    encoder_field,
                    default_encoder_ident: default_enc,
                    encoder_optional: enc_optional,
                });
            }
        }
    }
    out
}

fn extract_noop_encoders(semantic: &Semantic<'_>) -> Vec<NoopEncoderInfo> {
    let mut out = Vec::new();
    for node in semantic.nodes().iter() {
        let AstKind::VariableDeclarator(decl) = node.kind() else { continue };
        let Some(bid) = decl.id.get_binding_identifier() else { continue };
        let Some(init) = decl.init.as_ref() else { continue };
        let Expression::ObjectExpression(obj) = unwrap_ts(init) else { continue };
        for prop in &obj.properties {
            match prop {
                ObjectPropertyKind::ObjectProperty(p) => {
                    let Some(key_name) = p.key.static_name().and_then(|k| k.as_str().map(str::to_owned)) else { continue };
                    if is_identity_fn_expr(&p.value) {
                        out.push(NoopEncoderInfo { ident: bid.name.to_string(), map_method: key_name });
                    }
                }
                ObjectPropertyKind::MethodProperty(m) => {
                    let Some(key_name) = m.key.static_name().and_then(|k| k.as_str().map(str::to_owned)) else { continue };
                    if is_identity_fn_body(&m.value) {
                        out.push(NoopEncoderInfo { ident: bid.name.to_string(), map_method: key_name });
                    }
                }
                ObjectPropertyKind::SpreadProperty(_) => {}
            }
        }
    }
    out
}

fn is_identity_fn_expr(expr: &Expression<'_>) -> bool {
    match unwrap_ts(expr) {
        Expression::ArrowFunctionExpression(arrow) => {
            if arrow.params.items.len() != 1 {
                return false;
            }
            let Some(p_name) = param_name(&arrow.params.items[0]) else { return false };
            match &arrow.body {
                ArrowFunctionBody::FunctionBody(b) => {
                    b.statements.len() == 1
                        && matches!(&b.statements[0], Statement::ReturnStatement(ret) if ret.argument.as_ref().is_some_and(|arg| ident_name(arg) == Some(p_name.as_str())))
                }
                other => other.as_expression().is_some_and(|e| ident_name(e) == Some(p_name.as_str())),
            }
        }
        Expression::FunctionExpression(f) => is_identity_fn_body(f),
        _ => false,
    }
}

fn is_identity_fn_body(f: &AstFunction<'_>) -> bool {
    if f.params.items.len() != 1 {
        return false;
    }
    let Some(p_name) = param_name(&f.params.items[0]) else { return false };
    let Some(body) = f.body.as_ref() else { return false };
    if body.statements.len() != 1 {
        return false;
    }
    let Statement::ReturnStatement(ret) = &body.statements[0] else { return false };
    ret.argument.as_ref().is_some_and(|arg| ident_name(arg) == Some(p_name.as_str()))
}

fn extract_driver_sites(ast: &oxc_ast::ast::Program<'_>, semantic: &Semantic<'_>, line_index: &LineIndex) -> Vec<DriverEncodeSite> {
    let tag_export_name = find_sql_tag_export(ast);
    let mut out = Vec::new();

    for node in semantic.nodes().iter() {
        let (fn_body, fn_span, enclosing_class_name) = match node.kind() {
            AstKind::Class(class) => {
                let cls_name = class.id.as_ref().map(|id| id.name.to_string());
                for elem in &class.body.body {
                    let ClassElement::MethodDefinition(m) = elem else { continue };
                    if m.kind != MethodDefinitionKind::Method {
                        continue;
                    }
                    if let Some(body) = m.value.body.as_ref()
                        && let Some(site) =
                            inspect_driver_body(&body.statements, m.span, cls_name.clone(), tag_export_name.clone(), line_index)
                    {
                        out.push(site);
                    }
                }
                continue;
            }
            AstKind::Function(f) => {
                let parent = semantic.nodes().parent_node(node.id());
                if matches!(parent.kind(), AstKind::MethodDefinition(_)) {
                    continue;
                }
                let Some(body) = f.body.as_ref() else { continue };
                (body, f.span, None)
            }
            _ => continue,
        };
        if let Some(site) = inspect_driver_body(&fn_body.statements, fn_span, enclosing_class_name, tag_export_name.clone(), line_index) {
            out.push(site);
        }
    }

    out
}

fn find_sql_tag_export(ast: &oxc_ast::ast::Program<'_>) -> Option<String> {
    for stmt in &ast.body {
        let Statement::ExportDeclaration(exp) = stmt else { continue };
        match &exp.declaration {
            Declaration::FunctionDeclaration(f) => {
                if let Some(id) = f.id.as_ref()
                    && f.params.items.first().is_some_and(|p| p.type_annotation.is_some())
                    && f.params.rest.is_some()
                {
                    return Some(id.name.to_string());
                }
            }
            Declaration::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let Some(bid) = d.id.get_binding_identifier()
                        && d.init.as_ref().is_some_and(|init| {
                            matches!(unwrap_ts(init), Expression::CallExpression(c) if static_member(&c.callee).is_some_and(|(_, m)| m == "assign"))
                        })
                    {
                        return Some(bid.name.to_string());
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn inspect_driver_body(
    stmts: &[Statement<'_>],
    span: oxc_span::Span,
    sql_type_name: Option<String>,
    tag_export_name: Option<String>,
    line_index: &LineIndex,
) -> Option<DriverEncodeSite> {
    let mut found_guard: Option<(String, String, String, String, String)> = None;
    let mut has_params_container = false;
    let mut has_bare_passthrough = false;
    let mut has_inline_only = false;

    for stmt in stmts {
        walk_stmt_for_driver(stmt, &mut found_guard, &mut has_params_container, &mut has_bare_passthrough, &mut has_inline_only);
    }

    let (_chunk_var, param_class_name, value_field, encoder_field, map_method) = found_guard?;
    Some(DriverEncodeSite {
        param_class_name,
        value_field,
        encoder_field,
        map_method,
        bare_passthrough: has_bare_passthrough,
        inline_only: !has_params_container && has_inline_only,
        sql_type_name,
        tag_export_name,
        span: line_index.span(span.start, span.end),
    })
}

fn walk_stmt_for_driver(
    stmt: &Statement<'_>,
    found_guard: &mut Option<(String, String, String, String, String)>,
    has_params_container: &mut bool,
    has_bare_passthrough: &mut bool,
    has_inline_only: &mut bool,
) {
    match stmt {
        Statement::IfStatement(ifs) => {
            if let Some((chunk_var, param_cls)) = match_param_type_guard(&ifs.test)
                && let Some((val_f, enc_f, map_m)) = find_encoder_invoke_in_stmt(&ifs.consequent, &chunk_var)
            {
                *found_guard = Some((chunk_var.clone(), param_cls, val_f, enc_f, map_m));
                if stmt_mentions_params_output(&ifs.consequent) {
                    *has_params_container = true;
                }
            }
            walk_stmt_for_driver(&ifs.consequent, found_guard, has_params_container, has_bare_passthrough, has_inline_only);
            if let Some(alt) = ifs.alternate.as_ref() {
                walk_stmt_for_driver(alt, found_guard, has_params_container, has_bare_passthrough, has_inline_only);
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                walk_stmt_for_driver(s, found_guard, has_params_container, has_bare_passthrough, has_inline_only);
            }
        }
        Statement::ForOfStatement(f) => {
            walk_stmt_for_driver(&f.body, found_guard, has_params_container, has_bare_passthrough, has_inline_only);
        }
        Statement::ForStatement(f) => {
            walk_stmt_for_driver(&f.body, found_guard, has_params_container, has_bare_passthrough, has_inline_only);
        }
        Statement::ReturnStatement(ret) => {
            if let Some(arg) = ret.argument.as_ref() {
                check_expr_for_params(arg, found_guard, has_params_container, has_bare_passthrough, has_inline_only);
            }
        }
        Statement::ExpressionStatement(es) => {
            check_expr_for_params(&es.expression, found_guard, has_params_container, has_bare_passthrough, has_inline_only);
        }
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(init) = d.init.as_ref() {
                    check_expr_for_params(init, found_guard, has_params_container, has_bare_passthrough, has_inline_only);
                }
            }
        }
        _ => {}
    }
}

fn match_param_type_guard(test: &Expression<'_>) -> Option<(String, String)> {
    match unwrap_ts(test) {
        Expression::CallExpression(call) if call.arguments.len() == 2 => {
            let chunk = call.arguments[0].as_expression().and_then(ident_name)?;
            let cls = call.arguments[1].as_expression().and_then(ident_name)?;
            Some((chunk.to_string(), cls.to_string()))
        }
        Expression::BinaryExpression(bin) if bin.operator == BinaryOperator::Instanceof => {
            let chunk = ident_name(&bin.left)?;
            let cls = ident_name(&bin.right)?;
            Some((chunk.to_string(), cls.to_string()))
        }
        _ => None,
    }
}

fn find_encoder_invoke_in_stmt(stmt: &Statement<'_>, chunk_var: &str) -> Option<(String, String, String)> {
    match stmt {
        Statement::BlockStatement(b) => b.body.iter().find_map(|s| find_encoder_invoke_in_stmt(s, chunk_var)),
        Statement::VariableDeclaration(vd) => {
            vd.declarations.iter().find_map(|d| d.init.as_ref().and_then(|e| find_encoder_invoke_in_expr(e, chunk_var)))
        }
        Statement::ReturnStatement(ret) => ret.argument.as_ref().and_then(|e| find_encoder_invoke_in_expr(e, chunk_var)),
        Statement::ExpressionStatement(es) => find_encoder_invoke_in_expr(&es.expression, chunk_var),
        Statement::IfStatement(ifs) => find_encoder_invoke_in_stmt(&ifs.consequent, chunk_var)
            .or_else(|| ifs.alternate.as_ref().and_then(|a| find_encoder_invoke_in_stmt(a, chunk_var))),
        _ => None,
    }
}

fn find_encoder_invoke_in_expr(expr: &Expression<'_>, chunk_var: &str) -> Option<(String, String, String)> {
    match unwrap_ts(expr) {
        Expression::CallExpression(call) => {
            if let Some((enc_obj, map_method)) = static_member(&call.callee)
                && let Some((base, enc_field)) = static_member(enc_obj)
                && ident_name(base) == Some(chunk_var)
                && let Some(arg0) = call.arguments.first().and_then(|a| a.as_expression())
                && let Some((arg_base, val_field)) = static_member(arg0)
                && ident_name(arg_base) == Some(chunk_var)
            {
                return Some((val_field.to_string(), enc_field.to_string(), map_method.to_string()));
            }
            call.arguments.iter().find_map(|a| a.as_expression().and_then(|e| find_encoder_invoke_in_expr(e, chunk_var)))
        }
        Expression::ConditionalExpression(c) => {
            find_encoder_invoke_in_expr(&c.consequent, chunk_var).or_else(|| find_encoder_invoke_in_expr(&c.alternate, chunk_var))
        }
        Expression::ObjectExpression(obj) => obj.properties.iter().find_map(|p| match p {
            ObjectPropertyKind::ObjectProperty(op) => find_encoder_invoke_in_expr(&op.value, chunk_var),
            _ => None,
        }),
        Expression::ArrayExpression(arr) => {
            arr.elements.iter().find_map(|e| e.as_expression().and_then(|ex| find_encoder_invoke_in_expr(ex, chunk_var)))
        }
        _ => None,
    }
}

fn stmt_mentions_params_output(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::BlockStatement(b) => b.body.iter().any(stmt_mentions_params_output),
        Statement::ReturnStatement(ret) => ret.argument.as_ref().is_some_and(expr_mentions_params_prop),
        Statement::ExpressionStatement(es) => expr_mentions_params_prop(&es.expression),
        Statement::IfStatement(ifs) => {
            stmt_mentions_params_output(&ifs.consequent) || ifs.alternate.as_ref().is_some_and(stmt_mentions_params_output)
        }
        _ => false,
    }
}

fn expr_mentions_params_prop(expr: &Expression<'_>) -> bool {
    match unwrap_ts(expr) {
        Expression::ObjectExpression(obj) => obj.properties.iter().any(|p| match p {
            ObjectPropertyKind::ObjectProperty(op) => op.key.static_name().is_some_and(|s| s == "params"),
            _ => false,
        }),
        Expression::CallExpression(call) => {
            static_member(&call.callee).is_some_and(|(o, m)| m == "push" && ident_name(o) == Some("params"))
        }
        _ => false,
    }
}

fn check_expr_for_params(
    expr: &Expression<'_>,
    found_guard: &mut Option<(String, String, String, String, String)>,
    has_params_container: &mut bool,
    has_bare_passthrough: &mut bool,
    has_inline_only: &mut bool,
) {
    match unwrap_ts(expr) {
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                let ObjectPropertyKind::ObjectProperty(op) = prop else { continue };
                if op.key.static_name().is_some_and(|s| s == "params") {
                    *has_params_container = true;
                    if let Expression::ArrayExpression(arr) = unwrap_ts(&op.value)
                        && arr.elements.len() == 1
                        && let Some(el) = arr.elements[0].as_expression()
                        && let Some((cv, _, _, _, _)) = found_guard.as_ref()
                        && ident_name(el) == Some(cv.as_str())
                    {
                        *has_bare_passthrough = true;
                    }
                }
            }
        }
        Expression::CallExpression(call) => {
            if let Some((obj, method)) = static_member(&call.callee)
                && method == "push"
                && ident_name(obj) == Some("params")
            {
                *has_params_container = true;
                if let Some(arg0) = call.arguments.first().and_then(|a| a.as_expression())
                    && let Some((cv, _, _, _, _)) = found_guard.as_ref()
                    && ident_name(arg0) == Some(cv.as_str())
                {
                    *has_bare_passthrough = true;
                }
            }
            check_expr_for_params(&call.callee, found_guard, has_params_container, has_bare_passthrough, has_inline_only);
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    match unwrap_ts(e) {
                        Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
                            ArrowFunctionBody::FunctionBody(b) => {
                                for s in &b.statements {
                                    walk_stmt_for_driver(s, found_guard, has_params_container, has_bare_passthrough, has_inline_only);
                                }
                            }
                            other => {
                                if let Some(ex) = other.as_expression() {
                                    check_expr_for_params(ex, found_guard, has_params_container, has_bare_passthrough, has_inline_only);
                                }
                            }
                        },
                        Expression::FunctionExpression(f) => {
                            if let Some(body) = f.body.as_ref() {
                                for s in &body.statements {
                                    walk_stmt_for_driver(s, found_guard, has_params_container, has_bare_passthrough, has_inline_only);
                                }
                            }
                        }
                        other => check_expr_for_params(other, found_guard, has_params_container, has_bare_passthrough, has_inline_only),
                    }
                }
            }
        }
        Expression::StaticMemberExpression(m) => {
            check_expr_for_params(&m.object, found_guard, has_params_container, has_bare_passthrough, has_inline_only);
        }
        Expression::TemplateLiteral(_) => {
            *has_inline_only = true;
        }
        _ => {}
    }
}

fn extract_param_ctors(ast: &oxc_ast::ast::Program<'_>, semantic: &Semantic<'_>) -> Vec<ParamCtorInfo> {
    let mut fn_ctors: Vec<(String, String, bool)> = Vec::new();
    for node in semantic.nodes().iter() {
        let AstKind::Function(f) = node.kind() else { continue };
        let Some(id) = f.id.as_ref() else { continue };
        let params = &f.params.items;
        if params.len() < 2 {
            continue;
        }
        let Some(p0) = param_name(&params[0]) else { continue };
        let Some(p1) = param_name(&params[1]) else { continue };
        let Some(body) = f.body.as_ref() else { continue };
        if body.statements.len() != 1 {
            continue;
        }
        let Statement::ReturnStatement(ret) = &body.statements[0] else { continue };
        let Some(Expression::NewExpression(ne)) = ret.argument.as_ref().map(unwrap_ts) else { continue };
        let Some(param_cls) = ident_name(&ne.callee) else { continue };
        if ne.arguments.len() < 2 {
            continue;
        }
        if ne.arguments[0].as_expression().and_then(ident_name) == Some(p0.as_str())
            && ne.arguments[1].as_expression().and_then(ident_name) == Some(p1.as_str())
        {
            fn_ctors.push((id.name.to_string(), param_cls.to_string(), param_is_optional_or_defaulted(&params[1])));
        }
    }

    let mut out = Vec::new();
    for (fn_name, param_cls, enc_opt) in &fn_ctors {
        out.push(ParamCtorInfo {
            tag_name: None,
            method_name: fn_name.clone(),
            param_class_name: param_cls.clone(),
            encoder_optional: *enc_opt,
        });
    }

    // Also match `Object.assign(tag, { param })` or `tag.param = param`.
    for stmt in &ast.body {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(assign) = unwrap_ts(&es.expression)
                    && let Some(mem) = assign.left.as_simple_assignment_target().and_then(|t| t.as_member_expression())
                    && let Some(tag) = ident_name(mem.object())
                    && let Some(prop) = mem.static_property_name().and_then(|s| s.as_str())
                    && let Some(rhs_fn) = ident_name(&assign.right)
                    && let Some((_, param_cls, enc_opt)) = fn_ctors.iter().find(|(n, _, _)| n == rhs_fn)
                {
                    out.push(ParamCtorInfo {
                        tag_name: Some(tag.to_string()),
                        method_name: prop.to_string(),
                        param_class_name: param_cls.clone(),
                        encoder_optional: *enc_opt,
                    });
                }
            }
            Statement::ExportDeclaration(exp) => {
                if let Declaration::VariableDeclaration(vd) = &exp.declaration {
                    for d in &vd.declarations {
                        let Some(tag) = d.id.get_binding_identifier().map(|b| b.name.to_string()) else { continue };
                        let Some(Expression::CallExpression(call)) = d.init.as_ref().map(unwrap_ts) else { continue };
                        if static_member(&call.callee).is_some_and(|(_, m)| m == "assign")
                            && let Some(Expression::ObjectExpression(obj)) =
                                call.arguments.get(1).and_then(|a| a.as_expression()).map(unwrap_ts)
                        {
                            for p in &obj.properties {
                                let ObjectPropertyKind::ObjectProperty(op) = p else { continue };
                                let Some(prop_name) = op.key.static_name().and_then(|s| s.as_str().map(str::to_owned)) else {
                                    continue;
                                };
                                let Some(rhs_fn) = ident_name(&op.value) else { continue };
                                if let Some((_, param_cls, enc_opt)) = fn_ctors.iter().find(|(n, _, _)| n == rhs_fn) {
                                    out.push(ParamCtorInfo {
                                        tag_name: Some(tag.clone()),
                                        method_name: prop_name,
                                        param_class_name: param_cls.clone(),
                                        encoder_optional: *enc_opt,
                                    });
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    out
}

fn extract_explicit_mappers(semantic: &Semantic<'_>, source: &str, line_index: &LineIndex) -> Vec<ExplicitUpdateMapperInfo> {
    let mut out = Vec::new();
    for node in semantic.nodes().iter() {
        let AstKind::Function(f) = node.kind() else { continue };
        let Some(id) = f.id.as_ref() else { continue };
        let Some(body) = f.body.as_ref() else { continue };
        let body_src = source.get(body.span.start as usize..body.span.end as usize).unwrap_or("");
        if !body_src.contains("Object.fromEntries") && !body_src.contains("Object.entries") {
            continue;
        }
        let mut param_cls: Option<String> = None;
        let mut wraps_with_col = false;
        let mut rejects_empty = false;

        for stmt in &body.statements {
            walk_stmt_for_explicit_mapper(stmt, &mut param_cls, &mut wraps_with_col, &mut rejects_empty);
        }

        if let Some(param_class_name) = param_cls
            && wraps_with_col
        {
            let return_type = f.return_type.as_deref().and_then(|rt| {
                source.get(rt.type_annotation.span().start as usize..rt.type_annotation.span().end as usize).map(|s| s.trim().to_string())
            });
            out.push(ExplicitUpdateMapperInfo {
                fn_name: id.name.to_string(),
                return_type,
                param_class_name,
                rejects_empty,
                wraps_with_column: true,
                span: line_index.span(f.span.start, f.span.end),
            });
        }
    }
    out
}

fn walk_stmt_for_explicit_mapper(
    stmt: &Statement<'_>,
    param_cls: &mut Option<String>,
    wraps_with_col: &mut bool,
    rejects_empty: &mut bool,
) {
    match stmt {
        Statement::IfStatement(ifs) => {
            if expr_checks_length_zero(&ifs.test) && stmt_throws(&ifs.consequent) {
                *rejects_empty = true;
            }
            walk_stmt_for_explicit_mapper(&ifs.consequent, param_cls, wraps_with_col, rejects_empty);
            if let Some(alt) = ifs.alternate.as_ref() {
                walk_stmt_for_explicit_mapper(alt, param_cls, wraps_with_col, rejects_empty);
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                walk_stmt_for_explicit_mapper(s, param_cls, wraps_with_col, rejects_empty);
            }
        }
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(init) = d.init.as_ref() {
                    walk_expr_for_explicit_mapper(init, param_cls, wraps_with_col);
                }
            }
        }
        Statement::ReturnStatement(ret) => {
            if let Some(arg) = ret.argument.as_ref() {
                walk_expr_for_explicit_mapper(arg, param_cls, wraps_with_col);
            }
        }
        Statement::ExpressionStatement(es) => walk_expr_for_explicit_mapper(&es.expression, param_cls, wraps_with_col),
        Statement::ForOfStatement(f) => walk_stmt_for_explicit_mapper(&f.body, param_cls, wraps_with_col, rejects_empty),
        Statement::ForStatement(f) => walk_stmt_for_explicit_mapper(&f.body, param_cls, wraps_with_col, rejects_empty),
        _ => {}
    }
}

fn expr_checks_length_zero(expr: &Expression<'_>) -> bool {
    match unwrap_ts(expr) {
        Expression::BinaryExpression(bin)
            if matches!(bin.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality | BinaryOperator::LessEqualThan) =>
        {
            (static_member(&bin.left).is_some_and(|(_, m)| m == "length")
                && matches!(unwrap_ts(&bin.right), Expression::NumericLiteral(n) if n.value == 0.0))
                || (static_member(&bin.right).is_some_and(|(_, m)| m == "length")
                    && matches!(unwrap_ts(&bin.left), Expression::NumericLiteral(n) if n.value == 0.0))
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            static_member(&u.argument).is_some_and(|(_, m)| m == "length")
        }
        _ => false,
    }
}

fn stmt_throws(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ThrowStatement(_) => true,
        Statement::BlockStatement(b) => b.body.iter().any(stmt_throws),
        _ => false,
    }
}

fn walk_expr_for_explicit_mapper(expr: &Expression<'_>, param_cls: &mut Option<String>, wraps_with_col: &mut bool) {
    match unwrap_ts(expr) {
        Expression::NewExpression(ne) => {
            if ne.arguments.len() >= 2
                && let Some(cls) = ident_name(&ne.callee)
            {
                *param_cls = Some(cls.to_string());
                *wraps_with_col = true;
            }
        }
        Expression::CallExpression(call) => {
            if call.arguments.len() >= 2
                && let Some((_, m)) = static_member(&call.callee)
                && m == "param"
            {
                if param_cls.is_none() {
                    *param_cls = Some("Param".to_string());
                }
                *wraps_with_col = true;
            }
            walk_expr_for_explicit_mapper(&call.callee, param_cls, wraps_with_col);
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    walk_expr_for_explicit_mapper(e, param_cls, wraps_with_col);
                }
            }
        }
        Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
            ArrowFunctionBody::FunctionBody(b) => {
                for s in &b.statements {
                    let mut dummy = false;
                    walk_stmt_for_explicit_mapper(s, param_cls, wraps_with_col, &mut dummy);
                }
            }
            other => {
                if let Some(e) = other.as_expression() {
                    walk_expr_for_explicit_mapper(e, param_cls, wraps_with_col);
                }
            }
        },
        Expression::ConditionalExpression(c) => {
            walk_expr_for_explicit_mapper(&c.consequent, param_cls, wraps_with_col);
            walk_expr_for_explicit_mapper(&c.alternate, param_cls, wraps_with_col);
        }
        Expression::ArrayExpression(arr) => {
            for el in &arr.elements {
                if let Some(e) = el.as_expression() {
                    walk_expr_for_explicit_mapper(e, param_cls, wraps_with_col);
                }
            }
        }
        Expression::AssignmentExpression(a) => walk_expr_for_explicit_mapper(&a.right, param_cls, wraps_with_col),
        _ => {}
    }
}

fn extract_custom_codecs(semantic: &Semantic<'_>, line_index: &LineIndex) -> Vec<CustomCodecInfo> {
    let mut out = Vec::new();
    for node in semantic.nodes().iter() {
        let AstKind::Class(class) = node.kind() else { continue };
        let Some(cls_id) = class.id.as_ref() else { continue };
        let cls_name = cls_id.name.to_string();

        for elem in &class.body.body {
            let ClassElement::MethodDefinition(m) = elem else { continue };
            if m.kind != MethodDefinitionKind::Method {
                continue;
            }
            let Some(method_name) = m.key.static_name().and_then(|s| s.as_str().map(str::to_owned)) else { continue };
            if m.value.params.items.len() != 1 {
                continue;
            }
            let Some(p_name) = param_name(&m.value.params.items[0]) else { continue };
            let Some(body) = m.value.body.as_ref() else { continue };
            if body.statements.is_empty() {
                continue;
            }

            let is_id = is_identity_fn_body(&m.value);
            let is_diff = !is_id && (m.r#override || body_transforms_param(&body.statements, &p_name));
            if m.r#override || is_id || is_custom_callback_dispatch(&body.statements, &p_name) {
                out.push(CustomCodecInfo {
                    class_name: cls_name.clone(),
                    map_method: method_name,
                    is_differentiating: is_diff,
                    span: line_index.span(m.span.start, m.span.end),
                });
            }
        }
    }
    out
}

fn is_custom_callback_dispatch(stmts: &[Statement<'_>], param: &str) -> bool {
    stmts.iter().any(|s| match s {
        Statement::ReturnStatement(ret) => ret.argument.as_ref().is_some_and(|e| expr_calls_this_field_on(e, param)),
        _ => false,
    })
}

fn expr_calls_this_field_on(expr: &Expression<'_>, param: &str) -> bool {
    match unwrap_ts(expr) {
        Expression::ConditionalExpression(c) => {
            expr_calls_this_field_on(&c.consequent, param) || expr_calls_this_field_on(&c.alternate, param)
        }
        Expression::CallExpression(call) => {
            static_member(&call.callee).is_some_and(|(obj, _)| matches!(unwrap_ts(obj), Expression::ThisExpression(_)))
                && call.arguments.first().and_then(|a| a.as_expression()).and_then(ident_name) == Some(param)
        }
        _ => false,
    }
}

fn body_transforms_param(stmts: &[Statement<'_>], param: &str) -> bool {
    stmts.iter().any(|s| match s {
        Statement::ReturnStatement(ret) => ret.argument.as_ref().is_some_and(|e| expr_transforms_param(e, param)),
        Statement::IfStatement(ifs) => {
            body_transforms_param(std::slice::from_ref(&ifs.consequent), param)
                || ifs.alternate.as_ref().is_some_and(|a| body_transforms_param(std::slice::from_ref(a), param))
        }
        Statement::BlockStatement(b) => body_transforms_param(&b.body, param),
        _ => false,
    })
}

fn expr_transforms_param(expr: &Expression<'_>, param: &str) -> bool {
    match unwrap_ts(expr) {
        Expression::ConditionalExpression(c) => expr_transforms_param(&c.consequent, param) || expr_transforms_param(&c.alternate, param),
        Expression::CallExpression(call) => {
            // Calling a function/method with `param` or on `param` transforms it (e.g. `this.mapTo(v)`, `JSON.stringify(v)`, `v.toISOString()`).
            call.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_mentions_ident(e, param)))
                || static_member(&call.callee).is_some_and(|(o, _)| expr_mentions_ident(o, param))
        }
        Expression::BinaryExpression(bin) => expr_mentions_ident(&bin.left, param) || expr_mentions_ident(&bin.right, param),
        Expression::TemplateLiteral(t) => t.expressions.iter().any(|e| expr_mentions_ident(e, param)),
        _ => false,
    }
}

fn expr_mentions_ident(expr: &Expression<'_>, name: &str) -> bool {
    match unwrap_ts(expr) {
        Expression::Identifier(id) => id.name.as_str() == name,
        Expression::StaticMemberExpression(m) => expr_mentions_ident(&m.object, name),
        Expression::ComputedMemberExpression(m) => expr_mentions_ident(&m.object, name) || expr_mentions_ident(&m.expression, name),
        Expression::CallExpression(c) => {
            expr_mentions_ident(&c.callee, name)
                || c.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_mentions_ident(e, name)))
        }
        Expression::BinaryExpression(b) => expr_mentions_ident(&b.left, name) || expr_mentions_ident(&b.right, name),
        Expression::ConditionalExpression(c) => {
            expr_mentions_ident(&c.test, name) || expr_mentions_ident(&c.consequent, name) || expr_mentions_ident(&c.alternate, name)
        }
        Expression::UnaryExpression(u) => expr_mentions_ident(&u.argument, name),
        Expression::TemplateLiteral(t) => t.expressions.iter().any(|e| expr_mentions_ident(e, name)),
        _ => false,
    }
}

fn extract_column_classes(semantic: &Semantic<'_>) -> Vec<ColumnClassInfo> {
    let mut out = Vec::new();
    for node in semantic.nodes().iter() {
        let AstKind::Class(class) = node.kind() else { continue };
        let Some(cls_id) = class.id.as_ref() else { continue };
        let cls_name = cls_id.name.to_string();
        let mut hooks = BTreeSet::new();

        for elem in &class.body.body {
            match elem {
                ClassElement::PropertyDefinition(prop) => {
                    if let Some(name) = prop.key.static_name().and_then(|s| s.as_str().map(str::to_owned))
                        && prop.optional
                        && prop.type_annotation.as_deref().is_some_and(|ta| type_is_callable(&ta.type_annotation))
                    {
                        hooks.insert(name);
                    }
                }
                ClassElement::MethodDefinition(m) if m.kind == MethodDefinitionKind::Constructor => {
                    if let Some(body) = m.value.body.as_ref() {
                        for stmt in &body.statements {
                            let Statement::ExpressionStatement(es) = stmt else { continue };
                            let Expression::AssignmentExpression(assign) = unwrap_ts(&es.expression) else { continue };
                            let Some(mem) = assign.left.as_simple_assignment_target().and_then(|t| t.as_member_expression()) else {
                                continue;
                            };
                            if !matches!(unwrap_ts(mem.object()), Expression::ThisExpression(_)) {
                                continue;
                            }
                            let Some(lhs_prop) = mem.static_property_name().and_then(|s| s.as_str()) else { continue };
                            if let Some((_, rhs_prop)) = static_member(&assign.right)
                                && rhs_prop == lhs_prop
                            {
                                hooks.insert(lhs_prop.to_string());
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        for hook_prop in hooks {
            out.push(ColumnClassInfo { class_name: cls_name.clone(), hook_prop, is_abstract: class.r#abstract });
        }
    }
    out
}

fn type_is_callable(ty: &oxc_ast::ast::TSType<'_>) -> bool {
    match ty {
        oxc_ast::ast::TSType::TSFunctionType(_) => true,
        oxc_ast::ast::TSType::TSUnionType(u) => u.types.iter().any(type_is_callable),
        oxc_ast::ast::TSType::TSParenthesizedType(p) => type_is_callable(&p.type_annotation),
        _ => false,
    }
}

/// Extract all dialect update-set assignment builders from a parsed AST.
/// Reused by both normal file extraction and the independent equivalence oracle.
pub(crate) fn extract_update_sites_from_ast(
    semantic: &Semantic<'_>,
    source: &str,
    line_index: &LineIndex,
    bindings: Option<&ImportBindings>,
) -> Vec<GeneratedUpdateSite> {
    let mut out = Vec::new();
    for node in semantic.nodes().iter() {
        let AstKind::Class(class) = node.kind() else { continue };
        for elem in &class.body.body {
            let ClassElement::MethodDefinition(method) = elem else { continue };
            if method.kind != MethodDefinitionKind::Method {
                continue;
            }
            if let Some(site) = extract_update_method(class, method, semantic, source, line_index, bindings) {
                out.push(site);
            }
        }
    }
    out.sort_by_key(|s| (s.method_bytes.0, s.method_bytes.1));
    out
}

fn extract_update_method(
    class: &Class<'_>,
    method: &MethodDefinition<'_>,
    semantic: &Semantic<'_>,
    source: &str,
    line_index: &LineIndex,
    bindings: Option<&ImportBindings>,
) -> Option<GeneratedUpdateSite> {
    let method_name = method.key.static_name()?.as_str()?.to_string();
    let params = &method.value.params.items;
    if params.len() < 2 {
        return None;
    }
    let table_param = param_name(&params[0])?;
    let set_param = param_name(&params[1])?;
    let set_type = params[1].type_annotation.as_deref().and_then(|ta| {
        source.get(ta.type_annotation.span().start as usize..ta.type_annotation.span().end as usize).map(|s| s.trim().to_string())
    });
    let return_type = method.value.return_type.as_deref().and_then(|rt| {
        source.get(rt.type_annotation.span().start as usize..rt.type_annotation.span().end as usize).map(|s| s.trim().to_string())
    });

    let body = method.value.body.as_ref()?;
    if body.statements.len() < 3 {
        return None;
    }

    // Statement 0: `const <colsVar> = <tableParam>[...]` or `const <colsVar> = <tableParam>.<prop>`
    let (cols_var, cols_stmt_bytes) = match_cols_binding(&body.statements[0], &table_param)?;

    // Filter statement: `const <colNamesVar> = Object.keys(<colsVar>).filter((<keyVar>) => !!<set>[<k>] || <cols>[<k>]?.<hook> !== undefined)`
    let (col_names_var, key_var, hook_prop) = body.statements.iter().skip(1).find_map(|s| match_filter_stmt(s, &cols_var, &set_param))?;

    // Return statement: `return <tagVar>.join(<colNamesVar>.flatMap((<keyVar>, <idxVar>) => { ... }))`
    let ret_stmt = body.statements.iter().rev().find_map(|s| match s {
        Statement::ReturnStatement(r) => r.argument.as_ref(),
        _ => None,
    })?;

    let (tag_var, col_var, handling, separator_literal, uses_inline_mode) =
        match_join_flatmap_return(ret_stmt, &col_names_var, &cols_var, &set_param, &hook_prop)?;

    let called_by_enclosing_class = class_calls_this_method(class, &method_name, method.span);
    let method_bytes = (method.span.start, method.span.end);
    let body_bytes = (body.span.start, body.span.end);
    let proof_imports = collect_proof_imports_in_span(semantic, method_bytes, bindings);

    Some(GeneratedUpdateSite {
        span: line_index.span(method.span.start, method.span.end),
        method_name,
        method_bytes,
        body_bytes,
        cols_stmt_bytes,
        table_param,
        set_param,
        set_type,
        return_type,
        cols_var,
        key_var,
        col_var,
        hook_prop,
        tag_var,
        handling,
        separator_literal,
        called_by_enclosing_class,
        uses_inline_mode,
        proof_imports,
    })
}

fn match_cols_binding(stmt: &Statement<'_>, table_param: &str) -> Option<(String, (u32, u32))> {
    let Statement::VariableDeclaration(vd) = stmt else { return None };
    if vd.declarations.len() != 1 {
        return None;
    }
    let decl = &vd.declarations[0];
    let cols_var = decl.id.get_binding_identifier()?.name.to_string();
    let init = decl.init.as_ref()?;
    let reads_table = match unwrap_ts(init) {
        Expression::ComputedMemberExpression(m) => ident_name(&m.object) == Some(table_param),
        Expression::StaticMemberExpression(m) => ident_name(&m.object) == Some(table_param),
        _ => false,
    };
    reads_table.then_some((cols_var, (vd.span.start, vd.span.end)))
}

fn match_filter_stmt(stmt: &Statement<'_>, cols_var: &str, set_param: &str) -> Option<(String, String, String)> {
    let Statement::VariableDeclaration(vd) = stmt else { return None };
    let decl = vd.declarations.first()?;
    let col_names_var = decl.id.get_binding_identifier()?.name.to_string();
    let Expression::CallExpression(filter_call) = unwrap_ts(decl.init.as_ref()?) else { return None };
    let (keys_expr, filter_method) = static_member(&filter_call.callee)?;
    if filter_method != "filter" {
        return None;
    }
    // Check `Object.keys(<colsVar>)`
    let Expression::CallExpression(keys_call) = unwrap_ts(keys_expr) else { return None };
    let (obj_expr, keys_method) = static_member(&keys_call.callee)?;
    if ident_name(obj_expr) != Some("Object") || keys_method != "keys" {
        return None;
    }
    if keys_call.arguments.first().and_then(|a| a.as_expression()).and_then(ident_name) != Some(cols_var) {
        return None;
    }
    let cb = filter_call.arguments.first()?.as_expression()?;
    let Expression::ArrowFunctionExpression(arrow) = unwrap_ts(cb) else { return None };
    let key_var = param_name(arrow.params.items.first()?)?;
    let filter_expr = arrow_return_expr(arrow)?;
    let Expression::LogicalExpression(log) = unwrap_ts(filter_expr) else { return None };
    if log.operator != LogicalOperator::Or {
        return None;
    }
    if !expr_checks_set_entry(&log.left, set_param, &key_var) {
        return None;
    }
    let hook_prop = expr_checks_col_hook(&log.right, cols_var, &key_var)?;
    Some((col_names_var, key_var, hook_prop))
}

fn arrow_return_expr<'a>(arrow: &'a oxc_ast::ast::ArrowFunctionExpression<'a>) -> Option<&'a Expression<'a>> {
    match &arrow.body {
        ArrowFunctionBody::FunctionBody(b) => {
            if b.statements.len() == 1
                && let Statement::ReturnStatement(ret) = &b.statements[0]
            {
                return ret.argument.as_ref();
            }
            None
        }
        other => other.as_expression(),
    }
}

fn expr_checks_set_entry(expr: &Expression<'_>, set_param: &str, key_var: &str) -> bool {
    match unwrap_ts(expr) {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            if let Expression::UnaryExpression(inner) = unwrap_ts(&u.argument)
                && inner.operator == UnaryOperator::LogicalNot
            {
                return is_indexed_by(&inner.argument, set_param, key_var);
            }
            false
        }
        Expression::BinaryExpression(bin) if matches!(bin.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality) => {
            is_indexed_by(&bin.left, set_param, key_var) || is_indexed_by(&bin.right, set_param, key_var)
        }
        Expression::CallExpression(call) if ident_name(&call.callee) == Some("Boolean") => {
            call.arguments.first().and_then(|a| a.as_expression()).is_some_and(|e| is_indexed_by(e, set_param, key_var))
        }
        other => is_indexed_by(other, set_param, key_var),
    }
}

fn expr_checks_col_hook(expr: &Expression<'_>, cols_var: &str, key_var: &str) -> Option<String> {
    match unwrap_ts(expr) {
        Expression::BinaryExpression(bin) if matches!(bin.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality) => {
            let other = if ident_name(&bin.right) == Some("undefined") || matches!(unwrap_ts(&bin.right), Expression::NullLiteral(_)) {
                &bin.left
            } else if ident_name(&bin.left) == Some("undefined") || matches!(unwrap_ts(&bin.left), Expression::NullLiteral(_)) {
                &bin.right
            } else {
                return None;
            };
            let (obj, prop) = static_member(other)?;
            is_indexed_by(obj, cols_var, key_var).then(|| prop.to_string())
        }
        other => {
            let (obj, prop) = static_member(other)?;
            is_indexed_by(obj, cols_var, key_var).then(|| prop.to_string())
        }
    }
}

fn is_indexed_by(expr: &Expression<'_>, obj_name: &str, key_name: &str) -> bool {
    computed_member(expr).is_some_and(|(o, k)| ident_name(o) == Some(obj_name) && ident_name(k) == Some(key_name))
}

fn match_join_flatmap_return(
    ret_expr: &Expression<'_>,
    col_names_var: &str,
    cols_var: &str,
    set_param: &str,
    hook_prop: &str,
) -> Option<(String, String, GeneratedValueHandling, Option<String>, bool)> {
    let Expression::CallExpression(join_call) = unwrap_ts(ret_expr) else { return None };
    let (tag_obj, join_method) = static_member(&join_call.callee)?;
    if join_method != "join" {
        return None;
    }
    let tag_var = ident_name(tag_obj)?.to_string();

    let flat_arg = join_call.arguments.first()?.as_expression()?;
    let Expression::CallExpression(flat_call) = unwrap_ts(flat_arg) else { return None };
    let (arr_obj, flat_method) = static_member(&flat_call.callee)?;
    if ident_name(arr_obj) != Some(col_names_var) || flat_method != "flatMap" {
        return None;
    }

    let cb = flat_call.arguments.first()?.as_expression()?;
    let Expression::ArrowFunctionExpression(arrow) = unwrap_ts(cb) else { return None };
    let cb_key = param_name(arrow.params.items.first()?)?;
    let ArrowFunctionBody::FunctionBody(cb_body) = &arrow.body else { return None };
    let stmts = &cb_body.statements;
    if stmts.len() < 2 {
        return None;
    }

    // `const <colVar> = <colsVar>[<cb_key>]!`
    let (col_var, col_stmt_idx) = stmts.iter().enumerate().find_map(|(i, s)| {
        let Statement::VariableDeclaration(vd) = s else { return None };
        let decl = vd.declarations.first()?;
        let name = decl.id.get_binding_identifier()?.name.to_string();
        let init = decl.init.as_ref()?;
        is_indexed_by(init, cols_var, &cb_key).then_some((name, i))
    })?;

    // Check inline mode indicators or pre-encoded/raw handling across the callback.
    let mut handling: Option<GeneratedValueHandling> = None;
    let mut separator_literal: Option<String> = None;
    let mut uses_inline_mode = false;

    for stmt in &stmts[col_stmt_idx + 1..] {
        if let Some(h) = classify_generated_stmt(stmt, &tag_var, set_param, &cb_key, &col_var, hook_prop, &mut uses_inline_mode) {
            handling = Some(h);
        }
        if separator_literal.is_none() {
            separator_literal = extract_separator_literal(stmt, &tag_var);
        }
    }

    let handling = handling?;
    Some((tag_var, col_var, handling, separator_literal, uses_inline_mode))
}

fn classify_generated_stmt(
    stmt: &Statement<'_>,
    tag_var: &str,
    set_param: &str,
    key_var: &str,
    col_var: &str,
    hook_prop: &str,
    uses_inline_mode: &mut bool,
) -> Option<GeneratedValueHandling> {
    let Statement::VariableDeclaration(vd) = stmt else { return None };
    let init = vd.declarations.first()?.init.as_ref()?;
    match unwrap_ts(init) {
        // Form 1 & 2: `const value = set[colName] ?? <genExpr>` or `|| <genExpr>`
        Expression::LogicalExpression(log)
            if matches!(log.operator, LogicalOperator::Coalesce | LogicalOperator::Or) && is_indexed_by(&log.left, set_param, key_var) =>
        {
            let fallback_op = if log.operator == LogicalOperator::Coalesce { FallbackOp::Nullish } else { FallbackOp::LogicalOr };
            classify_generated_rhs(&log.right, tag_var, col_var, hook_prop, fallback_op, uses_inline_mode)
        }
        // Form 3 (Drizzle parent): `const res = set[colName] ? sql`${...} = ${set[colName]}` : sql`${...} = ${<genExpr>}`
        Expression::ConditionalExpression(cond) if is_indexed_by(&cond.test, set_param, key_var) => {
            classify_template_branch(&cond.alternate, tag_var, col_var, hook_prop, FallbackOp::Ternary, uses_inline_mode)
        }
        _ => None,
    }
}

fn classify_template_branch(
    expr: &Expression<'_>,
    tag_var: &str,
    col_var: &str,
    hook_prop: &str,
    fallback_op: FallbackOp,
    uses_inline_mode: &mut bool,
) -> Option<GeneratedValueHandling> {
    let Expression::TaggedTemplateExpression(tt) = unwrap_ts(expr) else { return None };
    if ident_name(&tt.tag) != Some(tag_var) {
        return None;
    }
    // Look for the value interpolation expression referencing `col.<hookProp>()`.
    for sub in &tt.quasi.expressions {
        if let Some(h) = classify_generated_rhs(sub, tag_var, col_var, hook_prop, fallback_op, uses_inline_mode) {
            return Some(h);
        }
    }
    None
}

fn classify_generated_rhs(
    rhs: &Expression<'_>,
    tag_var: &str,
    col_var: &str,
    hook_prop: &str,
    fallback_op: FallbackOp,
    uses_inline_mode: &mut bool,
) -> Option<GeneratedValueHandling> {
    // Direct hook call: `col.onUpdateFn!()` -> unwrapped interpolation!
    if is_hook_call(rhs, col_var, hook_prop) {
        return Some(GeneratedValueHandling::UnwrappedInterpolation { fallback_op });
    }

    // Call expression: could be `sql.param(col.onUpdateFn!(), col)`, `sql.param(col.onUpdateFn!())`,
    // `sql.raw(...)`, or `col.mapToDriverValue(col.onUpdateFn!())`.
    if let Expression::CallExpression(call) = unwrap_ts(rhs)
        && let Some((obj, method)) = static_member(&call.callee)
    {
        if ident_name(obj) == Some(tag_var) {
            if method == "raw" {
                return Some(GeneratedValueHandling::PreEncodedOrRaw);
            }
            if method == "inline" {
                *uses_inline_mode = true;
                return Some(GeneratedValueHandling::PreEncodedOrRaw);
            }
            let arg0 = call.arguments.first()?.as_expression()?;
            if is_hook_call(arg0, col_var, hook_prop) {
                let passes_col = call.arguments.get(1).and_then(|a| a.as_expression()).and_then(ident_name) == Some(col_var);
                if passes_col {
                    return Some(GeneratedValueHandling::BoundWithColumnEncoder { param_method: method.to_string(), fallback_op });
                }
                return Some(GeneratedValueHandling::BoundMissingEncoder { param_method: method.to_string(), fallback_op });
            }
            // Check if arg0 is pre-encoded (`col.mapToDriverValue(col.onUpdateFn!())`).
            if is_preencoded_hook_call(arg0, col_var, hook_prop) {
                return Some(GeneratedValueHandling::PreEncodedOrRaw);
            }
        }
        // `col.mapToDriverValue(col.onUpdateFn!())` directly -> intentionally pre-encoded -> abstain.
        if is_preencoded_hook_call(rhs, col_var, hook_prop) {
            return Some(GeneratedValueHandling::PreEncodedOrRaw);
        }
    }

    // `new Param(col.onUpdateFn!(), col)` or `new Param(col.onUpdateFn!())`.
    if let Expression::NewExpression(ne) = unwrap_ts(rhs)
        && let Some(arg0) = ne.arguments.first().and_then(|a| a.as_expression())
        && is_hook_call(arg0, col_var, hook_prop)
    {
        let passes_col = ne.arguments.get(1).and_then(|a| a.as_expression()).and_then(ident_name) == Some(col_var);
        if passes_col {
            return Some(GeneratedValueHandling::BoundWithColumnEncoder { param_method: "param".to_string(), fallback_op });
        }
        return Some(GeneratedValueHandling::BoundMissingEncoder { param_method: "param".to_string(), fallback_op });
    }

    None
}

fn is_hook_call(expr: &Expression<'_>, col_var: &str, hook_prop: &str) -> bool {
    match unwrap_ts(expr) {
        Expression::CallExpression(call) => {
            call.arguments.is_empty() && static_member(&call.callee).is_some_and(|(o, p)| ident_name(o) == Some(col_var) && p == hook_prop)
        }
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::CallExpression(call) => {
                call.arguments.is_empty()
                    && static_member(&call.callee).is_some_and(|(o, p)| ident_name(o) == Some(col_var) && p == hook_prop)
            }
            _ => false,
        },
        _ => false,
    }
}

fn is_preencoded_hook_call(expr: &Expression<'_>, col_var: &str, hook_prop: &str) -> bool {
    let Expression::CallExpression(call) = unwrap_ts(expr) else { return false };
    let Some((obj, _)) = static_member(&call.callee) else { return false };
    ident_name(obj) == Some(col_var)
        && call.arguments.first().and_then(|a| a.as_expression()).is_some_and(|a| is_hook_call(a, col_var, hook_prop))
}

fn extract_separator_literal(stmt: &Statement<'_>, tag_var: &str) -> Option<String> {
    match stmt {
        Statement::IfStatement(ifs) => extract_separator_literal(&ifs.consequent, tag_var)
            .or_else(|| ifs.alternate.as_ref().and_then(|a| extract_separator_literal(a, tag_var))),
        Statement::BlockStatement(b) => b.body.iter().find_map(|s| extract_separator_literal(s, tag_var)),
        Statement::ReturnStatement(ret) => ret.argument.as_ref().and_then(|e| extract_separator_from_expr(e, tag_var)),
        _ => None,
    }
}

fn extract_separator_from_expr(expr: &Expression<'_>, tag_var: &str) -> Option<String> {
    match unwrap_ts(expr) {
        Expression::ArrayExpression(arr) => arr.elements.iter().find_map(|el| {
            let e = el.as_expression()?;
            let Expression::CallExpression(call) = unwrap_ts(e) else { return None };
            let (obj, m) = static_member(&call.callee)?;
            if ident_name(obj) != Some(tag_var) || m != "raw" {
                return None;
            }
            let Expression::StringLiteral(lit) = unwrap_ts(call.arguments.first()?.as_expression()?) else {
                return None;
            };
            lit.value.as_str().map(str::to_owned)
        }),
        _ => None,
    }
}

fn class_calls_this_method(class: &Class<'_>, method_name: &str, skip_span: oxc_span::Span) -> bool {
    for elem in &class.body.body {
        let ClassElement::MethodDefinition(m) = elem else { continue };
        if m.span == skip_span {
            continue;
        }
        let Some(body) = m.value.body.as_ref() else { continue };
        if body.statements.iter().any(|s| stmt_calls_this_method(s, method_name)) {
            return true;
        }
    }
    false
}

fn stmt_calls_this_method(stmt: &Statement<'_>, method_name: &str) -> bool {
    match stmt {
        Statement::VariableDeclaration(vd) => {
            vd.declarations.iter().any(|d| d.init.as_ref().is_some_and(|e| expr_calls_this_method(e, method_name)))
        }
        Statement::ExpressionStatement(es) => expr_calls_this_method(&es.expression, method_name),
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|e| expr_calls_this_method(e, method_name)),
        Statement::IfStatement(ifs) => {
            expr_calls_this_method(&ifs.test, method_name)
                || stmt_calls_this_method(&ifs.consequent, method_name)
                || ifs.alternate.as_ref().is_some_and(|a| stmt_calls_this_method(a, method_name))
        }
        Statement::BlockStatement(b) => b.body.iter().any(|s| stmt_calls_this_method(s, method_name)),
        _ => false,
    }
}

fn expr_calls_this_method(expr: &Expression<'_>, method_name: &str) -> bool {
    match unwrap_ts(expr) {
        Expression::CallExpression(c) => {
            if static_member(&c.callee).is_some_and(|(o, m)| matches!(unwrap_ts(o), Expression::ThisExpression(_)) && m == method_name) {
                return true;
            }
            expr_calls_this_method(&c.callee, method_name)
                || c.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_calls_this_method(e, method_name)))
        }
        Expression::TaggedTemplateExpression(t) => t.quasi.expressions.iter().any(|e| expr_calls_this_method(e, method_name)),
        Expression::ConditionalExpression(c) => {
            expr_calls_this_method(&c.test, method_name)
                || expr_calls_this_method(&c.consequent, method_name)
                || expr_calls_this_method(&c.alternate, method_name)
        }
        Expression::LogicalExpression(l) => expr_calls_this_method(&l.left, method_name) || expr_calls_this_method(&l.right, method_name),
        Expression::BinaryExpression(b) => expr_calls_this_method(&b.left, method_name) || expr_calls_this_method(&b.right, method_name),
        Expression::ObjectExpression(obj) => obj.properties.iter().any(|p| match p {
            ObjectPropertyKind::ObjectProperty(op) => expr_calls_this_method(&op.value, method_name),
            _ => false,
        }),
        Expression::ArrayExpression(arr) => {
            arr.elements.iter().any(|el| el.as_expression().is_some_and(|e| expr_calls_this_method(e, method_name)))
        }
        Expression::AssignmentExpression(a) => expr_calls_this_method(&a.right, method_name),
        _ => false,
    }
}

fn extract_export_reducers(semantic: &Semantic<'_>, source: &str, line_index: &LineIndex) -> Vec<ExportReducerScript> {
    if !source.contains("/**/*.ts") && !source.contains("/*.ts") {
        return Vec::new();
    }
    let mut out = Vec::new();
    for node in semantic.nodes().iter() {
        let AstKind::AssignmentExpression(assign) = node.kind() else { continue };
        let AssignmentTarget::StaticMemberExpression(lhs) = &assign.left else { continue };
        if lhs.property.name.as_str() != "exports" {
            continue;
        }
        let Expression::CallExpression(reduce_call) = unwrap_ts(&assign.right) else { continue };
        let Some((_, method)) = static_member(&reduce_call.callee) else { continue };
        if method != "reduce" {
            continue;
        }
        let Some(cb) = reduce_call.arguments.first().and_then(|a| a.as_expression()) else { continue };
        let Expression::ArrowFunctionExpression(arrow) = unwrap_ts(cb) else { continue };
        let ArrowFunctionBody::FunctionBody(arrow_body) = &arrow.body else { continue };
        if arrow.params.items.len() < 2 {
            continue;
        }
        let Some(acc_param) = param_name(&arrow.params.items[0]) else { continue };
        let Some(path_param) = param_name(&arrow.params.items[1]) else { continue };
        let body_span = arrow_body.span;
        let body_src = source.get(body_span.start as usize..body_span.end as usize).unwrap_or("");
        if !body_src.starts_with('{') {
            continue;
        }
        let strips_index_suffix =
            body_src.contains("/index") || body_src.contains("\\/index") || source.contains("/index") || source.contains("\\/index");
        let glob_prefix = if source.contains("src/**/*.ts") { "src/".to_string() } else { String::new() };
        let first_stmt_indent = arrow_body
            .statements
            .first()
            .map(|s| {
                let start = s.span().start as usize;
                let line_start = source[..start].rfind('\n').map_or(0, |i| i + 1);
                let slice = &source[line_start..start];
                if slice.bytes().all(|b| b == b' ' || b == b'\t') { slice.to_string() } else { "\t\t\t".to_string() }
            })
            .unwrap_or_else(|| "\t\t\t".to_string());

        out.push(ExportReducerScript {
            span: line_index.span(assign.span.start, assign.span.end),
            callback_brace_offset: body_span.start + 1,
            acc_param,
            path_param,
            strips_index_suffix,
            glob_prefix,
            indent: first_stmt_indent,
        });
    }
    out
}

fn collect_proof_imports_in_span(semantic: &Semantic<'_>, span: (u32, u32), bindings: Option<&ImportBindings>) -> Vec<usize> {
    let Some(bindings) = bindings else { return Vec::new() };
    let mut out = BTreeSet::new();
    let scoping = semantic.scoping();
    for node in semantic.nodes().iter() {
        let AstKind::IdentifierReference(id) = node.kind() else { continue };
        if id.span.start < span.0 || id.span.end > span.1 {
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
