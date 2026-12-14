//! Extract exported pure numeric-threshold functions and direct literal test assertions.

use super::extract::ImportBindings;
use super::local::Cx;
use crate::finding::MODULE_ANCHOR;
use crate::model::{
    ConstantDialFacts, DialCmpOp, DialCond, DialExpr, DialValue, DirectLiteralAssertion, FileKind, LinearExpr, ThresholdFunction,
    ThresholdKind,
};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    ArrowFunctionBody, BindingPattern, CallExpression, Declaration, ExportDefaultDeclarationKind, Expression, FormalParameters,
    FunctionBody, Statement, TSType, VariableDeclarationKind,
};
use oxc_semantic::SymbolId;
use oxc_span::GetSpan;
use oxc_syntax::operator::{BinaryOperator, LogicalOperator, UnaryOperator};
use std::collections::{BTreeMap, BTreeSet};

const MAX_INT_MAGNITUDE: i64 = 1_000_000_000;
const MAX_LOWER_DEPTH: usize = 16;
const MAX_LOWER_NODES: usize = 64;

#[derive(Clone)]
struct TopConst {
    symbol: SymbolId,
    name: String,
    value: i64,
    span: crate::finding::Span,
}

#[derive(Clone)]
struct DefaultParam {
    symbol: SymbolId,
    name: String,
    value: i64,
    param_index: usize,
    span: crate::finding::Span,
}

enum BodyKind<'a> {
    Block(&'a FunctionBody<'a>),
    Expr(&'a Expression<'a>),
}

impl BodyKind<'_> {
    fn span(&self) -> oxc_span::Span {
        match self {
            BodyKind::Block(b) => b.span,
            BodyKind::Expr(e) => e.span(),
        }
    }
}

struct FunctionInput<'a> {
    export_name: String,
    display_name: String,
    fn_span: crate::finding::Span,
    is_async: bool,
    is_generator: bool,
    params: &'a FormalParameters<'a>,
    body: BodyKind<'a>,
}

pub fn extract(cx: &Cx, bindings: &ImportBindings) -> ConstantDialFacts {
    match cx.kind {
        FileKind::Source => ConstantDialFacts { functions: extract_functions(cx), assertions: Vec::new() },
        FileKind::Test => ConstantDialFacts { functions: Vec::new(), assertions: extract_assertions(cx, bindings) },
        _ => ConstantDialFacts::default(),
    }
}

fn extract_functions(cx: &Cx) -> Vec<ThresholdFunction> {
    let Some(AstKind::Program(program)) = cx.nodes().next().map(|n| n.kind()) else {
        return Vec::new();
    };
    let top_consts = collect_top_consts(cx, &program.body);
    let exported_locals = collect_exported_locals(cx, &program.body);
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();

    for stmt in &program.body {
        for input in exported_functions_in_stmt(cx, stmt, &exported_locals) {
            analyze_function(cx, &input, &top_consts, &mut seen, &mut out);
        }
    }
    out
}

fn collect_top_consts(cx: &Cx, body: &[Statement]) -> Vec<TopConst> {
    let mut out = Vec::new();
    for stmt in body {
        let decl = match stmt {
            Statement::VariableDeclaration(v) if v.kind == VariableDeclarationKind::Const => &**v,
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::VariableDeclaration(v) if v.kind == VariableDeclarationKind::Const => &**v,
                _ => continue,
            },
            _ => continue,
        };
        for d in &decl.declarations {
            let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
            let Some(symbol) = id.symbol_id.get() else { continue };
            if cx.semantic.scoping().symbol_is_mutated(symbol) {
                continue;
            }
            let Some(value) = d.init.as_ref().and_then(int_literal) else { continue };
            out.push(TopConst { symbol, name: id.name.to_string(), value, span: cx.span(d.span.start, d.span.end) });
        }
    }
    out
}

fn collect_exported_locals(cx: &Cx, body: &[Statement]) -> BTreeMap<SymbolId, Vec<String>> {
    let mut map: BTreeMap<SymbolId, Vec<String>> = BTreeMap::new();
    for stmt in body {
        match stmt {
            Statement::ExportNamedDeclaration(e) => {
                for spec in &e.specifiers {
                    let Some(local) = spec.local.identifier_name() else { continue };
                    let Some(exported) = spec.exported.identifier_name() else { continue };
                    let Some(sym) = cx.semantic.scoping().find_binding(cx.semantic.scoping().root_scope_id(), local) else {
                        continue;
                    };
                    map.entry(sym).or_default().push(exported.to_string());
                }
            }
            Statement::ExportDefaultDeclaration(e) => {
                if let ExportDefaultDeclarationKind::Identifier(id) = &e.declaration
                    && let Some(sym) = cx.index().symbol(id)
                {
                    map.entry(sym).or_default().push("default".to_string());
                }
            }
            _ => {}
        }
    }
    map
}

fn arrow_body<'a>(body: &'a ArrowFunctionBody<'a>) -> Option<BodyKind<'a>> {
    match body {
        ArrowFunctionBody::FunctionBody(b) => Some(BodyKind::Block(b)),
        other => other.as_expression().map(BodyKind::Expr),
    }
}

fn exported_functions_in_stmt<'a>(
    cx: &Cx,
    stmt: &'a Statement<'a>,
    exported_locals: &BTreeMap<SymbolId, Vec<String>>,
) -> Vec<FunctionInput<'a>> {
    let mut out = Vec::new();
    match stmt {
        Statement::ExportDeclaration(e) => match &e.declaration {
            Declaration::FunctionDeclaration(f) => {
                if let (Some(id), Some(body)) = (&f.id, &f.body) {
                    out.push(FunctionInput {
                        export_name: id.name.to_string(),
                        display_name: id.name.to_string(),
                        fn_span: cx.span(f.span.start, f.span.end),
                        is_async: f.r#async,
                        is_generator: f.generator,
                        params: &f.params,
                        body: BodyKind::Block(body),
                    });
                }
            }
            Declaration::VariableDeclaration(v) => {
                push_var_functions(cx, v, |id| vec![id.name.to_string()], &mut out);
            }
            _ => {}
        },
        Statement::ExportDefaultDeclaration(e) => match &e.declaration {
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    let display = f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.to_string());
                    out.push(FunctionInput {
                        export_name: "default".to_string(),
                        display_name: display,
                        fn_span: cx.span(f.span.start, f.span.end),
                        is_async: f.r#async,
                        is_generator: f.generator,
                        params: &f.params,
                        body: BodyKind::Block(body),
                    });
                }
            }
            ExportDefaultDeclarationKind::ArrowFunctionExpression(a) => {
                if let Some(body) = arrow_body(&a.body) {
                    out.push(FunctionInput {
                        export_name: "default".to_string(),
                        display_name: "default".to_string(),
                        fn_span: cx.span(a.span.start, a.span.end),
                        is_async: a.r#async,
                        is_generator: false,
                        params: &a.params,
                        body,
                    });
                }
            }
            ExportDefaultDeclarationKind::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    let display = f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.to_string());
                    out.push(FunctionInput {
                        export_name: "default".to_string(),
                        display_name: display,
                        fn_span: cx.span(f.span.start, f.span.end),
                        is_async: f.r#async,
                        is_generator: f.generator,
                        params: &f.params,
                        body: BodyKind::Block(body),
                    });
                }
            }
            _ => {}
        },
        Statement::FunctionDeclaration(f) => {
            if let (Some(id), Some(body)) = (&f.id, &f.body)
                && let Some(sym) = id.symbol_id.get()
                && let Some(exports) = exported_locals.get(&sym)
            {
                for export_name in exports {
                    out.push(FunctionInput {
                        export_name: export_name.clone(),
                        display_name: id.name.to_string(),
                        fn_span: cx.span(f.span.start, f.span.end),
                        is_async: f.r#async,
                        is_generator: f.generator,
                        params: &f.params,
                        body: BodyKind::Block(body),
                    });
                }
            }
        }
        Statement::VariableDeclaration(v) => {
            push_var_functions(cx, v, |id| id.symbol_id.get().and_then(|s| exported_locals.get(&s)).cloned().unwrap_or_default(), &mut out);
        }
        _ => {}
    }
    out
}

fn push_var_functions<'a>(
    cx: &Cx,
    v: &'a oxc_ast::ast::VariableDeclaration<'a>,
    exports_for: impl Fn(&oxc_ast::ast::BindingIdentifier<'a>) -> Vec<String>,
    out: &mut Vec<FunctionInput<'a>>,
) {
    if v.kind != VariableDeclarationKind::Const {
        return;
    }
    for d in &v.declarations {
        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
        let exports = exports_for(id);
        if exports.is_empty() {
            continue;
        }
        let Some(init) = d.init.as_ref().map(|e| e.get_inner_expression()) else { continue };
        for export_name in exports {
            match init {
                Expression::ArrowFunctionExpression(a) => {
                    if let Some(body) = arrow_body(&a.body) {
                        out.push(FunctionInput {
                            export_name,
                            display_name: id.name.to_string(),
                            fn_span: cx.span(d.span.start, d.span.end),
                            is_async: a.r#async,
                            is_generator: false,
                            params: &a.params,
                            body,
                        });
                    }
                }
                Expression::FunctionExpression(f) => {
                    if let Some(body) = &f.body {
                        out.push(FunctionInput {
                            export_name,
                            display_name: id.name.to_string(),
                            fn_span: cx.span(d.span.start, d.span.end),
                            is_async: f.r#async,
                            is_generator: f.generator,
                            params: &f.params,
                            body: BodyKind::Block(body),
                        });
                    }
                }
                _ => {}
            }
        }
    }
}

fn analyze_function(
    cx: &Cx,
    input: &FunctionInput<'_>,
    top_consts: &[TopConst],
    seen: &mut BTreeSet<(String, u32, u32)>,
    out: &mut Vec<ThresholdFunction>,
) {
    if input.is_async || input.is_generator || input.params.rest.is_some() || input.params.items.is_empty() {
        return;
    }
    let Some((required, defaults)) = parse_params(cx, input.params, top_consts) else { return };
    if required.is_empty() || required.len() > 3 || input.params.items.len() > 4 {
        return;
    }

    let referenced = collect_referenced_symbols(cx, input.body.span());

    // Candidate default parameters.
    for def in &defaults {
        if !referenced.contains(&def.symbol) {
            continue;
        }
        let env = base_env(&required, &defaults, top_consts, def.symbol);
        let Some(body) = lower_function_body(cx, &input.body, &env) else { continue };
        if !body.references_threshold() {
            continue;
        }
        if seen.insert((input.export_name.clone(), input.fn_span.start, def.span.start)) {
            out.push(ThresholdFunction {
                export_name: input.export_name.clone(),
                display_name: input.display_name.clone(),
                fn_span: input.fn_span,
                param_count: required.len(),
                const_name: def.name.clone(),
                const_value: def.value,
                const_span: def.span,
                const_anchor: input.display_name.clone(),
                kind: ThresholdKind::DefaultParam { param_index: def.param_index },
                body,
            });
        }
    }

    // Candidate top-level integer constants.
    for tc in top_consts {
        if !referenced.contains(&tc.symbol) {
            continue;
        }
        let env = base_env(&required, &defaults, top_consts, tc.symbol);
        let Some(body) = lower_function_body(cx, &input.body, &env) else { continue };
        if !body.references_threshold() {
            continue;
        }
        if seen.insert((input.export_name.clone(), input.fn_span.start, tc.span.start)) {
            out.push(ThresholdFunction {
                export_name: input.export_name.clone(),
                display_name: input.display_name.clone(),
                fn_span: input.fn_span,
                param_count: required.len(),
                const_name: tc.name.clone(),
                const_value: tc.value,
                const_span: tc.span,
                const_anchor: MODULE_ANCHOR.to_string(),
                kind: ThresholdKind::TopLevelConst,
                body,
            });
        }
    }
}

fn parse_params(cx: &Cx, params: &FormalParameters, top_consts: &[TopConst]) -> Option<(Vec<SymbolId>, Vec<DefaultParam>)> {
    let mut required = Vec::new();
    let mut defaults = Vec::new();
    for (index, param) in params.items.iter().enumerate() {
        if let Some(ann) = &param.type_annotation
            && !matches!(ann.type_annotation, TSType::TSNumberKeyword(_))
        {
            return None;
        }
        let BindingPattern::BindingIdentifier(id) = &param.pattern else {
            return None;
        };
        let symbol = id.symbol_id.get()?;
        if cx.semantic.scoping().symbol_is_mutated(symbol) {
            return None;
        }
        if let Some(init) = &param.initializer {
            let (name, value, span) = if let Some(value) = int_literal(init) {
                (id.name.to_string(), value, cx.span(param.span.start, param.span.end))
            } else if let Expression::Identifier(ref_id) = init.get_inner_expression()
                && let Some(ref_sym) = cx.index().symbol(ref_id)
                && let Some(tc) = top_consts.iter().find(|tc| tc.symbol == ref_sym)
            {
                (tc.name.clone(), tc.value, tc.span)
            } else {
                return None;
            };
            defaults.push(DefaultParam { symbol, name, value, param_index: index, span });
        } else if param.optional || !defaults.is_empty() {
            return None;
        } else {
            required.push(symbol);
        }
    }
    Some((required, defaults))
}

fn collect_referenced_symbols(cx: &Cx, span: oxc_span::Span) -> BTreeSet<SymbolId> {
    let mut out = BTreeSet::new();
    for node in cx.nodes() {
        let AstKind::IdentifierReference(id) = node.kind() else { continue };
        if id.span.start >= span.start
            && id.span.end <= span.end
            && let Some(sym) = cx.index().symbol(id)
        {
            out.insert(sym);
        }
    }
    out
}

fn base_env(
    required: &[SymbolId],
    defaults: &[DefaultParam],
    top_consts: &[TopConst],
    threshold: SymbolId,
) -> BTreeMap<SymbolId, LinearExpr> {
    let mut env = BTreeMap::new();
    for tc in top_consts {
        env.insert(tc.symbol, LinearExpr::constant(tc.value));
    }
    for (i, &sym) in required.iter().enumerate() {
        env.insert(sym, LinearExpr::param(i));
    }
    for def in defaults {
        env.insert(def.symbol, LinearExpr::constant(def.value));
    }
    env.insert(threshold, LinearExpr::threshold());
    env
}

struct LowerState<'c, 's, 'a> {
    cx: &'c Cx<'s, 'a>,
    nodes: usize,
}

impl<'c, 's, 'a> LowerState<'c, 's, 'a> {
    fn tick(&mut self, depth: usize) -> Option<()> {
        if depth > MAX_LOWER_DEPTH || self.nodes >= MAX_LOWER_NODES {
            return None;
        }
        self.nodes += 1;
        Some(())
    }

    fn lower_block(
        &mut self,
        stmts: &[Statement],
        fallback: Option<DialExpr>,
        env: &BTreeMap<SymbolId, LinearExpr>,
        depth: usize,
    ) -> Option<DialExpr> {
        self.tick(depth)?;
        let Some((first, rest)) = stmts.split_first() else {
            return fallback;
        };
        match first {
            Statement::EmptyStatement(_) => self.lower_block(rest, fallback, env, depth + 1),
            Statement::VariableDeclaration(v) if v.kind == VariableDeclarationKind::Const => {
                let mut next_env = env.clone();
                for d in &v.declarations {
                    let BindingPattern::BindingIdentifier(id) = &d.id else { return None };
                    let sym = id.symbol_id.get()?;
                    if self.cx.semantic.scoping().symbol_is_mutated(sym) {
                        return None;
                    }
                    let expr = self.lower_linear(d.init.as_ref()?, &next_env, depth + 1)?;
                    next_env.insert(sym, expr);
                }
                self.lower_block(rest, fallback, &next_env, depth + 1)
            }
            Statement::ReturnStatement(ret) => {
                // Reject unreachable impure trailing statements by requiring none after a return.
                if !rest.is_empty() {
                    return None;
                }
                self.lower_value_expr(ret.argument.as_ref()?, env, depth + 1)
            }
            Statement::BlockStatement(block) => {
                let after = if rest.is_empty() { fallback } else { Some(self.lower_block(rest, fallback, env, depth + 1)?) };
                self.lower_block(&block.body, after, env, depth + 1)
            }
            Statement::IfStatement(if_s) => {
                let cond = self.lower_cond(&if_s.test, env, depth + 1)?;
                let after = if rest.is_empty() { fallback } else { Some(self.lower_block(rest, fallback, env, depth + 1)?) };
                let then_expr = self.lower_stmt(&if_s.consequent, after.clone(), env, depth + 1)?;
                let else_expr = match &if_s.alternate {
                    Some(alt) => self.lower_stmt(alt, after, env, depth + 1)?,
                    None => after?,
                };
                Some(DialExpr::Branch { cond, then_expr: Box::new(then_expr), else_expr: Box::new(else_expr) })
            }
            _ => None,
        }
    }

    fn lower_stmt(
        &mut self,
        stmt: &Statement,
        fallback: Option<DialExpr>,
        env: &BTreeMap<SymbolId, LinearExpr>,
        depth: usize,
    ) -> Option<DialExpr> {
        match stmt {
            Statement::BlockStatement(block) => self.lower_block(&block.body, fallback, env, depth + 1),
            other => self.lower_block(std::slice::from_ref(other), fallback, env, depth + 1),
        }
    }

    fn lower_value_expr(&mut self, expr: &Expression, env: &BTreeMap<SymbolId, LinearExpr>, depth: usize) -> Option<DialExpr> {
        self.tick(depth)?;
        let inner = expr.get_inner_expression();
        if let Some(lit) = dial_value(inner) {
            return Some(DialExpr::Lit(lit));
        }
        if let Expression::ConditionalExpression(c) = inner {
            let cond = self.lower_cond(&c.test, env, depth + 1)?;
            let then_expr = self.lower_value_expr(&c.consequent, env, depth + 1)?;
            let else_expr = self.lower_value_expr(&c.alternate, env, depth + 1)?;
            return Some(DialExpr::Branch { cond, then_expr: Box::new(then_expr), else_expr: Box::new(else_expr) });
        }
        if let Some(cond) = self.lower_cond(inner, env, depth + 1) {
            return Some(DialExpr::Branch {
                cond,
                then_expr: Box::new(DialExpr::Lit(DialValue::Bool(true))),
                else_expr: Box::new(DialExpr::Lit(DialValue::Bool(false))),
            });
        }
        None
    }

    fn lower_cond(&mut self, expr: &Expression, env: &BTreeMap<SymbolId, LinearExpr>, depth: usize) -> Option<DialCond> {
        self.tick(depth)?;
        match expr.get_inner_expression() {
            Expression::BinaryExpression(b) => {
                let op = match b.operator {
                    BinaryOperator::LessThan => DialCmpOp::Lt,
                    BinaryOperator::LessEqualThan => DialCmpOp::Le,
                    BinaryOperator::GreaterThan => DialCmpOp::Gt,
                    BinaryOperator::GreaterEqualThan => DialCmpOp::Ge,
                    BinaryOperator::StrictEquality | BinaryOperator::Equality => DialCmpOp::Eq,
                    BinaryOperator::StrictInequality | BinaryOperator::Inequality => DialCmpOp::Ne,
                    _ => return None,
                };
                let lhs = self.lower_linear(&b.left, env, depth + 1)?;
                let rhs = self.lower_linear(&b.right, env, depth + 1)?;
                Some(DialCond::Cmp { lhs, op, rhs })
            }
            Expression::LogicalExpression(l) => match l.operator {
                LogicalOperator::And => Some(DialCond::And(
                    Box::new(self.lower_cond(&l.left, env, depth + 1)?),
                    Box::new(self.lower_cond(&l.right, env, depth + 1)?),
                )),
                LogicalOperator::Or => Some(DialCond::Or(
                    Box::new(self.lower_cond(&l.left, env, depth + 1)?),
                    Box::new(self.lower_cond(&l.right, env, depth + 1)?),
                )),
                _ => None,
            },
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
                Some(DialCond::Not(Box::new(self.lower_cond(&u.argument, env, depth + 1)?)))
            }
            _ => None,
        }
    }

    fn lower_linear(&mut self, expr: &Expression, env: &BTreeMap<SymbolId, LinearExpr>, depth: usize) -> Option<LinearExpr> {
        self.tick(depth)?;
        match expr.get_inner_expression() {
            Expression::NumericLiteral(n) => Some(LinearExpr::constant(f64_to_int(n.value)?)),
            Expression::Identifier(id) => env.get(&self.cx.index().symbol(id)?).copied(),
            Expression::UnaryExpression(u) => match u.operator {
                UnaryOperator::UnaryNegation => self.lower_linear(&u.argument, env, depth + 1)?.checked_neg(),
                UnaryOperator::UnaryPlus => self.lower_linear(&u.argument, env, depth + 1),
                _ => None,
            },
            Expression::BinaryExpression(b) => {
                let lhs = self.lower_linear(&b.left, env, depth + 1)?;
                let rhs = self.lower_linear(&b.right, env, depth + 1)?;
                match b.operator {
                    BinaryOperator::Addition => lhs.checked_add(rhs),
                    BinaryOperator::Subtraction => lhs.checked_sub(rhs),
                    BinaryOperator::Multiplication if lhs.is_pure_constant() => rhs.scale(lhs.offset),
                    BinaryOperator::Multiplication if rhs.is_pure_constant() => lhs.scale(rhs.offset),
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

fn lower_function_body(cx: &Cx, body: &BodyKind<'_>, env: &BTreeMap<SymbolId, LinearExpr>) -> Option<DialExpr> {
    let mut state = LowerState { cx, nodes: 0 };
    match body {
        BodyKind::Block(b) => state.lower_block(&b.statements, None, env, 0),
        BodyKind::Expr(e) => state.lower_value_expr(e, env, 0),
    }
}

fn extract_assertions(cx: &Cx, bindings: &ImportBindings) -> Vec<DirectLiteralAssertion> {
    let mut out = Vec::new();
    for node in cx.nodes() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Some((target_call, expected_expr)) = match_assertion(call) else { continue };
        let Some(expected) = dial_value(expected_expr.get_inner_expression()) else { continue };
        let Some((import, export_name)) = resolve_callee(cx, &target_call.callee, bindings) else { continue };
        let Some(args) = parse_literal_args(target_call) else { continue };
        out.push(DirectLiteralAssertion { import, export_name, args, expected, span: cx.span(call.span.start, call.span.end) });
    }
    out
}

fn match_assertion<'a>(call: &'a CallExpression<'a>) -> Option<(&'a CallExpression<'a>, &'a Expression<'a>)> {
    if let Some(member) = call.callee.get_member_expr() {
        let method = member.static_property_name()?.as_str()?;
        if matches!(method, "toBe" | "toEqual" | "toStrictEqual") && call.arguments.len() == 1 {
            let Expression::CallExpression(expect_call) = member.object().get_inner_expression() else {
                return None;
            };
            let Expression::Identifier(id) = expect_call.callee.get_inner_expression() else {
                return None;
            };
            if id.name != "expect" || expect_call.arguments.len() != 1 {
                return None;
            }
            let Expression::CallExpression(target) = expect_call.arguments[0].as_expression()?.get_inner_expression() else {
                return None;
            };
            let expected = call.arguments[0].as_expression()?;
            return Some((target, expected));
        }
        if matches!(method, "strictEqual" | "equal") && call.arguments.len() >= 2 {
            let Expression::Identifier(obj) = member.object().get_inner_expression() else {
                return None;
            };
            if obj.name != "assert" {
                return None;
            }
            let Expression::CallExpression(target) = call.arguments[0].as_expression()?.get_inner_expression() else {
                return None;
            };
            let expected = call.arguments[1].as_expression()?;
            return Some((target, expected));
        }
    }
    if let Expression::Identifier(id) = call.callee.get_inner_expression()
        && id.name == "strictEqual"
        && call.arguments.len() >= 2
    {
        let Expression::CallExpression(target) = call.arguments[0].as_expression()?.get_inner_expression() else {
            return None;
        };
        let expected = call.arguments[1].as_expression()?;
        return Some((target, expected));
    }
    None
}

fn resolve_callee(cx: &Cx, callee: &Expression, bindings: &ImportBindings) -> Option<(usize, String)> {
    match callee.get_inner_expression() {
        Expression::Identifier(id) => {
            let sym = cx.index().symbol(id)?;
            bindings.get(&sym).cloned()
        }
        Expression::StaticMemberExpression(m) => {
            let Expression::Identifier(ns) = m.object.get_inner_expression() else { return None };
            let sym = cx.index().symbol(ns)?;
            let (import, bound) = bindings.get(&sym)?;
            (bound == "*").then(|| (*import, m.property.name.to_string()))
        }
        _ => None,
    }
}

fn parse_literal_args(call: &CallExpression) -> Option<Vec<Option<i64>>> {
    if call.arguments.is_empty() || call.arguments.len() > 4 {
        return None;
    }
    let mut out = Vec::with_capacity(call.arguments.len());
    for arg in &call.arguments {
        let expr = arg.as_expression()?.get_inner_expression();
        if let Some(n) = int_literal(expr) {
            out.push(Some(n));
        } else if matches!(expr, Expression::Identifier(id) if id.name == "undefined") {
            out.push(None);
        } else {
            return None;
        }
    }
    Some(out)
}

fn dial_value(expr: &Expression) -> Option<DialValue> {
    match expr.get_inner_expression() {
        Expression::StringLiteral(s) => s.value.as_str().map(|v| DialValue::Str(v.to_string())),
        Expression::TemplateLiteral(t) if t.expressions.is_empty() => {
            t.quasis.first()?.value.cooked.as_ref()?.as_str().map(|v| DialValue::Str(v.to_string()))
        }
        Expression::BooleanLiteral(b) => Some(DialValue::Bool(b.value)),
        Expression::NullLiteral(_) => Some(DialValue::Null),
        other => int_literal(other).map(DialValue::Int),
    }
}

fn int_literal(expr: &Expression) -> Option<i64> {
    match expr.get_inner_expression() {
        Expression::NumericLiteral(n) => f64_to_int(n.value),
        Expression::UnaryExpression(u) => match u.operator {
            UnaryOperator::UnaryNegation => int_literal(&u.argument)?.checked_neg(),
            UnaryOperator::UnaryPlus => int_literal(&u.argument),
            _ => None,
        },
        _ => None,
    }
}

fn f64_to_int(v: f64) -> Option<i64> {
    if !v.is_finite() || v.fract() != 0.0 || v.abs() > MAX_INT_MAGNITUDE as f64 {
        return None;
    }
    Some(v as i64)
}
