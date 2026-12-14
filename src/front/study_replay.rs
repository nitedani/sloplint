//! Front-end AST extractor for React Strict Mode navigation effects (`--study replay`).
//! Keeps all Oxc parser and semantic inspection inside `src/front/`.

use super::local::LineIndex;
use crate::model::{FileKind, Program};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, Expression, ObjectPropertyKind,
    PropertyKey, Statement, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_semantic::{NodeId, Semantic, SemanticBuilder};
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const EFFECT_HOOKS: &[&str] = &["useEffect", "useLayoutEffect", "useIsomorphicLayoutEffect"];

const RENDER_RESOLVERS: &[&str] = &["useResolvedPath", "resolvePath", "resolveTo", "useHref"];

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum EffectHookKind {
    Effect,
    LayoutEffect,
    IsomorphicLayoutEffect,
}

impl EffectHookKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Effect => "useEffect",
            Self::LayoutEffect => "useLayoutEffect",
            Self::IsomorphicLayoutEffect => "useIsomorphicLayoutEffect",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NavSource {
    UseNavigateHook,
    PropOrParam,
    Context,
}

impl NavSource {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::UseNavigateHook => "useNavigate()",
            Self::PropOrParam => "prop/param",
            Self::Context => "context",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetKind {
    /// Absolute path literal (e.g. `"/dashboard"` or `` `/users/${id}` ``) — invariant under replay.
    AbsoluteLiteral(String),
    /// Derived in render body via `useResolvedPath` / `resolvePath` / `resolveTo` / `createPath` / `useHref`.
    ResolvedAtRender { resolver: String, serialized_with_create_path: bool },
    /// Relative string literal (e.g. `"b"`, `"./child"`, `"../next"`) passed raw into the effect.
    RelativeLiteral(String),
    /// Dynamic prop, parameter, or unresolved local value (e.g. `to` in `<Navigate to={to} />`).
    UnresolvedDynamic(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RelativeOption {
    DefaultRoute,
    Route,
    Path,
    Dynamic(String),
}

impl RelativeOption {
    pub fn as_str(&self) -> &str {
        match self {
            Self::DefaultRoute => "route (default)",
            Self::Route => "route",
            Self::Path => "path",
            Self::Dynamic(expr) => expr.as_str(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReplaceOption {
    Absent,
    True,
    False,
    Dynamic(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplaySite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayEffectIr {
    pub id_key: String,
    pub component_name: String,
    pub path: String,
    pub source_digest: String,
    pub effect_hook: EffectHookKind,
    pub nav_source: NavSource,
    pub nav_callee: String,
    pub target_expr: String,
    pub target_kind: TargetKind,
    pub relative: RelativeOption,
    pub replace: ReplaceOption,
    pub state_expr: Option<String>,
    pub has_cleanup: bool,
    pub cleanup_has_rollback: bool,
    pub ref_guard: Option<String>,
    pub is_async_deferred: bool,
    pub component_site: ReplaySite,
    pub effect_site: ReplaySite,
    pub navigate_site: ReplaySite,
    pub resolve_site: Option<ReplaySite>,
}

/// Extracts React components and hooks that invoke a router navigation function inside an effect.
pub fn extract_program(program: &Program) -> Vec<ReplayEffectIr> {
    let mut effects = Vec::new();
    for file in &program.files {
        if file.kind != FileKind::Source {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        if !text.contains("Effect") || (!text.contains("navigate") && !text.contains("Navigate")) {
            continue;
        }
        let allocator = Allocator::default();
        let source_type = SourceType::from_path(file.path.as_str()).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
        extract_file(file.path.as_str(), text, &semantic, &mut effects);
    }
    effects.sort_by(|a, b| {
        a.path
            .cmp(&b.path)
            .then_with(|| a.navigate_site.line.cmp(&b.navigate_site.line))
            .then_with(|| a.navigate_site.column.cmp(&b.navigate_site.column))
            .then_with(|| a.component_name.cmp(&b.component_name))
    });
    effects.dedup_by(|a, b| {
        a.path == b.path
            && a.navigate_site.line == b.navigate_site.line
            && a.navigate_site.column == b.navigate_site.column
            && a.component_name == b.component_name
    });
    effects
}

struct ExtractCtx<'a> {
    path: &'a str,
    text: &'a str,
    lines: LineIndex<'a>,
    source_digest: String,
}

impl<'a> ExtractCtx<'a> {
    fn site(&self, span: Span, label: impl Into<String>) -> ReplaySite {
        let loc = self.lines.span(span.start, span.end);
        let raw = self.text.get(span.start as usize..span.end as usize).unwrap_or("");
        ReplaySite { path: self.path.to_string(), line: loc.line, column: loc.column, label: label.into(), excerpt: compact_snippet(raw) }
    }

    fn slice(&self, span: Span) -> String {
        compact_snippet(self.text.get(span.start as usize..span.end as usize).unwrap_or(""))
    }
}

#[derive(Debug, Clone)]
enum RenderValue {
    AbsoluteLiteral(String),
    RelativeLiteral(String),
    ResolvedAtRender { resolver: String, serialized_with_create_path: bool, site: ReplaySite },
    Dynamic(String),
}

struct ComponentEnv {
    nav_bindings: BTreeMap<String, NavSource>,
    router_bindings: BTreeMap<String, NavSource>,
    props_param: Option<String>,
    refs: BTreeSet<String>,
    values: BTreeMap<String, RenderValue>,
}

impl ComponentEnv {
    fn new() -> Self {
        Self {
            nav_bindings: BTreeMap::new(),
            router_bindings: BTreeMap::new(),
            props_param: None,
            refs: BTreeSet::new(),
            values: BTreeMap::new(),
        }
    }
}

fn extract_file(path: &str, text: &str, semantic: &Semantic, out: &mut Vec<ReplayEffectIr>) {
    let ctx = ExtractCtx {
        path,
        text,
        lines: LineIndex::new(text),
        source_digest: format!("xxh3:{:032x}", xxhash_rust::xxh3::xxh3_128(text.as_bytes())),
    };

    for node in semantic.nodes().iter() {
        match node.kind() {
            AstKind::Function(func) => {
                let Some(body) = func.body.as_deref() else { continue };
                let Some(name) = function_component_name(semantic, node.id(), func.id.as_ref().map(|i| i.name.as_str())) else {
                    continue;
                };
                if !is_component_or_hook_name(&name) {
                    continue;
                }
                let mut env = ComponentEnv::new();
                collect_params(&func.params.items, &mut env);
                analyze_component_body(&ctx, &name, func.span, &body.statements, &mut env, out);
            }
            AstKind::ArrowFunctionExpression(arrow) => {
                let ArrowFunctionBody::FunctionBody(body) = &arrow.body else { continue };
                let Some(name) = function_component_name(semantic, node.id(), None) else { continue };
                if !is_component_or_hook_name(&name) {
                    continue;
                }
                let mut env = ComponentEnv::new();
                collect_params(&arrow.params.items, &mut env);
                analyze_component_body(&ctx, &name, arrow.span, &body.statements, &mut env, out);
            }
            _ => {}
        }
    }
}

fn function_component_name(semantic: &Semantic, node_id: NodeId, own_name: Option<&str>) -> Option<String> {
    if let Some(name) = own_name {
        return Some(name.to_string());
    }
    let mut cur = node_id;
    for _ in 0..4 {
        let parent = semantic.nodes().parent_node(cur);
        match parent.kind() {
            AstKind::VariableDeclarator(decl) => {
                if let BindingPattern::BindingIdentifier(id) = &decl.id {
                    return Some(id.name.to_string());
                }
                return None;
            }
            AstKind::ExportDefaultDeclaration(_) => return Some("default".to_string()),
            AstKind::CallExpression(call) => {
                // Handle React.forwardRef((props, ref) => ...) / React.memo((props) => ...)
                let callee = callee_tail_name(&call.callee);
                if matches!(callee.as_deref(), Some("forwardRef" | "memo")) {
                    cur = parent.id();
                    continue;
                }
                return None;
            }
            AstKind::ParenthesizedExpression(_) | AstKind::TSAsExpression(_) => {
                cur = parent.id();
                continue;
            }
            _ => return None,
        }
    }
    None
}

fn is_component_or_hook_name(name: &str) -> bool {
    if name == "default" {
        return true;
    }
    let mut chars = name.chars();
    let Some(first) = chars.next() else { return false };
    if first.is_ascii_uppercase() {
        return true;
    }
    name.starts_with("use") && name.chars().nth(3).is_some_and(|c| c.is_ascii_uppercase())
}

fn collect_params(params: &[oxc_ast::ast::FormalParameter<'_>], env: &mut ComponentEnv) {
    for (idx, param) in params.iter().enumerate() {
        match &param.pattern {
            BindingPattern::BindingIdentifier(id) => {
                let name = id.name.to_string();
                if name == "navigate" {
                    env.nav_bindings.insert(name.clone(), NavSource::PropOrParam);
                } else if name == "router" || name == "navigator" {
                    env.router_bindings.insert(name.clone(), NavSource::PropOrParam);
                } else if idx == 0 {
                    env.props_param = Some(name.clone());
                }
                env.values.insert(name.clone(), RenderValue::Dynamic(name));
            }
            BindingPattern::ObjectPattern(obj) => {
                for prop in &obj.properties {
                    if let Some(binding_name) = binding_ident_name(&prop.value) {
                        let key = prop_key_name(&prop.key).unwrap_or_else(|| binding_name.clone());
                        if key == "navigate" || binding_name == "navigate" {
                            env.nav_bindings.insert(binding_name.clone(), NavSource::PropOrParam);
                        } else if key == "router" || key == "navigator" {
                            env.router_bindings.insert(binding_name.clone(), NavSource::PropOrParam);
                        }
                        env.values.insert(binding_name.clone(), RenderValue::Dynamic(binding_name));
                    }
                }
            }
            BindingPattern::AssignmentPattern(assign) => {
                if let Some(name) = binding_ident_name(&assign.left) {
                    if name == "navigate" {
                        env.nav_bindings.insert(name.clone(), NavSource::PropOrParam);
                    }
                    env.values.insert(name.clone(), RenderValue::Dynamic(name));
                }
            }
            _ => {}
        }
    }
}

fn analyze_component_body(
    ctx: &ExtractCtx,
    component_name: &str,
    component_span: Span,
    stmts: &[Statement<'_>],
    env: &mut ComponentEnv,
    out: &mut Vec<ReplayEffectIr>,
) {
    // First pass over top-level render statements to collect render-time bindings, hooks, and refs.
    for stmt in stmts {
        if let Statement::VariableDeclaration(decl) = stmt {
            record_var_decl(ctx, decl, env);
        }
    }

    // Second pass to find useEffect / useLayoutEffect / useIsomorphicLayoutEffect calls.
    for stmt in stmts {
        collect_effects_in_stmt(ctx, component_name, component_span, stmt, env, out);
    }
}

fn record_var_decl(ctx: &ExtractCtx, decl: &VariableDeclaration<'_>, env: &mut ComponentEnv) {
    for declarator in &decl.declarations {
        let Some(init) = declarator.init.as_ref() else { continue };
        let init_unwrapped = unwrap_expr(init);

        // Track `const navigate = useNavigate()` or `const router = useRouter()` or `useContext(...)`
        if let Expression::CallExpression(call) = init_unwrapped
            && let Some(callee) = callee_tail_name(&call.callee)
        {
            if callee == "useNavigate" {
                if let Some(name) = binding_ident_name(&declarator.id) {
                    env.nav_bindings.insert(name, NavSource::UseNavigateHook);
                }
                continue;
            }
            if callee == "useRouter" {
                if let Some(name) = binding_ident_name(&declarator.id) {
                    env.router_bindings.insert(name, NavSource::UseNavigateHook);
                }
                continue;
            }
            if callee == "useRef" {
                if let Some(name) = binding_ident_name(&declarator.id) {
                    env.refs.insert(name);
                }
                continue;
            }
            if callee == "useContext" {
                record_context_binding(&declarator.id, env);
                continue;
            }
        }

        // Track resolved path / literal / dynamic values in render body.
        let val = eval_render_expr(ctx, init_unwrapped, env);
        match &declarator.id {
            BindingPattern::BindingIdentifier(id) => {
                if let Some(v) = val {
                    env.values.insert(id.name.to_string(), v);
                }
            }
            BindingPattern::ObjectPattern(obj) => {
                for prop in &obj.properties {
                    let Some(binding) = binding_ident_name(&prop.value) else { continue };
                    let key = prop_key_name(&prop.key).unwrap_or_else(|| binding.clone());
                    if key == "navigate" {
                        env.nav_bindings.insert(binding.clone(), NavSource::PropOrParam);
                    }
                    if let Some(RenderValue::ResolvedAtRender { resolver, serialized_with_create_path, site }) = &val
                        && key == "pathname"
                    {
                        env.values.insert(
                            binding,
                            RenderValue::ResolvedAtRender {
                                resolver: resolver.clone(),
                                serialized_with_create_path: *serialized_with_create_path,
                                site: site.clone(),
                            },
                        );
                    }
                }
            }
            _ => {}
        }
    }
}

fn record_context_binding(pat: &BindingPattern<'_>, env: &mut ComponentEnv) {
    match pat {
        BindingPattern::BindingIdentifier(id) => {
            let name = id.name.to_string();
            if name == "navigate" {
                env.nav_bindings.insert(name, NavSource::Context);
            } else {
                env.router_bindings.insert(name, NavSource::Context);
            }
        }
        BindingPattern::ObjectPattern(obj) => {
            for prop in &obj.properties {
                let Some(binding) = binding_ident_name(&prop.value) else { continue };
                let key = prop_key_name(&prop.key).unwrap_or_else(|| binding.clone());
                if key == "navigate" || binding == "navigate" {
                    env.nav_bindings.insert(binding, NavSource::Context);
                } else if key == "router" || key == "navigator" {
                    env.router_bindings.insert(binding, NavSource::Context);
                }
            }
        }
        _ => {}
    }
}

fn eval_render_expr(ctx: &ExtractCtx, expr: &Expression<'_>, env: &ComponentEnv) -> Option<RenderValue> {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::StringLiteral(s) => s.value.as_str().map(classify_string_literal),
        Expression::TemplateLiteral(tpl) => classify_template_literal(ctx, tpl),
        Expression::BinaryExpression(bin) if bin.operator == BinaryOperator::Addition => {
            if let Some(RenderValue::AbsoluteLiteral(_)) = eval_render_expr(ctx, &bin.left, env) {
                return Some(RenderValue::AbsoluteLiteral(ctx.slice(bin.span)));
            }
            Some(RenderValue::Dynamic(ctx.slice(bin.span)))
        }
        Expression::Identifier(id) => env.values.get(id.name.as_str()).cloned(),
        Expression::StaticMemberExpression(mem) => {
            let obj = unwrap_expr(&mem.object);
            if let Expression::Identifier(id) = obj
                && let Some(RenderValue::ResolvedAtRender { resolver, serialized_with_create_path, site }) =
                    env.values.get(id.name.as_str())
                && mem.property.name.as_str() == "pathname"
            {
                return Some(RenderValue::ResolvedAtRender {
                    resolver: resolver.clone(),
                    serialized_with_create_path: *serialized_with_create_path,
                    site: site.clone(),
                });
            }
            Some(RenderValue::Dynamic(ctx.slice(expr.span())))
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
                if prop_key_name(&p.key).as_deref() == Some("pathname") {
                    return eval_render_expr(ctx, &p.value, env);
                }
            }
            None
        }
        Expression::CallExpression(call) => eval_render_call(ctx, call, env),
        _ => Some(RenderValue::Dynamic(ctx.slice(expr.span()))),
    }
}

fn eval_render_call(ctx: &ExtractCtx, call: &CallExpression<'_>, env: &ComponentEnv) -> Option<RenderValue> {
    let callee = callee_tail_name(&call.callee)?;
    if callee == "useMemo" {
        // `useMemo(() => createPath(resolveTo(...)), [...])`
        let first = call.arguments.first().and_then(|a| a.as_expression()).map(unwrap_expr)?;
        let ret_expr = extract_single_return_expr(first)?;
        return eval_render_expr(ctx, ret_expr, env);
    }
    if RENDER_RESOLVERS.contains(&callee.as_str()) {
        let site = ctx.site(call.span, format!("render-time resolution via `{callee}`"));
        return Some(RenderValue::ResolvedAtRender { resolver: callee, serialized_with_create_path: false, site });
    }
    if callee == "createPath" {
        let arg = call.arguments.first().and_then(|a| a.as_expression()).map(unwrap_expr)?;
        match eval_render_expr(ctx, arg, env)? {
            RenderValue::ResolvedAtRender { resolver, site, .. } => {
                return Some(RenderValue::ResolvedAtRender {
                    resolver: format!("{resolver} + createPath"),
                    serialized_with_create_path: true,
                    site,
                });
            }
            RenderValue::AbsoluteLiteral(lit) => {
                return Some(RenderValue::AbsoluteLiteral(lit));
            }
            RenderValue::RelativeLiteral(lit) => {
                return Some(RenderValue::RelativeLiteral(lit));
            }
            RenderValue::Dynamic(d) => {
                return Some(RenderValue::Dynamic(d));
            }
        }
    }
    Some(RenderValue::Dynamic(ctx.slice(call.span)))
}

fn extract_single_return_expr<'a>(expr: &'a Expression<'a>) -> Option<&'a Expression<'a>> {
    match expr {
        Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
            ArrowFunctionBody::FunctionBody(body) => find_return_expr(&body.statements),
            other => other.as_expression(),
        },
        Expression::FunctionExpression(func) => func.body.as_deref().and_then(|b| find_return_expr(&b.statements)),
        _ => None,
    }
}

fn find_return_expr<'a>(stmts: &'a [Statement<'a>]) -> Option<&'a Expression<'a>> {
    for stmt in stmts {
        if let Statement::ReturnStatement(ret) = stmt {
            return ret.argument.as_ref();
        }
    }
    None
}

fn classify_string_literal(s: &str) -> RenderValue {
    if s.starts_with('/') { RenderValue::AbsoluteLiteral(s.to_string()) } else { RenderValue::RelativeLiteral(s.to_string()) }
}

fn classify_template_literal(ctx: &ExtractCtx, tpl: &oxc_ast::ast::TemplateLiteral<'_>) -> Option<RenderValue> {
    let first = tpl.quasis.first().map(|q| q.value.raw.as_str()).unwrap_or("");
    if first.starts_with('/') {
        Some(RenderValue::AbsoluteLiteral(ctx.slice(tpl.span)))
    } else if tpl.expressions.is_empty() {
        Some(classify_string_literal(first))
    } else if !first.is_empty() {
        Some(RenderValue::RelativeLiteral(ctx.slice(tpl.span)))
    } else {
        Some(RenderValue::Dynamic(ctx.slice(tpl.span)))
    }
}

fn collect_effects_in_stmt(
    ctx: &ExtractCtx,
    component_name: &str,
    component_span: Span,
    stmt: &Statement<'_>,
    env: &ComponentEnv,
    out: &mut Vec<ReplayEffectIr>,
) {
    match stmt {
        Statement::ExpressionStatement(es) => {
            if let Expression::CallExpression(call) = unwrap_expr(&es.expression)
                && let Some(hook_kind) = match_effect_hook(call)
            {
                inspect_effect_call(ctx, component_name, component_span, call, hook_kind, env, out);
            }
        }
        Statement::BlockStatement(block) => {
            for s in &block.body {
                collect_effects_in_stmt(ctx, component_name, component_span, s, env, out);
            }
        }
        _ => {}
    }
}

fn match_effect_hook(call: &CallExpression<'_>) -> Option<EffectHookKind> {
    let name = callee_tail_name(&call.callee)?;
    if !EFFECT_HOOKS.contains(&name.as_str()) {
        return None;
    }
    match name.as_str() {
        "useEffect" => Some(EffectHookKind::Effect),
        "useLayoutEffect" => Some(EffectHookKind::LayoutEffect),
        "useIsomorphicLayoutEffect" => Some(EffectHookKind::IsomorphicLayoutEffect),
        _ => None,
    }
}

fn inspect_effect_call(
    ctx: &ExtractCtx,
    component_name: &str,
    component_span: Span,
    call: &CallExpression<'_>,
    effect_hook: EffectHookKind,
    env: &ComponentEnv,
    out: &mut Vec<ReplayEffectIr>,
) {
    let Some(first_arg) = call.arguments.first().and_then(|a| a.as_expression()).map(unwrap_expr) else {
        return;
    };

    let (stmts, is_async_cb, single_expr): (&[Statement<'_>], bool, Option<&Expression<'_>>) = match first_arg {
        Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
            ArrowFunctionBody::FunctionBody(body) => (&body.statements, arrow.r#async, None),
            other => (&[], arrow.r#async, other.as_expression()),
        },
        Expression::FunctionExpression(func) => {
            let body_stmts = func.body.as_deref().map_or(&[][..], |b| &b.statements);
            (body_stmts, func.r#async, None)
        }
        _ => return,
    };

    let ref_guard = detect_run_once_ref_guard(stmts, &env.refs);
    let (has_cleanup, cleanup_has_rollback) = detect_cleanup(stmts, env);

    let mut local_values = env.values.clone();
    let mut nav_calls = Vec::new();
    if let Some(expr) = single_expr {
        collect_nav_calls_in_expr(ctx, expr, env, &local_values, is_async_cb, &mut nav_calls);
    } else {
        let mut saw_await = is_async_cb;
        collect_nav_calls_in_stmts(ctx, stmts, env, &mut local_values, &mut saw_await, false, &mut nav_calls);
    }

    let component_site = ctx.site(component_span, format!("component `{component_name}`"));
    let effect_site = ctx.site(call.span, format!("{} effect", effect_hook.as_str()));

    for nav in nav_calls {
        let id_key = format!("replay:{}:{component_name}:{}", ctx.path, nav.navigate_site.line);
        out.push(ReplayEffectIr {
            id_key,
            component_name: component_name.to_string(),
            path: ctx.path.to_string(),
            source_digest: ctx.source_digest.clone(),
            effect_hook,
            nav_source: nav.nav_source,
            nav_callee: nav.nav_callee,
            target_expr: nav.target_expr,
            target_kind: nav.target_kind,
            relative: nav.relative,
            replace: nav.replace,
            state_expr: nav.state_expr,
            has_cleanup,
            cleanup_has_rollback,
            ref_guard: ref_guard.clone(),
            is_async_deferred: nav.is_async_deferred,
            component_site: component_site.clone(),
            effect_site: effect_site.clone(),
            navigate_site: nav.navigate_site,
            resolve_site: nav.resolve_site,
        });
    }
}

struct FoundNavCall {
    nav_source: NavSource,
    nav_callee: String,
    target_expr: String,
    target_kind: TargetKind,
    relative: RelativeOption,
    replace: ReplaceOption,
    state_expr: Option<String>,
    is_async_deferred: bool,
    navigate_site: ReplaySite,
    resolve_site: Option<ReplaySite>,
}

fn collect_nav_calls_in_stmts(
    ctx: &ExtractCtx,
    stmts: &[Statement<'_>],
    env: &ComponentEnv,
    local_values: &mut BTreeMap<String, RenderValue>,
    saw_await: &mut bool,
    in_nested_cb: bool,
    out: &mut Vec<FoundNavCall>,
) {
    for stmt in stmts {
        match stmt {
            Statement::ReturnStatement(_) => {
                // Skip returned cleanup function; cleanup is inspected separately by `detect_cleanup`.
            }
            Statement::VariableDeclaration(decl) => {
                for d in &decl.declarations {
                    if let Some(init) = d.init.as_ref() {
                        if expr_contains_await(init) {
                            *saw_await = true;
                        }
                        if let Some(name) = binding_ident_name(&d.id) {
                            let val = eval_effect_local_expr(ctx, init, local_values);
                            if let Some(v) = val {
                                local_values.insert(name, v);
                            }
                        }
                        collect_nav_calls_in_expr(ctx, init, env, local_values, *saw_await || in_nested_cb, out);
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                if expr_contains_await(&es.expression) {
                    *saw_await = true;
                }
                collect_nav_calls_in_expr(ctx, &es.expression, env, local_values, *saw_await || in_nested_cb, out);
            }
            Statement::IfStatement(ifs) => {
                if expr_contains_await(&ifs.test) {
                    *saw_await = true;
                }
                collect_nav_calls_in_stmt_single(ctx, &ifs.consequent, env, local_values, saw_await, in_nested_cb, out);
                if let Some(alt) = ifs.alternate.as_ref() {
                    collect_nav_calls_in_stmt_single(ctx, alt, env, local_values, saw_await, in_nested_cb, out);
                }
            }
            Statement::BlockStatement(block) => {
                collect_nav_calls_in_stmts(ctx, &block.body, env, local_values, saw_await, in_nested_cb, out);
            }
            Statement::TryStatement(ts) => {
                collect_nav_calls_in_stmts(ctx, &ts.block.body, env, local_values, saw_await, in_nested_cb, out);
            }
            _ => {}
        }
    }
}

fn collect_nav_calls_in_stmt_single(
    ctx: &ExtractCtx,
    stmt: &Statement<'_>,
    env: &ComponentEnv,
    local_values: &mut BTreeMap<String, RenderValue>,
    saw_await: &mut bool,
    in_nested_cb: bool,
    out: &mut Vec<FoundNavCall>,
) {
    match stmt {
        Statement::BlockStatement(block) => {
            collect_nav_calls_in_stmts(ctx, &block.body, env, local_values, saw_await, in_nested_cb, out);
        }
        _ => collect_nav_calls_in_stmts(ctx, std::slice::from_ref(stmt), env, local_values, saw_await, in_nested_cb, out),
    }
}

fn eval_effect_local_expr(ctx: &ExtractCtx, expr: &Expression<'_>, local_values: &BTreeMap<String, RenderValue>) -> Option<RenderValue> {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::StringLiteral(s) => s.value.as_str().map(classify_string_literal),
        Expression::TemplateLiteral(tpl) => classify_template_literal(ctx, tpl),
        Expression::BinaryExpression(bin) if bin.operator == BinaryOperator::Addition => {
            if let Some(RenderValue::AbsoluteLiteral(_)) = eval_effect_local_expr(ctx, &bin.left, local_values) {
                return Some(RenderValue::AbsoluteLiteral(ctx.slice(bin.span)));
            }
            Some(RenderValue::Dynamic(ctx.slice(bin.span)))
        }
        Expression::Identifier(id) => local_values.get(id.name.as_str()).cloned(),
        Expression::CallExpression(call) => {
            let callee = callee_tail_name(&call.callee)?;
            // `createPath(resolved)` inside the effect stays render-resolved if `resolved` came from render!
            if callee == "createPath" {
                let arg = call.arguments.first().and_then(|a| a.as_expression()).map(unwrap_expr)?;
                if let Some(RenderValue::ResolvedAtRender { resolver, site, .. }) = eval_effect_local_expr(ctx, arg, local_values) {
                    return Some(RenderValue::ResolvedAtRender {
                        resolver: format!("{resolver} + createPath"),
                        serialized_with_create_path: true,
                        site,
                    });
                }
            }
            Some(RenderValue::Dynamic(ctx.slice(call.span)))
        }
        _ => Some(RenderValue::Dynamic(ctx.slice(expr.span()))),
    }
}

fn collect_nav_calls_in_expr(
    ctx: &ExtractCtx,
    expr: &Expression<'_>,
    env: &ComponentEnv,
    local_values: &BTreeMap<String, RenderValue>,
    deferred: bool,
    out: &mut Vec<FoundNavCall>,
) {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::CallExpression(call) => {
            if let Some((nav_source, nav_callee)) = match_navigate_callee(&call.callee, env) {
                if let Some(found) = extract_navigate_call(ctx, call, nav_source, nav_callee, local_values, deferred) {
                    out.push(found);
                }
                return;
            }
            // Check nested callbacks like `setTimeout(() => navigate(to), 0)` or `promise.then(() => navigate(to))`.
            for arg in &call.arguments {
                if let Some(arg_expr) = arg.as_expression() {
                    let inner = unwrap_expr(arg_expr);
                    match inner {
                        Expression::ArrowFunctionExpression(arrow) => {
                            let mut sub_vals = local_values.clone();
                            let mut sub_await = true;
                            match &arrow.body {
                                ArrowFunctionBody::FunctionBody(body) => {
                                    collect_nav_calls_in_stmts(ctx, &body.statements, env, &mut sub_vals, &mut sub_await, true, out);
                                }
                                other => {
                                    if let Some(body_expr) = other.as_expression() {
                                        collect_nav_calls_in_expr(ctx, body_expr, env, &sub_vals, true, out);
                                    }
                                }
                            }
                        }
                        Expression::FunctionExpression(func) => {
                            if let Some(body) = func.body.as_deref() {
                                let mut sub_vals = local_values.clone();
                                let mut sub_await = true;
                                collect_nav_calls_in_stmts(ctx, &body.statements, env, &mut sub_vals, &mut sub_await, true, out);
                            }
                        }
                        _ => collect_nav_calls_in_expr(ctx, inner, env, local_values, deferred, out),
                    }
                }
            }
            collect_nav_calls_in_expr(ctx, &call.callee, env, local_values, deferred, out);
        }
        Expression::LogicalExpression(log) => {
            collect_nav_calls_in_expr(ctx, &log.left, env, local_values, deferred, out);
            collect_nav_calls_in_expr(ctx, &log.right, env, local_values, deferred, out);
        }
        Expression::ConditionalExpression(cond) => {
            collect_nav_calls_in_expr(ctx, &cond.consequent, env, local_values, deferred, out);
            collect_nav_calls_in_expr(ctx, &cond.alternate, env, local_values, deferred, out);
        }
        Expression::AwaitExpression(aw) => {
            collect_nav_calls_in_expr(ctx, &aw.argument, env, local_values, true, out);
        }
        Expression::SequenceExpression(seq) => {
            for e in &seq.expressions {
                collect_nav_calls_in_expr(ctx, e, env, local_values, deferred, out);
            }
        }
        _ => {}
    }
}

fn match_navigate_callee(callee: &Expression<'_>, env: &ComponentEnv) -> Option<(NavSource, String)> {
    let callee = unwrap_expr(callee);
    match callee {
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            env.nav_bindings.get(name).map(|src| (*src, name.to_string()))
        }
        Expression::StaticMemberExpression(mem) => {
            if mem.property.name.as_str() != "navigate" {
                return None;
            }
            if let Expression::Identifier(obj) = unwrap_expr(&mem.object) {
                let obj_name = obj.name.as_str();
                if let Some(src) = env.router_bindings.get(obj_name) {
                    return Some((*src, format!("{obj_name}.navigate")));
                }
                if env.props_param.as_deref() == Some(obj_name) {
                    return Some((NavSource::PropOrParam, format!("{obj_name}.navigate")));
                }
            }
            None
        }
        _ => None,
    }
}

fn extract_navigate_call(
    ctx: &ExtractCtx,
    call: &CallExpression<'_>,
    nav_source: NavSource,
    nav_callee: String,
    local_values: &BTreeMap<String, RenderValue>,
    deferred: bool,
) -> Option<FoundNavCall> {
    let target_arg = call.arguments.first().and_then(|a| a.as_expression()).map(unwrap_expr)?;
    // Skip numeric history deltas such as `navigate(-1)` or `navigate(1)`.
    if is_numeric_delta(target_arg) {
        return None;
    }

    let target_expr = ctx.slice(target_arg.span());
    let (target_kind, resolve_site) = classify_target_arg(ctx, target_arg, local_values);
    let (relative, replace, state_expr) = extract_nav_options(ctx, call.arguments.get(1));
    let navigate_site = ctx.site(call.span, format!("navigation call `{nav_callee}(...)`"));

    Some(FoundNavCall {
        nav_source,
        nav_callee,
        target_expr,
        target_kind,
        relative,
        replace,
        state_expr,
        is_async_deferred: deferred,
        navigate_site,
        resolve_site,
    })
}

fn is_numeric_delta(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::NumericLiteral(_) => true,
        Expression::UnaryExpression(u) => matches!(unwrap_expr(&u.argument), Expression::NumericLiteral(_)),
        _ => false,
    }
}

fn classify_target_arg(
    ctx: &ExtractCtx,
    expr: &Expression<'_>,
    local_values: &BTreeMap<String, RenderValue>,
) -> (TargetKind, Option<ReplaySite>) {
    let expr = unwrap_expr(expr);
    if let Some(val) = eval_effect_local_expr(ctx, expr, local_values) {
        match val {
            RenderValue::AbsoluteLiteral(s) => return (TargetKind::AbsoluteLiteral(s), None),
            RenderValue::RelativeLiteral(s) => return (TargetKind::RelativeLiteral(s), None),
            RenderValue::ResolvedAtRender { resolver, serialized_with_create_path, site } => {
                return (TargetKind::ResolvedAtRender { resolver, serialized_with_create_path }, Some(site));
            }
            RenderValue::Dynamic(d) => return (TargetKind::UnresolvedDynamic(d), None),
        }
    }
    if let Expression::ObjectExpression(obj) = expr {
        for prop in &obj.properties {
            let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
            if prop_key_name(&p.key).as_deref() == Some("pathname") {
                return classify_target_arg(ctx, &p.value, local_values);
            }
        }
    }
    (TargetKind::UnresolvedDynamic(ctx.slice(expr.span())), None)
}

fn extract_nav_options(ctx: &ExtractCtx, arg: Option<&Argument<'_>>) -> (RelativeOption, ReplaceOption, Option<String>) {
    let Some(Expression::ObjectExpression(obj)) = arg.and_then(|a| a.as_expression()).map(unwrap_expr) else {
        return (RelativeOption::DefaultRoute, ReplaceOption::Absent, None);
    };
    let mut relative = RelativeOption::DefaultRoute;
    let mut replace = ReplaceOption::Absent;
    let mut state_expr = None;
    for prop in &obj.properties {
        let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
        let Some(key) = prop_key_name(&p.key) else { continue };
        let val = unwrap_expr(&p.value);
        match key.as_str() {
            "relative" => {
                relative = match val {
                    Expression::StringLiteral(s) if s.value.as_str() == Some("path") => RelativeOption::Path,
                    Expression::StringLiteral(s) if s.value.as_str() == Some("route") => RelativeOption::Route,
                    _ => RelativeOption::Dynamic(ctx.slice(val.span())),
                };
            }
            "replace" => {
                replace = match val {
                    Expression::BooleanLiteral(b) if b.value => ReplaceOption::True,
                    Expression::BooleanLiteral(_) => ReplaceOption::False,
                    _ => ReplaceOption::Dynamic(ctx.slice(val.span())),
                };
            }
            "state" => {
                state_expr = Some(ctx.slice(val.span()));
            }
            _ => {}
        }
    }
    (relative, replace, state_expr)
}

/// Detects a run-once ref guard inside the effect callback (e.g. `if (didRunRef.current) return; didRunRef.current = true;`),
/// requiring BOTH a conditional read AND a write to the same `ref.current` inside the effect callback (not cleanup).
fn detect_run_once_ref_guard(stmts: &[Statement<'_>], refs: &BTreeSet<String>) -> Option<String> {
    let mut read_in_cond = BTreeSet::new();
    let mut written = BTreeSet::new();
    collect_ref_accesses_in_stmts(stmts, false, &mut read_in_cond, &mut written);
    for name in &read_in_cond {
        if written.contains(name) && (refs.contains(name) || is_ref_like_name(name)) {
            return Some(name.clone());
        }
    }
    None
}

fn is_ref_like_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    lower.contains("ref") || lower.contains("didrun") || lower.contains("hasrun") || lower.contains("once") || lower.contains("ran")
}

fn collect_ref_accesses_in_stmts(
    stmts: &[Statement<'_>],
    in_cond: bool,
    read_in_cond: &mut BTreeSet<String>,
    written: &mut BTreeSet<String>,
) {
    for stmt in stmts {
        match stmt {
            Statement::ReturnStatement(_) => {
                // Cleanup functions do not count as run-once effect guards.
            }
            Statement::IfStatement(ifs) => {
                collect_ref_accesses_in_expr(&ifs.test, true, read_in_cond, written);
                collect_ref_accesses_in_stmt_single(&ifs.consequent, false, read_in_cond, written);
                if let Some(alt) = ifs.alternate.as_ref() {
                    collect_ref_accesses_in_stmt_single(alt, false, read_in_cond, written);
                }
            }
            Statement::ExpressionStatement(es) => {
                collect_ref_accesses_in_expr(&es.expression, in_cond, read_in_cond, written);
            }
            Statement::BlockStatement(block) => {
                collect_ref_accesses_in_stmts(&block.body, in_cond, read_in_cond, written);
            }
            Statement::VariableDeclaration(decl) => {
                for d in &decl.declarations {
                    if let Some(init) = d.init.as_ref() {
                        collect_ref_accesses_in_expr(init, in_cond, read_in_cond, written);
                    }
                }
            }
            _ => {}
        }
    }
}

fn collect_ref_accesses_in_stmt_single(
    stmt: &Statement<'_>,
    in_cond: bool,
    read_in_cond: &mut BTreeSet<String>,
    written: &mut BTreeSet<String>,
) {
    match stmt {
        Statement::BlockStatement(block) => collect_ref_accesses_in_stmts(&block.body, in_cond, read_in_cond, written),
        _ => collect_ref_accesses_in_stmts(std::slice::from_ref(stmt), in_cond, read_in_cond, written),
    }
}

fn collect_ref_accesses_in_expr(expr: &Expression<'_>, in_cond: bool, read_in_cond: &mut BTreeSet<String>, written: &mut BTreeSet<String>) {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::StaticMemberExpression(mem) => {
            if mem.property.name.as_str() == "current"
                && let Expression::Identifier(obj) = unwrap_expr(&mem.object)
                && in_cond
            {
                read_in_cond.insert(obj.name.to_string());
            }
        }
        Expression::AssignmentExpression(assign) => {
            if let Some(ref_name) = assignment_target_ref_current(&assign.left) {
                written.insert(ref_name);
            }
            collect_ref_accesses_in_expr(&assign.right, in_cond, read_in_cond, written);
        }
        Expression::UpdateExpression(upd) => {
            if let oxc_ast::ast::SimpleAssignmentTarget::StaticMemberExpression(mem) = &upd.argument
                && mem.property.name.as_str() == "current"
                && let Expression::Identifier(obj) = unwrap_expr(&mem.object)
            {
                written.insert(obj.name.to_string());
            }
        }
        Expression::UnaryExpression(u) => collect_ref_accesses_in_expr(&u.argument, in_cond, read_in_cond, written),
        Expression::BinaryExpression(b) => {
            collect_ref_accesses_in_expr(&b.left, in_cond, read_in_cond, written);
            collect_ref_accesses_in_expr(&b.right, in_cond, read_in_cond, written);
        }
        Expression::LogicalExpression(l) => {
            collect_ref_accesses_in_expr(&l.left, true, read_in_cond, written);
            collect_ref_accesses_in_expr(&l.right, in_cond, read_in_cond, written);
        }
        Expression::ConditionalExpression(c) => {
            collect_ref_accesses_in_expr(&c.test, true, read_in_cond, written);
            collect_ref_accesses_in_expr(&c.consequent, false, read_in_cond, written);
            collect_ref_accesses_in_expr(&c.alternate, false, read_in_cond, written);
        }
        _ => {}
    }
}

fn assignment_target_ref_current(target: &AssignmentTarget<'_>) -> Option<String> {
    if let AssignmentTarget::StaticMemberExpression(mem) = target
        && mem.property.name.as_str() == "current"
        && let Expression::Identifier(obj) = unwrap_expr(&mem.object)
    {
        return Some(obj.name.to_string());
    }
    None
}

fn detect_cleanup(stmts: &[Statement<'_>], env: &ComponentEnv) -> (bool, bool) {
    for stmt in stmts {
        let Statement::ReturnStatement(ret) = stmt else { continue };
        let Some(arg) = ret.argument.as_ref().map(unwrap_expr) else { continue };
        let cleanup_stmts: Option<&[Statement<'_>]> = match arg {
            Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
                ArrowFunctionBody::FunctionBody(body) => Some(&body.statements),
                other => {
                    if let Some(expr) = other.as_expression() {
                        return (true, expr_is_rollback(expr, env));
                    }
                    None
                }
            },
            Expression::FunctionExpression(func) => func.body.as_deref().map(|b| b.statements.as_slice()),
            _ => None,
        };
        if let Some(c_stmts) = cleanup_stmts {
            let has_rollback = cleanup_contains_rollback(c_stmts, env);
            return (true, has_rollback);
        }
    }
    (false, false)
}

fn cleanup_contains_rollback(stmts: &[Statement<'_>], env: &ComponentEnv) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) if expr_is_rollback(&es.expression, env) => return true,
            Statement::BlockStatement(block) if cleanup_contains_rollback(&block.body, env) => return true,
            Statement::IfStatement(ifs) if cleanup_contains_rollback(std::slice::from_ref(&ifs.consequent), env) => return true,
            _ => {}
        }
    }
    false
}

fn expr_is_rollback(expr: &Expression<'_>, env: &ComponentEnv) -> bool {
    let expr = unwrap_expr(expr);
    if let Expression::CallExpression(call) = expr {
        if match_navigate_callee(&call.callee, env).is_some() {
            return true;
        }
        if let Some(tail) = callee_tail_name(&call.callee)
            && matches!(tail.as_str(), "abort" | "back" | "go" | "cancel" | "clearTimeout")
        {
            return true;
        }
    }
    false
}

fn expr_contains_await(expr: &Expression<'_>) -> bool {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::AwaitExpression(_) => true,
        Expression::CallExpression(call) => {
            expr_contains_await(&call.callee) || call.arguments.iter().any(|a| a.as_expression().is_some_and(expr_contains_await))
        }
        Expression::BinaryExpression(b) => expr_contains_await(&b.left) || expr_contains_await(&b.right),
        Expression::LogicalExpression(l) => expr_contains_await(&l.left) || expr_contains_await(&l.right),
        Expression::ConditionalExpression(c) => {
            expr_contains_await(&c.test) || expr_contains_await(&c.consequent) || expr_contains_await(&c.alternate)
        }
        _ => false,
    }
}

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(a) => expr = &a.expression,
            Expression::TSTypeAssertion(a) => expr = &a.expression,
            Expression::TSNonNullExpression(n) => expr = &n.expression,
            Expression::TSSatisfiesExpression(s) => expr = &s.expression,
            _ => return expr,
        }
    }
}

fn callee_tail_name(callee: &Expression<'_>) -> Option<String> {
    match unwrap_expr(callee) {
        Expression::Identifier(id) => Some(id.name.to_string()),
        Expression::StaticMemberExpression(mem) => Some(mem.property.name.to_string()),
        _ => None,
    }
}

fn binding_ident_name(pat: &BindingPattern<'_>) -> Option<String> {
    match pat {
        BindingPattern::BindingIdentifier(id) => Some(id.name.to_string()),
        BindingPattern::AssignmentPattern(assign) => binding_ident_name(&assign.left),
        _ => None,
    }
}

fn prop_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(String::from),
        _ => None,
    }
}

fn compact_snippet(raw: &str) -> String {
    let trimmed = raw.trim();
    let single: String = trimmed.split_whitespace().collect::<Vec<_>>().join(" ");
    if single.len() <= 140 {
        single
    } else {
        let mut end = 137;
        while !single.is_char_boundary(end) {
            end -= 1;
        }
        format!("{}...", &single[..end])
    }
}
