//! Front-end Oxc AST + template/string assembly + Oxc re-parsing extractor for
//! `namespace-default-substitution`.
//!
//! Extracts module-loader setter emitters (such as `System.register` setter arrays emitted via
//! template/string literals or direct AST calls) without any hardcoded repository, file, or
//! identifier names:
//! - resolves emitted setter parameters, imported binding targets, and all realizable branch
//!   shapes (selected/used-exports branch vs wildcard/enumeration copy-loop branch),
//! - re-parses each assembled setter function body with Oxc (`Parser` + `SemanticBuilder`),
//! - lowers each branch's ordered statement sequence into pure-Rust `SetterOp` values
//!   (`AssignDefault`, `ForInCopy`, `OtherWrite`),
//! - emits soundness blockers (`Unknown`, silent in default CLI) for opaque plugin/string
//!   transforms, custom getters/proxies, shadowed intrinsics, unresolved placeholder bindings,
//!   or unproved register wiring.
//!
//! All Oxc AST/semantic inspection stays strictly inside `src/front/`;
//! `src/study/namespace_default.rs` consumes only the parser-free IR types below.

use crate::front::local::LineIndex;
use crate::model::{FileKind, Program, RepoPath};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, ClassElement, Declaration,
    Expression, ForInStatement, ForOfStatement, ForStatementLeft, IfStatement, LogicalOperator, MethodDefinitionKind, ObjectMethodKind,
    ObjectPropertyKind, PropertyKey, Statement, TemplateLiteral, UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_semantic::{Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];
const MAX_CANDIDATE_FILES: usize = 64;
const MAX_BRANCH_EXPLORATIONS: usize = 16;
const UNRESOLVED_PREFIX: &str = "__sz_unresolved_";
const PROP_PREFIX: &str = "__sz_prop_";
const VAR_PREFIX: &str = "__sz_v_";

// ---------------------------------------------------------------------------
// Public Parser-Free IR (consumed by `src/study/namespace_default.rs`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NamespaceDefaultSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DefaultAssignMode {
    LogicalOr,
    NullishCoalescing,
    InPresenceCheck,
    InverseInPresenceCheck,
    Direct,
}

impl DefaultAssignMode {
    pub const fn label(self) -> &'static str {
        match self {
            Self::LogicalOr => "LogicalOr (mod.default || mod)",
            Self::NullishCoalescing => "NullishCoalescing (mod.default ?? mod)",
            Self::InPresenceCheck => "InPresenceCheck (\"default\" in mod ? mod.default : mod)",
            Self::InverseInPresenceCheck => "InverseInPresenceCheck (!(\"default\" in mod) ? mod : mod.default)",
            Self::Direct => "Direct (mod.default)",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SetterOp {
    AssignDefault { mode: DefaultAssignMode, fallback_is_namespace: bool },
    ForInCopy { skips_default: bool, copies_own_enumerable: bool },
    OtherWrite,
}

impl SetterOp {
    pub fn describe(&self) -> String {
        match self {
            Self::AssignDefault { mode, fallback_is_namespace } => {
                format!("AssignDefault({}, fallback_is_namespace={fallback_is_namespace})", mode.label())
            }
            Self::ForInCopy { skips_default, copies_own_enumerable } => {
                format!("ForInCopy(skips_default={skips_default}, copies_own_enumerable={copies_own_enumerable})")
            }
            Self::OtherWrite => "OtherWrite".to_string(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum BranchKind {
    Selected,
    Enumerate,
}

impl BranchKind {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Selected => "selected",
            Self::Enumerate => "enumerate",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SetterBranchIr {
    pub kind: BranchKind,
    pub label: String,
    pub ops: Vec<SetterOp>,
    pub site: NamespaceDefaultSite,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NamespaceDefaultEmitterIr {
    pub path: String,
    pub name: String,
    pub source_digests: Vec<(String, String)>,
    pub setter_param: String,
    pub branches: Vec<SetterBranchIr>,
    pub sites: Vec<NamespaceDefaultSite>,
    pub unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone, Default)]
pub struct NamespaceDefaultProgramIr {
    pub emitters: Vec<NamespaceDefaultEmitterIr>,
}

// ---------------------------------------------------------------------------
// Public Entry Point
// ---------------------------------------------------------------------------

pub fn extract_program(program: &Program) -> NamespaceDefaultProgramIr {
    let mut out = NamespaceDefaultProgramIr::default();
    let mut parsed_files = 0usize;

    for file in &program.files {
        if parsed_files >= MAX_CANDIDATE_FILES {
            break;
        }
        if !is_candidate_source_path(file.kind, &file.path) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else {
            continue;
        };
        if !might_contain_system_register(text) {
            continue;
        }
        parsed_files += 1;
        extract_file(file.path.as_str(), text, &mut out.emitters);
    }

    out.emitters.sort_by(|a, b| a.path.cmp(&b.path).then_with(|| a.name.cmp(&b.name)));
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
    !s.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn might_contain_system_register(text: &str) -> bool {
    text.contains("System.register") || (text.contains("setters") && text.contains("default"))
}

// ---------------------------------------------------------------------------
// Per-File Extraction
// ---------------------------------------------------------------------------

struct FileContext<'a> {
    path: &'a str,
    text: &'a str,
    lines: &'a LineIndex<'a>,
    digest: &'a str,
    semantic: &'a Semantic<'a>,
}

impl<'a> FileContext<'a> {
    fn site(&self, span: Span, label: impl Into<String>) -> NamespaceDefaultSite {
        let s = self.lines.span(span.start, span.end);
        let excerpt = line_excerpt(self.text, s.line);
        NamespaceDefaultSite { path: self.path.to_string(), line: s.line, column: s.column, label: label.into(), excerpt }
    }
}

struct CallableUnit<'a> {
    display_name: String,
    span: Span,
    param_syms: BTreeSet<SymbolId>,
    body_stmts: &'a [Statement<'a>],
    arrow_expr: Option<&'a Expression<'a>>,
}

fn extract_file(path: &str, text: &str, out: &mut Vec<NamespaceDefaultEmitterIr>) {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return;
    }
    let semantic = SemanticBuilder::new().build(&parsed.program).semantic;
    let lines = LineIndex::new(text);
    let digest = fnv1a_digest(text);
    let ctx = FileContext { path, text, lines: &lines, digest: &digest, semantic: &semantic };

    // 1. Direct AST `System.register(...)` calls at module level or inside functions.
    let mut direct_spans = BTreeSet::new();
    collect_direct_system_register_calls(&ctx, &parsed.program.body, None, &mut direct_spans, out);

    // 2. Generated `System.register(...)` template/string emitters inside callable units.
    let mut units = Vec::new();
    collect_callable_units(&parsed.program.body, None, &mut units);

    for unit in &units {
        if let Some(emitter) = analyze_emitter_unit(&ctx, unit, &direct_spans) {
            out.push(emitter);
        }
    }
}

fn collect_callable_units<'a>(stmts: &'a [Statement<'a>], class_name: Option<&str>, out: &mut Vec<CallableUnit<'a>>) {
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    let name = f.id.as_ref().map_or_else(|| "<anonymous>".to_string(), |id| id.name.to_string());
                    out.push(CallableUnit {
                        display_name: qualify_name(class_name, &name),
                        span: f.span,
                        param_syms: collect_param_symbols(&f.params),
                        body_stmts: &body.statements,
                        arrow_expr: None,
                    });
                }
            }
            Statement::ClassDeclaration(c) => {
                let cname = c.id.as_ref().map(|id| id.name.as_str());
                collect_class_methods(&c.body.body, cname, out);
            }
            Statement::VariableDeclaration(vd) => {
                collect_var_decl_callables(vd, class_name, out);
            }
            Statement::ExportDeclaration(exp) => {
                collect_declaration_callables(&exp.declaration, class_name, out);
            }
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                oxc_ast::ast::ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some(body) = &f.body {
                        let name = f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.to_string());
                        out.push(CallableUnit {
                            display_name: qualify_name(class_name, &name),
                            span: f.span,
                            param_syms: collect_param_symbols(&f.params),
                            body_stmts: &body.statements,
                            arrow_expr: None,
                        });
                    }
                }
                oxc_ast::ast::ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                    let cname = c.id.as_ref().map(|id| id.name.as_str()).or(Some("default"));
                    collect_class_methods(&c.body.body, cname, out);
                }
                _ => {
                    if let Some(expr) = exp.declaration.as_expression() {
                        collect_expr_callable(expr, "default", class_name, out);
                    }
                }
            },
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(assign) = peel_expr(&es.expression) {
                    let lhs_name = assignment_target_display(&assign.left).unwrap_or_else(|| "exports".to_string());
                    collect_expr_callable(&assign.right, &lhs_name, class_name, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_declaration_callables<'a>(decl: &'a Declaration<'a>, class_name: Option<&str>, out: &mut Vec<CallableUnit<'a>>) {
    match decl {
        Declaration::FunctionDeclaration(f) => {
            if let Some(body) = &f.body {
                let name = f.id.as_ref().map_or_else(|| "<anonymous>".to_string(), |id| id.name.to_string());
                out.push(CallableUnit {
                    display_name: qualify_name(class_name, &name),
                    span: f.span,
                    param_syms: collect_param_symbols(&f.params),
                    body_stmts: &body.statements,
                    arrow_expr: None,
                });
            }
        }
        Declaration::ClassDeclaration(c) => {
            let cname = c.id.as_ref().map(|id| id.name.as_str());
            collect_class_methods(&c.body.body, cname, out);
        }
        Declaration::VariableDeclaration(vd) => {
            collect_var_decl_callables(vd, class_name, out);
        }
        _ => {}
    }
}

fn collect_class_methods<'a>(elements: &'a [ClassElement<'a>], class_name: Option<&str>, out: &mut Vec<CallableUnit<'a>>) {
    for el in elements {
        match el {
            ClassElement::MethodDefinition(m) => {
                if m.kind == MethodDefinitionKind::Get {
                    continue;
                }
                if let Some(body) = &m.value.body {
                    let mname = prop_key_name(&m.key).unwrap_or_else(|| "<method>".to_string());
                    out.push(CallableUnit {
                        display_name: qualify_name(class_name, &mname),
                        span: m.span,
                        param_syms: collect_param_symbols(&m.value.params),
                        body_stmts: &body.statements,
                        arrow_expr: None,
                    });
                }
            }
            ClassElement::PropertyDefinition(p) => {
                if let Some(val) = &p.value {
                    let pname = prop_key_name(&p.key).unwrap_or_else(|| "<field>".to_string());
                    collect_expr_callable(val, &pname, class_name, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_var_decl_callables<'a>(vd: &'a VariableDeclaration<'a>, class_name: Option<&str>, out: &mut Vec<CallableUnit<'a>>) {
    for d in &vd.declarations {
        if let Some(init) = &d.init {
            let name = binding_ident_name(&d.id).unwrap_or_else(|| "<var>".to_string());
            collect_expr_callable(init, &name, class_name, out);
        }
    }
}

fn collect_expr_callable<'a>(expr: &'a Expression<'a>, name: &str, class_name: Option<&str>, out: &mut Vec<CallableUnit<'a>>) {
    match peel_expr(expr) {
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                out.push(CallableUnit {
                    display_name: qualify_name(class_name, name),
                    span: f.span,
                    param_syms: collect_param_symbols(&f.params),
                    body_stmts: &body.statements,
                    arrow_expr: None,
                });
            }
        }
        Expression::ArrowFunctionExpression(a) => {
            let (body_stmts, arrow_expr) = arrow_body_parts(&a.body);
            out.push(CallableUnit {
                display_name: qualify_name(class_name, name),
                span: a.span,
                param_syms: collect_param_symbols(&a.params),
                body_stmts,
                arrow_expr,
            });
        }
        Expression::ClassExpression(c) => {
            let cname = c.id.as_ref().map(|id| id.name.as_str()).or(Some(name));
            collect_class_methods(&c.body.body, cname, out);
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop
                    && let Some(k) = prop_key_name(&p.key)
                {
                    collect_expr_callable(&p.value, &k, Some(name), out);
                }
            }
        }
        _ => {}
    }
}

fn arrow_body_parts<'a>(body: &'a ArrowFunctionBody<'a>) -> (&'a [Statement<'a>], Option<&'a Expression<'a>>) {
    match body {
        ArrowFunctionBody::FunctionBody(fb) => (&fb.statements, None),
        other => (&[], other.as_expression()),
    }
}

fn collect_param_symbols(params: &oxc_ast::ast::FormalParameters<'_>) -> BTreeSet<SymbolId> {
    let mut syms = BTreeSet::new();
    for p in &params.items {
        collect_binding_symbols(&p.pattern, &mut syms);
    }
    if let Some(rest) = &params.rest {
        collect_binding_symbols(&rest.rest.argument, &mut syms);
    }
    syms
}

fn collect_binding_symbols(pat: &BindingPattern<'_>, out: &mut BTreeSet<SymbolId>) {
    match pat {
        BindingPattern::BindingIdentifier(id) => {
            if let Some(sym) = id.symbol_id.get() {
                out.insert(sym);
            }
        }
        BindingPattern::ObjectPattern(obj) => {
            for prop in &obj.properties {
                collect_binding_symbols(&prop.value, out);
            }
            if let Some(rest) = &obj.rest {
                collect_binding_symbols(&rest.argument, out);
            }
        }
        BindingPattern::ArrayPattern(arr) => {
            for el in &arr.elements {
                if let Some(bp) = el.as_binding_pattern() {
                    collect_binding_symbols(bp, out);
                }
            }
            if let Some(rest) = &arr.rest {
                collect_binding_symbols(&rest.argument, out);
            }
        }
        BindingPattern::AssignmentPattern(ap) => {
            collect_binding_symbols(&ap.left, out);
        }
    }
}

// ---------------------------------------------------------------------------
// Path A: Direct AST `System.register(...)` Call Extraction
// ---------------------------------------------------------------------------

fn collect_direct_system_register_calls<'a>(
    ctx: &FileContext<'a>,
    stmts: &'a [Statement<'a>],
    owner: Option<&str>,
    seen_spans: &mut BTreeSet<Span>,
    out: &mut Vec<NamespaceDefaultEmitterIr>,
) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                check_direct_register_expr(ctx, &es.expression, owner, seen_spans, out);
            }
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let Some(init) = &d.init {
                        let name = binding_ident_name(&d.id);
                        check_direct_register_expr(ctx, init, name.as_deref().or(owner), seen_spans, out);
                    }
                }
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    check_direct_register_expr(ctx, arg, owner, seen_spans, out);
                }
            }
            Statement::BlockStatement(b) => {
                collect_direct_system_register_calls(ctx, &b.body, owner, seen_spans, out);
            }
            Statement::IfStatement(ifs) => {
                collect_direct_system_register_calls(ctx, std::slice::from_ref(&ifs.consequent), owner, seen_spans, out);
                if let Some(alt) = &ifs.alternate {
                    collect_direct_system_register_calls(ctx, std::slice::from_ref(alt), owner, seen_spans, out);
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    let name = f.id.as_ref().map(|id| id.name.as_str());
                    collect_direct_system_register_calls(ctx, &body.statements, name.or(owner), seen_spans, out);
                }
            }
            Statement::ExportDeclaration(exp) => {
                if let Declaration::FunctionDeclaration(f) = &exp.declaration
                    && let Some(body) = &f.body
                {
                    let name = f.id.as_ref().map(|id| id.name.as_str());
                    collect_direct_system_register_calls(ctx, &body.statements, name.or(owner), seen_spans, out);
                }
            }
            _ => {}
        }
    }
}

fn check_direct_register_expr<'a>(
    ctx: &FileContext<'a>,
    expr: &'a Expression<'a>,
    owner: Option<&str>,
    seen_spans: &mut BTreeSet<Span>,
    out: &mut Vec<NamespaceDefaultEmitterIr>,
) {
    let Expression::CallExpression(call) = peel_expr(expr) else {
        return;
    };
    if !is_system_register_call(call) {
        return;
    }
    let Some(declare_fn) = call.arguments.iter().rev().find_map(|arg| match arg.as_expression().map(peel_expr) {
        Some(Expression::FunctionExpression(f)) => f.body.as_deref().map(|b| b.statements.as_slice()),
        Some(Expression::ArrowFunctionExpression(a)) => match &a.body {
            ArrowFunctionBody::FunctionBody(b) => Some(b.statements.as_slice()),
            _ => None,
        },
        _ => None,
    }) else {
        return;
    };

    let Some(setters_arr) = find_returned_setters_array(declare_fn) else {
        return;
    };
    seen_spans.insert(call.span);

    let mut branches = Vec::new();
    let mut unknown_reasons = Vec::new();
    let mut setter_param = String::new();
    let mut sites = Vec::new();

    if contains_proxy_or_default_getter_in_stmts(declare_fn) {
        unknown_reasons.push("custom getter or Proxy detected inside System.register module".to_string());
    }

    for elem in &setters_arr.elements {
        let Some(expr) = elem.as_expression() else {
            continue;
        };
        let (param_opt, body_stmts, fn_span) = match peel_expr(expr) {
            Expression::FunctionExpression(f) => {
                let p = first_param_name(&f.params);
                let b = f.body.as_deref().map_or(&[][..], |b| b.statements.as_slice());
                (p, b, f.span)
            }
            Expression::ArrowFunctionExpression(a) => {
                let p = first_param_name(&a.params);
                let b = match &a.body {
                    ArrowFunctionBody::FunctionBody(fb) => fb.statements.as_slice(),
                    _ => &[][..],
                };
                (p, b, a.span)
            }
            _ => {
                unknown_reasons.push("non-function setter element in System.register setters array".to_string());
                continue;
            }
        };
        let Some(param_name) = param_opt else {
            continue;
        };
        let lowered = lower_setter_stmts(body_stmts, &param_name, false, Some(ctx.semantic));
        if !lowered.blockers.is_empty() {
            unknown_reasons.extend(lowered.blockers);
            continue;
        }
        if !lowered.ops.iter().any(|op| matches!(op, SetterOp::AssignDefault { fallback_is_namespace: true, .. })) {
            continue;
        }
        if setter_param.is_empty() {
            setter_param = param_name;
        }
        let kind = if lowered.ops.iter().any(|op| matches!(op, SetterOp::ForInCopy { .. })) {
            BranchKind::Enumerate
        } else {
            BranchKind::Selected
        };
        let primary_span = lowered.default_assign_span.unwrap_or(fn_span);
        let site = ctx.site(primary_span, format!("System.register setter ({} branch)", kind.label()));
        sites.push(site.clone());
        branches.push(SetterBranchIr { kind, label: kind.label().to_string(), ops: lowered.ops, site });
    }

    if branches.is_empty() && unknown_reasons.is_empty() {
        return;
    }

    sites.push(ctx.site(call.span, "System.register call"));
    branches.sort_by_key(|b| b.kind);
    dedup_reasons(&mut unknown_reasons);

    out.push(NamespaceDefaultEmitterIr {
        path: ctx.path.to_string(),
        name: owner.unwrap_or("System.register").to_string(),
        source_digests: vec![(ctx.path.to_string(), ctx.digest.to_string())],
        setter_param: if setter_param.is_empty() { "module".to_string() } else { setter_param },
        branches,
        sites,
        unknown_reasons,
    });
}

fn is_system_register_call(call: &CallExpression<'_>) -> bool {
    match peel_expr(&call.callee) {
        Expression::StaticMemberExpression(m) => {
            m.property.name == "register" && matches!(peel_expr(&m.object), Expression::Identifier(id) if id.name == "System")
        }
        _ => false,
    }
}

fn find_returned_setters_array<'a>(stmts: &'a [Statement<'a>]) -> Option<&'a oxc_ast::ast::ArrayExpression<'a>> {
    for stmt in stmts {
        if let Statement::ReturnStatement(ret) = stmt
            && let Some(arg) = &ret.argument
            && let Expression::ObjectExpression(obj) = peel_expr(arg)
        {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop
                    && prop_key_name(&p.key).as_deref() == Some("setters")
                    && let Expression::ArrayExpression(arr) = peel_expr(&p.value)
                {
                    return Some(arr);
                }
            }
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Path B: Generated `System.register` Template / String Emitter Extraction
// ---------------------------------------------------------------------------

struct UnitScan {
    has_system_register: bool,
    system_register_span: Option<Span>,
    has_setters_key: bool,
    setters_span: Option<Span>,
    setters_var_syms: Vec<(SymbolId, Span)>,
    code_var_syms: BTreeSet<SymbolId>,
    setters_var_used_in_register: bool,
    opaque_transform_reason: Option<(String, Span)>,
    custom_getter_or_proxy: Option<(String, Span)>,
    has_default_fallback_template: bool,
}

fn analyze_emitter_unit<'a>(
    ctx: &FileContext<'a>,
    unit: &CallableUnit<'a>,
    direct_spans: &BTreeSet<Span>,
) -> Option<NamespaceDefaultEmitterIr> {
    if direct_spans.iter().any(|s| s.start >= unit.span.start && s.end <= unit.span.end) {
        return None;
    }

    let const_strings = collect_local_const_strings(unit.body_stmts);
    let scan = scan_unit(ctx, unit, &const_strings);

    if !scan.has_system_register && !(scan.has_setters_key && scan.has_default_fallback_template) {
        return None;
    }

    let mut unknown_reasons = Vec::new();
    let mut sites = Vec::new();

    if !scan.has_system_register {
        unknown_reasons.push("setter template is not wired into a System.register emission".to_string());
        if let Some(sp) = scan.setters_span {
            sites.push(ctx.site(sp, "unwired setter template"));
        }
        return Some(NamespaceDefaultEmitterIr {
            path: ctx.path.to_string(),
            name: unit.display_name.clone(),
            source_digests: vec![(ctx.path.to_string(), ctx.digest.to_string())],
            setter_param: String::new(),
            branches: Vec::new(),
            sites,
            unknown_reasons,
        });
    }

    if !scan.setters_var_syms.is_empty() && !scan.setters_var_used_in_register {
        unknown_reasons.push("setter array binding is not proved to flow into System.register emission".to_string());
    }
    if let Some((reason, sp)) = &scan.opaque_transform_reason {
        unknown_reasons.push(reason.clone());
        sites.push(ctx.site(*sp, "opaque transform"));
    }
    if let Some((reason, sp)) = &scan.custom_getter_or_proxy {
        unknown_reasons.push(reason.clone());
        sites.push(ctx.site(*sp, "custom getter or Proxy"));
    }

    let mut branches = Vec::new();
    let mut setter_param = String::new();

    // Sub-strategy B1: instruction-buffer setter builder callbacks (e.g. webpack SystemLibraryPlugin).
    let mut builders = Vec::new();
    find_instruction_buffer_builders(ctx, unit.body_stmts, unit.arrow_expr, &mut builders);
    for builder in &builders {
        extract_builder_branches(ctx, builder, &const_strings, &mut setter_param, &mut branches, &mut unknown_reasons, &mut sites);
    }

    // Sub-strategy B2: direct template/string `System.register` emitters (without push buffer).
    if branches.is_empty() && builders.is_empty() {
        extract_direct_template_branches(ctx, unit, &const_strings, &mut setter_param, &mut branches, &mut unknown_reasons, &mut sites);
    }

    if branches.is_empty() && unknown_reasons.is_empty() {
        return None;
    }

    if let Some(sp) = scan.system_register_span {
        sites.push(ctx.site(sp, "System.register emission"));
    }

    // Ensure primary failing site comes first, then other branch sites, then register site.
    branches.sort_by_key(|b| b.kind);
    dedup_branches(&mut branches);
    dedup_reasons(&mut unknown_reasons);

    let mut ordered_sites = Vec::new();
    for b in &branches {
        ordered_sites.push(b.site.clone());
    }
    for s in sites {
        if !ordered_sites.iter().any(|existing| existing.line == s.line && existing.column == s.column && existing.label == s.label) {
            ordered_sites.push(s);
        }
    }

    Some(NamespaceDefaultEmitterIr {
        path: ctx.path.to_string(),
        name: unit.display_name.clone(),
        source_digests: vec![(ctx.path.to_string(), ctx.digest.to_string())],
        setter_param: if setter_param.is_empty() { "module".to_string() } else { setter_param },
        branches,
        sites: ordered_sites,
        unknown_reasons,
    })
}

fn scan_unit<'a>(ctx: &FileContext<'a>, unit: &CallableUnit<'a>, const_strings: &BTreeMap<SymbolId, String>) -> UnitScan {
    let mut scan = UnitScan {
        has_system_register: false,
        system_register_span: None,
        has_setters_key: false,
        setters_span: None,
        setters_var_syms: Vec::new(),
        code_var_syms: BTreeSet::new(),
        setters_var_used_in_register: false,
        opaque_transform_reason: None,
        custom_getter_or_proxy: None,
        has_default_fallback_template: false,
    };

    // Pass 1: find System.register strings, setters bindings, proxy/getter templates, default fallback strings.
    let mut register_expr_spans: Vec<Span> = Vec::new();
    for stmt in unit.body_stmts {
        scan_stmt_pass1(stmt, ctx, unit, const_strings, &mut scan, &mut register_expr_spans);
    }
    if let Some(expr) = unit.arrow_expr {
        scan_expr_pass1(expr, ctx, unit, const_strings, &mut scan, &mut register_expr_spans);
    }

    // Pass 2: verify setters_var_syms flow into a System.register expression and check opaque transforms.
    let setters_sym_set: BTreeSet<SymbolId> = scan.setters_var_syms.iter().map(|(s, _)| *s).collect();
    let code_sym_set: BTreeSet<SymbolId> = scan.code_var_syms.clone();
    if !setters_sym_set.is_empty() || !code_sym_set.is_empty() {
        for stmt in unit.body_stmts {
            check_wiring_in_stmt(stmt, ctx, unit, &setters_sym_set, &code_sym_set, &mut scan);
        }
        if let Some(expr) = unit.arrow_expr {
            check_wiring_in_expr(expr, ctx, unit, &setters_sym_set, &code_sym_set, &mut scan);
        }
    }
    if setters_sym_set.is_empty() && scan.has_setters_key {
        scan.setters_var_used_in_register = true;
    }

    scan
}

fn scan_stmt_pass1<'a>(
    stmt: &'a Statement<'a>,
    ctx: &FileContext<'a>,
    unit: &CallableUnit<'a>,
    const_strings: &BTreeMap<SymbolId, String>,
    scan: &mut UnitScan,
    register_expr_spans: &mut Vec<Span>,
) {
    match stmt {
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(init) = &d.init {
                    let before_setters = scan.has_setters_key;
                    let before_reg = scan.has_system_register;
                    scan_expr_pass1(init, ctx, unit, const_strings, scan, register_expr_spans);
                    if let BindingPattern::BindingIdentifier(id) = &d.id
                        && let Some(sym) = id.symbol_id.get()
                    {
                        if !before_setters && scan.has_setters_key && !scan.has_system_register && !before_reg {
                            scan.setters_var_syms.push((sym, d.span));
                        }
                        if expr_mentions_setter_text(init) {
                            scan.code_var_syms.insert(sym);
                        }
                    }
                }
            }
        }
        Statement::ReturnStatement(ret) => {
            if let Some(arg) = &ret.argument {
                scan_expr_pass1(arg, ctx, unit, const_strings, scan, register_expr_spans);
            }
        }
        Statement::ExpressionStatement(es) => {
            scan_expr_pass1(&es.expression, ctx, unit, const_strings, scan, register_expr_spans);
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                scan_stmt_pass1(s, ctx, unit, const_strings, scan, register_expr_spans);
            }
        }
        Statement::IfStatement(ifs) => {
            scan_expr_pass1(&ifs.test, ctx, unit, const_strings, scan, register_expr_spans);
            scan_stmt_pass1(&ifs.consequent, ctx, unit, const_strings, scan, register_expr_spans);
            if let Some(alt) = &ifs.alternate {
                scan_stmt_pass1(alt, ctx, unit, const_strings, scan, register_expr_spans);
            }
        }
        Statement::ForOfStatement(f) => {
            scan_stmt_pass1(&f.body, ctx, unit, const_strings, scan, register_expr_spans);
        }
        Statement::ForInStatement(f) => {
            scan_stmt_pass1(&f.body, ctx, unit, const_strings, scan, register_expr_spans);
        }
        Statement::ForStatement(f) => {
            scan_stmt_pass1(&f.body, ctx, unit, const_strings, scan, register_expr_spans);
        }
        Statement::WhileStatement(w) => {
            scan_stmt_pass1(&w.body, ctx, unit, const_strings, scan, register_expr_spans);
        }
        Statement::SwitchStatement(sw) => {
            for case in &sw.cases {
                for s in &case.consequent {
                    scan_stmt_pass1(s, ctx, unit, const_strings, scan, register_expr_spans);
                }
            }
        }
        Statement::TryStatement(tr) => {
            for s in &tr.block.body {
                scan_stmt_pass1(s, ctx, unit, const_strings, scan, register_expr_spans);
            }
            if let Some(h) = &tr.handler {
                for s in &h.body.body {
                    scan_stmt_pass1(s, ctx, unit, const_strings, scan, register_expr_spans);
                }
            }
            if let Some(f) = &tr.finalizer {
                for s in &f.body {
                    scan_stmt_pass1(s, ctx, unit, const_strings, scan, register_expr_spans);
                }
            }
        }
        _ => {}
    }
}

fn scan_expr_pass1<'a>(
    expr: &'a Expression<'a>,
    ctx: &FileContext<'a>,
    unit: &CallableUnit<'a>,
    const_strings: &BTreeMap<SymbolId, String>,
    scan: &mut UnitScan,
    register_expr_spans: &mut Vec<Span>,
) {
    match peel_expr(expr) {
        Expression::StringLiteral(s) => {
            if let Some(val) = s.value.as_str() {
                inspect_raw_template_text(val, s.span, scan, register_expr_spans);
            }
        }
        Expression::TemplateLiteral(tpl) => {
            let joined = tpl.quasis.iter().map(|q| q.value.raw.as_str()).collect::<Vec<_>>().join("");
            inspect_raw_template_text(&joined, tpl.span, scan, register_expr_spans);
            for e in &tpl.expressions {
                scan_expr_pass1(e, ctx, unit, const_strings, scan, register_expr_spans);
            }
        }
        Expression::CallExpression(call) => {
            check_call_for_opaque_transform(call, ctx, unit, scan);
            scan_expr_pass1(&call.callee, ctx, unit, const_strings, scan, register_expr_spans);
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    scan_expr_pass1(e, ctx, unit, const_strings, scan, register_expr_spans);
                }
            }
        }
        Expression::NewExpression(ne) => {
            if matches!(peel_expr(&ne.callee), Expression::Identifier(id) if id.name == "Proxy") && scan.custom_getter_or_proxy.is_none() {
                scan.custom_getter_or_proxy = Some(("Proxy constructor in setter emitter".to_string(), ne.span));
            }
            for arg in &ne.arguments {
                if let Some(e) = arg.as_expression() {
                    scan_expr_pass1(e, ctx, unit, const_strings, scan, register_expr_spans);
                }
            }
        }
        Expression::ArrayExpression(arr) => {
            for el in &arr.elements {
                if let Some(e) = el.as_expression() {
                    scan_expr_pass1(e, ctx, unit, const_strings, scan, register_expr_spans);
                }
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop {
                    scan_expr_pass1(&p.value, ctx, unit, const_strings, scan, register_expr_spans);
                }
            }
        }
        Expression::ConditionalExpression(c) => {
            scan_expr_pass1(&c.test, ctx, unit, const_strings, scan, register_expr_spans);
            scan_expr_pass1(&c.consequent, ctx, unit, const_strings, scan, register_expr_spans);
            scan_expr_pass1(&c.alternate, ctx, unit, const_strings, scan, register_expr_spans);
        }
        Expression::BinaryExpression(b) => {
            scan_expr_pass1(&b.left, ctx, unit, const_strings, scan, register_expr_spans);
            scan_expr_pass1(&b.right, ctx, unit, const_strings, scan, register_expr_spans);
        }
        Expression::LogicalExpression(l) => {
            scan_expr_pass1(&l.left, ctx, unit, const_strings, scan, register_expr_spans);
            scan_expr_pass1(&l.right, ctx, unit, const_strings, scan, register_expr_spans);
        }
        Expression::AssignmentExpression(a) => {
            scan_expr_pass1(&a.right, ctx, unit, const_strings, scan, register_expr_spans);
        }
        Expression::StaticMemberExpression(m) => {
            scan_expr_pass1(&m.object, ctx, unit, const_strings, scan, register_expr_spans);
        }
        Expression::ComputedMemberExpression(m) => {
            scan_expr_pass1(&m.object, ctx, unit, const_strings, scan, register_expr_spans);
            scan_expr_pass1(&m.expression, ctx, unit, const_strings, scan, register_expr_spans);
        }
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(fb) => {
                for s in &fb.statements {
                    scan_stmt_pass1(s, ctx, unit, const_strings, scan, register_expr_spans);
                }
            }
            other => {
                if let Some(e) = other.as_expression() {
                    scan_expr_pass1(e, ctx, unit, const_strings, scan, register_expr_spans);
                }
            }
        },
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                for s in &body.statements {
                    scan_stmt_pass1(s, ctx, unit, const_strings, scan, register_expr_spans);
                }
            }
        }
        _ => {}
    }
}

fn inspect_raw_template_text(raw: &str, span: Span, scan: &mut UnitScan, register_expr_spans: &mut Vec<Span>) {
    if raw.contains("System.register(") {
        scan.has_system_register = true;
        if scan.system_register_span.is_none() {
            scan.system_register_span = Some(span);
        }
        register_expr_spans.push(span);
    }
    if raw.contains("setters:") || raw.contains("setters :") {
        scan.has_setters_key = true;
        if scan.setters_span.is_none() {
            scan.setters_span = Some(span);
        }
    }
    if raw.contains("default") && (raw.contains("||") || raw.contains("??") || raw.contains(" in ")) {
        scan.has_default_fallback_template = true;
    }
    if scan.custom_getter_or_proxy.is_none() && contains_proxy_or_default_getter_in_source(raw) {
        scan.custom_getter_or_proxy = Some(("custom getter or Proxy in generated setter code".to_string(), span));
    }
}

fn check_call_for_opaque_transform<'a>(call: &'a CallExpression<'a>, ctx: &FileContext<'a>, unit: &CallableUnit<'a>, scan: &mut UnitScan) {
    if scan.opaque_transform_reason.is_some() {
        return;
    }
    match peel_expr(&call.callee) {
        Expression::StaticMemberExpression(m) => {
            let method = m.property.name.as_str();
            if matches!(method, "replace" | "replaceAll") && expr_mentions_setter_text(&m.object) {
                scan.opaque_transform_reason =
                    Some((format!("opaque string `{method}()` transform applied to generated setter code"), call.span));
            } else if matches!(method, "call" | "apply")
                && call.arguments.iter().any(|a| a.as_expression().is_some_and(expr_mentions_setter_text))
            {
                scan.opaque_transform_reason =
                    Some(("opaque plugin/hook transform applied to generated setter code".to_string(), call.span));
            }
        }
        Expression::Identifier(id) => {
            // Only flag direct callback parameter calls on non-array assembled strings/templates
            // (e.g. `transform(setterTemplate)`), not line-array join/indent helpers like `joinBlock([...])`.
            if let Some(sym) = ctx.semantic.scoping().get_reference(id.reference_id()).symbol_id()
                && unit.param_syms.contains(&sym)
                && call.arguments.iter().any(|a| {
                    a.as_expression().is_some_and(|e| {
                        matches!(peel_expr(e), Expression::TemplateLiteral(_) | Expression::StringLiteral(_))
                            && expr_mentions_setter_text(e)
                    })
                })
            {
                scan.opaque_transform_reason =
                    Some((format!("opaque callback parameter `{}` transforms generated setter code", id.name), call.span));
            }
        }
        _ => {}
    }
}

fn expr_mentions_setter_text(expr: &Expression<'_>) -> bool {
    match peel_expr(expr) {
        Expression::StringLiteral(s) => {
            s.value.contains("System.register(")
                || s.value.contains("setters:")
                || s.value.contains("function(")
                || s.value.contains("default")
        }
        Expression::TemplateLiteral(tpl) => tpl.quasis.iter().any(|q| {
            let r = q.value.raw.as_str();
            r.contains("System.register(") || r.contains("setters:") || r.contains("function(") || r.contains("default")
        }),
        Expression::CallExpression(c) => {
            expr_mentions_setter_text(&c.callee) || c.arguments.iter().any(|a| a.as_expression().is_some_and(expr_mentions_setter_text))
        }
        Expression::ArrayExpression(arr) => arr.elements.iter().any(|e| e.as_expression().is_some_and(expr_mentions_setter_text)),
        Expression::BinaryExpression(b) => expr_mentions_setter_text(&b.left) || expr_mentions_setter_text(&b.right),
        Expression::ConditionalExpression(c) => expr_mentions_setter_text(&c.consequent) || expr_mentions_setter_text(&c.alternate),
        _ => false,
    }
}

fn check_wiring_in_stmt<'a>(
    stmt: &'a Statement<'a>,
    ctx: &FileContext<'a>,
    unit: &CallableUnit<'a>,
    setters_syms: &BTreeSet<SymbolId>,
    code_syms: &BTreeSet<SymbolId>,
    scan: &mut UnitScan,
) {
    match stmt {
        Statement::ReturnStatement(ret) => {
            if let Some(arg) = &ret.argument {
                check_wiring_in_expr(arg, ctx, unit, setters_syms, code_syms, scan);
            }
        }
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(init) = &d.init {
                    check_wiring_in_expr(init, ctx, unit, setters_syms, code_syms, scan);
                }
            }
        }
        Statement::ExpressionStatement(es) => {
            check_wiring_in_expr(&es.expression, ctx, unit, setters_syms, code_syms, scan);
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                check_wiring_in_stmt(s, ctx, unit, setters_syms, code_syms, scan);
            }
        }
        Statement::IfStatement(ifs) => {
            check_wiring_in_stmt(&ifs.consequent, ctx, unit, setters_syms, code_syms, scan);
            if let Some(alt) = &ifs.alternate {
                check_wiring_in_stmt(alt, ctx, unit, setters_syms, code_syms, scan);
            }
        }
        _ => {}
    }
}

fn check_wiring_in_expr<'a>(
    expr: &'a Expression<'a>,
    ctx: &FileContext<'a>,
    unit: &CallableUnit<'a>,
    setters_syms: &BTreeSet<SymbolId>,
    code_syms: &BTreeSet<SymbolId>,
    scan: &mut UnitScan,
) {
    if !setters_syms.is_empty()
        && expr_contains_system_register_literal(expr)
        && expr_references_any_symbol(expr, ctx.semantic, setters_syms)
    {
        scan.setters_var_used_in_register = true;
    }
    // Check opaque transform directly on a `setters` or `System.register` code variable.
    if scan.opaque_transform_reason.is_none() {
        check_opaque_on_symbols(expr, ctx, unit, code_syms, &mut scan.opaque_transform_reason);
    }
}

fn check_opaque_on_symbols<'a>(
    expr: &'a Expression<'a>,
    ctx: &FileContext<'a>,
    unit: &CallableUnit<'a>,
    target_syms: &BTreeSet<SymbolId>,
    reason: &mut Option<(String, Span)>,
) {
    if reason.is_some() {
        return;
    }
    match peel_expr(expr) {
        Expression::CallExpression(call) => {
            match peel_expr(&call.callee) {
                Expression::StaticMemberExpression(m) => {
                    let method = m.property.name.as_str();
                    if matches!(method, "replace" | "replaceAll") && expr_references_any_symbol(&m.object, ctx.semantic, target_syms) {
                        *reason = Some((format!("opaque string `{method}()` transform applied to setter variable"), call.span));
                        return;
                    }
                    if matches!(method, "call" | "apply")
                        && call
                            .arguments
                            .iter()
                            .any(|a| a.as_expression().is_some_and(|e| expr_references_any_symbol(e, ctx.semantic, target_syms)))
                    {
                        *reason = Some(("opaque plugin/hook transform applied to setter variable".to_string(), call.span));
                        return;
                    }
                }
                Expression::Identifier(id) => {
                    // Direct callback parameter call on a code/setter variable (e.g. `transform(code)`),
                    // excluding array-join/indent helpers like `indentBlock([setterBlock, ...])`.
                    if let Some(sym) = ctx.semantic.scoping().get_reference(id.reference_id()).symbol_id()
                        && unit.param_syms.contains(&sym)
                        && call.arguments.iter().any(|a| {
                            a.as_expression().is_some_and(|e| {
                                matches!(peel_expr(e), Expression::Identifier(arg_id) if ctx.semantic.scoping().get_reference(arg_id.reference_id()).symbol_id().is_some_and(|s| target_syms.contains(&s)))
                            })
                        })
                    {
                        *reason = Some((format!("opaque callback parameter `{}` transforms setter code", id.name), call.span));
                        return;
                    }
                }
                _ => {}
            }
            check_opaque_on_symbols(&call.callee, ctx, unit, target_syms, reason);
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    check_opaque_on_symbols(e, ctx, unit, target_syms, reason);
                }
            }
        }
        Expression::NewExpression(ne) => {
            for arg in &ne.arguments {
                if let Some(e) = arg.as_expression() {
                    check_opaque_on_symbols(e, ctx, unit, target_syms, reason);
                }
            }
        }
        Expression::ArrayExpression(arr) => {
            for el in &arr.elements {
                if let Some(e) = el.as_expression() {
                    check_opaque_on_symbols(e, ctx, unit, target_syms, reason);
                }
            }
        }
        Expression::TemplateLiteral(tpl) => {
            for e in &tpl.expressions {
                check_opaque_on_symbols(e, ctx, unit, target_syms, reason);
            }
        }
        Expression::BinaryExpression(b) => {
            check_opaque_on_symbols(&b.left, ctx, unit, target_syms, reason);
            check_opaque_on_symbols(&b.right, ctx, unit, target_syms, reason);
        }
        Expression::AssignmentExpression(a) => {
            check_opaque_on_symbols(&a.right, ctx, unit, target_syms, reason);
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Sub-Strategy B1: Instruction-Buffer Setter Builder (e.g. webpack)
// ---------------------------------------------------------------------------

struct InstructionBufferBuilder<'a> {
    body_stmts: &'a [Statement<'a>],
    ins_sym: SymbolId,
    handled_syms: BTreeSet<SymbolId>,
    setter_header_template: String,
    wrapper_span: Span,
    opaque_transform: Option<(String, Span)>,
}

fn find_instruction_buffer_builders<'a>(
    ctx: &FileContext<'a>,
    stmts: &'a [Statement<'a>],
    arrow_expr: Option<&'a Expression<'a>>,
    out: &mut Vec<InstructionBufferBuilder<'a>>,
) {
    if let Some(b) = try_match_builder_block(ctx, stmts) {
        out.push(b);
    }
    for stmt in stmts {
        visit_stmt_for_builders(ctx, stmt, out);
    }
    if let Some(expr) = arrow_expr {
        visit_expr_for_builders(ctx, expr, out);
    }
}

fn visit_stmt_for_builders<'a>(ctx: &FileContext<'a>, stmt: &'a Statement<'a>, out: &mut Vec<InstructionBufferBuilder<'a>>) {
    match stmt {
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(init) = &d.init {
                    visit_expr_for_builders(ctx, init, out);
                }
            }
        }
        Statement::ReturnStatement(ret) => {
            if let Some(arg) = &ret.argument {
                visit_expr_for_builders(ctx, arg, out);
            }
        }
        Statement::ExpressionStatement(es) => visit_expr_for_builders(ctx, &es.expression, out),
        Statement::BlockStatement(b) => {
            for s in &b.body {
                visit_stmt_for_builders(ctx, s, out);
            }
        }
        Statement::IfStatement(ifs) => {
            visit_expr_for_builders(ctx, &ifs.test, out);
            visit_stmt_for_builders(ctx, &ifs.consequent, out);
            if let Some(alt) = &ifs.alternate {
                visit_stmt_for_builders(ctx, alt, out);
            }
        }
        Statement::ForOfStatement(f) => visit_stmt_for_builders(ctx, &f.body, out),
        Statement::ForInStatement(f) => visit_stmt_for_builders(ctx, &f.body, out),
        Statement::ForStatement(f) => visit_stmt_for_builders(ctx, &f.body, out),
        Statement::WhileStatement(w) => visit_stmt_for_builders(ctx, &w.body, out),
        _ => {}
    }
}

fn visit_expr_for_builders<'a>(ctx: &FileContext<'a>, expr: &'a Expression<'a>, out: &mut Vec<InstructionBufferBuilder<'a>>) {
    match peel_expr(expr) {
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(fb) => {
                if let Some(b) = try_match_builder_block(ctx, &fb.statements) {
                    out.push(b);
                }
                for s in &fb.statements {
                    visit_stmt_for_builders(ctx, s, out);
                }
            }
            other => {
                if let Some(e) = other.as_expression() {
                    visit_expr_for_builders(ctx, e, out);
                }
            }
        },
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                if let Some(b) = try_match_builder_block(ctx, &body.statements) {
                    out.push(b);
                }
                for s in &body.statements {
                    visit_stmt_for_builders(ctx, s, out);
                }
            }
        }
        Expression::CallExpression(c) => {
            visit_expr_for_builders(ctx, &c.callee, out);
            for arg in &c.arguments {
                if let Some(e) = arg.as_expression() {
                    visit_expr_for_builders(ctx, e, out);
                }
            }
        }
        Expression::NewExpression(ne) => {
            for arg in &ne.arguments {
                if let Some(e) = arg.as_expression() {
                    visit_expr_for_builders(ctx, e, out);
                }
            }
        }
        Expression::ArrayExpression(arr) => {
            for el in &arr.elements {
                if let Some(e) = el.as_expression() {
                    visit_expr_for_builders(ctx, e, out);
                }
            }
        }
        Expression::ConditionalExpression(c) => {
            visit_expr_for_builders(ctx, &c.test, out);
            visit_expr_for_builders(ctx, &c.consequent, out);
            visit_expr_for_builders(ctx, &c.alternate, out);
        }
        Expression::TemplateLiteral(tpl) => {
            for e in &tpl.expressions {
                visit_expr_for_builders(ctx, e, out);
            }
        }
        Expression::BinaryExpression(b) => {
            visit_expr_for_builders(ctx, &b.left, out);
            visit_expr_for_builders(ctx, &b.right, out);
        }
        Expression::StaticMemberExpression(m) => visit_expr_for_builders(ctx, &m.object, out),
        Expression::ComputedMemberExpression(m) => {
            visit_expr_for_builders(ctx, &m.object, out);
            visit_expr_for_builders(ctx, &m.expression, out);
        }
        _ => {}
    }
}

fn try_match_builder_block<'a>(ctx: &FileContext<'a>, stmts: &'a [Statement<'a>]) -> Option<InstructionBufferBuilder<'a>> {
    // Collect local `const <arr> = []` arrays declared directly in this block.
    let mut empty_arrays: Vec<SymbolId> = Vec::new();
    for stmt in stmts {
        if let Statement::VariableDeclaration(vd) = stmt {
            for d in &vd.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(sym) = id.symbol_id.get()
                    && let Some(init) = &d.init
                    && matches!(peel_expr(init), Expression::ArrayExpression(arr) if arr.elements.is_empty())
                {
                    empty_arrays.push(sym);
                }
            }
        }
    }
    if empty_arrays.is_empty() {
        return None;
    }

    // Find a return statement (or push to outer setters array) wrapping one of those arrays inside
    // a JS function header like `"function(module) {" ... ins ... "}"` or `` `function(m) { ${ins.join(...)} }` ``.
    let mut found: Option<(SymbolId, String, Span)> = None;
    for stmt in stmts {
        match stmt {
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument
                    && let Some((ins_sym, header)) = match_setter_wrapper_expr(ctx, arg, &empty_arrays)
                {
                    found = Some((ins_sym, header, ret.span));
                    break;
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::CallExpression(call) = peel_expr(&es.expression)
                    && matches!(peel_expr(&call.callee), Expression::StaticMemberExpression(m) if m.property.name == "push")
                    && let Some(arg) = call.arguments.first().and_then(|a| a.as_expression())
                    && let Some((ins_sym, header)) = match_setter_wrapper_expr(ctx, arg, &empty_arrays)
                {
                    found = Some((ins_sym, header, call.span));
                    break;
                }
            }
            _ => {}
        }
    }
    let (ins_sym, setter_header_template, wrapper_span) = found?;

    let handled_syms: BTreeSet<SymbolId> = empty_arrays.into_iter().filter(|s| *s != ins_sym).collect();

    // Check for opaque `.replace()` / `.replaceAll()` on `ins_sym` or wrapped result.
    let mut opaque_transform = None;
    let ins_set = BTreeSet::from([ins_sym]);
    for stmt in stmts {
        if opaque_transform.is_none() {
            find_opaque_on_ins_stmt(stmt, ctx, &ins_set, &mut opaque_transform);
        }
    }

    Some(InstructionBufferBuilder { body_stmts: stmts, ins_sym, handled_syms, setter_header_template, wrapper_span, opaque_transform })
}

fn find_opaque_on_ins_stmt<'a>(
    stmt: &'a Statement<'a>,
    ctx: &FileContext<'a>,
    ins_set: &BTreeSet<SymbolId>,
    reason: &mut Option<(String, Span)>,
) {
    match stmt {
        Statement::ReturnStatement(ret) => {
            if let Some(arg) = &ret.argument {
                find_opaque_on_ins_expr(arg, ctx, ins_set, reason);
            }
        }
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(init) = &d.init {
                    find_opaque_on_ins_expr(init, ctx, ins_set, reason);
                }
            }
        }
        Statement::ExpressionStatement(es) => find_opaque_on_ins_expr(&es.expression, ctx, ins_set, reason),
        Statement::BlockStatement(b) => {
            for s in &b.body {
                find_opaque_on_ins_stmt(s, ctx, ins_set, reason);
            }
        }
        _ => {}
    }
}

fn find_opaque_on_ins_expr<'a>(
    expr: &'a Expression<'a>,
    ctx: &FileContext<'a>,
    ins_set: &BTreeSet<SymbolId>,
    reason: &mut Option<(String, Span)>,
) {
    if reason.is_some() {
        return;
    }
    match peel_expr(expr) {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = peel_expr(&call.callee) {
                let method = m.property.name.as_str();
                if matches!(method, "replace" | "replaceAll") && expr_references_any_symbol(&m.object, ctx.semantic, ins_set) {
                    *reason = Some((format!("opaque string `{method}()` transform applied to setter instructions"), call.span));
                    return;
                }
            }
            find_opaque_on_ins_expr(&call.callee, ctx, ins_set, reason);
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    find_opaque_on_ins_expr(e, ctx, ins_set, reason);
                }
            }
        }
        Expression::ArrayExpression(arr) => {
            for el in &arr.elements {
                if let Some(e) = el.as_expression() {
                    find_opaque_on_ins_expr(e, ctx, ins_set, reason);
                }
            }
        }
        Expression::TemplateLiteral(tpl) => {
            for e in &tpl.expressions {
                find_opaque_on_ins_expr(e, ctx, ins_set, reason);
            }
        }
        Expression::BinaryExpression(b) => {
            find_opaque_on_ins_expr(&b.left, ctx, ins_set, reason);
            find_opaque_on_ins_expr(&b.right, ctx, ins_set, reason);
        }
        _ => {}
    }
}

fn match_setter_wrapper_expr<'a>(ctx: &FileContext<'a>, expr: &'a Expression<'a>, empty_arrays: &[SymbolId]) -> Option<(SymbolId, String)> {
    let mut parts = Vec::new();
    let mut referenced_arr: Option<SymbolId> = None;
    let arr_set: BTreeSet<SymbolId> = empty_arrays.iter().copied().collect();
    collect_wrapper_parts(ctx, expr, &arr_set, &mut parts, &mut referenced_arr);
    let ins_sym = referenced_arr?;
    let combined = parts.join("\n");
    if combined.contains("function(") || combined.contains("function (") || combined.contains("=>") {
        Some((ins_sym, combined))
    } else {
        None
    }
}

fn collect_wrapper_parts<'a>(
    ctx: &FileContext<'a>,
    expr: &'a Expression<'a>,
    arr_set: &BTreeSet<SymbolId>,
    parts: &mut Vec<String>,
    referenced_arr: &mut Option<SymbolId>,
) {
    match peel_expr(expr) {
        Expression::StringLiteral(s) => {
            if let Some(val) = s.value.as_str() {
                parts.push(val.to_string());
            }
        }
        Expression::TemplateLiteral(tpl) => {
            let mut s = String::new();
            for (i, q) in tpl.quasis.iter().enumerate() {
                s.push_str(q.value.raw.as_str());
                if let Some(e) = tpl.expressions.get(i) {
                    if let Some(sym) = expr_direct_or_join_symbol(e, ctx.semantic, arr_set) {
                        *referenced_arr = Some(sym);
                    } else if let Some(lit) = eval_const_string_expr(e, ctx.semantic, &BTreeMap::new()) {
                        s.push_str(&lit);
                    } else {
                        s.push_str("__sz_param__");
                    }
                }
            }
            parts.push(s);
        }
        Expression::ArrayExpression(arr) => {
            for el in &arr.elements {
                if let Some(e) = el.as_expression() {
                    collect_wrapper_parts(ctx, e, arr_set, parts, referenced_arr);
                }
            }
        }
        Expression::CallExpression(call) => {
            if let Some(sym) = expr_direct_or_join_symbol(expr, ctx.semantic, arr_set) {
                *referenced_arr = Some(sym);
                return;
            }
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_wrapper_parts(ctx, e, arr_set, parts, referenced_arr);
                }
            }
        }
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            collect_wrapper_parts(ctx, &b.left, arr_set, parts, referenced_arr);
            collect_wrapper_parts(ctx, &b.right, arr_set, parts, referenced_arr);
        }
        Expression::Identifier(id) => {
            if let Some(sym) = ctx.semantic.scoping().get_reference(id.reference_id()).symbol_id()
                && arr_set.contains(&sym)
            {
                *referenced_arr = Some(sym);
            }
        }
        _ => {}
    }
}

fn expr_direct_or_join_symbol(expr: &Expression<'_>, semantic: &Semantic<'_>, arr_set: &BTreeSet<SymbolId>) -> Option<SymbolId> {
    match peel_expr(expr) {
        Expression::Identifier(id) => {
            let sym = semantic.scoping().get_reference(id.reference_id()).symbol_id()?;
            arr_set.contains(&sym).then_some(sym)
        }
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(m) = peel_expr(&call.callee)
                && m.property.name == "join"
                && let Some(sym) = expr_direct_or_join_symbol(&m.object, semantic, arr_set)
            {
                return Some(sym);
            }
            if call.arguments.len() == 1
                && let Some(arg) = call.arguments[0].as_expression()
            {
                return expr_direct_or_join_symbol(arg, semantic, arr_set);
            }
            None
        }
        _ => None,
    }
}

/// Parses the assembled setter wrapper string (e.g. `"function(module) {\n}"`) with Oxc to recover
/// the formal parameter identifier name.
fn parse_setter_param_with_oxc(wrapper_src: &str) -> Option<String> {
    let wrapped = format!("({wrapper_src})");
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, &wrapped, SourceType::mjs()).parse();
    if !parsed.diagnostics.is_empty() {
        return None;
    }
    let Statement::ExpressionStatement(es) = parsed.program.body.first()? else {
        return None;
    };
    let name = match peel_expr(&es.expression) {
        Expression::FunctionExpression(f) => first_param_name(&f.params)?,
        Expression::ArrowFunctionExpression(a) => first_param_name(&a.params)?,
        _ => return None,
    };
    if name.starts_with("__sz_") { None } else { Some(name) }
}

fn extract_builder_branches<'a>(
    ctx: &FileContext<'a>,
    builder: &InstructionBufferBuilder<'a>,
    const_strings: &BTreeMap<SymbolId, String>,
    setter_param_out: &mut String,
    branches_out: &mut Vec<SetterBranchIr>,
    unknown_reasons: &mut Vec<String>,
    sites: &mut Vec<NamespaceDefaultSite>,
) {
    if let Some((reason, sp)) = &builder.opaque_transform {
        unknown_reasons.push(reason.clone());
        sites.push(ctx.site(*sp, "opaque transform on setter instructions"));
        return;
    }

    let Some(setter_param) = parse_setter_param_with_oxc(&builder.setter_header_template) else {
        unknown_reasons.push("could not resolve generated setter function parameter via Oxc parse".to_string());
        sites.push(ctx.site(builder.wrapper_span, "unparsed setter wrapper"));
        return;
    };
    if setter_param_out.is_empty() {
        *setter_param_out = setter_param.clone();
    }

    // Collect local boolean flag variables declared in this builder that gate `instructions.push`.
    let flag_syms = collect_branch_flag_symbols(ctx, builder.body_stmts, builder.ins_sym);
    let mut local_consts = const_strings.clone();
    local_consts.extend(collect_local_const_strings(builder.body_stmts));

    // Explore boolean valuations of up to 2 primary flag variables (4 combinations max, <= MAX_BRANCH_EXPLORATIONS).
    let active_flags: Vec<SymbolId> = flag_syms.into_iter().take(2).collect();
    let num_configs = 1usize << active_flags.len();

    for mask in 0..num_configs.min(MAX_BRANCH_EXPLORATIONS) {
        let mut flag_vals = BTreeMap::new();
        for (bit, &sym) in active_flags.iter().enumerate() {
            // Try `true` first (bit inverted) so selected (`otherUnused = true`) runs before enumerate (`otherUnused = false`).
            flag_vals.insert(sym, ((mask >> bit) & 1) == 0);
        }

        let mut env = SymbolicBuilderEnv {
            ctx,
            ins_sym: builder.ins_sym,
            handled_syms: &builder.handled_syms,
            flag_vals: &flag_vals,
            const_strings: &local_consts,
            handled_len: 0,
            handled_has_default: false,
            emitted: Vec::new(),
            prop_counter: 0,
            str_counter: 0,
            unresolved_counter: 0,
        };
        env.exec_stmts(builder.body_stmts, None);

        if env.emitted.is_empty() {
            continue;
        }

        let assembled_body: String = env.emitted.iter().map(|(code, _)| code.as_str()).collect::<Vec<_>>().join("\n");
        let assembled_fn = format!("(function({setter_param}) {{\n{assembled_body}\n}})");

        let lowered = parse_and_lower_generated_setter(&assembled_fn, &setter_param, env.handled_has_default);
        if !lowered.blockers.is_empty() {
            unknown_reasons.extend(lowered.blockers);
            let sp = env.emitted.first().map_or(builder.wrapper_span, |(_, s)| *s);
            sites.push(ctx.site(sp, "soundness blocker in generated setter"));
            continue;
        }

        if !lowered.ops.iter().any(|op| matches!(op, SetterOp::AssignDefault { fallback_is_namespace: true, .. })) {
            continue;
        }

        let kind = if lowered.ops.iter().any(|op| matches!(op, SetterOp::ForInCopy { .. })) {
            BranchKind::Enumerate
        } else {
            BranchKind::Selected
        };

        // Pick the exact source span of the emitted statement that produced the AssignDefault op.
        let primary_span = lowered
            .default_assign_stmt_idx
            .and_then(|idx| env.emitted.get(idx))
            .or_else(|| env.emitted.first())
            .map_or(builder.wrapper_span, |(_, sp)| *sp);
        let site = ctx.site(primary_span, format!("generated setter default assignment ({} branch)", kind.label()));

        branches_out.push(SetterBranchIr { kind, label: kind.label().to_string(), ops: lowered.ops, site });
    }
}

fn collect_branch_flag_symbols<'a>(ctx: &FileContext<'a>, stmts: &'a [Statement<'a>], ins_sym: SymbolId) -> Vec<SymbolId> {
    // 1. Collect all local variables declared in this block (excluding ins_sym and empty arrays).
    let mut candidate_bool_syms = BTreeSet::new();
    for stmt in stmts {
        if let Statement::VariableDeclaration(vd) = stmt {
            for d in &vd.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(sym) = id.symbol_id.get()
                    && sym != ins_sym
                    && d.init.as_ref().is_some_and(|e| !matches!(peel_expr(e), Expression::ArrayExpression(_)))
                {
                    candidate_bool_syms.insert(sym);
                }
            }
        }
    }

    // 2. Find which candidate symbols appear inside `if (...)` test conditions that gate `ins_sym.push(...)`.
    let mut used_in_ifs = Vec::new();
    let mut seen = BTreeSet::new();
    collect_if_gating_flags(ctx, stmts, ins_sym, &candidate_bool_syms, &mut seen, &mut used_in_ifs);
    used_in_ifs
}

fn collect_if_gating_flags<'a>(
    ctx: &FileContext<'a>,
    stmts: &'a [Statement<'a>],
    ins_sym: SymbolId,
    candidates: &BTreeSet<SymbolId>,
    seen: &mut BTreeSet<SymbolId>,
    out: &mut Vec<SymbolId>,
) {
    for stmt in stmts {
        match stmt {
            Statement::IfStatement(ifs) => {
                let mut test_syms = Vec::new();
                collect_direct_flag_idents(&ifs.test, ctx.semantic, candidates, &mut test_syms);
                if stmt_pushes_to_symbol(&ifs.consequent, ctx.semantic, ins_sym)
                    || ifs.alternate.as_ref().is_some_and(|a| stmt_pushes_to_symbol(a, ctx.semantic, ins_sym))
                {
                    for sym in test_syms {
                        if seen.insert(sym) {
                            out.push(sym);
                        }
                    }
                }
                collect_if_gating_flags(ctx, std::slice::from_ref(&ifs.consequent), ins_sym, candidates, seen, out);
                if let Some(alt) = &ifs.alternate {
                    collect_if_gating_flags(ctx, std::slice::from_ref(alt), ins_sym, candidates, seen, out);
                }
            }
            Statement::BlockStatement(b) => collect_if_gating_flags(ctx, &b.body, ins_sym, candidates, seen, out),
            Statement::ForOfStatement(f) => {
                collect_if_gating_flags(ctx, std::slice::from_ref(&f.body), ins_sym, candidates, seen, out);
            }
            Statement::ForInStatement(f) => {
                collect_if_gating_flags(ctx, std::slice::from_ref(&f.body), ins_sym, candidates, seen, out);
            }
            Statement::ForStatement(f) => {
                collect_if_gating_flags(ctx, std::slice::from_ref(&f.body), ins_sym, candidates, seen, out);
            }
            _ => {}
        }
    }
}

fn collect_direct_flag_idents(expr: &Expression<'_>, semantic: &Semantic<'_>, candidates: &BTreeSet<SymbolId>, out: &mut Vec<SymbolId>) {
    match peel_expr(expr) {
        Expression::Identifier(id) => {
            if let Some(sym) = semantic.scoping().get_reference(id.reference_id()).symbol_id()
                && candidates.contains(&sym)
            {
                out.push(sym);
            }
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            collect_direct_flag_idents(&u.argument, semantic, candidates, out);
        }
        Expression::LogicalExpression(l) => {
            collect_direct_flag_idents(&l.left, semantic, candidates, out);
            collect_direct_flag_idents(&l.right, semantic, candidates, out);
        }
        _ => {}
    }
}

fn stmt_pushes_to_symbol(stmt: &Statement<'_>, semantic: &Semantic<'_>, target: SymbolId) -> bool {
    match stmt {
        Statement::ExpressionStatement(es) => match peel_expr(&es.expression) {
            Expression::CallExpression(c) => is_push_on_symbol(c, semantic, target),
            _ => false,
        },
        Statement::BlockStatement(b) => b.body.iter().any(|s| stmt_pushes_to_symbol(s, semantic, target)),
        Statement::IfStatement(ifs) => {
            stmt_pushes_to_symbol(&ifs.consequent, semantic, target)
                || ifs.alternate.as_ref().is_some_and(|a| stmt_pushes_to_symbol(a, semantic, target))
        }
        Statement::ForOfStatement(f) => stmt_pushes_to_symbol(&f.body, semantic, target),
        Statement::ForInStatement(f) => stmt_pushes_to_symbol(&f.body, semantic, target),
        Statement::ForStatement(f) => stmt_pushes_to_symbol(&f.body, semantic, target),
        _ => false,
    }
}

fn is_push_on_symbol(call: &CallExpression<'_>, semantic: &Semantic<'_>, target: SymbolId) -> bool {
    if let Expression::StaticMemberExpression(m) = peel_expr(&call.callee)
        && m.property.name == "push"
        && let Expression::Identifier(id) = peel_expr(&m.object)
    {
        return semantic.scoping().get_reference(id.reference_id()).symbol_id() == Some(target);
    }
    false
}

struct LoopContext {
    iter_sym: Option<SymbolId>,
    used_sym: Option<SymbolId>,
}

struct SymbolicBuilderEnv<'a, 'b> {
    ctx: &'b FileContext<'a>,
    ins_sym: SymbolId,
    handled_syms: &'b BTreeSet<SymbolId>,
    flag_vals: &'b BTreeMap<SymbolId, bool>,
    const_strings: &'b BTreeMap<SymbolId, String>,
    handled_len: usize,
    handled_has_default: bool,
    emitted: Vec<(String, Span)>,
    prop_counter: usize,
    str_counter: usize,
    unresolved_counter: usize,
}

impl<'a, 'b> SymbolicBuilderEnv<'a, 'b> {
    fn exec_stmts(&mut self, stmts: &'a [Statement<'a>], loop_ctx: Option<&LoopContext>) {
        let mut cur_loop = loop_ctx.map(|l| LoopContext { iter_sym: l.iter_sym, used_sym: l.used_sym });
        for stmt in stmts {
            match stmt {
                Statement::VariableDeclaration(vd) => {
                    // Inside an export loop, track the first local initialized from a method call on `iter_sym`.
                    if let Some(ref mut lc) = cur_loop
                        && lc.used_sym.is_none()
                    {
                        for d in &vd.declarations {
                            if let BindingPattern::BindingIdentifier(id) = &d.id
                                && let Some(sym) = id.symbol_id.get()
                                && let Some(init) = &d.init
                                && lc
                                    .iter_sym
                                    .is_some_and(|isym| expr_references_any_symbol(init, self.ctx.semantic, &BTreeSet::from([isym])))
                            {
                                lc.used_sym = Some(sym);
                            }
                        }
                    }
                }
                Statement::ExpressionStatement(es) => {
                    if let Expression::CallExpression(call) = peel_expr(&es.expression) {
                        if is_push_on_symbol(call, self.ctx.semantic, self.ins_sym) {
                            for arg in &call.arguments {
                                if let Some(e) = arg.as_expression()
                                    && let Some(assembled) = self.assemble_code_expr(e)
                                {
                                    self.emitted.push((assembled, e.span()));
                                }
                            }
                        } else if self.handled_syms.iter().any(|&hs| is_push_on_symbol(call, self.ctx.semantic, hs)) {
                            self.handled_len += 1;
                            if cur_loop.is_some() {
                                self.handled_has_default = true;
                            }
                        }
                    }
                }
                Statement::BlockStatement(b) => {
                    self.exec_stmts(&b.body, cur_loop.as_ref());
                }
                Statement::IfStatement(ifs) => {
                    match self.eval_cond(&ifs.test, cur_loop.as_ref()) {
                        Some(true) => self.exec_stmts(std::slice::from_ref(&ifs.consequent), cur_loop.as_ref()),
                        Some(false) => {
                            if let Some(alt) = &ifs.alternate {
                                self.exec_stmts(std::slice::from_ref(alt), cur_loop.as_ref());
                            }
                        }
                        None => {
                            // If neither branch pushes to `instructions` or `handled`, skip safely.
                            // Otherwise prefer a branch that pushes default-related code.
                            let cons_pushes = stmt_pushes_to_symbol(&ifs.consequent, self.ctx.semantic, self.ins_sym);
                            let alt_pushes =
                                ifs.alternate.as_ref().is_some_and(|a| stmt_pushes_to_symbol(a, self.ctx.semantic, self.ins_sym));
                            if cons_pushes && !alt_pushes {
                                self.exec_stmts(std::slice::from_ref(&ifs.consequent), cur_loop.as_ref());
                            } else if alt_pushes
                                && !cons_pushes
                                && let Some(alt) = &ifs.alternate
                            {
                                self.exec_stmts(std::slice::from_ref(alt), cur_loop.as_ref());
                            }
                        }
                    }
                }
                Statement::ForOfStatement(f) => {
                    let iter_sym = for_left_symbol(&f.left);
                    let lc = LoopContext { iter_sym, used_sym: None };
                    self.exec_stmts(std::slice::from_ref(&f.body), Some(&lc));
                }
                Statement::ForInStatement(f) => {
                    let iter_sym = for_left_symbol(&f.left);
                    let lc = LoopContext { iter_sym, used_sym: None };
                    self.exec_stmts(std::slice::from_ref(&f.body), Some(&lc));
                }
                Statement::ForStatement(f) => {
                    let lc = LoopContext { iter_sym: None, used_sym: None };
                    self.exec_stmts(std::slice::from_ref(&f.body), Some(&lc));
                }
                _ => {}
            }
        }
    }

    fn eval_cond(&self, expr: &Expression<'_>, loop_ctx: Option<&LoopContext>) -> Option<bool> {
        match peel_expr(expr) {
            Expression::BooleanLiteral(b) => Some(b.value),
            Expression::Identifier(id) => {
                let sym = self.ctx.semantic.scoping().get_reference(id.reference_id()).symbol_id()?;
                if let Some(&v) = self.flag_vals.get(&sym) {
                    return Some(v);
                }
                if loop_ctx.is_some_and(|lc| lc.used_sym == Some(sym)) {
                    // Simulate a used `"default"` export.
                    return Some(true);
                }
                None
            }
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => self.eval_cond(&u.argument, loop_ctx).map(|b| !b),
            Expression::LogicalExpression(l) => match l.operator {
                LogicalOperator::Or => match (self.eval_cond(&l.left, loop_ctx), self.eval_cond(&l.right, loop_ctx)) {
                    (Some(true), _) | (_, Some(true)) => Some(true),
                    (Some(false), Some(false)) => Some(false),
                    _ => None,
                },
                LogicalOperator::And => match (self.eval_cond(&l.left, loop_ctx), self.eval_cond(&l.right, loop_ctx)) {
                    (Some(false), _) | (_, Some(false)) => Some(false),
                    (Some(true), Some(true)) => Some(true),
                    _ => None,
                },
                LogicalOperator::Coalesce => None,
            },
            Expression::BinaryExpression(b) => self.eval_binary_cond(b, loop_ctx),
            Expression::StaticMemberExpression(m) if m.property.name == "length" => {
                if let Expression::Identifier(id) = peel_expr(&m.object)
                    && let Some(sym) = self.ctx.semantic.scoping().get_reference(id.reference_id()).symbol_id()
                {
                    if self.handled_syms.contains(&sym) {
                        return Some(self.handled_len > 0);
                    }
                    if sym == self.ins_sym {
                        return Some(!self.emitted.is_empty());
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn eval_binary_cond(&self, b: &oxc_ast::ast::BinaryExpression<'_>, loop_ctx: Option<&LoopContext>) -> Option<bool> {
        // 1. `<handled>.length > 0` / `=== 0` / `!== 0`
        if let Some(len) = self.array_length_of(&b.left)
            && let Some(rhs_num) = const_num_value(&b.right)
        {
            return match b.operator {
                BinaryOperator::GreaterThan => Some(len as f64 > rhs_num),
                BinaryOperator::GreaterEqualThan => Some(len as f64 >= rhs_num),
                BinaryOperator::LessThan => Some((len as f64) < rhs_num),
                BinaryOperator::LessEqualThan => Some((len as f64) <= rhs_num),
                BinaryOperator::StrictEquality | BinaryOperator::Equality => Some((len as f64 - rhs_num).abs() < f64::EPSILON),
                BinaryOperator::StrictInequality | BinaryOperator::Inequality => Some((len as f64 - rhs_num).abs() >= f64::EPSILON),
                _ => None,
            };
        }

        // 2. `<export>.name === "default"` or `"default" === <export>.name`
        let left_is_default_lit = is_string_lit(&b.left, "default");
        let right_is_default_lit = is_string_lit(&b.right, "default");
        if left_is_default_lit ^ right_is_default_lit {
            return match b.operator {
                BinaryOperator::StrictEquality | BinaryOperator::Equality => Some(true),
                BinaryOperator::StrictInequality | BinaryOperator::Inequality => Some(false),
                _ => None,
            };
        }

        // 3. `<used> !== <export>.name` (unrenamed default export -> `used === export.name`, so `!==` is false)
        if let Some(lc) = loop_ctx
            && let (Some(used_sym), Some(iter_sym)) = (lc.used_sym, lc.iter_sym)
        {
            let matches_pair = (is_ident_sym(&b.left, self.ctx.semantic, used_sym)
                && is_member_of_sym(&b.right, self.ctx.semantic, iter_sym))
                || (is_ident_sym(&b.right, self.ctx.semantic, used_sym) && is_member_of_sym(&b.left, self.ctx.semantic, iter_sym));
            if matches_pair {
                return match b.operator {
                    BinaryOperator::StrictInequality | BinaryOperator::Inequality => Some(false),
                    BinaryOperator::StrictEquality | BinaryOperator::Equality => Some(true),
                    _ => None,
                };
            }
        }

        None
    }

    fn array_length_of(&self, expr: &Expression<'_>) -> Option<usize> {
        let Expression::StaticMemberExpression(m) = peel_expr(expr) else {
            return None;
        };
        if m.property.name != "length" {
            return None;
        }
        let Expression::Identifier(id) = peel_expr(&m.object) else {
            return None;
        };
        let sym = self.ctx.semantic.scoping().get_reference(id.reference_id()).symbol_id()?;
        if self.handled_syms.contains(&sym) {
            return Some(self.handled_len);
        }
        if sym == self.ins_sym {
            return Some(self.emitted.len());
        }
        None
    }

    fn assemble_code_expr(&mut self, expr: &Expression<'_>) -> Option<String> {
        assemble_js_template_expr(
            expr,
            self.ctx.semantic,
            self.const_strings,
            &mut self.prop_counter,
            &mut self.str_counter,
            &mut self.unresolved_counter,
        )
    }
}

// ---------------------------------------------------------------------------
// Sub-Strategy B2: Direct Template / String `System.register` Emitter
// ---------------------------------------------------------------------------

fn extract_direct_template_branches<'a>(
    ctx: &FileContext<'a>,
    unit: &CallableUnit<'a>,
    const_strings: &BTreeMap<SymbolId, String>,
    setter_param_out: &mut String,
    branches_out: &mut Vec<SetterBranchIr>,
    unknown_reasons: &mut Vec<String>,
    sites: &mut Vec<NamespaceDefaultSite>,
) {
    let mut candidates: Vec<(&'a Expression<'a>, Span)> = Vec::new();
    collect_register_template_exprs(unit.body_stmts, unit.arrow_expr, &mut candidates);

    let mut prop_counter = 0usize;
    let mut str_counter = 0usize;
    let mut unresolved_counter = 0usize;

    for (expr, span) in candidates {
        let Some(assembled) =
            assemble_js_template_expr(expr, ctx.semantic, const_strings, &mut prop_counter, &mut str_counter, &mut unresolved_counter)
        else {
            continue;
        };
        if !assembled.contains("System.register(") && !assembled.contains("setters:") && !assembled.contains("setters :") {
            continue;
        }
        let parsed_setters = parse_register_snippet_setters(&assembled);
        match parsed_setters {
            Ok(found_setters) => {
                for (param_name, lowered) in found_setters {
                    if !lowered.blockers.is_empty() {
                        unknown_reasons.extend(lowered.blockers);
                        sites.push(ctx.site(span, "soundness blocker in generated setter template"));
                        continue;
                    }
                    if !lowered.ops.iter().any(|op| matches!(op, SetterOp::AssignDefault { fallback_is_namespace: true, .. })) {
                        continue;
                    }
                    if setter_param_out.is_empty() {
                        *setter_param_out = param_name;
                    }
                    let kind = if lowered.ops.iter().any(|op| matches!(op, SetterOp::ForInCopy { .. })) {
                        BranchKind::Enumerate
                    } else {
                        BranchKind::Selected
                    };
                    let site = ctx.site(span, format!("generated setter template ({} branch)", kind.label()));
                    branches_out.push(SetterBranchIr { kind, label: kind.label().to_string(), ops: lowered.ops, site });
                }
            }
            Err(reason) => {
                if assembled.contains("default") {
                    unknown_reasons.push(reason);
                    sites.push(ctx.site(span, "unparseable generated System.register template"));
                }
            }
        }
    }
}

fn collect_register_template_exprs<'a>(
    stmts: &'a [Statement<'a>],
    arrow_expr: Option<&'a Expression<'a>>,
    out: &mut Vec<(&'a Expression<'a>, Span)>,
) {
    if let Some(e) = arrow_expr {
        collect_register_expr_candidates(e, out);
        return;
    }
    for stmt in stmts {
        match stmt {
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    collect_register_expr_candidates(arg, out);
                }
            }
            Statement::ExpressionStatement(es) => {
                collect_register_expr_candidates(&es.expression, out);
            }
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    if let Some(init) = &d.init
                        && expr_contains_system_register_literal(init)
                    {
                        collect_register_expr_candidates(init, out);
                    }
                }
            }
            Statement::BlockStatement(b) => collect_register_template_exprs(&b.body, None, out),
            Statement::IfStatement(ifs) => {
                collect_register_template_exprs(std::slice::from_ref(&ifs.consequent), None, out);
                if let Some(alt) = &ifs.alternate {
                    collect_register_template_exprs(std::slice::from_ref(alt), None, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_register_expr_candidates<'a>(expr: &'a Expression<'a>, out: &mut Vec<(&'a Expression<'a>, Span)>) {
    match peel_expr(expr) {
        Expression::ConditionalExpression(c) => {
            collect_register_expr_candidates(&c.consequent, out);
            collect_register_expr_candidates(&c.alternate, out);
        }
        other => {
            if expr_contains_system_register_literal(other) {
                out.push((other, other.span()));
            }
        }
    }
}

/// Parses an assembled `System.register(...)` JS string with Oxc and lowers every setter function
/// inside its returned `setters: [...]` array.
fn parse_register_snippet_setters(source: &str) -> Result<Vec<(String, LoweredSetter)>, String> {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, SourceType::mjs()).parse();
    if !parsed.diagnostics.is_empty() {
        return Err("generated System.register template did not parse cleanly with Oxc".to_string());
    }
    let semantic = SemanticBuilder::new().build(&parsed.program).semantic;
    let mut results = Vec::new();
    collect_parsed_setters_from_stmts(&parsed.program.body, &semantic, &mut results);
    Ok(results)
}

fn collect_parsed_setters_from_stmts<'a>(stmts: &'a [Statement<'a>], semantic: &Semantic<'a>, out: &mut Vec<(String, LoweredSetter)>) {
    for stmt in stmts {
        if let Statement::ExpressionStatement(es) = stmt
            && let Expression::CallExpression(call) = peel_expr(&es.expression)
            && is_system_register_call(call)
        {
            for arg in &call.arguments {
                let body_stmts = match arg.as_expression().map(peel_expr) {
                    Some(Expression::FunctionExpression(f)) => f.body.as_deref().map(|b| b.statements.as_slice()),
                    Some(Expression::ArrowFunctionExpression(a)) => match &a.body {
                        ArrowFunctionBody::FunctionBody(fb) => Some(fb.statements.as_slice()),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(declare_stmts) = body_stmts
                    && let Some(setters_arr) = find_returned_setters_array(declare_stmts)
                {
                    let has_proxy_or_getter = contains_proxy_or_default_getter_in_stmts(declare_stmts);
                    for elem in &setters_arr.elements {
                        let Some(e) = elem.as_expression() else {
                            continue;
                        };
                        let (param_opt, fn_body) = match peel_expr(e) {
                            Expression::FunctionExpression(f) => {
                                (first_param_name(&f.params), f.body.as_deref().map_or(&[][..], |b| b.statements.as_slice()))
                            }
                            Expression::ArrowFunctionExpression(a) => {
                                let b = match &a.body {
                                    ArrowFunctionBody::FunctionBody(fb) => fb.statements.as_slice(),
                                    _ => &[][..],
                                };
                                (first_param_name(&a.params), b)
                            }
                            _ => continue,
                        };
                        let Some(param) = param_opt else {
                            continue;
                        };
                        let mut lowered = lower_setter_stmts(fn_body, &param, false, Some(semantic));
                        if has_proxy_or_getter {
                            lowered.blockers.push("custom getter or Proxy in generated System.register module".to_string());
                        }
                        out.push((param, lowered));
                    }
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Template / String Assembly Helper (Pure AST -> Syntactically Valid JS)
// ---------------------------------------------------------------------------

fn assemble_js_template_expr(
    expr: &Expression<'_>,
    semantic: &Semantic<'_>,
    const_strings: &BTreeMap<SymbolId, String>,
    prop_counter: &mut usize,
    str_counter: &mut usize,
    unresolved_counter: &mut usize,
) -> Option<String> {
    match peel_expr(expr) {
        Expression::StringLiteral(s) => s.value.as_str().map(str::to_string),
        Expression::TemplateLiteral(tpl) => {
            Some(assemble_template_literal(tpl, semantic, const_strings, prop_counter, str_counter, unresolved_counter))
        }
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            let l = assemble_js_template_expr(&b.left, semantic, const_strings, prop_counter, str_counter, unresolved_counter)?;
            let r = assemble_js_template_expr(&b.right, semantic, const_strings, prop_counter, str_counter, unresolved_counter)?;
            Some(format!("{l}{r}"))
        }
        Expression::ArrayExpression(arr) => {
            let mut lines = Vec::new();
            for el in &arr.elements {
                if let Some(e) = el.as_expression()
                    && let Some(part) = assemble_js_template_expr(e, semantic, const_strings, prop_counter, str_counter, unresolved_counter)
                {
                    lines.push(part);
                }
            }
            Some(lines.join("\n"))
        }
        Expression::CallExpression(call) => {
            // `[...].join(sep)`
            if let Expression::StaticMemberExpression(m) = peel_expr(&call.callee)
                && m.property.name == "join"
            {
                let sep = call
                    .arguments
                    .first()
                    .and_then(|a| a.as_expression())
                    .and_then(|e| match peel_expr(e) {
                        Expression::StringLiteral(s) => s.value.as_str(),
                        _ => None,
                    })
                    .unwrap_or(",");
                if let Expression::ArrayExpression(arr) = peel_expr(&m.object) {
                    let mut parts = Vec::new();
                    for el in &arr.elements {
                        if let Some(e) = el.as_expression()
                            && let Some(p) =
                                assemble_js_template_expr(e, semantic, const_strings, prop_counter, str_counter, unresolved_counter)
                        {
                            parts.push(p);
                        }
                    }
                    return Some(parts.join(sep));
                }
            }
            // Formatting helpers like `Template.asString([...])` / `Template.indent([...])` / `joinLines([...])`.
            if call.arguments.len() == 1
                && let Some(arg) = call.arguments[0].as_expression()
            {
                return assemble_js_template_expr(arg, semantic, const_strings, prop_counter, str_counter, unresolved_counter);
            }
            None
        }
        Expression::Identifier(id) => {
            let sym = semantic.scoping().get_reference(id.reference_id()).symbol_id()?;
            const_strings.get(&sym).cloned()
        }
        _ => None,
    }
}

fn assemble_template_literal(
    tpl: &TemplateLiteral<'_>,
    semantic: &Semantic<'_>,
    const_strings: &BTreeMap<SymbolId, String>,
    prop_counter: &mut usize,
    str_counter: &mut usize,
    unresolved_counter: &mut usize,
) -> String {
    let mut out = String::new();
    for (i, q) in tpl.quasis.iter().enumerate() {
        out.push_str(q.value.raw.as_str());
        let Some(expr) = tpl.expressions.get(i) else {
            continue;
        };
        let next_quasi = tpl.quasis.get(i + 1).map_or("", |nq| nq.value.raw.as_str());

        // 1. If the interpolated expression is a known constant string, splice it directly.
        if let Some(lit) = eval_const_string_expr(expr, semantic, const_strings) {
            out.push_str(&lit);
            continue;
        }

        // 2. If inside a quoted JS string inside the template (e.g. `"${dep}"`), emit a safe string token.
        if is_inside_js_quotes(&out) {
            let idx = *str_counter;
            *str_counter += 1;
            out.push_str(&format!("__sz_str_{idx}__"));
            continue;
        }

        // 3. Adjacent property accessor suffix (e.g. `${external}${propertyAccess([used])}` or `module${propertyAccess([name])}`):
        // preceded directly by an identifier character with no space/operator, followed by `=`, `;`, `)`, `,`, or whitespace.
        let prev_is_ident = out.chars().last().is_some_and(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$');
        let next_is_delim = next_quasi.is_empty() || next_quasi.starts_with([' ', '\t', '\n', '\r', '=', ';', ')', ',', '|', '&', '?']);
        if prev_is_ident && next_is_delim {
            let idx = *prop_counter;
            *prop_counter += 1;
            out.push_str(&format!("[\"{PROP_PREFIX}{idx}__\"]"));
            continue;
        }

        // 4. Local/parameter identifier binding -> deterministic placeholder preserving variable identity across lines.
        if let Expression::Identifier(id) = peel_expr(expr)
            && let Some(sym) = semantic.scoping().get_reference(id.reference_id()).symbol_id()
        {
            // If this appears on the RHS of an assignment (`= ${expr}`), distinguish an unresolved
            // dynamic value placeholder from a target/object identifier before `[` or `.` or `=`.
            let lhs_context = next_quasi.trim_start().starts_with(['[', '.', '='])
                || next_quasi.is_empty()
                || (out.trim_end().ends_with('(') && next_quasi.trim_start().starts_with(','))
                || out.trim_end().ends_with("var")
                || out.trim_end().ends_with("let")
                || out.trim_end().ends_with("const")
                || out.trim_end().ends_with("if(")
                || out.trim_end().ends_with("if (");
            if lhs_context {
                out.push_str(&format!("{VAR_PREFIX}{}__", sym.index()));
            } else {
                let idx = *unresolved_counter;
                *unresolved_counter += 1;
                out.push_str(&format!("{UNRESOLVED_PREFIX}{idx}__"));
            }
            continue;
        }

        // 5. Any other dynamic expression (call, computed expr, unknown placeholder): mark unresolved.
        let idx = *unresolved_counter;
        *unresolved_counter += 1;
        out.push_str(&format!("{UNRESOLVED_PREFIX}{idx}__"));
    }
    out
}

fn is_inside_js_quotes(prefix: &str) -> bool {
    let mut in_single = false;
    let mut in_double = false;
    let mut escaped = false;
    for ch in prefix.chars() {
        if escaped {
            escaped = false;
            continue;
        }
        match ch {
            '\\' if in_single || in_double => escaped = true,
            '\'' if !in_double => in_single = !in_single,
            '"' if !in_single => in_double = !in_double,
            _ => {}
        }
    }
    in_single || in_double
}

// ---------------------------------------------------------------------------
// Oxc Re-Parse & Pure AST Lowering of Generated Setter Function Body
// ---------------------------------------------------------------------------

struct LoweredSetter {
    ops: Vec<SetterOp>,
    default_assign_span: Option<Span>,
    default_assign_stmt_idx: Option<usize>,
    blockers: Vec<String>,
}

fn parse_and_lower_generated_setter(source: &str, setter_param: &str, handled_has_default: bool) -> LoweredSetter {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, SourceType::mjs()).parse();
    if !parsed.diagnostics.is_empty() {
        return LoweredSetter {
            ops: Vec::new(),
            default_assign_span: None,
            default_assign_stmt_idx: None,
            blockers: vec!["generated setter body did not parse cleanly with Oxc".to_string()],
        };
    }
    let semantic = SemanticBuilder::new().build(&parsed.program).semantic;
    let Some(Statement::ExpressionStatement(es)) = parsed.program.body.first() else {
        return LoweredSetter {
            ops: Vec::new(),
            default_assign_span: None,
            default_assign_stmt_idx: None,
            blockers: vec!["generated setter wrapper is not a function expression".to_string()],
        };
    };
    let body_stmts = match peel_expr(&es.expression) {
        Expression::FunctionExpression(f) => f.body.as_deref().map_or(&[][..], |b| b.statements.as_slice()),
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(fb) => fb.statements.as_slice(),
            _ => &[][..],
        },
        _ => {
            return LoweredSetter {
                ops: Vec::new(),
                default_assign_span: None,
                default_assign_stmt_idx: None,
                blockers: vec!["generated setter wrapper is not a function".to_string()],
            };
        }
    };
    lower_setter_stmts(body_stmts, setter_param, handled_has_default, Some(&semantic))
}

fn lower_setter_stmts(
    stmts: &[Statement<'_>],
    setter_param: &str,
    handled_has_default: bool,
    _semantic: Option<&Semantic<'_>>,
) -> LoweredSetter {
    let mut ops = Vec::new();
    let mut default_assign_span = None;
    let mut default_assign_stmt_idx = None;
    let mut default_target_root: Option<String> = None;
    let mut blockers = Vec::new();

    if contains_proxy_or_default_getter_in_stmts(stmts) {
        blockers.push("custom getter or Proxy inside setter body".to_string());
    }
    let shadows_object = stmts_shadow_ident(stmts, "Object");
    let shadows_param = stmts_shadow_ident(stmts, setter_param);
    if shadows_param {
        blockers.push(format!("setter parameter `{setter_param}` is shadowed inside setter body"));
    }

    for (stmt_idx, stmt) in stmts.iter().enumerate() {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if let Some((target_root, op)) = try_lower_default_assignment_expr(&es.expression, setter_param, &mut blockers) {
                    if default_assign_span.is_none() {
                        default_assign_span = Some(es.span);
                        default_assign_stmt_idx = Some(stmt_idx);
                    }
                    if default_target_root.is_none() {
                        default_target_root = target_root;
                    }
                    ops.push(op);
                } else if let Some(copy_op) = try_lower_copy_call(
                    &es.expression,
                    setter_param,
                    default_target_root.as_deref(),
                    handled_has_default,
                    shadows_object,
                    &mut blockers,
                ) {
                    ops.push(copy_op);
                } else if matches!(peel_expr(&es.expression), Expression::AssignmentExpression(_)) {
                    ops.push(SetterOp::OtherWrite);
                }
            }
            Statement::IfStatement(ifs) => {
                if let Some((target_root, op)) = try_lower_default_if_stmt(ifs, setter_param) {
                    if default_assign_span.is_none() {
                        default_assign_span = Some(ifs.span);
                        default_assign_stmt_idx = Some(stmt_idx);
                    }
                    if default_target_root.is_none() {
                        default_target_root = target_root;
                    }
                    ops.push(op);
                } else {
                    ops.push(SetterOp::OtherWrite);
                }
            }
            Statement::ForInStatement(fi) => {
                if let Some(copy_op) = try_lower_for_in_copy(fi, setter_param, default_target_root.as_deref(), handled_has_default) {
                    ops.push(copy_op);
                } else {
                    ops.push(SetterOp::OtherWrite);
                }
            }
            Statement::ForOfStatement(fo) => {
                if let Some(copy_op) = try_lower_for_of_keys_copy(
                    fo,
                    setter_param,
                    default_target_root.as_deref(),
                    handled_has_default,
                    shadows_object,
                    &mut blockers,
                ) {
                    ops.push(copy_op);
                } else {
                    ops.push(SetterOp::OtherWrite);
                }
            }
            _ => {}
        }
    }

    if shadows_object
        && ops.iter().any(|op| {
            matches!(
                op,
                SetterOp::AssignDefault { mode: DefaultAssignMode::InPresenceCheck | DefaultAssignMode::InverseInPresenceCheck, .. }
            )
        })
    {
        // Only block if `Object` was actually used in a presence check (not `"default" in mod`).
        if stmts_call_object_method(stmts) {
            blockers.push("shadowed `Object` intrinsic in setter body".to_string());
        }
    }

    LoweredSetter { ops, default_assign_span, default_assign_stmt_idx, blockers }
}

fn try_lower_default_assignment_expr(
    expr: &Expression<'_>,
    setter_param: &str,
    blockers: &mut Vec<String>,
) -> Option<(Option<String>, SetterOp)> {
    let Expression::AssignmentExpression(assign) = peel_expr(expr) else {
        return None;
    };
    if assign.operator != AssignmentOperator::Assign {
        return None;
    }

    let (target_root, target_is_default_or_slot) = classify_assign_target(&assign.left);
    if !target_is_default_or_slot {
        return None;
    }

    // Check for unresolved placeholder on RHS of a `"default"` assignment.
    if expr_contains_unresolved(&assign.right) {
        blockers.push("unresolved placeholder binding in generated default-export setter assignment".to_string());
        return None;
    }

    let rhs = peel_expr(&assign.right);
    if let Some((mode, fallback_is_namespace)) = classify_default_rhs(rhs, setter_param) {
        return Some((target_root, SetterOp::AssignDefault { mode, fallback_is_namespace }));
    }

    // If the target explicitly writes `["default"]` / `.default`, check if RHS is an unrecognized
    // dynamic expression that depends on `setter_param`.
    if target_is_explicit_default(&assign.left) && expr_mentions_ident(rhs, setter_param) {
        blockers.push("unrecognized default-export assignment expression in generated setter".to_string());
    }
    None
}

fn try_lower_default_if_stmt(ifs: &IfStatement<'_>, setter_param: &str) -> Option<(Option<String>, SetterOp)> {
    let alt = ifs.alternate.as_ref()?;
    let (c_target, c_rhs) = extract_single_assign(&ifs.consequent)?;
    let (a_target, a_rhs) = extract_single_assign(alt)?;
    let (c_root, c_ok) = classify_assign_target(c_target);
    let (a_root, a_ok) = classify_assign_target(a_target);
    if !c_ok || !a_ok || c_root != a_root {
        return None;
    }
    let test = peel_expr(&ifs.test);
    if is_default_presence_test(test, setter_param) && is_param_default(c_rhs, setter_param) && is_param_ident(a_rhs, setter_param) {
        return Some((c_root, SetterOp::AssignDefault { mode: DefaultAssignMode::InPresenceCheck, fallback_is_namespace: true }));
    }
    if is_negated_default_presence_test(test, setter_param) && is_param_ident(c_rhs, setter_param) && is_param_default(a_rhs, setter_param)
    {
        return Some((c_root, SetterOp::AssignDefault { mode: DefaultAssignMode::InverseInPresenceCheck, fallback_is_namespace: true }));
    }
    if is_param_default(test, setter_param) && is_param_default(c_rhs, setter_param) && is_param_ident(a_rhs, setter_param) {
        return Some((c_root, SetterOp::AssignDefault { mode: DefaultAssignMode::LogicalOr, fallback_is_namespace: true }));
    }
    None
}

fn extract_single_assign<'a>(stmt: &'a Statement<'a>) -> Option<(&'a AssignmentTarget<'a>, &'a Expression<'a>)> {
    match stmt {
        Statement::ExpressionStatement(es) => match peel_expr(&es.expression) {
            Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Assign => Some((&a.left, &a.right)),
            _ => None,
        },
        Statement::BlockStatement(b) if b.body.len() == 1 => extract_single_assign(&b.body[0]),
        _ => None,
    }
}

fn classify_assign_target(target: &AssignmentTarget<'_>) -> (Option<String>, bool) {
    match target {
        AssignmentTarget::AssignmentTargetIdentifier(id) => (Some(id.name.to_string()), true),
        AssignmentTarget::StaticMemberExpression(m) => {
            let root = ident_name_of(&m.object);
            (root, m.property.name == "default")
        }
        AssignmentTarget::ComputedMemberExpression(m) => {
            let root = ident_name_of(&m.object);
            let is_default_or_slot = match peel_expr(&m.expression) {
                Expression::StringLiteral(s) => s.value == "default" || s.value.starts_with(PROP_PREFIX),
                Expression::Identifier(id) => id.name.starts_with(VAR_PREFIX),
                _ => false,
            };
            (root, is_default_or_slot)
        }
        _ => (None, false),
    }
}

fn target_is_explicit_default(target: &AssignmentTarget<'_>) -> bool {
    match target {
        AssignmentTarget::StaticMemberExpression(m) => m.property.name == "default",
        AssignmentTarget::ComputedMemberExpression(m) => is_string_lit(&m.expression, "default"),
        _ => false,
    }
}

fn classify_default_rhs(rhs: &Expression<'_>, setter_param: &str) -> Option<(DefaultAssignMode, bool)> {
    match peel_expr(rhs) {
        Expression::LogicalExpression(l) => {
            if is_param_default(&l.left, setter_param) && is_param_ident(&l.right, setter_param) {
                match l.operator {
                    LogicalOperator::Or => Some((DefaultAssignMode::LogicalOr, true)),
                    LogicalOperator::Coalesce => Some((DefaultAssignMode::NullishCoalescing, true)),
                    LogicalOperator::And => None,
                }
            } else {
                None
            }
        }
        Expression::ConditionalExpression(c) => {
            let test = peel_expr(&c.test);
            let cons = peel_expr(&c.consequent);
            let alt = peel_expr(&c.alternate);
            if is_default_presence_test(test, setter_param) && is_param_default(cons, setter_param) && is_param_ident(alt, setter_param) {
                return Some((DefaultAssignMode::InPresenceCheck, true));
            }
            if is_negated_default_presence_test(test, setter_param)
                && is_param_ident(cons, setter_param)
                && is_param_default(alt, setter_param)
            {
                return Some((DefaultAssignMode::InverseInPresenceCheck, true));
            }
            if is_param_default(test, setter_param) && is_param_default(cons, setter_param) && is_param_ident(alt, setter_param) {
                return Some((DefaultAssignMode::LogicalOr, true));
            }
            if is_negated_param_default(test, setter_param) && is_param_ident(cons, setter_param) && is_param_default(alt, setter_param) {
                return Some((DefaultAssignMode::LogicalOr, true));
            }
            if is_non_nullish_param_default(test, setter_param) && is_param_default(cons, setter_param) && is_param_ident(alt, setter_param)
            {
                return Some((DefaultAssignMode::NullishCoalescing, true));
            }
            if is_nullish_param_default(test, setter_param) && is_param_ident(cons, setter_param) && is_param_default(alt, setter_param) {
                return Some((DefaultAssignMode::NullishCoalescing, true));
            }
            None
        }
        other if is_param_default(other, setter_param) => Some((DefaultAssignMode::Direct, false)),
        _ => None,
    }
}

fn is_param_ident(expr: &Expression<'_>, param: &str) -> bool {
    matches!(peel_expr(expr), Expression::Identifier(id) if id.name == param)
}

fn is_param_default(expr: &Expression<'_>, param: &str) -> bool {
    match peel_expr(expr) {
        Expression::StaticMemberExpression(m) => m.property.name == "default" && is_param_ident(&m.object, param),
        Expression::ComputedMemberExpression(m) => is_string_lit(&m.expression, "default") && is_param_ident(&m.object, param),
        _ => false,
    }
}

fn is_negated_param_default(expr: &Expression<'_>, param: &str) -> bool {
    matches!(peel_expr(expr), Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot && is_param_default(&u.argument, param))
}

fn is_default_presence_test(expr: &Expression<'_>, param: &str) -> bool {
    match peel_expr(expr) {
        Expression::BinaryExpression(b) => {
            b.operator == BinaryOperator::In && is_string_lit(&b.left, "default") && is_param_ident(&b.right, param)
        }
        Expression::CallExpression(c) => is_has_own_default_call(c, param),
        _ => false,
    }
}

fn is_negated_default_presence_test(expr: &Expression<'_>, param: &str) -> bool {
    matches!(
        peel_expr(expr),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot && is_default_presence_test(&u.argument, param)
    )
}

fn is_has_own_default_call(call: &CallExpression<'_>, param: &str) -> bool {
    let Expression::StaticMemberExpression(m) = peel_expr(&call.callee) else {
        return false;
    };
    let method = m.property.name.as_str();
    if method == "hasOwn" && matches!(peel_expr(&m.object), Expression::Identifier(id) if id.name == "Object") {
        return call.arguments.len() == 2
            && call.arguments[0].as_expression().is_some_and(|e| is_param_ident(e, param))
            && call.arguments[1].as_expression().is_some_and(|e| is_string_lit(e, "default"));
    }
    if method == "call"
        && let Expression::StaticMemberExpression(inner) = peel_expr(&m.object)
        && inner.property.name == "hasOwnProperty"
    {
        return call.arguments.len() == 2
            && call.arguments[0].as_expression().is_some_and(|e| is_param_ident(e, param))
            && call.arguments[1].as_expression().is_some_and(|e| is_string_lit(e, "default"));
    }
    if method == "hasOwnProperty" && is_param_ident(&m.object, param) {
        return call.arguments.len() == 1 && call.arguments[0].as_expression().is_some_and(|e| is_string_lit(e, "default"));
    }
    false
}

fn is_non_nullish_param_default(expr: &Expression<'_>, param: &str) -> bool {
    let Expression::BinaryExpression(b) = peel_expr(expr) else {
        return false;
    };
    b.operator == BinaryOperator::Inequality
        && ((is_param_default(&b.left, param) && matches!(peel_expr(&b.right), Expression::NullLiteral(_)))
            || (is_param_default(&b.right, param) && matches!(peel_expr(&b.left), Expression::NullLiteral(_))))
}

fn is_nullish_param_default(expr: &Expression<'_>, param: &str) -> bool {
    let Expression::BinaryExpression(b) = peel_expr(expr) else {
        return false;
    };
    b.operator == BinaryOperator::Equality
        && ((is_param_default(&b.left, param) && matches!(peel_expr(&b.right), Expression::NullLiteral(_)))
            || (is_param_default(&b.right, param) && matches!(peel_expr(&b.left), Expression::NullLiteral(_))))
}

// ---------------------------------------------------------------------------
// Lowering Property-Copy Loops (`Object.keys(...).forEach`, `for..in`, `for..of`, `Object.assign`)
// ---------------------------------------------------------------------------

fn try_lower_copy_call(
    expr: &Expression<'_>,
    setter_param: &str,
    default_target_root: Option<&str>,
    handled_has_default: bool,
    shadows_object: bool,
    blockers: &mut Vec<String>,
) -> Option<SetterOp> {
    let Expression::CallExpression(call) = peel_expr(expr) else {
        return None;
    };
    let Expression::StaticMemberExpression(m) = peel_expr(&call.callee) else {
        return None;
    };

    // 1. `Object.assign(target, mod)`
    if m.property.name == "assign"
        && matches!(peel_expr(&m.object), Expression::Identifier(id) if id.name == "Object")
        && call.arguments.len() >= 2
        && let (Some(dst), Some(src)) = (call.arguments[0].as_expression(), call.arguments[1].as_expression())
        && is_param_ident(src, setter_param)
        && target_matches_root(ident_name_of(dst).as_deref(), default_target_root)
    {
        if shadows_object {
            blockers.push("shadowed `Object` intrinsic in Object.assign copy".to_string());
            return None;
        }
        return Some(SetterOp::ForInCopy { skips_default: false, copies_own_enumerable: true });
    }

    // 2. `Object.keys(mod).forEach(function(key) { ... })`
    if m.property.name == "forEach"
        && is_object_keys_of(&m.object, setter_param)
        && let Some(cb) = call.arguments.first().and_then(|a| a.as_expression())
    {
        if shadows_object {
            blockers.push("shadowed `Object` intrinsic in Object.keys copy loop".to_string());
            return None;
        }
        let (key_name, body_stmts) = match peel_expr(cb) {
            Expression::FunctionExpression(f) => {
                (first_param_name(&f.params)?, f.body.as_deref().map_or(&[][..], |b| b.statements.as_slice()))
            }
            Expression::ArrowFunctionExpression(a) => {
                let b = match &a.body {
                    ArrowFunctionBody::FunctionBody(fb) => fb.statements.as_slice(),
                    _ => &[][..],
                };
                (first_param_name(&a.params)?, b)
            }
            _ => return None,
        };
        let skips_default = analyze_copy_loop_body(body_stmts, &key_name, setter_param, default_target_root, handled_has_default)?;
        return Some(SetterOp::ForInCopy { skips_default, copies_own_enumerable: true });
    }

    None
}

fn try_lower_for_in_copy(
    fi: &ForInStatement<'_>,
    setter_param: &str,
    default_target_root: Option<&str>,
    handled_has_default: bool,
) -> Option<SetterOp> {
    if !is_param_ident(&fi.right, setter_param) {
        return None;
    }
    let key_name = for_left_name(&fi.left)?;
    let body_stmts = stmt_slice(&fi.body);
    let skips_default = analyze_copy_loop_body(body_stmts, &key_name, setter_param, default_target_root, handled_has_default)?;
    Some(SetterOp::ForInCopy { skips_default, copies_own_enumerable: true })
}

fn try_lower_for_of_keys_copy(
    fo: &ForOfStatement<'_>,
    setter_param: &str,
    default_target_root: Option<&str>,
    handled_has_default: bool,
    shadows_object: bool,
    blockers: &mut Vec<String>,
) -> Option<SetterOp> {
    if !is_object_keys_of(&fo.right, setter_param) {
        return None;
    }
    if shadows_object {
        blockers.push("shadowed `Object` intrinsic in Object.keys for..of loop".to_string());
        return None;
    }
    let key_name = for_left_name(&fo.left)?;
    let body_stmts = stmt_slice(&fo.body);
    let skips_default = analyze_copy_loop_body(body_stmts, &key_name, setter_param, default_target_root, handled_has_default)?;
    Some(SetterOp::ForInCopy { skips_default, copies_own_enumerable: true })
}

fn is_object_keys_of(expr: &Expression<'_>, setter_param: &str) -> bool {
    let Expression::CallExpression(c) = peel_expr(expr) else {
        return false;
    };
    let Expression::StaticMemberExpression(m) = peel_expr(&c.callee) else {
        return false;
    };
    m.property.name == "keys"
        && matches!(peel_expr(&m.object), Expression::Identifier(id) if id.name == "Object")
        && c.arguments.len() == 1
        && c.arguments[0].as_expression().is_some_and(|e| is_param_ident(e, setter_param))
}

/// Returns `Some(skips_default)` when the loop body copies `target[key] = mod[key]` for the
/// matching target root, or `None` if it is not a property copy of `mod`.
fn analyze_copy_loop_body(
    stmts: &[Statement<'_>],
    key_name: &str,
    setter_param: &str,
    default_target_root: Option<&str>,
    handled_has_default: bool,
) -> Option<bool> {
    let mut skipped_by_guard = false;
    for stmt in stmts {
        match stmt {
            Statement::IfStatement(ifs) => {
                // Early skip: `if (key === "default") return;` / `continue;`
                if is_early_exit(&ifs.consequent) && cond_skips_default_on_true(&ifs.test, key_name, handled_has_default) {
                    skipped_by_guard = true;
                    continue;
                }
                // Guarded copy: `if (<cond>) { target[key] = mod[key]; }`
                let inner_stmts = stmt_slice(&ifs.consequent);
                if contains_key_copy(inner_stmts, key_name, setter_param, default_target_root) {
                    let skips = skipped_by_guard || !cond_allows_default(&ifs.test, key_name, setter_param, handled_has_default);
                    return Some(skips);
                }
            }
            Statement::ExpressionStatement(es) => {
                if is_key_copy_expr(&es.expression, key_name, setter_param, default_target_root) {
                    return Some(skipped_by_guard);
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(skips) = analyze_copy_loop_body(&b.body, key_name, setter_param, default_target_root, handled_has_default) {
                    return Some(skipped_by_guard || skips);
                }
            }
            _ => {}
        }
    }
    None
}

fn contains_key_copy(stmts: &[Statement<'_>], key_name: &str, setter_param: &str, default_target_root: Option<&str>) -> bool {
    stmts.iter().any(|s| match s {
        Statement::ExpressionStatement(es) => is_key_copy_expr(&es.expression, key_name, setter_param, default_target_root),
        Statement::BlockStatement(b) => contains_key_copy(&b.body, key_name, setter_param, default_target_root),
        Statement::IfStatement(ifs) => contains_key_copy(stmt_slice(&ifs.consequent), key_name, setter_param, default_target_root),
        _ => false,
    })
}

fn is_key_copy_expr(expr: &Expression<'_>, key_name: &str, setter_param: &str, default_target_root: Option<&str>) -> bool {
    let Expression::AssignmentExpression(assign) = peel_expr(expr) else {
        return false;
    };
    if assign.operator != AssignmentOperator::Assign {
        return false;
    }
    let AssignmentTarget::ComputedMemberExpression(lhs) = &assign.left else {
        return false;
    };
    if !is_param_ident(&lhs.expression, key_name) {
        return false;
    }
    if !target_matches_root(ident_name_of(&lhs.object).as_deref(), default_target_root) {
        return false;
    }
    matches!(
        peel_expr(&assign.right),
        Expression::ComputedMemberExpression(rhs) if is_param_ident(&rhs.object, setter_param) && is_param_ident(&rhs.expression, key_name)
    )
}

fn target_matches_root(candidate: Option<&str>, expected: Option<&str>) -> bool {
    match (candidate, expected) {
        (Some(c), Some(e)) => c == e,
        (Some(_), None) => true,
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

fn cond_skips_default_on_true(test: &Expression<'_>, key_name: &str, handled_has_default: bool) -> bool {
    match peel_expr(test) {
        Expression::BinaryExpression(b) => {
            // `key === "default"` / `"default" === key`
            if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality)
                && ((is_param_ident(&b.left, key_name) && is_string_lit(&b.right, "default"))
                    || (is_param_ident(&b.right, key_name) && is_string_lit(&b.left, "default")))
            {
                return true;
            }
            // `handled.indexOf(key) >= 0` / `!== -1` as early return skips default if handled contains default.
            if handled_has_default && is_index_of_present_check(b, key_name) {
                return true;
            }
            false
        }
        Expression::CallExpression(c) => handled_has_default && is_includes_or_has_call(c, key_name),
        _ => false,
    }
}

fn cond_allows_default(test: &Expression<'_>, key_name: &str, setter_param: &str, handled_has_default: bool) -> bool {
    match peel_expr(test) {
        Expression::BinaryExpression(b) => {
            // `key !== "default"` / `"default" !== key` -> excludes default
            if matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality)
                && ((is_param_ident(&b.left, key_name) && is_string_lit(&b.right, "default"))
                    || (is_param_ident(&b.right, key_name) && is_string_lit(&b.left, "default")))
            {
                return false;
            }
            // `handled.indexOf(key) < 0` / `=== -1`: allows default iff default is NOT in handled.
            if is_index_of_absent_check(b, key_name) {
                return !handled_has_default;
            }
            // `handled.indexOf(key) >= 0` / `!== -1`: allows default iff default IS in handled.
            if is_index_of_present_check(b, key_name) {
                return handled_has_default;
            }
            true
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            if let Expression::CallExpression(c) = peel_expr(&u.argument)
                && is_includes_or_has_call(c, key_name)
            {
                return !handled_has_default;
            }
            true
        }
        Expression::CallExpression(c) => {
            if is_has_own_key_call(c, setter_param, key_name) {
                return true;
            }
            if is_includes_or_has_call(c, key_name) {
                return handled_has_default;
            }
            true
        }
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::And => {
            cond_allows_default(&l.left, key_name, setter_param, handled_has_default)
                && cond_allows_default(&l.right, key_name, setter_param, handled_has_default)
        }
        _ => true,
    }
}

fn is_index_of_call(expr: &Expression<'_>, key_name: &str) -> bool {
    matches!(
        peel_expr(expr),
        Expression::CallExpression(c)
            if matches!(peel_expr(&c.callee), Expression::StaticMemberExpression(m) if m.property.name == "indexOf")
                && c.arguments.len() == 1
                && c.arguments[0].as_expression().is_some_and(|e| is_param_ident(e, key_name))
    )
}

fn is_index_of_present_check(b: &oxc_ast::ast::BinaryExpression<'_>, key_name: &str) -> bool {
    if !is_index_of_call(&b.left, key_name) {
        return false;
    }
    match (b.operator, const_num_value(&b.right)) {
        (BinaryOperator::GreaterEqualThan, Some(v)) if (v - 0.0).abs() < f64::EPSILON => true,
        (BinaryOperator::GreaterThan | BinaryOperator::StrictInequality | BinaryOperator::Inequality, Some(v))
            if (v - (-1.0)).abs() < f64::EPSILON =>
        {
            true
        }
        _ => false,
    }
}

fn is_index_of_absent_check(b: &oxc_ast::ast::BinaryExpression<'_>, key_name: &str) -> bool {
    if !is_index_of_call(&b.left, key_name) {
        return false;
    }
    match (b.operator, const_num_value(&b.right)) {
        (BinaryOperator::LessThan, Some(v)) if (v - 0.0).abs() < f64::EPSILON => true,
        (BinaryOperator::StrictEquality | BinaryOperator::Equality, Some(v)) if (v - (-1.0)).abs() < f64::EPSILON => true,
        _ => false,
    }
}

fn is_includes_or_has_call(call: &CallExpression<'_>, key_name: &str) -> bool {
    matches!(peel_expr(&call.callee), Expression::StaticMemberExpression(m) if matches!(m.property.name.as_str(), "includes" | "has"))
        && call.arguments.len() == 1
        && call.arguments[0].as_expression().is_some_and(|e| is_param_ident(e, key_name))
}

fn is_has_own_key_call(call: &CallExpression<'_>, setter_param: &str, key_name: &str) -> bool {
    let Expression::StaticMemberExpression(m) = peel_expr(&call.callee) else {
        return false;
    };
    let method = m.property.name.as_str();
    if method == "hasOwn" && matches!(peel_expr(&m.object), Expression::Identifier(id) if id.name == "Object") {
        return call.arguments.len() == 2
            && call.arguments[0].as_expression().is_some_and(|e| is_param_ident(e, setter_param))
            && call.arguments[1].as_expression().is_some_and(|e| is_param_ident(e, key_name));
    }
    if method == "call"
        && let Expression::StaticMemberExpression(inner) = peel_expr(&m.object)
        && inner.property.name == "hasOwnProperty"
    {
        return call.arguments.len() == 2
            && call.arguments[0].as_expression().is_some_and(|e| is_param_ident(e, setter_param))
            && call.arguments[1].as_expression().is_some_and(|e| is_param_ident(e, key_name));
    }
    if method == "hasOwnProperty" && is_param_ident(&m.object, setter_param) {
        return call.arguments.len() == 1 && call.arguments[0].as_expression().is_some_and(|e| is_param_ident(e, key_name));
    }
    false
}

// ---------------------------------------------------------------------------
// Soundness Blocker & Utility Helpers
// ---------------------------------------------------------------------------

fn contains_proxy_or_default_getter_in_source(raw: &str) -> bool {
    if raw.contains("new Proxy(") || raw.contains("new Proxy (") {
        return true;
    }
    if raw.contains("get default(") || raw.contains("get default (") {
        return true;
    }
    if raw.contains("defineProperty(") && (raw.contains("\"default\"") || raw.contains("'default'")) && raw.contains("get") {
        return true;
    }
    false
}

fn contains_proxy_or_default_getter_in_stmts(stmts: &[Statement<'_>]) -> bool {
    stmts.iter().any(stmt_has_proxy_or_default_getter)
}

fn stmt_has_proxy_or_default_getter(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ExpressionStatement(es) => expr_has_proxy_or_default_getter(&es.expression),
        Statement::VariableDeclaration(vd) => vd.declarations.iter().any(|d| d.init.as_ref().is_some_and(expr_has_proxy_or_default_getter)),
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(expr_has_proxy_or_default_getter),
        Statement::BlockStatement(b) => contains_proxy_or_default_getter_in_stmts(&b.body),
        Statement::IfStatement(ifs) => {
            stmt_has_proxy_or_default_getter(&ifs.consequent) || ifs.alternate.as_ref().is_some_and(stmt_has_proxy_or_default_getter)
        }
        _ => false,
    }
}

fn expr_has_proxy_or_default_getter(expr: &Expression<'_>) -> bool {
    match peel_expr(expr) {
        Expression::NewExpression(ne) => {
            matches!(peel_expr(&ne.callee), Expression::Identifier(id) if id.name == "Proxy")
                || ne.arguments.iter().any(|a| a.as_expression().is_some_and(expr_has_proxy_or_default_getter))
        }
        Expression::CallExpression(c) => {
            if let Expression::StaticMemberExpression(m) = peel_expr(&c.callee)
                && m.property.name == "defineProperty"
                && c.arguments.len() >= 3
                && c.arguments[1].as_expression().is_some_and(|e| is_string_lit(e, "default"))
                && c.arguments[2].as_expression().is_some_and(descriptor_has_getter)
            {
                return true;
            }
            expr_has_proxy_or_default_getter(&c.callee)
                || c.arguments.iter().any(|a| a.as_expression().is_some_and(expr_has_proxy_or_default_getter))
        }
        Expression::ObjectExpression(obj) => obj.properties.iter().any(|prop| match prop {
            ObjectPropertyKind::ObjectProperty(p) => expr_has_proxy_or_default_getter(&p.value),
            ObjectPropertyKind::MethodProperty(m) => m.kind == ObjectMethodKind::Get && prop_key_name(&m.key).as_deref() == Some("default"),
            ObjectPropertyKind::SpreadProperty(s) => expr_has_proxy_or_default_getter(&s.argument),
        }),
        Expression::AssignmentExpression(a) => expr_has_proxy_or_default_getter(&a.right),
        _ => false,
    }
}

fn descriptor_has_getter(expr: &Expression<'_>) -> bool {
    let Expression::ObjectExpression(obj) = peel_expr(expr) else {
        return false;
    };
    obj.properties
        .iter()
        .any(|prop| matches!(prop, ObjectPropertyKind::ObjectProperty(p) if prop_key_name(&p.key).as_deref() == Some("get")))
}

fn stmts_shadow_ident(stmts: &[Statement<'_>], name: &str) -> bool {
    stmts.iter().any(|s| match s {
        Statement::VariableDeclaration(vd) => vd.declarations.iter().any(|d| binding_ident_name(&d.id).as_deref() == Some(name)),
        Statement::FunctionDeclaration(f) => f.id.as_ref().is_some_and(|id| id.name == name),
        _ => false,
    })
}

fn stmts_call_object_method(stmts: &[Statement<'_>]) -> bool {
    stmts.iter().any(|s| match s {
        Statement::ExpressionStatement(es) => expr_mentions_ident(&es.expression, "Object"),
        Statement::IfStatement(ifs) => expr_mentions_ident(&ifs.test, "Object"),
        _ => false,
    })
}

fn collect_local_const_strings(stmts: &[Statement<'_>]) -> BTreeMap<SymbolId, String> {
    let mut map = BTreeMap::new();
    for stmt in stmts {
        if let Statement::VariableDeclaration(vd) = stmt
            && vd.kind.is_const()
        {
            for d in &vd.declarations {
                if let BindingPattern::BindingIdentifier(id) = &d.id
                    && let Some(sym) = id.symbol_id.get()
                    && let Some(init) = &d.init
                    && let Expression::StringLiteral(s) = peel_expr(init)
                    && let Some(val) = s.value.as_str()
                {
                    map.insert(sym, val.to_string());
                }
            }
        }
    }
    map
}

fn eval_const_string_expr(expr: &Expression<'_>, semantic: &Semantic<'_>, const_strings: &BTreeMap<SymbolId, String>) -> Option<String> {
    match peel_expr(expr) {
        Expression::StringLiteral(s) => s.value.as_str().map(str::to_string),
        Expression::Identifier(id) => {
            let sym = semantic.scoping().get_reference(id.reference_id()).symbol_id()?;
            const_strings.get(&sym).cloned()
        }
        Expression::TemplateLiteral(tpl) if tpl.expressions.is_empty() => Some(tpl.quasis.iter().map(|q| q.value.raw.as_str()).collect()),
        _ => None,
    }
}

fn expr_contains_system_register_literal(expr: &Expression<'_>) -> bool {
    match peel_expr(expr) {
        Expression::StringLiteral(s) => s.value.contains("System.register("),
        Expression::TemplateLiteral(tpl) => {
            tpl.quasis.iter().any(|q| q.value.raw.contains("System.register("))
                || tpl.expressions.iter().any(expr_contains_system_register_literal)
        }
        Expression::ArrayExpression(arr) => {
            arr.elements.iter().any(|e| e.as_expression().is_some_and(expr_contains_system_register_literal))
        }
        Expression::CallExpression(c) => {
            expr_contains_system_register_literal(&c.callee)
                || c.arguments.iter().any(|a| a.as_expression().is_some_and(expr_contains_system_register_literal))
        }
        Expression::NewExpression(ne) => ne.arguments.iter().any(|a| a.as_expression().is_some_and(expr_contains_system_register_literal)),
        Expression::BinaryExpression(b) => {
            expr_contains_system_register_literal(&b.left) || expr_contains_system_register_literal(&b.right)
        }
        Expression::ConditionalExpression(c) => {
            expr_contains_system_register_literal(&c.consequent) || expr_contains_system_register_literal(&c.alternate)
        }
        _ => false,
    }
}

fn expr_references_any_symbol(expr: &Expression<'_>, semantic: &Semantic<'_>, syms: &BTreeSet<SymbolId>) -> bool {
    match peel_expr(expr) {
        Expression::Identifier(id) => semantic.scoping().get_reference(id.reference_id()).symbol_id().is_some_and(|s| syms.contains(&s)),
        Expression::ArrayExpression(arr) => {
            arr.elements.iter().any(|e| e.as_expression().is_some_and(|ex| expr_references_any_symbol(ex, semantic, syms)))
        }
        Expression::CallExpression(c) => {
            expr_references_any_symbol(&c.callee, semantic, syms)
                || c.arguments.iter().any(|a| a.as_expression().is_some_and(|ex| expr_references_any_symbol(ex, semantic, syms)))
        }
        Expression::NewExpression(ne) => {
            ne.arguments.iter().any(|a| a.as_expression().is_some_and(|ex| expr_references_any_symbol(ex, semantic, syms)))
        }
        Expression::TemplateLiteral(tpl) => tpl.expressions.iter().any(|e| expr_references_any_symbol(e, semantic, syms)),
        Expression::BinaryExpression(b) => {
            expr_references_any_symbol(&b.left, semantic, syms) || expr_references_any_symbol(&b.right, semantic, syms)
        }
        Expression::LogicalExpression(l) => {
            expr_references_any_symbol(&l.left, semantic, syms) || expr_references_any_symbol(&l.right, semantic, syms)
        }
        Expression::ConditionalExpression(c) => {
            expr_references_any_symbol(&c.test, semantic, syms)
                || expr_references_any_symbol(&c.consequent, semantic, syms)
                || expr_references_any_symbol(&c.alternate, semantic, syms)
        }
        Expression::StaticMemberExpression(m) => expr_references_any_symbol(&m.object, semantic, syms),
        Expression::ComputedMemberExpression(m) => {
            expr_references_any_symbol(&m.object, semantic, syms) || expr_references_any_symbol(&m.expression, semantic, syms)
        }
        _ => false,
    }
}

fn expr_contains_unresolved(expr: &Expression<'_>) -> bool {
    match peel_expr(expr) {
        Expression::Identifier(id) => id.name.starts_with(UNRESOLVED_PREFIX),
        Expression::LogicalExpression(l) => expr_contains_unresolved(&l.left) || expr_contains_unresolved(&l.right),
        Expression::ConditionalExpression(c) => {
            expr_contains_unresolved(&c.test) || expr_contains_unresolved(&c.consequent) || expr_contains_unresolved(&c.alternate)
        }
        Expression::BinaryExpression(b) => expr_contains_unresolved(&b.left) || expr_contains_unresolved(&b.right),
        Expression::UnaryExpression(u) => expr_contains_unresolved(&u.argument),
        Expression::CallExpression(c) => {
            expr_contains_unresolved(&c.callee) || c.arguments.iter().any(|a| a.as_expression().is_some_and(expr_contains_unresolved))
        }
        Expression::StaticMemberExpression(m) => expr_contains_unresolved(&m.object),
        Expression::ComputedMemberExpression(m) => expr_contains_unresolved(&m.object) || expr_contains_unresolved(&m.expression),
        _ => false,
    }
}

fn expr_mentions_ident(expr: &Expression<'_>, name: &str) -> bool {
    match peel_expr(expr) {
        Expression::Identifier(id) => id.name == name,
        Expression::LogicalExpression(l) => expr_mentions_ident(&l.left, name) || expr_mentions_ident(&l.right, name),
        Expression::ConditionalExpression(c) => {
            expr_mentions_ident(&c.test, name) || expr_mentions_ident(&c.consequent, name) || expr_mentions_ident(&c.alternate, name)
        }
        Expression::BinaryExpression(b) => expr_mentions_ident(&b.left, name) || expr_mentions_ident(&b.right, name),
        Expression::UnaryExpression(u) => expr_mentions_ident(&u.argument, name),
        Expression::CallExpression(c) => {
            expr_mentions_ident(&c.callee, name)
                || c.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_mentions_ident(e, name)))
        }
        Expression::StaticMemberExpression(m) => expr_mentions_ident(&m.object, name),
        Expression::ComputedMemberExpression(m) => expr_mentions_ident(&m.object, name) || expr_mentions_ident(&m.expression, name),
        _ => false,
    }
}

fn is_ident_sym(expr: &Expression<'_>, semantic: &Semantic<'_>, sym: SymbolId) -> bool {
    matches!(peel_expr(expr), Expression::Identifier(id) if semantic.scoping().get_reference(id.reference_id()).symbol_id() == Some(sym))
}

fn is_member_of_sym(expr: &Expression<'_>, semantic: &Semantic<'_>, sym: SymbolId) -> bool {
    match peel_expr(expr) {
        Expression::StaticMemberExpression(m) => is_ident_sym(&m.object, semantic, sym),
        Expression::ComputedMemberExpression(m) => is_ident_sym(&m.object, semantic, sym),
        _ => false,
    }
}

fn is_string_lit(expr: &Expression<'_>, expected: &str) -> bool {
    matches!(peel_expr(expr), Expression::StringLiteral(s) if s.value == expected)
}

fn const_num_value(expr: &Expression<'_>) -> Option<f64> {
    match peel_expr(expr) {
        Expression::NumericLiteral(n) => Some(n.value),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => const_num_value(&u.argument).map(|v| -v),
        _ => None,
    }
}

fn peel_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(t) => expr = &t.expression,
            Expression::TSSatisfiesExpression(t) => expr = &t.expression,
            Expression::TSTypeAssertion(t) => expr = &t.expression,
            Expression::TSNonNullExpression(t) => expr = &t.expression,
            _ => return expr,
        }
    }
}

fn ident_name_of(expr: &Expression<'_>) -> Option<String> {
    match peel_expr(expr) {
        Expression::Identifier(id) => Some(id.name.to_string()),
        _ => None,
    }
}

fn first_param_name(params: &oxc_ast::ast::FormalParameters<'_>) -> Option<String> {
    let first = params.items.first()?;
    binding_ident_name(&first.pattern)
}

fn binding_ident_name(pat: &BindingPattern<'_>) -> Option<String> {
    match pat {
        BindingPattern::BindingIdentifier(id) => Some(id.name.to_string()),
        BindingPattern::AssignmentPattern(ap) => binding_ident_name(&ap.left),
        _ => None,
    }
}

fn for_left_symbol(left: &ForStatementLeft<'_>) -> Option<SymbolId> {
    match left {
        ForStatementLeft::VariableDeclaration(vd) => vd.declarations.first().and_then(|d| match &d.id {
            BindingPattern::BindingIdentifier(id) => id.symbol_id.get(),
            _ => None,
        }),
        _ => None,
    }
}

fn for_left_name(left: &ForStatementLeft<'_>) -> Option<String> {
    match left {
        ForStatementLeft::VariableDeclaration(vd) => vd.declarations.first().and_then(|d| binding_ident_name(&d.id)),
        ForStatementLeft::AssignmentTargetIdentifier(id) => Some(id.name.to_string()),
        _ => None,
    }
}

fn stmt_slice<'a>(stmt: &'a Statement<'a>) -> &'a [Statement<'a>] {
    match stmt {
        Statement::BlockStatement(b) => &b.body,
        other => std::slice::from_ref(other),
    }
}

fn prop_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_string),
        PropertyKey::NumericLiteral(n) => Some(n.value.to_string()),
        _ => None,
    }
}

fn assignment_target_display(target: &AssignmentTarget<'_>) -> Option<String> {
    match target {
        AssignmentTarget::AssignmentTargetIdentifier(id) => Some(id.name.to_string()),
        AssignmentTarget::StaticMemberExpression(m) => Some(m.property.name.to_string()),
        _ => None,
    }
}

fn qualify_name(class_name: Option<&str>, name: &str) -> String {
    match class_name {
        Some(c) if !c.is_empty() => format!("{c}.{name}"),
        _ => name.to_string(),
    }
}

fn dedup_branches(branches: &mut Vec<SetterBranchIr>) {
    let mut seen = BTreeSet::new();
    branches.retain(|b| seen.insert((b.kind, b.ops.iter().map(SetterOp::describe).collect::<Vec<_>>())));
}

fn dedup_reasons(reasons: &mut Vec<String>) {
    let mut seen = BTreeSet::new();
    reasons.retain(|r| seen.insert(r.clone()));
}

fn line_excerpt(text: &str, line: u32) -> String {
    text.lines().nth(line.saturating_sub(1) as usize).unwrap_or("").trim().chars().take(160).collect()
}

fn fnv1a_digest(text: &str) -> String {
    let mut hash: u64 = 0xcbf29ce484222325;
    for &b in text.as_bytes() {
        hash ^= u64::from(b);
        hash = hash.wrapping_mul(0x100000001b3);
    }
    format!("{hash:016x}")
}
