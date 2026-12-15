//! Front-end Oxc AST extractor for `--study removal` (Stale Removal Identity &
//! Observation Prover).
//!
//! Extracts keyed handle-registry classes and closure/factory objects storing live
//! object handles in a private `Map<K, H>` or `Record` with:
//! - an allocating/get-or-create path (`get(key)` -> return existing or construct + insert),
//! - a guarded insertion path (`!has(key)` -> `set(key, handle)` + optional subscriber event),
//! - a removal path (`current = store.get(handle.<key>)` -> ordered `destroy`, `delete`,
//!   and subscriber `notify` effects with their exact dominating guard predicates),
//! - positive evidence for matching add/remove subscriber notifications, and
//! - soundness blockers (`WeakMap`, escaping store, mutable handle key field, reentrant
//!   destructor mutating the store, unmodeled guards, or opaque event semantics).
//!
//! All Oxc AST inspection stays inside `src/front/`; `src/study/removal.rs` consumes only
//! the parser-free IR below.

use crate::front::local::LineIndex;
use crate::model::{FileId, FileKind, Program, Resolution};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrayExpressionElement, ArrowFunctionBody, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, ChainElement,
    Class, ClassElement, Declaration, ExportDefaultDeclarationKind, Expression, ForOfStatement, FormalParameters, Function, FunctionBody,
    IfStatement, ImportDeclarationSpecifier, LogicalOperator, MethodDefinitionKind, ObjectPropertyKind, PropertyKey, Statement,
    TSAccessibility, UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

// ---------------------------------------------------------------------------
// Public Parser-Free IR (consumed by `src/study/removal.rs`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RemovalSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StoreBackingKind {
    Map,
    RecordObject,
    WeakMap,
}

impl StoreBackingKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::Map => "Map",
            Self::RecordObject => "Record object",
            Self::WeakMap => "WeakMap",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GuardExpr {
    True,
    /// `current !== undefined` / `if (current)` / `store.has(key)` / `key in store`
    SlotPresent,
    /// `current === handle` / `handle === current` / `Object.is(current, handle)`
    IdentityMatch,
    Not(Box<GuardExpr>),
    And(Box<GuardExpr>, Box<GuardExpr>),
    Or(Box<GuardExpr>, Box<GuardExpr>),
    Unmodeled(String),
}

impl GuardExpr {
    pub fn is_true(&self) -> bool {
        matches!(self, Self::True)
    }

    pub fn first_unmodeled(&self) -> Option<&str> {
        match self {
            Self::Unmodeled(msg) => Some(msg.as_str()),
            Self::Not(inner) => inner.first_unmodeled(),
            Self::And(a, b) | Self::Or(a, b) => a.first_unmodeled().or_else(|| b.first_unmodeled()),
            Self::True | Self::SlotPresent | Self::IdentityMatch => None,
        }
    }

    pub fn display(&self) -> String {
        match self {
            Self::True => "unconditional".to_string(),
            Self::SlotPresent => "slot_present".to_string(),
            Self::IdentityMatch => "current === handle".to_string(),
            Self::Not(inner) => format!("!({})", inner.display()),
            Self::And(a, b) => format!("{} && {}", a.display(), b.display()),
            Self::Or(a, b) => format!("({} || {})", a.display(), b.display()),
            Self::Unmodeled(s) => format!("unmodeled({s})"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EffectTarget {
    /// The handle argument passed into `remove(handle)`.
    HandleArg,
    /// The slot handle looked up via `store.get(handle.key)`.
    CurrentSlot,
}

impl EffectTarget {
    pub fn label(self) -> &'static str {
        match self {
            Self::HandleArg => "arg",
            Self::CurrentSlot => "current",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RemovalEffectKind {
    Destroy { method_name: String, receiver: EffectTarget },
    StoreDelete,
    Notify { notifier: String, event_tag: String, payload_target: EffectTarget },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RemovalEffectIr {
    pub kind: RemovalEffectKind,
    pub guard: GuardExpr,
    pub site: RemovalSite,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NotifyEventIr {
    pub notifier: String,
    pub event_tag: Option<String>,
    pub payload_carries_handle: bool,
    pub payload_target: Option<EffectTarget>,
    pub site: RemovalSite,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuildMethodIr {
    pub method_name: String,
    pub allocates_fresh: bool,
    pub calls_add_or_sets: bool,
    pub key_bound_to_handle: bool,
    pub constructed_class: Option<String>,
    pub site: RemovalSite,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AddMethodIr {
    pub method_name: String,
    pub guarded_absent: bool,
    pub notify: Option<NotifyEventIr>,
    pub site: RemovalSite,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RemoveMethodIr {
    pub method_name: String,
    pub handle_param: String,
    pub lookup_var: Option<String>,
    pub key_field: String,
    pub effects: Vec<RemovalEffectIr>,
    pub unmodeled_effects: Vec<String>,
    pub site: RemovalSite,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HandleRegistryIr {
    pub path: String,
    pub registry_name: String,
    pub store_name: String,
    pub store_kind: StoreBackingKind,
    pub key_field: String,
    pub build_method: Option<BuildMethodIr>,
    pub add_method: Option<AddMethodIr>,
    pub remove_method: RemoveMethodIr,
    /// Positive add/remove subscriber protocol evidence: `(notifier, add_tag, remove_tag)`.
    pub subscriber_protocol: Option<(String, String, String)>,
    /// Soundness blockers forcing `StudyStatus::Unknown`.
    pub blocking_reasons: Vec<String>,
    pub source_digests: Vec<(String, String)>,
    pub extra_sites: Vec<RemovalSite>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RemovalProgramIr {
    pub registries: Vec<HandleRegistryIr>,
}

// ---------------------------------------------------------------------------
// Internal Extraction Types
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum StoreRef {
    ThisPrivate(String),
    ThisProp(String),
    LocalVar(String),
}

impl StoreRef {
    fn display_name(&self) -> String {
        match self {
            Self::ThisPrivate(n) => format!("this.#{n}"),
            Self::ThisProp(n) => format!("this.{n}"),
            Self::LocalVar(n) => n.clone(),
        }
    }
}

#[derive(Debug, Clone)]
struct StoreCandidate {
    store_ref: StoreRef,
    kind: StoreBackingKind,
    explicit_public: bool,
    init_site: RemovalSite,
}

struct MethodView<'a> {
    name: String,
    params: &'a FormalParameters<'a>,
    body: &'a FunctionBody<'a>,
    span: Span,
    is_constructor: bool,
    is_getter: bool,
}

#[derive(Clone)]
struct LocalCtx<'a> {
    path: &'a str,
    text: &'a str,
    lines: &'a LineIndex<'a>,
}

impl<'a> LocalCtx<'a> {
    fn site(&self, span: Span, label: impl Into<String>) -> RemovalSite {
        let loc = self.lines.span(span.start, span.end);
        let raw = self.text.get(span.start as usize..span.end as usize).unwrap_or("");
        let excerpt = raw.lines().next().unwrap_or("").trim().chars().take(120).collect();
        RemovalSite { path: self.path.to_string(), line: loc.line, column: loc.column, label: label.into(), excerpt }
    }

    fn snippet(&self, span: Span) -> String {
        let raw = self.text.get(span.start as usize..span.end as usize).unwrap_or("");
        raw.lines().next().unwrap_or("").trim().chars().take(80).collect()
    }
}

// ---------------------------------------------------------------------------
// Top-Level Program Entry Point
// ---------------------------------------------------------------------------

pub fn extract_program(program: &Program) -> RemovalProgramIr {
    let mut registries = Vec::new();
    let mut path_to_id: BTreeMap<&str, FileId> = BTreeMap::new();
    for (file_id, file) in program.files.iter().enumerate() {
        path_to_id.insert(file.path.as_str(), file_id);
    }

    for (file_id, file) in program.files.iter().enumerate() {
        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else {
            continue;
        };
        if !looks_like_removal_candidate(text) {
            continue;
        }

        let allocator = Allocator::default();
        let source_type = SourceType::from_path(file.path.as_str()).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let lines = LineIndex::new(text);
        let ctx = LocalCtx { path: file.path.as_str(), text, lines: &lines };
        let file_digest = digest_text(text);
        let import_map = build_local_import_map(program, file_id, &parsed.program.body, &path_to_id);

        let mut classes: Vec<(String, &Class<'_>)> = Vec::new();
        collect_classes(&parsed.program.body, &mut classes);

        for (class_name, class) in &classes {
            if let Some(mut reg) = extract_class_registry(&ctx, &file_digest, class_name, class, &parsed.program.body, &classes) {
                inspect_external_handle_class(program, &import_map, &mut reg);
                registries.push(reg);
            }
        }

        extract_factory_registries(&ctx, &file_digest, &parsed.program.body, &classes, program, &import_map, &mut registries);
    }

    registries.sort_by(|a, b| {
        a.path
            .cmp(&b.path)
            .then_with(|| a.registry_name.cmp(&b.registry_name))
            .then_with(|| a.remove_method.method_name.cmp(&b.remove_method.method_name))
    });
    RemovalProgramIr { registries }
}

fn build_local_import_map(
    program: &Program,
    file_id: FileId,
    stmts: &[Statement<'_>],
    path_to_id: &BTreeMap<&str, FileId>,
) -> BTreeMap<String, (FileId, String)> {
    let mut spec_to_target: BTreeMap<&str, FileId> = BTreeMap::new();
    let file = &program.files[file_id];
    if let Some(resolutions) = program.resolutions.get(file_id) {
        for (imp, res) in file.imports.iter().zip(resolutions.iter()) {
            if imp.type_only {
                continue;
            }
            if let Resolution::File(p) = res
                && let Some(&tid) = path_to_id.get(p.as_str())
            {
                spec_to_target.insert(imp.specifier.as_str(), tid);
            }
        }
    }

    let mut out = BTreeMap::new();
    for stmt in stmts {
        let Statement::ImportDeclaration(imp) = stmt else { continue };
        if imp.import_kind.is_type() {
            continue;
        }
        let Some(spec) = imp.source.value.as_str() else { continue };
        let Some(&target_id) = spec_to_target.get(spec) else { continue };
        if let Some(specifiers) = &imp.specifiers {
            for item in specifiers {
                match item {
                    ImportDeclarationSpecifier::ImportSpecifier(s) if !s.import_kind.is_type() => {
                        let local = s.local.name.as_str().to_string();
                        let imported = s.imported.name().as_str().to_string();
                        out.insert(local, (target_id, imported));
                    }
                    ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                        let local = s.local.name.as_str().to_string();
                        out.insert(local, (target_id, "default".to_string()));
                    }
                    _ => {}
                }
            }
        }
    }
    out
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn looks_like_removal_candidate(text: &str) -> bool {
    text.contains(".delete(") || text.contains("delete ")
}

fn digest_text(text: &str) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    format!("fnv1a:{hash:016x}")
}

fn push_unique_digest(list: &mut Vec<(String, String)>, path: &str, digest: &str) {
    if !list.iter().any(|(p, _)| p == path) {
        list.push((path.to_string(), digest.to_string()));
    }
}

fn push_unique_site(list: &mut Vec<RemovalSite>, site: RemovalSite) {
    if !list.iter().any(|s| s.path == site.path && s.line == site.line && s.column == site.column && s.label == site.label) {
        list.push(site);
    }
}

fn push_unique_reason(reasons: &mut Vec<String>, reason: String) {
    if !reasons.contains(&reason) {
        reasons.push(reason);
    }
}

// ---------------------------------------------------------------------------
// Class & Factory Discovery
// ---------------------------------------------------------------------------

fn collect_classes<'a>(stmts: &'a [Statement<'a>], out: &mut Vec<(String, &'a Class<'a>)>) {
    for stmt in stmts {
        match stmt {
            Statement::ClassDeclaration(c) => {
                let name = c.id.as_ref().map_or_else(|| "AnonymousClass".to_string(), |id| id.name.to_string());
                out.push((name, c));
            }
            Statement::ExportDeclaration(exp) => {
                if let Declaration::ClassDeclaration(c) = &exp.declaration {
                    let name = c.id.as_ref().map_or_else(|| "ExportedClass".to_string(), |id| id.name.to_string());
                    out.push((name, c));
                }
            }
            Statement::ExportDefaultDeclaration(exp) => {
                if let ExportDefaultDeclarationKind::ClassDeclaration(c) = &exp.declaration {
                    let name = c.id.as_ref().map_or_else(|| "DefaultExportClass".to_string(), |id| id.name.to_string());
                    out.push((name, c));
                }
            }
            Statement::VariableDeclaration(vd) => {
                collect_var_classes(vd, out);
            }
            _ => {}
        }
    }
}

fn collect_var_classes<'a>(vd: &'a VariableDeclaration<'a>, out: &mut Vec<(String, &'a Class<'a>)>) {
    for decl in &vd.declarations {
        if let BindingPattern::BindingIdentifier(id) = &decl.id
            && let Some(init) = &decl.init
            && let Expression::ClassExpression(c) = init.get_inner_expression()
        {
            out.push((id.name.to_string(), c));
        }
    }
}

fn extract_class_registry<'a>(
    ctx: &LocalCtx<'a>,
    file_digest: &str,
    class_name: &str,
    class: &'a Class<'a>,
    program_body: &'a [Statement<'a>],
    local_classes: &[(String, &'a Class<'a>)],
) -> Option<HandleRegistryIr> {
    let methods = collect_class_methods(class);
    let stores = collect_class_stores(ctx, class, &methods);
    if stores.is_empty() {
        return None;
    }

    for store in &stores {
        if let Some(reg) = analyze_registry_methods(ctx, file_digest, class_name, store, &methods, Some(class), program_body, local_classes)
        {
            return Some(reg);
        }
    }
    None
}

fn collect_class_methods<'a>(class: &'a Class<'a>) -> Vec<MethodView<'a>> {
    let mut out = Vec::new();
    for el in &class.body.body {
        let ClassElement::MethodDefinition(m) = el else { continue };
        let Some(body) = &m.value.body else { continue };
        let Some(name) = property_key_name(&m.key) else { continue };
        out.push(MethodView {
            name,
            params: &m.value.params,
            body,
            span: m.span,
            is_constructor: m.kind == MethodDefinitionKind::Constructor,
            is_getter: m.kind == MethodDefinitionKind::Get,
        });
    }
    out
}

fn collect_class_stores<'a>(ctx: &LocalCtx<'a>, class: &'a Class<'a>, methods: &[MethodView<'a>]) -> Vec<StoreCandidate> {
    let mut stores: Vec<StoreCandidate> = Vec::new();
    let mut prop_accessibility: BTreeMap<String, Option<TSAccessibility>> = BTreeMap::new();

    for el in &class.body.body {
        let ClassElement::PropertyDefinition(p) = el else { continue };
        if p.r#static {
            continue;
        }
        let Some(store_ref) = prop_key_to_store_ref(&p.key) else { continue };
        if let StoreRef::ThisProp(ref n) = store_ref {
            prop_accessibility.insert(n.clone(), p.accessibility);
        }
        if let Some(init) = &p.value
            && let Some(kind) = classify_store_initializer(init)
        {
            let explicit_public = matches!(p.accessibility, Some(TSAccessibility::Public));
            stores.push(StoreCandidate { store_ref, kind, explicit_public, init_site: ctx.site(p.span, "backing store initialization") });
        }
    }

    for m in methods.iter().filter(|m| m.is_constructor) {
        for stmt in &m.body.statements {
            if let Statement::ExpressionStatement(es) = stmt
                && let Expression::AssignmentExpression(assign) = es.expression.get_inner_expression()
                && let Some(store_ref) = assign_target_to_store_ref(&assign.left)
                && let Some(kind) = classify_store_initializer(&assign.right)
                && !stores.iter().any(|s| s.store_ref == store_ref)
            {
                let explicit_public = match &store_ref {
                    StoreRef::ThisProp(n) => matches!(prop_accessibility.get(n).copied().flatten(), Some(TSAccessibility::Public)),
                    _ => false,
                };
                stores.push(StoreCandidate {
                    store_ref,
                    kind,
                    explicit_public,
                    init_site: ctx.site(es.span, "backing store initialization"),
                });
            }
        }
    }

    stores
}

#[allow(clippy::too_many_arguments)]
fn extract_factory_registries<'a>(
    ctx: &LocalCtx<'a>,
    file_digest: &str,
    stmts: &'a [Statement<'a>],
    local_classes: &[(String, &'a Class<'a>)],
    program: &Program,
    import_map: &BTreeMap<String, (FileId, String)>,
    out: &mut Vec<HandleRegistryIr>,
) {
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(mut reg) = extract_factory_function(ctx, file_digest, f, stmts, local_classes) {
                    inspect_external_handle_class(program, import_map, &mut reg);
                    out.push(reg);
                }
            }
            Statement::ExportDeclaration(exp) => {
                if let Declaration::FunctionDeclaration(f) = &exp.declaration
                    && let Some(mut reg) = extract_factory_function(ctx, file_digest, f, stmts, local_classes)
                {
                    inspect_external_handle_class(program, import_map, &mut reg);
                    out.push(reg);
                }
            }
            Statement::ExportDefaultDeclaration(exp) => {
                if let ExportDefaultDeclarationKind::FunctionDeclaration(f) = &exp.declaration
                    && let Some(mut reg) = extract_factory_function(ctx, file_digest, f, stmts, local_classes)
                {
                    inspect_external_handle_class(program, import_map, &mut reg);
                    out.push(reg);
                }
            }
            _ => {}
        }
    }
}

fn extract_factory_function<'a>(
    ctx: &LocalCtx<'a>,
    file_digest: &str,
    func: &'a Function<'a>,
    program_body: &'a [Statement<'a>],
    local_classes: &[(String, &'a Class<'a>)],
) -> Option<HandleRegistryIr> {
    let body = func.body.as_ref()?;
    let fn_name = func.id.as_ref().map_or_else(|| "factoryRegistry".to_string(), |id| id.name.to_string());

    let mut stores: Vec<StoreCandidate> = Vec::new();
    let mut nested_fns: Vec<MethodView<'a>> = Vec::new();
    let mut returned_obj_methods: Vec<MethodView<'a>> = Vec::new();
    let mut returned_store_escaped: BTreeSet<String> = BTreeSet::new();

    for stmt in &body.statements {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
                    let Some(init) = &decl.init else { continue };
                    if let Some(kind) = classify_store_initializer(init) {
                        stores.push(StoreCandidate {
                            store_ref: StoreRef::LocalVar(id.name.to_string()),
                            kind,
                            explicit_public: false,
                            init_site: ctx.site(decl.span, "backing store initialization"),
                        });
                    } else if let Expression::FunctionExpression(fe) = init.get_inner_expression()
                        && let Some(fbody) = &fe.body
                    {
                        nested_fns.push(MethodView {
                            name: id.name.to_string(),
                            params: &fe.params,
                            body: fbody,
                            span: decl.span,
                            is_constructor: false,
                            is_getter: false,
                        });
                    } else if let Expression::ArrowFunctionExpression(af) = init.get_inner_expression()
                        && let ArrowFunctionBody::FunctionBody(fbody) = &af.body
                    {
                        nested_fns.push(MethodView {
                            name: id.name.to_string(),
                            params: &af.params,
                            body: fbody,
                            span: decl.span,
                            is_constructor: false,
                            is_getter: false,
                        });
                    }
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && let Some(fbody) = &f.body
                {
                    nested_fns.push(MethodView {
                        name: id.name.to_string(),
                        params: &f.params,
                        body: fbody,
                        span: f.span,
                        is_constructor: false,
                        is_getter: false,
                    });
                }
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument
                    && let Expression::ObjectExpression(obj) = arg.get_inner_expression()
                {
                    for prop in &obj.properties {
                        match prop {
                            ObjectPropertyKind::ObjectProperty(op) => {
                                let Some(pname) = property_key_name(&op.key) else { continue };
                                match op.value.get_inner_expression() {
                                    Expression::FunctionExpression(fe) => {
                                        if let Some(fbody) = &fe.body {
                                            returned_obj_methods.push(MethodView {
                                                name: pname,
                                                params: &fe.params,
                                                body: fbody,
                                                span: op.span,
                                                is_constructor: false,
                                                is_getter: false,
                                            });
                                        }
                                    }
                                    Expression::ArrowFunctionExpression(af) => {
                                        if let ArrowFunctionBody::FunctionBody(fbody) = &af.body {
                                            returned_obj_methods.push(MethodView {
                                                name: pname,
                                                params: &af.params,
                                                body: fbody,
                                                span: op.span,
                                                is_constructor: false,
                                                is_getter: false,
                                            });
                                        }
                                    }
                                    Expression::Identifier(id) => {
                                        returned_store_escaped.insert(id.name.to_string());
                                    }
                                    _ => {}
                                }
                            }
                            ObjectPropertyKind::MethodProperty(mp) => {
                                if let Some(pname) = property_key_name(&mp.key)
                                    && let Some(fbody) = &mp.value.body
                                {
                                    returned_obj_methods.push(MethodView {
                                        name: pname,
                                        params: &mp.value.params,
                                        body: fbody,
                                        span: mp.span,
                                        is_constructor: false,
                                        is_getter: false,
                                    });
                                }
                            }
                            ObjectPropertyKind::SpreadProperty(_) => {}
                        }
                    }
                }
            }
            _ => {}
        }
    }

    if stores.is_empty() {
        return None;
    }
    nested_fns.extend(returned_obj_methods);
    if nested_fns.is_empty() {
        return None;
    }

    for store in &stores {
        if let Some(mut reg) = analyze_registry_methods(ctx, file_digest, &fn_name, store, &nested_fns, None, program_body, local_classes) {
            if let StoreRef::LocalVar(ref name) = store.store_ref
                && returned_store_escaped.contains(name)
            {
                push_unique_reason(
                    &mut reg.blocking_reasons,
                    format!("backing store `{}` escapes encapsulation via returned registry object", store.store_ref.display_name()),
                );
            }
            return Some(reg);
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Core Registry Analysis (shared by classes & factory closures)
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn analyze_registry_methods<'a>(
    ctx: &LocalCtx<'a>,
    file_digest: &str,
    registry_name: &str,
    store: &StoreCandidate,
    methods: &[MethodView<'a>],
    enclosing_class: Option<&'a Class<'a>>,
    program_body: &'a [Statement<'a>],
    local_classes: &[(String, &'a Class<'a>)],
) -> Option<HandleRegistryIr> {
    let getter_methods = find_store_getters(methods, &store.store_ref);
    let has_methods = find_store_has_helpers(methods, &store.store_ref);

    // 1. Find the removal method that deletes from `store.store_ref` using `handle.<keyField>`.
    let mut remove_found: Option<(RemoveMethodIr, &MethodView<'a>)> = None;
    for m in methods.iter().filter(|m| !m.is_constructor && !m.is_getter) {
        if let Some(rem) = extract_remove_method(ctx, m, &store.store_ref, store.kind, &getter_methods, &has_methods) {
            remove_found = Some((rem, m));
            break;
        }
    }
    let (remove_ir, remove_view) = remove_found?;
    let key_field = remove_ir.key_field.clone();

    // 2. Find `add` method (inserts `handle` into `store` under `handle.<keyField>`).
    let mut add_ir: Option<AddMethodIr> = None;
    for m in methods.iter().filter(|m| !m.is_constructor && !m.is_getter && m.name != remove_view.name) {
        if let Some(a) = extract_add_method(ctx, m, &store.store_ref, store.kind, &key_field, &getter_methods, &has_methods) {
            add_ir = Some(a);
            break;
        }
    }

    // 3. Find `build` / `getOrCreate` method (looks up by key, allocates fresh handle on miss, inserts).
    let add_name = add_ir.as_ref().map(|a| a.method_name.as_str());
    let mut build_ir: Option<BuildMethodIr> = None;
    let mut build_inline_notify: Option<NotifyEventIr> = None;
    let mut build_callback_reentrant = false;

    for m in methods.iter().filter(|m| !m.is_constructor && !m.is_getter && m.name != remove_view.name && Some(m.name.as_str()) != add_name)
    {
        if let Some((b, inline_notify, cb_reentrant)) =
            extract_build_method(ctx, m, &store.store_ref, store.kind, &key_field, add_name, &getter_methods, &remove_ir.method_name)
        {
            build_ir = Some(b);
            build_inline_notify = inline_notify;
            build_callback_reentrant = cb_reentrant;
            break;
        }
    }

    // Require at least one of `build` or `add` on the same store + key field to avoid false positives on plain Map wrappers.
    if build_ir.is_none() && add_ir.is_none() {
        return None;
    }

    // If `build` inserted inline without a separate `add` method, synthesize `add_ir` from `build`'s guarded insertion.
    if add_ir.is_none()
        && let Some(ref b) = build_ir
        && b.calls_add_or_sets
    {
        add_ir = Some(AddMethodIr {
            method_name: b.method_name.clone(),
            guarded_absent: true,
            notify: build_inline_notify,
            site: b.site.clone(),
        });
    }

    let add_notify = add_ir.as_ref().and_then(|a| a.notify.clone());

    // 4. Establish positive add/remove subscriber protocol & collect soundness blockers.
    let mut blocking_reasons: Vec<String> = Vec::new();
    let mut extra_sites: Vec<RemovalSite> = vec![store.init_site.clone()];

    if let Some(ref b) = build_ir {
        push_unique_site(&mut extra_sites, b.site.clone());
    }
    if let Some(ref a) = add_ir {
        push_unique_site(&mut extra_sites, a.site.clone());
        if let Some(ref n) = a.notify {
            push_unique_site(&mut extra_sites, n.site.clone());
        }
    }
    push_unique_site(&mut extra_sites, remove_ir.site.clone());
    for eff in &remove_ir.effects {
        push_unique_site(&mut extra_sites, eff.site.clone());
    }

    if store.kind == StoreBackingKind::WeakMap {
        push_unique_reason(
            &mut blocking_reasons,
            format!(
                "backing store `{}` is a WeakMap (GC-driven eviction is outside bounded handle-history scope)",
                store.store_ref.display_name()
            ),
        );
    }

    for u in &remove_ir.unmodeled_effects {
        push_unique_reason(&mut blocking_reasons, u.clone());
    }
    for eff in &remove_ir.effects {
        if let Some(u) = eff.guard.first_unmodeled() {
            push_unique_reason(&mut blocking_reasons, format!("unmodeled guard predicate in `{}`: `{u}`", remove_ir.method_name));
        }
    }

    let subscriber_protocol = resolve_subscriber_protocol(&add_notify, &remove_ir, &mut blocking_reasons);

    if subscriber_protocol.is_none() && blocking_reasons.is_empty() {
        let has_destroy = remove_ir.effects.iter().any(|e| matches!(e.kind, RemovalEffectKind::Destroy { .. }));
        let has_unguarded_delete =
            remove_ir.effects.iter().any(|e| matches!(e.kind, RemovalEffectKind::StoreDelete) && !guard_implies_identity(&e.guard));
        if has_destroy || has_unguarded_delete {
            push_unique_reason(
                &mut blocking_reasons,
                "no matching add/remove subscriber notification protocol; private cleanup is not condemned without subscriber protocol evidence"
                    .to_string(),
            );
        } else {
            return None;
        }
    }

    // 5. Check escaping internal store.
    if store.explicit_public {
        push_unique_reason(
            &mut blocking_reasons,
            format!("backing store `{}` is declared public and may be mutated externally", store.store_ref.display_name()),
        );
    }
    if let Some(escape_site) = check_store_escapes(ctx, methods, &store.store_ref) {
        push_unique_site(&mut extra_sites, escape_site);
        push_unique_reason(
            &mut blocking_reasons,
            format!(
                "backing store `{}` escapes encapsulation (returned, passed out, or aliased externally)",
                store.store_ref.display_name()
            ),
        );
    }
    if let StoreRef::ThisProp(ref prop_name) = store.store_ref
        && check_external_prop_access(program_body, enclosing_class.map(|c| c.span), prop_name)
    {
        push_unique_reason(
            &mut blocking_reasons,
            format!("backing store `{}` is accessed directly outside `{registry_name}`", store.store_ref.display_name()),
        );
    }

    // 6. Check mutable handle key field inside the registry itself.
    if let Some(mut_site) = check_registry_mutates_handle_key(ctx, methods, &key_field) {
        push_unique_site(&mut extra_sites, mut_site);
        push_unique_reason(&mut blocking_reasons, format!("handle key field `{key_field}` is mutated after allocation"));
    }

    // 7. Check reentrant destructor on registry-local methods & same-file handle class.
    if build_callback_reentrant {
        push_unique_reason(
            &mut blocking_reasons,
            "handle construction passes a callback that reentrantly mutates the registry store".to_string(),
        );
    }
    let destroy_names: Vec<(String, bool)> = remove_ir
        .effects
        .iter()
        .filter_map(|e| match &e.kind {
            RemovalEffectKind::Destroy { method_name, .. } => {
                let on_registry = methods.iter().any(|m| m.name == *method_name);
                Some((method_name.clone(), on_registry))
            }
            _ => None,
        })
        .collect();

    for (dname, on_registry) in &destroy_names {
        if *on_registry
            && method_mutates_store_or_calls_registry(
                methods,
                dname,
                &store.store_ref,
                &remove_ir.method_name,
                add_ir.as_ref().map(|a| a.method_name.as_str()),
                build_ir.as_ref().map(|b| b.method_name.as_str()),
                2,
            )
        {
            push_unique_reason(&mut blocking_reasons, format!("destructor `{dname}` reentrantly mutates the registry backing store"));
        }
    }

    if let Some(ref b) = build_ir
        && let Some(ref hclass_name) = b.constructed_class
        && let Some((_, hclass)) = local_classes.iter().find(|(n, _)| n == hclass_name)
    {
        inspect_handle_class(
            ctx,
            hclass,
            &key_field,
            &destroy_names,
            &remove_ir.method_name,
            add_ir.as_ref().map(|a| a.method_name.as_str()),
            &mut blocking_reasons,
            &mut extra_sites,
        );
    }

    let source_digests = vec![(ctx.path.to_string(), file_digest.to_string())];

    Some(HandleRegistryIr {
        path: ctx.path.to_string(),
        registry_name: registry_name.to_string(),
        store_name: store.store_ref.display_name(),
        store_kind: store.kind,
        key_field,
        build_method: build_ir,
        add_method: add_ir,
        remove_method: remove_ir,
        subscriber_protocol,
        blocking_reasons,
        source_digests,
        extra_sites,
    })
}

fn guard_implies_identity(guard: &GuardExpr) -> bool {
    match guard {
        GuardExpr::IdentityMatch => true,
        GuardExpr::And(a, b) => guard_implies_identity(a) || guard_implies_identity(b),
        _ => false,
    }
}

fn resolve_subscriber_protocol(
    add_notify: &Option<NotifyEventIr>,
    remove_ir: &RemoveMethodIr,
    blocking_reasons: &mut Vec<String>,
) -> Option<(String, String, String)> {
    let rem_notifies: Vec<(&str, &str)> = remove_ir
        .effects
        .iter()
        .filter_map(|e| match &e.kind {
            RemovalEffectKind::Notify { notifier, event_tag, .. } => Some((notifier.as_str(), event_tag.as_str())),
            _ => None,
        })
        .collect();

    match (add_notify, rem_notifies.first()) {
        (Some(add_ev), Some(&(rem_notifier, rem_tag))) => {
            if !add_ev.payload_carries_handle {
                push_unique_reason(
                    blocking_reasons,
                    format!("insertion notification `{}` does not carry the inserted handle", add_ev.notifier),
                );
                return None;
            }
            let Some(ref add_tag) = add_ev.event_tag else {
                push_unique_reason(
                    blocking_reasons,
                    format!("insertion notification `{}` has dynamic/unknown event type", add_ev.notifier),
                );
                return None;
            };
            if add_ev.notifier != rem_notifier {
                push_unique_reason(
                    blocking_reasons,
                    format!(
                        "add notification uses `{}` while remove notification uses `{}` (unmatched subscriber protocol)",
                        add_ev.notifier, rem_notifier
                    ),
                );
                return None;
            }
            if add_tag == rem_tag {
                push_unique_reason(
                    blocking_reasons,
                    format!("add and remove notifications share identical tag `{add_tag}` (ambiguous lifecycle protocol)"),
                );
                return None;
            }
            Some((rem_notifier.to_string(), add_tag.clone(), rem_tag.to_string()))
        }
        (None, Some(&(rem_notifier, rem_tag))) => {
            push_unique_reason(
                blocking_reasons,
                format!("removal emits `{rem_notifier}({rem_tag})` without a matching insertion notification on add"),
            );
            None
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Getter Helper Identification
// ---------------------------------------------------------------------------

fn find_store_getters(methods: &[MethodView<'_>], store: &StoreRef) -> BTreeSet<String> {
    let mut getters = BTreeSet::new();
    for m in methods.iter().filter(|m| !m.is_constructor && !m.is_getter) {
        let Some(param) = first_param_name(m.params) else { continue };
        let Some(ret_expr) = single_return_expr(m.body) else { continue };
        if is_store_get(ret_expr, store, |arg| is_ident(arg, &param)) {
            getters.insert(m.name.clone());
        }
    }
    getters
}

fn find_store_has_helpers(methods: &[MethodView<'_>], store: &StoreRef) -> BTreeSet<String> {
    let mut helpers = BTreeSet::new();
    for m in methods.iter().filter(|m| !m.is_constructor && !m.is_getter) {
        let Some(param) = first_param_name(m.params) else { continue };
        let Some(ret_expr) = single_return_expr(m.body) else { continue };
        if is_store_has(ret_expr, store, |arg| is_ident(arg, &param)) {
            helpers.insert(m.name.clone());
        }
    }
    helpers
}

// ---------------------------------------------------------------------------
// Removal Method Extraction
// ---------------------------------------------------------------------------

struct RemoveWalkEnv<'a> {
    ctx: &'a LocalCtx<'a>,
    store: &'a StoreRef,
    store_kind: StoreBackingKind,
    handle_param: String,
    key_field: Option<String>,
    lookup_var: Option<String>,
    key_aliases: BTreeMap<String, String>,
    lookup_vars: BTreeMap<String, String>,
    getter_methods: &'a BTreeSet<String>,
    has_methods: &'a BTreeSet<String>,
    effects: Vec<RemovalEffectIr>,
    unmodeled_effects: Vec<String>,
}

fn extract_remove_method<'a>(
    ctx: &LocalCtx<'a>,
    method: &MethodView<'a>,
    store: &StoreRef,
    store_kind: StoreBackingKind,
    getter_methods: &BTreeSet<String>,
    has_methods: &BTreeSet<String>,
) -> Option<RemoveMethodIr> {
    let handle_param = first_param_name(method.params)?;
    let mut env = RemoveWalkEnv {
        ctx,
        store,
        store_kind,
        handle_param: handle_param.clone(),
        key_field: None,
        lookup_var: None,
        key_aliases: BTreeMap::new(),
        lookup_vars: BTreeMap::new(),
        getter_methods,
        has_methods,
        effects: Vec::new(),
        unmodeled_effects: Vec::new(),
    };

    let mut guards: Vec<GuardExpr> = Vec::new();
    walk_remove_stmts(&mut env, &method.body.statements, &mut guards);

    let has_delete = env.effects.iter().any(|e| matches!(e.kind, RemovalEffectKind::StoreDelete));
    if !has_delete {
        return None;
    }
    let key_field = env.key_field?;

    Some(RemoveMethodIr {
        method_name: method.name.clone(),
        handle_param,
        lookup_var: env.lookup_var,
        key_field,
        effects: env.effects,
        unmodeled_effects: env.unmodeled_effects,
        site: ctx.site(method.span, format!("remove method `{}`", method.name)),
    })
}

fn walk_remove_stmts(env: &mut RemoveWalkEnv<'_>, stmts: &[Statement<'_>], guards: &mut Vec<GuardExpr>) {
    let saved_len = guards.len();
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                handle_remove_var_decl(env, vd);
            }
            Statement::BlockStatement(block) => {
                walk_remove_stmts(env, &block.body, guards);
            }
            Statement::IfStatement(if_stmt) => {
                handle_remove_if(env, if_stmt, guards);
            }
            Statement::ExpressionStatement(es) => {
                let guard = fold_guards(guards);
                handle_remove_expr_stmt(env, &es.expression, &guard, es.span);
            }
            Statement::ForOfStatement(fo) => {
                let guard = fold_guards(guards);
                handle_remove_for_of(env, fo, &guard);
            }
            Statement::TryStatement(ts) => {
                walk_remove_stmts(env, &ts.block.body, guards);
                if let Some(fin) = &ts.finalizer {
                    walk_remove_stmts(env, &fin.body, guards);
                }
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    let guard = fold_guards(guards);
                    handle_remove_expr_stmt(env, arg, &guard, ret.span);
                }
            }
            _ => {}
        }
    }
    guards.truncate(saved_len);
}

fn handle_remove_var_decl(env: &mut RemoveWalkEnv<'_>, vd: &VariableDeclaration<'_>) {
    for decl in &vd.declarations {
        let Some(init) = &decl.init else { continue };
        match &decl.id {
            BindingPattern::BindingIdentifier(id) => {
                let name = id.name.to_string();
                if let Some(prop) = extract_member_prop_on_ident(init, &env.handle_param) {
                    env.key_aliases.insert(name, prop);
                    continue;
                }
                if let Some(kf) = extract_lookup_key_field(env, init) {
                    if env.key_field.is_none() {
                        env.key_field = Some(kf.clone());
                    }
                    if env.lookup_var.is_none() {
                        env.lookup_var = Some(name.clone());
                    }
                    env.lookup_vars.insert(name, kf);
                }
            }
            BindingPattern::ObjectPattern(obj) if is_ident(init, &env.handle_param) => {
                for prop in &obj.properties {
                    if let Some(kname) = property_key_name(&prop.key)
                        && let BindingPattern::BindingIdentifier(bid) = &prop.value
                    {
                        env.key_aliases.insert(bid.name.to_string(), kname);
                    }
                }
            }
            _ => {}
        }
    }
}

fn handle_remove_if(env: &mut RemoveWalkEnv<'_>, if_stmt: &IfStatement<'_>, guards: &mut Vec<GuardExpr>) {
    let test_inner = if_stmt.test.get_inner_expression();
    if let Some(kf) = extract_store_delete_key_field(env, test_inner) {
        if env.key_field.is_none() {
            env.key_field = Some(kf);
        }
        let guard = fold_guards(guards);
        env.effects.push(RemovalEffectIr {
            kind: RemovalEffectKind::StoreDelete,
            guard,
            site: env.ctx.site(if_stmt.test.span(), "backing store deletion"),
        });
        guards.push(GuardExpr::SlotPresent);
        walk_remove_branch(env, &if_stmt.consequent, guards);
        guards.pop();
        if let Some(alt) = &if_stmt.alternate {
            guards.push(GuardExpr::Not(Box::new(GuardExpr::SlotPresent)));
            walk_remove_branch(env, alt, guards);
            guards.pop();
        }
        return;
    }

    let cond = lower_guard(env, &if_stmt.test);
    if if_stmt.alternate.is_none() && stmt_always_exits(&if_stmt.consequent) {
        guards.push(cond.clone());
        walk_remove_branch(env, &if_stmt.consequent, guards);
        guards.pop();
        guards.push(negate_guard(cond));
        return;
    }

    guards.push(cond.clone());
    walk_remove_branch(env, &if_stmt.consequent, guards);
    guards.pop();

    if let Some(alt) = &if_stmt.alternate {
        guards.push(negate_guard(cond));
        walk_remove_branch(env, alt, guards);
        guards.pop();
    }
}

fn walk_remove_branch(env: &mut RemoveWalkEnv<'_>, stmt: &Statement<'_>, guards: &mut Vec<GuardExpr>) {
    match stmt {
        Statement::BlockStatement(b) => walk_remove_stmts(env, &b.body, guards),
        other => walk_remove_stmts(env, std::slice::from_ref(other), guards),
    }
}

fn stmt_always_exits(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(_) | Statement::ThrowStatement(_) => true,
        Statement::BlockStatement(b) => b.body.last().is_some_and(stmt_always_exits),
        _ => false,
    }
}

fn handle_remove_expr_stmt(env: &mut RemoveWalkEnv<'_>, expr: &Expression<'_>, guard: &GuardExpr, stmt_span: Span) {
    let inner = expr.get_inner_expression();

    if let Some(kf) = extract_store_delete_key_field(env, inner) {
        if let Some(ref existing) = env.key_field {
            if *existing != kf {
                env.unmodeled_effects.push(format!("store deletion key `{kf}` differs from lookup key `{existing}`"));
                return;
            }
        } else {
            env.key_field = Some(kf);
        }
        env.effects.push(RemovalEffectIr {
            kind: RemovalEffectKind::StoreDelete,
            guard: guard.clone(),
            site: env.ctx.site(stmt_span, "backing store deletion"),
        });
        return;
    }

    if is_any_store_delete(inner, env.store, env.store_kind) {
        env.unmodeled_effects.push(format!("store deletion uses an unmodeled key expression `{}`", env.ctx.snippet(stmt_span)));
        return;
    }

    let Expression::CallExpression(call) = inner else { return };

    if let Some(cb_stmts) = extract_sync_batch_callback(call) {
        let mut inner_guards = vec![guard.clone()];
        walk_remove_stmts(env, cb_stmts, &mut inner_guards);
        return;
    }

    if let Some(ev) = extract_foreach_listener_notify(env.ctx, call, &env.handle_param, &env.lookup_vars) {
        record_remove_notify(env, ev, guard);
        return;
    }

    if let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression() {
        let obj = mem.object.get_inner_expression();
        let method_name = mem.property.name.to_string();
        if is_ident(obj, &env.handle_param) {
            env.effects.push(RemovalEffectIr {
                kind: RemovalEffectKind::Destroy { method_name: method_name.clone(), receiver: EffectTarget::HandleArg },
                guard: guard.clone(),
                site: env.ctx.site(stmt_span, format!("handle destructor `{}.{method_name}()`", env.handle_param)),
            });
            return;
        }
        if let Expression::Identifier(id) = obj
            && env.lookup_vars.contains_key(id.name.as_str())
        {
            env.effects.push(RemovalEffectIr {
                kind: RemovalEffectKind::Destroy { method_name: method_name.clone(), receiver: EffectTarget::CurrentSlot },
                guard: guard.clone(),
                site: env.ctx.site(stmt_span, format!("slot destructor `{}.{method_name}()`", id.name)),
            });
            return;
        }
    }

    if let Some(ev) = extract_notify_call(env.ctx, call, &env.handle_param, &env.lookup_vars, stmt_span) {
        record_remove_notify(env, ev, guard);
        return;
    }

    if call.arguments.len() == 1
        && let Some(arg_expr) = call.arguments[0].as_expression()
    {
        let receiver = if is_ident(arg_expr, &env.handle_param) {
            Some(EffectTarget::HandleArg)
        } else if let Expression::Identifier(id) = arg_expr.get_inner_expression()
            && env.lookup_vars.contains_key(id.name.as_str())
        {
            Some(EffectTarget::CurrentSlot)
        } else {
            None
        };
        if let Some(receiver) = receiver
            && let Some(callee_name) = simple_callee_name(call)
            && !env.getter_methods.contains(&callee_name)
            && !env.has_methods.contains(&callee_name)
        {
            env.effects.push(RemovalEffectIr {
                kind: RemovalEffectKind::Destroy { method_name: callee_name.clone(), receiver },
                guard: guard.clone(),
                site: env.ctx.site(stmt_span, format!("handle cleanup `{callee_name}(...)`")),
            });
        }
    }
}

fn handle_remove_for_of(env: &mut RemoveWalkEnv<'_>, fo: &ForOfStatement<'_>, guard: &GuardExpr) {
    let Some(listener_source) = extract_listener_iterable_name(&fo.right) else { return };
    let body_stmts: &[Statement<'_>] = match &fo.body {
        Statement::BlockStatement(b) => &b.body,
        other => std::slice::from_ref(other),
    };
    for s in body_stmts {
        if let Statement::ExpressionStatement(es) = s
            && let Expression::CallExpression(call) = es.expression.get_inner_expression()
            && let Some(ev) = extract_event_args(env.ctx, &listener_source, &call.arguments, &env.handle_param, &env.lookup_vars, es.span)
        {
            record_remove_notify(env, ev, guard);
        }
    }
}

fn record_remove_notify(env: &mut RemoveWalkEnv<'_>, ev: NotifyEventIr, guard: &GuardExpr) {
    let Some(event_tag) = ev.event_tag else {
        env.unmodeled_effects.push(format!("removal notification `{}` uses a dynamic or non-literal event tag", ev.notifier));
        return;
    };
    if !ev.payload_carries_handle {
        env.unmodeled_effects.push(format!("removal notification `{}` does not carry the removed handle in its payload", ev.notifier));
        return;
    }
    let payload_target = ev.payload_target.unwrap_or(EffectTarget::HandleArg);
    env.effects.push(RemovalEffectIr {
        kind: RemovalEffectKind::Notify { notifier: ev.notifier, event_tag, payload_target },
        guard: guard.clone(),
        site: ev.site,
    });
}

fn lower_guard(env: &mut RemoveWalkEnv<'_>, expr: &Expression<'_>) -> GuardExpr {
    let inner = expr.get_inner_expression();
    match inner {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => negate_guard(lower_guard(env, &u.argument)),
        Expression::LogicalExpression(l) => {
            let lhs = lower_guard(env, &l.left);
            let rhs = lower_guard(env, &l.right);
            match l.operator {
                LogicalOperator::And => combine_and(lhs, rhs),
                LogicalOperator::Or => GuardExpr::Or(Box::new(lhs), Box::new(rhs)),
                LogicalOperator::Coalesce => GuardExpr::Unmodeled(env.ctx.snippet(inner.span())),
            }
        }
        Expression::Identifier(id) if env.lookup_vars.contains_key(id.name.as_str()) => GuardExpr::SlotPresent,
        Expression::CallExpression(call) => {
            if matches!(call.callee.get_inner_expression(), Expression::Identifier(id) if id.name == "Boolean")
                && call.arguments.len() == 1
                && let Some(arg) = call.arguments[0].as_expression()
                && is_lookup_expr(env, arg)
            {
                return GuardExpr::SlotPresent;
            }
            if let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression()
                && matches!(mem.object.get_inner_expression(), Expression::Identifier(id) if id.name == "Object")
                && mem.property.name == "is"
                && call.arguments.len() == 2
                && let (Some(a), Some(b)) = (call.arguments[0].as_expression(), call.arguments[1].as_expression())
                && is_identity_pair(env, a, b)
            {
                return GuardExpr::IdentityMatch;
            }
            if let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression()
                && matches!(mem.object.get_inner_expression(), Expression::Identifier(id) if id.name == "Object")
                && mem.property.name == "hasOwn"
                && call.arguments.len() == 2
                && let (Some(a), Some(b)) = (call.arguments[0].as_expression(), call.arguments[1].as_expression())
                && matches_store_ref(a, env.store)
                && resolve_handle_key_expr(b, &env.handle_param, &env.key_aliases).is_some()
            {
                return GuardExpr::SlotPresent;
            }
            if is_store_has_or_get_key(env, inner) {
                return GuardExpr::SlotPresent;
            }
            GuardExpr::Unmodeled(env.ctx.snippet(inner.span()))
        }
        Expression::BinaryExpression(bin) => match bin.operator {
            BinaryOperator::StrictEquality | BinaryOperator::Equality => {
                if is_identity_pair(env, &bin.left, &bin.right) {
                    GuardExpr::IdentityMatch
                } else if is_nullish_pair(env, &bin.left, &bin.right) {
                    GuardExpr::Not(Box::new(GuardExpr::SlotPresent))
                } else {
                    GuardExpr::Unmodeled(env.ctx.snippet(inner.span()))
                }
            }
            BinaryOperator::StrictInequality | BinaryOperator::Inequality => {
                if is_identity_pair(env, &bin.left, &bin.right) {
                    GuardExpr::Not(Box::new(GuardExpr::IdentityMatch))
                } else if is_nullish_pair(env, &bin.left, &bin.right) {
                    GuardExpr::SlotPresent
                } else {
                    GuardExpr::Unmodeled(env.ctx.snippet(inner.span()))
                }
            }
            BinaryOperator::In => {
                if matches_store_ref(&bin.right, env.store)
                    && resolve_handle_key_expr(&bin.left, &env.handle_param, &env.key_aliases).is_some()
                {
                    GuardExpr::SlotPresent
                } else {
                    GuardExpr::Unmodeled(env.ctx.snippet(inner.span()))
                }
            }
            _ => GuardExpr::Unmodeled(env.ctx.snippet(inner.span())),
        },
        Expression::ComputedMemberExpression(_) if is_lookup_expr(env, inner) => GuardExpr::SlotPresent,
        _ => GuardExpr::Unmodeled(env.ctx.snippet(inner.span())),
    }
}

fn is_lookup_expr(env: &mut RemoveWalkEnv<'_>, expr: &Expression<'_>) -> bool {
    let inner = expr.get_inner_expression();
    if let Expression::Identifier(id) = inner
        && env.lookup_vars.contains_key(id.name.as_str())
    {
        return true;
    }
    if let Some(kf) = extract_lookup_key_field(env, inner) {
        if env.key_field.is_none() {
            env.key_field = Some(kf);
        }
        return true;
    }
    false
}

fn is_identity_pair(env: &mut RemoveWalkEnv<'_>, a: &Expression<'_>, b: &Expression<'_>) -> bool {
    (is_lookup_expr(env, a) && is_ident(b, &env.handle_param)) || (is_ident(a, &env.handle_param) && is_lookup_expr(env, b))
}

fn is_nullish_pair(env: &mut RemoveWalkEnv<'_>, a: &Expression<'_>, b: &Expression<'_>) -> bool {
    (is_lookup_expr(env, a) && is_null_or_undefined(b)) || (is_null_or_undefined(a) && is_lookup_expr(env, b))
}

fn is_null_or_undefined(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::NullLiteral(_) => true,
        Expression::Identifier(id) if id.name == "undefined" => true,
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Void => true,
        _ => false,
    }
}

fn is_store_has_or_get_key(env: &mut RemoveWalkEnv<'_>, expr: &Expression<'_>) -> bool {
    let mut found_kf = None;
    let matched = is_store_has(expr, env.store, |arg| {
        if let Some(kf) = resolve_handle_key_expr(arg, &env.handle_param, &env.key_aliases) {
            found_kf = Some(kf);
            true
        } else {
            false
        }
    }) || is_this_helper_call(expr, env.has_methods, |arg| {
        if let Some(kf) = resolve_handle_key_expr(arg, &env.handle_param, &env.key_aliases) {
            found_kf = Some(kf);
            true
        } else {
            false
        }
    }) || is_store_get(expr, env.store, |arg| {
        if let Some(kf) = resolve_handle_key_expr(arg, &env.handle_param, &env.key_aliases) {
            found_kf = Some(kf);
            true
        } else {
            false
        }
    }) || is_this_helper_call(expr, env.getter_methods, |arg| {
        if let Some(kf) = resolve_handle_key_expr(arg, &env.handle_param, &env.key_aliases) {
            found_kf = Some(kf);
            true
        } else {
            false
        }
    });
    if matched && env.key_field.is_none() {
        env.key_field = found_kf;
    }
    matched
}

fn extract_lookup_key_field(env: &RemoveWalkEnv<'_>, expr: &Expression<'_>) -> Option<String> {
    let mut found = None;
    if is_store_get(expr, env.store, |arg| {
        found = resolve_handle_key_expr(arg, &env.handle_param, &env.key_aliases);
        found.is_some()
    }) {
        return found;
    }
    if is_this_helper_call(expr, env.getter_methods, |arg| {
        found = resolve_handle_key_expr(arg, &env.handle_param, &env.key_aliases);
        found.is_some()
    }) {
        return found;
    }
    None
}

fn extract_store_delete_key_field(env: &RemoveWalkEnv<'_>, expr: &Expression<'_>) -> Option<String> {
    let inner = expr.get_inner_expression();
    match inner {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression()
                && mem.property.name == "delete"
                && matches_store_ref(&mem.object, env.store)
                && call.arguments.len() == 1
                && let Some(arg) = call.arguments[0].as_expression()
            {
                return resolve_handle_key_expr(arg, &env.handle_param, &env.key_aliases);
            }
            None
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Delete => {
            if let Expression::ComputedMemberExpression(cm) = u.argument.get_inner_expression()
                && matches_store_ref(&cm.object, env.store)
            {
                return resolve_handle_key_expr(&cm.expression, &env.handle_param, &env.key_aliases);
            }
            None
        }
        _ => None,
    }
}

fn is_any_store_delete(expr: &Expression<'_>, store: &StoreRef, store_kind: StoreBackingKind) -> bool {
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => {
            matches!(
                call.callee.get_inner_expression(),
                Expression::StaticMemberExpression(mem)
                    if mem.property.name == "delete" && matches_store_ref(&mem.object, store)
            )
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Delete && store_kind == StoreBackingKind::RecordObject => {
            matches!(
                u.argument.get_inner_expression(),
                Expression::ComputedMemberExpression(cm) if matches_store_ref(&cm.object, store)
            )
        }
        _ => false,
    }
}

fn negate_guard(g: GuardExpr) -> GuardExpr {
    match g {
        GuardExpr::Not(inner) => *inner,
        other => GuardExpr::Not(Box::new(other)),
    }
}

fn combine_and(a: GuardExpr, b: GuardExpr) -> GuardExpr {
    if a.is_true() {
        b
    } else if b.is_true() {
        a
    } else {
        GuardExpr::And(Box::new(a), Box::new(b))
    }
}

fn fold_guards(guards: &[GuardExpr]) -> GuardExpr {
    guards.iter().cloned().fold(GuardExpr::True, combine_and)
}

// ---------------------------------------------------------------------------
// Add Method Extraction
// ---------------------------------------------------------------------------

fn extract_add_method<'a>(
    ctx: &LocalCtx<'a>,
    method: &MethodView<'a>,
    store: &StoreRef,
    store_kind: StoreBackingKind,
    key_field: &str,
    getter_methods: &BTreeSet<String>,
    has_methods: &BTreeSet<String>,
) -> Option<AddMethodIr> {
    let handle_param = first_param_name(method.params)?;
    let mut key_aliases: BTreeMap<String, String> = BTreeMap::new();
    let mut has_set = false;
    let mut guarded_absent = false;
    let mut notify: Option<NotifyEventIr> = None;

    scan_add_stmts(
        ctx,
        &method.body.statements,
        store,
        store_kind,
        &handle_param,
        key_field,
        getter_methods,
        has_methods,
        &mut key_aliases,
        false,
        &mut has_set,
        &mut guarded_absent,
        &mut notify,
    );

    if !has_set {
        return None;
    }

    Some(AddMethodIr {
        method_name: method.name.clone(),
        guarded_absent,
        notify,
        site: ctx.site(method.span, format!("insert method `{}`", method.name)),
    })
}

#[allow(clippy::too_many_arguments)]
fn scan_add_stmts(
    ctx: &LocalCtx<'_>,
    stmts: &[Statement<'_>],
    store: &StoreRef,
    store_kind: StoreBackingKind,
    handle_param: &str,
    key_field: &str,
    getter_methods: &BTreeSet<String>,
    has_methods: &BTreeSet<String>,
    key_aliases: &mut BTreeMap<String, String>,
    in_absent_guard: bool,
    has_set: &mut bool,
    guarded_absent: &mut bool,
    notify: &mut Option<NotifyEventIr>,
) {
    let mut absent_active = in_absent_guard;
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let BindingPattern::BindingIdentifier(id) = &decl.id
                        && let Some(init) = &decl.init
                        && let Some(prop) = extract_member_prop_on_ident(init, handle_param)
                    {
                        key_aliases.insert(id.name.to_string(), prop);
                    }
                }
            }
            Statement::BlockStatement(b) => {
                scan_add_stmts(
                    ctx,
                    &b.body,
                    store,
                    store_kind,
                    handle_param,
                    key_field,
                    getter_methods,
                    has_methods,
                    key_aliases,
                    absent_active,
                    has_set,
                    guarded_absent,
                    notify,
                );
            }
            Statement::IfStatement(if_stmt) => {
                let is_absent_test =
                    is_absent_slot_check(&if_stmt.test, store, handle_param, key_field, key_aliases, getter_methods, has_methods);
                let is_present_test =
                    is_present_slot_check(&if_stmt.test, store, handle_param, key_field, key_aliases, getter_methods, has_methods);
                if if_stmt.alternate.is_none() && is_present_test && stmt_always_exits(&if_stmt.consequent) {
                    absent_active = true;
                    continue;
                }
                let branch_stmts: &[Statement<'_>] = match &if_stmt.consequent {
                    Statement::BlockStatement(b) => &b.body,
                    other => std::slice::from_ref(other),
                };
                scan_add_stmts(
                    ctx,
                    branch_stmts,
                    store,
                    store_kind,
                    handle_param,
                    key_field,
                    getter_methods,
                    has_methods,
                    key_aliases,
                    absent_active || is_absent_test,
                    has_set,
                    guarded_absent,
                    notify,
                );
            }
            Statement::ExpressionStatement(es) => {
                let inner = es.expression.get_inner_expression();
                if is_store_set_handle(inner, store, store_kind, handle_param, key_field, key_aliases) {
                    *has_set = true;
                    if absent_active {
                        *guarded_absent = true;
                    }
                    continue;
                }
                if let Expression::CallExpression(call) = inner {
                    if let Some(cb_stmts) = extract_sync_batch_callback(call) {
                        scan_add_stmts(
                            ctx,
                            cb_stmts,
                            store,
                            store_kind,
                            handle_param,
                            key_field,
                            getter_methods,
                            has_methods,
                            key_aliases,
                            absent_active,
                            has_set,
                            guarded_absent,
                            notify,
                        );
                        continue;
                    }
                    if notify.is_none() {
                        let empty_lookup = BTreeMap::new();
                        if let Some(ev) = extract_foreach_listener_notify(ctx, call, handle_param, &empty_lookup)
                            .or_else(|| extract_notify_call(ctx, call, handle_param, &empty_lookup, es.span))
                        {
                            *notify = Some(ev);
                        }
                    }
                }
            }
            Statement::ForOfStatement(fo) => {
                if notify.is_none()
                    && let Some(listener_source) = extract_listener_iterable_name(&fo.right)
                {
                    let body_stmts: &[Statement<'_>] = match &fo.body {
                        Statement::BlockStatement(b) => &b.body,
                        other => std::slice::from_ref(other),
                    };
                    let empty_lookup = BTreeMap::new();
                    for s in body_stmts {
                        if let Statement::ExpressionStatement(es) = s
                            && let Expression::CallExpression(call) = es.expression.get_inner_expression()
                            && let Some(ev) =
                                extract_event_args(ctx, &listener_source, &call.arguments, handle_param, &empty_lookup, es.span)
                        {
                            *notify = Some(ev);
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

fn is_present_slot_check(
    expr: &Expression<'_>,
    store: &StoreRef,
    handle_param: &str,
    key_field: &str,
    key_aliases: &BTreeMap<String, String>,
    getter_methods: &BTreeSet<String>,
    has_methods: &BTreeSet<String>,
) -> bool {
    let matches_key = |arg: &Expression<'_>| resolve_handle_key_expr(arg, handle_param, key_aliases).as_deref() == Some(key_field);
    is_store_has(expr, store, matches_key)
        || is_this_helper_call(expr, has_methods, matches_key)
        || is_store_get(expr, store, matches_key)
        || is_this_helper_call(expr, getter_methods, matches_key)
}

fn is_absent_slot_check(
    expr: &Expression<'_>,
    store: &StoreRef,
    handle_param: &str,
    key_field: &str,
    key_aliases: &BTreeMap<String, String>,
    getter_methods: &BTreeSet<String>,
    has_methods: &BTreeSet<String>,
) -> bool {
    let inner = expr.get_inner_expression();
    match inner {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            is_present_slot_check(&u.argument, store, handle_param, key_field, key_aliases, getter_methods, has_methods)
        }
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            (is_present_slot_check(&b.left, store, handle_param, key_field, key_aliases, getter_methods, has_methods)
                && is_null_or_undefined(&b.right))
                || (is_null_or_undefined(&b.left)
                    && is_present_slot_check(&b.right, store, handle_param, key_field, key_aliases, getter_methods, has_methods))
        }
        _ => false,
    }
}

fn is_store_set_handle(
    expr: &Expression<'_>,
    store: &StoreRef,
    store_kind: StoreBackingKind,
    handle_param: &str,
    key_field: &str,
    key_aliases: &BTreeMap<String, String>,
) -> bool {
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression()
                && mem.property.name == "set"
                && matches_store_ref(&mem.object, store)
                && call.arguments.len() == 2
                && let (Some(k_arg), Some(v_arg)) = (call.arguments[0].as_expression(), call.arguments[1].as_expression())
            {
                return resolve_handle_key_expr(k_arg, handle_param, key_aliases).as_deref() == Some(key_field)
                    && is_ident(v_arg, handle_param);
            }
            false
        }
        Expression::AssignmentExpression(assign) if store_kind == StoreBackingKind::RecordObject => {
            if let AssignmentTarget::ComputedMemberExpression(cm) = &assign.left
                && matches_store_ref(&cm.object, store)
            {
                return resolve_handle_key_expr(&cm.expression, handle_param, key_aliases).as_deref() == Some(key_field)
                    && is_ident(&assign.right, handle_param);
            }
            false
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Build / Get-or-Create Method Extraction
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn extract_build_method<'a>(
    ctx: &LocalCtx<'a>,
    method: &MethodView<'a>,
    store: &StoreRef,
    store_kind: StoreBackingKind,
    key_field: &str,
    add_name: Option<&str>,
    getter_methods: &BTreeSet<String>,
    remove_name: &str,
) -> Option<(BuildMethodIr, Option<NotifyEventIr>, bool)> {
    let mut handle_var: Option<String> = None;
    let mut key_var: Option<String> = None;
    let mut allocates_fresh = false;
    let mut calls_add_or_sets = false;
    let mut key_bound_to_handle = false;
    let mut constructed_class: Option<String> = None;
    let mut inline_notify: Option<NotifyEventIr> = None;
    let mut callback_reentrant = false;

    for stmt in &method.body.statements {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
                    let Some(init) = &decl.init else { continue };
                    if handle_var.is_none()
                        && let Some(kv) = extract_any_lookup_key_var(init, store, getter_methods)
                    {
                        handle_var = Some(id.name.to_string());
                        key_var = kv;
                        continue;
                    }
                    if handle_var.is_some()
                        && !allocates_fresh
                        && let Some((cls, bound, cb_reent)) =
                            inspect_allocation_expr(init, key_field, key_var.as_deref(), store, remove_name)
                    {
                        allocates_fresh = true;
                        key_bound_to_handle = bound;
                        constructed_class = cls;
                        callback_reentrant |= cb_reent;
                        handle_var = Some(id.name.to_string());
                    }
                }
            }
            Statement::IfStatement(if_stmt) => {
                let Some(ref hvar) = handle_var else { continue };
                if is_ident_present(&if_stmt.test, hvar) && stmt_returns_ident(&if_stmt.consequent, hvar) {
                    continue;
                }
                if is_ident_absent(&if_stmt.test, hvar) {
                    let body_stmts: &[Statement<'_>] = match &if_stmt.consequent {
                        Statement::BlockStatement(b) => &b.body,
                        other => std::slice::from_ref(other),
                    };
                    scan_build_alloc_stmts(
                        ctx,
                        body_stmts,
                        hvar,
                        key_field,
                        key_var.as_deref(),
                        store,
                        store_kind,
                        add_name,
                        remove_name,
                        &mut allocates_fresh,
                        &mut calls_add_or_sets,
                        &mut key_bound_to_handle,
                        &mut constructed_class,
                        &mut inline_notify,
                        &mut callback_reentrant,
                    );
                }
            }
            Statement::ExpressionStatement(_) => {
                let Some(ref hvar) = handle_var else { continue };
                if allocates_fresh {
                    scan_build_alloc_stmts(
                        ctx,
                        std::slice::from_ref(stmt),
                        hvar,
                        key_field,
                        key_var.as_deref(),
                        store,
                        store_kind,
                        add_name,
                        remove_name,
                        &mut allocates_fresh,
                        &mut calls_add_or_sets,
                        &mut key_bound_to_handle,
                        &mut constructed_class,
                        &mut inline_notify,
                        &mut callback_reentrant,
                    );
                }
            }
            _ => {}
        }
    }

    if !allocates_fresh || !calls_add_or_sets {
        return None;
    }

    Some((
        BuildMethodIr {
            method_name: method.name.clone(),
            allocates_fresh,
            calls_add_or_sets,
            key_bound_to_handle,
            constructed_class,
            site: ctx.site(method.span, format!("get-or-create method `{}`", method.name)),
        },
        inline_notify,
        callback_reentrant,
    ))
}

#[allow(clippy::too_many_arguments)]
fn scan_build_alloc_stmts(
    ctx: &LocalCtx<'_>,
    stmts: &[Statement<'_>],
    handle_var: &str,
    key_field: &str,
    key_var: Option<&str>,
    store: &StoreRef,
    store_kind: StoreBackingKind,
    add_name: Option<&str>,
    remove_name: &str,
    allocates_fresh: &mut bool,
    calls_add_or_sets: &mut bool,
    key_bound_to_handle: &mut bool,
    constructed_class: &mut Option<String>,
    inline_notify: &mut Option<NotifyEventIr>,
    callback_reentrant: &mut bool,
) {
    for stmt in stmts {
        let Statement::ExpressionStatement(es) = stmt else { continue };
        let inner = es.expression.get_inner_expression();

        if let Expression::AssignmentExpression(assign) = inner
            && let AssignmentTarget::AssignmentTargetIdentifier(id) = &assign.left
            && id.name == handle_var
            && let Some((cls, bound, cb_reent)) = inspect_allocation_expr(&assign.right, key_field, key_var, store, remove_name)
        {
            *allocates_fresh = true;
            *key_bound_to_handle |= bound;
            if constructed_class.is_none() {
                *constructed_class = cls;
            }
            *callback_reentrant |= cb_reent;
            continue;
        }

        if let Expression::CallExpression(call) = inner {
            if let Some(aname) = add_name
                && simple_callee_name(call).as_deref() == Some(aname)
                && call.arguments.len() == 1
                && call.arguments[0].as_expression().is_some_and(|a| is_ident(a, handle_var))
            {
                *calls_add_or_sets = true;
                continue;
            }
            if let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression()
                && mem.property.name == "set"
                && matches_store_ref(&mem.object, store)
                && call.arguments.len() == 2
                && call.arguments[1].as_expression().is_some_and(|a| is_ident(a, handle_var))
            {
                *calls_add_or_sets = true;
                continue;
            }
            if inline_notify.is_none() {
                let empty_lookup = BTreeMap::new();
                if let Some(ev) = extract_foreach_listener_notify(ctx, call, handle_var, &empty_lookup)
                    .or_else(|| extract_notify_call(ctx, call, handle_var, &empty_lookup, es.span))
                {
                    *inline_notify = Some(ev);
                }
            }
        }

        if store_kind == StoreBackingKind::RecordObject
            && let Expression::AssignmentExpression(assign) = inner
            && let AssignmentTarget::ComputedMemberExpression(cm) = &assign.left
            && matches_store_ref(&cm.object, store)
            && is_ident(&assign.right, handle_var)
        {
            *calls_add_or_sets = true;
        }
    }
}

fn inspect_allocation_expr(
    expr: &Expression<'_>,
    key_field: &str,
    key_var: Option<&str>,
    store: &StoreRef,
    remove_name: &str,
) -> Option<(Option<String>, bool, bool)> {
    let inner = expr.get_inner_expression();
    match inner {
        Expression::NewExpression(new_expr) => {
            let cls = match new_expr.callee.get_inner_expression() {
                Expression::Identifier(id) => Some(id.name.to_string()),
                _ => None,
            };
            let mut bound = false;
            let mut cb_reentrant = false;
            for arg in &new_expr.arguments {
                let Some(ae) = arg.as_expression() else { continue };
                if key_var.is_some_and(|kv| is_ident(ae, kv)) {
                    bound = true;
                }
                if let Expression::ObjectExpression(obj) = ae.get_inner_expression() {
                    for prop in &obj.properties {
                        let ObjectPropertyKind::ObjectProperty(op) = prop else { continue };
                        if property_key_name(&op.key).as_deref() == Some(key_field) {
                            bound = true;
                        }
                        if expr_contains_reentrant_callback(&op.value, store, remove_name) {
                            cb_reentrant = true;
                        }
                    }
                } else if expr_contains_reentrant_callback(ae, store, remove_name) {
                    cb_reentrant = true;
                }
            }
            Some((cls, bound, cb_reentrant))
        }
        Expression::ObjectExpression(obj) => {
            let mut bound = false;
            let mut cb_reentrant = false;
            for prop in &obj.properties {
                let ObjectPropertyKind::ObjectProperty(op) = prop else { continue };
                if property_key_name(&op.key).as_deref() == Some(key_field) {
                    bound = true;
                }
                if expr_contains_reentrant_callback(&op.value, store, remove_name) {
                    cb_reentrant = true;
                }
            }
            Some((None, bound, cb_reentrant))
        }
        Expression::CallExpression(call) => {
            let mut bound = false;
            let mut cb_reentrant = false;
            for arg in &call.arguments {
                let Some(ae) = arg.as_expression() else { continue };
                if key_var.is_some_and(|kv| is_ident(ae, kv)) {
                    bound = true;
                }
                if expr_contains_reentrant_callback(ae, store, remove_name) {
                    cb_reentrant = true;
                }
            }
            Some((None, bound, cb_reentrant))
        }
        _ => None,
    }
}

fn expr_contains_reentrant_callback(expr: &Expression<'_>, store: &StoreRef, remove_name: &str) -> bool {
    match expr.get_inner_expression() {
        Expression::ArrowFunctionExpression(af) => match &af.body {
            ArrowFunctionBody::FunctionBody(b) => stmts_mutate_store_or_call_remove(&b.statements, store, remove_name),
            other => other.as_expression().is_some_and(|e| expr_mutates_store_or_calls_remove(e, store, remove_name)),
        },
        Expression::FunctionExpression(fe) => {
            fe.body.as_ref().is_some_and(|b| stmts_mutate_store_or_call_remove(&b.statements, store, remove_name))
        }
        _ => false,
    }
}

fn stmts_mutate_store_or_call_remove(stmts: &[Statement<'_>], store: &StoreRef, remove_name: &str) -> bool {
    stmts.iter().any(|s| stmt_mutates_store_or_calls_remove(s, store, remove_name))
}

fn stmt_mutates_store_or_calls_remove(stmt: &Statement<'_>, store: &StoreRef, remove_name: &str) -> bool {
    match stmt {
        Statement::ExpressionStatement(es) => expr_mutates_store_or_calls_remove(&es.expression, store, remove_name),
        Statement::BlockStatement(b) => stmts_mutate_store_or_call_remove(&b.body, store, remove_name),
        Statement::IfStatement(i) => {
            stmt_mutates_store_or_calls_remove(&i.consequent, store, remove_name)
                || i.alternate.as_ref().is_some_and(|a| stmt_mutates_store_or_calls_remove(a, store, remove_name))
        }
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|a| expr_mutates_store_or_calls_remove(a, store, remove_name)),
        _ => false,
    }
}

fn expr_mutates_store_or_calls_remove(expr: &Expression<'_>, store: &StoreRef, remove_name: &str) -> bool {
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression() {
                if matches_store_ref(&mem.object, store) && matches!(mem.property.name.as_str(), "set" | "delete" | "clear") {
                    return true;
                }
                if mem.property.name == remove_name {
                    return true;
                }
            }
            if let Expression::Identifier(id) = call.callee.get_inner_expression()
                && id.name == remove_name
            {
                return true;
            }
            false
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Delete => {
            matches!(
                u.argument.get_inner_expression(),
                Expression::ComputedMemberExpression(cm) if matches_store_ref(&cm.object, store)
            )
        }
        Expression::AssignmentExpression(a) => {
            matches!(
                &a.left,
                AssignmentTarget::ComputedMemberExpression(cm) if matches_store_ref(&cm.object, store)
            )
        }
        _ => false,
    }
}

fn extract_any_lookup_key_var(expr: &Expression<'_>, store: &StoreRef, getter_methods: &BTreeSet<String>) -> Option<Option<String>> {
    let mut kv: Option<String> = None;
    let matched = is_store_get(expr, store, |arg| {
        if let Expression::Identifier(id) = arg.get_inner_expression() {
            kv = Some(id.name.to_string());
        }
        true
    }) || is_this_helper_call(expr, getter_methods, |arg| {
        if let Expression::Identifier(id) = arg.get_inner_expression() {
            kv = Some(id.name.to_string());
        }
        true
    });
    if matched { Some(kv) } else { None }
}

// ---------------------------------------------------------------------------
// Notification Extraction Helpers
// ---------------------------------------------------------------------------

fn extract_notify_call(
    ctx: &LocalCtx<'_>,
    call: &CallExpression<'_>,
    handle_param: &str,
    lookup_vars: &BTreeMap<String, String>,
    stmt_span: Span,
) -> Option<NotifyEventIr> {
    let notifier = match call.callee.get_inner_expression() {
        Expression::StaticMemberExpression(mem) => match mem.object.get_inner_expression() {
            Expression::ThisExpression(_) => mem.property.name.to_string(),
            Expression::StaticMemberExpression(inner_mem)
                if matches!(inner_mem.object.get_inner_expression(), Expression::ThisExpression(_)) =>
            {
                format!("{}.{}", inner_mem.property.name, mem.property.name)
            }
            Expression::PrivateFieldExpression(pf) if matches!(pf.object.get_inner_expression(), Expression::ThisExpression(_)) => {
                format!("#{}.{}", pf.field.name, mem.property.name)
            }
            Expression::Identifier(id) => format!("{}.{}", id.name, mem.property.name),
            _ => return None,
        },
        Expression::Identifier(id) => id.name.to_string(),
        _ => return None,
    };

    extract_event_args(ctx, &notifier, &call.arguments, handle_param, lookup_vars, stmt_span)
}

fn extract_foreach_listener_notify(
    ctx: &LocalCtx<'_>,
    call: &CallExpression<'_>,
    handle_param: &str,
    lookup_vars: &BTreeMap<String, String>,
) -> Option<NotifyEventIr> {
    let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression() else { return None };
    if mem.property.name != "forEach" || call.arguments.len() != 1 {
        return None;
    }
    let listener_source = extract_listener_iterable_name(&mem.object)?;
    let cb = call.arguments[0].as_expression()?.get_inner_expression();
    match cb {
        Expression::ArrowFunctionExpression(af) => match &af.body {
            ArrowFunctionBody::FunctionBody(b) => {
                for s in &b.statements {
                    if let Statement::ExpressionStatement(es) = s
                        && let Expression::CallExpression(inner_call) = es.expression.get_inner_expression()
                        && let Some(ev) =
                            extract_event_args(ctx, &listener_source, &inner_call.arguments, handle_param, lookup_vars, es.span)
                    {
                        return Some(ev);
                    }
                }
            }
            other => {
                if let Some(e) = other.as_expression()
                    && let Expression::CallExpression(inner_call) = e.get_inner_expression()
                {
                    return extract_event_args(ctx, &listener_source, &inner_call.arguments, handle_param, lookup_vars, e.span());
                }
            }
        },
        Expression::FunctionExpression(fe) => {
            let b = fe.body.as_ref()?;
            for s in &b.statements {
                if let Statement::ExpressionStatement(es) = s
                    && let Expression::CallExpression(inner_call) = es.expression.get_inner_expression()
                    && let Some(ev) = extract_event_args(ctx, &listener_source, &inner_call.arguments, handle_param, lookup_vars, es.span)
                {
                    return Some(ev);
                }
            }
        }
        _ => {}
    }
    None
}

fn extract_listener_iterable_name(expr: &Expression<'_>) -> Option<String> {
    match expr.get_inner_expression() {
        Expression::StaticMemberExpression(m) if matches!(m.object.get_inner_expression(), Expression::ThisExpression(_)) => {
            Some(format!("this.{}", m.property.name))
        }
        Expression::PrivateFieldExpression(pf) if matches!(pf.object.get_inner_expression(), Expression::ThisExpression(_)) => {
            Some(format!("this.#{}", pf.field.name))
        }
        Expression::Identifier(id) => Some(id.name.to_string()),
        _ => None,
    }
}

fn extract_event_args(
    ctx: &LocalCtx<'_>,
    notifier: &str,
    args: &[Argument<'_>],
    handle_param: &str,
    lookup_vars: &BTreeMap<String, String>,
    span: Span,
) -> Option<NotifyEventIr> {
    if args.len() == 1
        && let Some(arg) = args[0].as_expression()
        && let Expression::ObjectExpression(obj) = arg.get_inner_expression()
    {
        let mut string_tag: Option<String> = None;
        let mut dynamic_tag = false;
        let mut payload_target: Option<EffectTarget> = None;

        for prop in &obj.properties {
            let ObjectPropertyKind::ObjectProperty(op) = prop else { continue };
            let val = op.value.get_inner_expression();
            if is_ident(val, handle_param) {
                payload_target = Some(EffectTarget::HandleArg);
                continue;
            }
            if let Expression::Identifier(id) = val
                && lookup_vars.contains_key(id.name.as_str())
            {
                payload_target = Some(EffectTarget::CurrentSlot);
                continue;
            }
            if let Expression::StringLiteral(sl) = val {
                if string_tag.is_none() {
                    string_tag = sl.value.as_str().map(String::from);
                }
            } else if let Some(kname) = property_key_name(&op.key)
                && matches!(kname.as_str(), "type" | "kind" | "event" | "action")
            {
                dynamic_tag = true;
            }
        }

        if payload_target.is_some() && (string_tag.is_some() || dynamic_tag) {
            return Some(NotifyEventIr {
                notifier: notifier.to_string(),
                event_tag: if dynamic_tag && string_tag.is_none() { None } else { string_tag },
                payload_carries_handle: true,
                payload_target,
                site: ctx.site(span, format!("subscriber notification `{notifier}`")),
            });
        }
        return None;
    }

    if args.len() >= 2
        && let (Some(a0), Some(a1)) = (args[0].as_expression(), args[1].as_expression())
    {
        let payload_target = if is_ident(a1, handle_param) {
            Some(EffectTarget::HandleArg)
        } else if let Expression::Identifier(id) = a1.get_inner_expression()
            && lookup_vars.contains_key(id.name.as_str())
        {
            Some(EffectTarget::CurrentSlot)
        } else {
            None
        };
        if let Some(target) = payload_target {
            let tag = match a0.get_inner_expression() {
                Expression::StringLiteral(sl) => sl.value.as_str().map(String::from),
                _ => None,
            };
            return Some(NotifyEventIr {
                notifier: notifier.to_string(),
                event_tag: tag,
                payload_carries_handle: true,
                payload_target: Some(target),
                site: ctx.site(span, format!("subscriber notification `{notifier}`")),
            });
        }
    }

    None
}

// ---------------------------------------------------------------------------
// Soundness Blockers: Escaping Store, Mutable Key, Reentrant Destructor
// ---------------------------------------------------------------------------

fn check_store_escapes(ctx: &LocalCtx<'_>, methods: &[MethodView<'_>], store: &StoreRef) -> Option<RemovalSite> {
    for m in methods {
        if let Some(span) = find_store_escape_in_stmts(&m.body.statements, store, m.is_constructor) {
            return Some(ctx.site(span, format!("backing store escapes in `{}`", m.name)));
        }
    }
    None
}

fn find_store_escape_in_stmts(stmts: &[Statement<'_>], store: &StoreRef, is_ctor: bool) -> Option<Span> {
    for stmt in stmts {
        match stmt {
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument
                    && expr_escapes_store(arg, store)
                {
                    return Some(ret.span);
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Some(sp) = find_store_escape_in_expr(&es.expression, store, is_ctor) {
                    return Some(sp);
                }
            }
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let Some(init) = &decl.init
                        && let Some(sp) = find_store_escape_in_expr(init, store, is_ctor)
                    {
                        return Some(sp);
                    }
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(sp) = find_store_escape_in_stmts(&b.body, store, is_ctor) {
                    return Some(sp);
                }
            }
            Statement::IfStatement(i) => {
                if let Some(sp) = find_store_escape_in_stmts(std::slice::from_ref(&i.consequent), store, is_ctor) {
                    return Some(sp);
                }
                if let Some(alt) = &i.alternate
                    && let Some(sp) = find_store_escape_in_stmts(std::slice::from_ref(alt), store, is_ctor)
                {
                    return Some(sp);
                }
            }
            Statement::TryStatement(t) => {
                if let Some(sp) = find_store_escape_in_stmts(&t.block.body, store, is_ctor) {
                    return Some(sp);
                }
            }
            _ => {}
        }
    }
    None
}

fn expr_escapes_store(expr: &Expression<'_>, store: &StoreRef) -> bool {
    let inner = expr.get_inner_expression();
    if matches_store_ref(inner, store) {
        return true;
    }
    match inner {
        Expression::ObjectExpression(obj) => obj.properties.iter().any(|p| match p {
            ObjectPropertyKind::ObjectProperty(op) => expr_escapes_store(&op.value, store),
            ObjectPropertyKind::SpreadProperty(sp) => expr_escapes_store(&sp.argument, store),
            ObjectPropertyKind::MethodProperty(_) => false,
        }),
        Expression::ArrayExpression(arr) => arr.elements.iter().any(|el| match el {
            ArrayExpressionElement::SpreadElement(sp) => expr_escapes_store(&sp.argument, store),
            _ => el.as_expression().is_some_and(|e| expr_escapes_store(e, store)),
        }),
        _ => false,
    }
}

fn find_store_escape_in_expr(expr: &Expression<'_>, store: &StoreRef, is_ctor: bool) -> Option<Span> {
    let inner = expr.get_inner_expression();
    match inner {
        Expression::CallExpression(call) => {
            let is_safe_object_builtin = matches!(
                call.callee.get_inner_expression(),
                Expression::StaticMemberExpression(mem)
                    if matches!(mem.object.get_inner_expression(), Expression::Identifier(id) if id.name == "Object")
                    && matches!(mem.property.name.as_str(), "hasOwn" | "keys" | "values" | "entries")
            );
            if !is_safe_object_builtin {
                for arg in &call.arguments {
                    if arg.as_expression().is_some_and(|e| expr_escapes_store(e, store)) {
                        return Some(call.span);
                    }
                }
            }
            None
        }
        Expression::NewExpression(ne) => {
            for arg in &ne.arguments {
                if arg.as_expression().is_some_and(|e| expr_escapes_store(e, store)) {
                    return Some(ne.span);
                }
            }
            None
        }
        Expression::AssignmentExpression(assign) => {
            if !is_ctor && expr_escapes_store(&assign.right, store) {
                return Some(assign.span);
            }
            if is_ctor && expr_escapes_store(&assign.right, store) {
                let left_is_same = assign_target_to_store_ref(&assign.left).as_ref() == Some(store);
                if !left_is_same {
                    return Some(assign.span);
                }
            }
            None
        }
        _ => None,
    }
}

fn check_external_prop_access(stmts: &[Statement<'_>], class_span: Option<Span>, prop_name: &str) -> bool {
    stmts.iter().any(|s| stmt_accesses_prop_outside(s, class_span, prop_name))
}

fn stmt_accesses_prop_outside(stmt: &Statement<'_>, class_span: Option<Span>, prop_name: &str) -> bool {
    if let Some(cs) = class_span
        && stmt.span().start >= cs.start
        && stmt.span().end <= cs.end
    {
        return false;
    }
    match stmt {
        Statement::ExpressionStatement(es) => expr_accesses_prop(&es.expression, prop_name),
        Statement::VariableDeclaration(vd) => {
            vd.declarations.iter().any(|d| d.init.as_ref().is_some_and(|i| expr_accesses_prop(i, prop_name)))
        }
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|a| expr_accesses_prop(a, prop_name)),
        Statement::BlockStatement(b) => b.body.iter().any(|s| stmt_accesses_prop_outside(s, class_span, prop_name)),
        Statement::IfStatement(i) => {
            expr_accesses_prop(&i.test, prop_name)
                || stmt_accesses_prop_outside(&i.consequent, class_span, prop_name)
                || i.alternate.as_ref().is_some_and(|a| stmt_accesses_prop_outside(a, class_span, prop_name))
        }
        Statement::FunctionDeclaration(f) => {
            f.body.as_ref().is_some_and(|b| b.statements.iter().any(|s| stmt_accesses_prop_outside(s, class_span, prop_name)))
        }
        Statement::ExportDeclaration(exp) => match &exp.declaration {
            Declaration::FunctionDeclaration(f) => {
                f.body.as_ref().is_some_and(|b| b.statements.iter().any(|s| stmt_accesses_prop_outside(s, class_span, prop_name)))
            }
            Declaration::VariableDeclaration(vd) => {
                vd.declarations.iter().any(|d| d.init.as_ref().is_some_and(|i| expr_accesses_prop(i, prop_name)))
            }
            _ => false,
        },
        _ => false,
    }
}

fn expr_accesses_prop(expr: &Expression<'_>, prop_name: &str) -> bool {
    match expr.get_inner_expression() {
        Expression::StaticMemberExpression(m) => {
            if m.property.name == prop_name && !matches!(m.object.get_inner_expression(), Expression::ThisExpression(_)) {
                return true;
            }
            expr_accesses_prop(&m.object, prop_name)
        }
        Expression::CallExpression(c) => {
            expr_accesses_prop(&c.callee, prop_name)
                || c.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_accesses_prop(e, prop_name)))
        }
        Expression::AssignmentExpression(a) => expr_accesses_prop(&a.right, prop_name),
        _ => false,
    }
}

fn check_registry_mutates_handle_key(ctx: &LocalCtx<'_>, methods: &[MethodView<'_>], key_field: &str) -> Option<RemovalSite> {
    for m in methods.iter().filter(|m| !m.is_constructor) {
        if let Some(span) = find_prop_assignment_in_stmts(&m.body.statements, key_field, false) {
            return Some(ctx.site(span, format!("mutates handle key `{key_field}` in `{}`", m.name)));
        }
    }
    None
}

fn find_prop_assignment_in_stmts(stmts: &[Statement<'_>], key_field: &str, only_this: bool) -> Option<Span> {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(assign) = es.expression.get_inner_expression()
                    && let AssignmentTarget::StaticMemberExpression(m) = &assign.left
                    && m.property.name == key_field
                    && (!only_this || matches!(m.object.get_inner_expression(), Expression::ThisExpression(_)))
                {
                    return Some(assign.span);
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(sp) = find_prop_assignment_in_stmts(&b.body, key_field, only_this) {
                    return Some(sp);
                }
            }
            Statement::IfStatement(i) => {
                if let Some(sp) = find_prop_assignment_in_stmts(std::slice::from_ref(&i.consequent), key_field, only_this) {
                    return Some(sp);
                }
                if let Some(alt) = &i.alternate
                    && let Some(sp) = find_prop_assignment_in_stmts(std::slice::from_ref(alt), key_field, only_this)
                {
                    return Some(sp);
                }
            }
            Statement::TryStatement(t) => {
                if let Some(sp) = find_prop_assignment_in_stmts(&t.block.body, key_field, only_this) {
                    return Some(sp);
                }
            }
            _ => {}
        }
    }
    None
}

fn method_mutates_store_or_calls_registry(
    methods: &[MethodView<'_>],
    method_name: &str,
    store: &StoreRef,
    remove_name: &str,
    add_name: Option<&str>,
    build_name: Option<&str>,
    depth: usize,
) -> bool {
    let Some(m) = methods.iter().find(|m| m.name == method_name) else { return false };
    let mut called_this: Vec<String> = Vec::new();
    if stmts_mutate_store_or_collect_this_calls(&m.body.statements, store, remove_name, add_name, build_name, &mut called_this) {
        return true;
    }
    if depth == 0 {
        return false;
    }
    called_this.into_iter().any(|callee| {
        callee != method_name
            && method_mutates_store_or_calls_registry(methods, &callee, store, remove_name, add_name, build_name, depth - 1)
    })
}

fn stmts_mutate_store_or_collect_this_calls(
    stmts: &[Statement<'_>],
    store: &StoreRef,
    remove_name: &str,
    add_name: Option<&str>,
    build_name: Option<&str>,
    called_this: &mut Vec<String>,
) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if expr_mutates_store_or_calls_remove(&es.expression, store, remove_name) {
                    return true;
                }
                if let Expression::CallExpression(call) = es.expression.get_inner_expression()
                    && let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression()
                    && matches!(mem.object.get_inner_expression(), Expression::ThisExpression(_))
                {
                    let name = mem.property.name.as_str();
                    if name == remove_name || Some(name) == add_name || Some(name) == build_name {
                        return true;
                    }
                    called_this.push(name.to_string());
                }
            }
            Statement::BlockStatement(b) => {
                if stmts_mutate_store_or_collect_this_calls(&b.body, store, remove_name, add_name, build_name, called_this) {
                    return true;
                }
            }
            Statement::IfStatement(i) => {
                if stmts_mutate_store_or_collect_this_calls(
                    std::slice::from_ref(&i.consequent),
                    store,
                    remove_name,
                    add_name,
                    build_name,
                    called_this,
                ) {
                    return true;
                }
                if let Some(alt) = &i.alternate
                    && stmts_mutate_store_or_collect_this_calls(
                        std::slice::from_ref(alt),
                        store,
                        remove_name,
                        add_name,
                        build_name,
                        called_this,
                    )
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn inspect_handle_class(
    ctx: &LocalCtx<'_>,
    hclass: &Class<'_>,
    key_field: &str,
    destroy_names: &[(String, bool)],
    remove_name: &str,
    add_name: Option<&str>,
    blocking_reasons: &mut Vec<String>,
    extra_sites: &mut Vec<RemovalSite>,
) {
    let methods = collect_class_methods(hclass);
    for m in methods.iter().filter(|m| !m.is_constructor) {
        if let Some(sp) = find_prop_assignment_in_stmts(&m.body.statements, key_field, true) {
            push_unique_site(extra_sites, ctx.site(sp, format!("mutates handle key `{key_field}`")));
            push_unique_reason(blocking_reasons, format!("handle key field `{key_field}` is mutated in `{}`", m.name));
        }
    }

    for (dname, on_registry) in destroy_names {
        if *on_registry {
            continue;
        }
        if let Some(sp) = handle_method_reenters_registry(&methods, dname, remove_name, add_name, 2) {
            push_unique_site(extra_sites, ctx.site(sp, format!("reentrant destructor `{dname}`")));
            push_unique_reason(blocking_reasons, format!("destructor `{dname}` may reentrantly mutate the registry backing store"));
        }
    }
}

fn handle_method_reenters_registry(
    methods: &[MethodView<'_>],
    method_name: &str,
    remove_name: &str,
    add_name: Option<&str>,
    depth: usize,
) -> Option<Span> {
    let m = methods.iter().find(|m| m.name == method_name)?;
    let mut called_this: Vec<String> = Vec::new();
    if let Some(sp) = find_reentrant_call_in_stmts(&m.body.statements, remove_name, add_name, &mut called_this) {
        return Some(sp);
    }
    if depth == 0 {
        return None;
    }
    for callee in called_this {
        if callee != method_name
            && let Some(sp) = handle_method_reenters_registry(methods, &callee, remove_name, add_name, depth - 1)
        {
            return Some(sp);
        }
    }
    None
}

fn find_reentrant_call_in_stmts(
    stmts: &[Statement<'_>],
    remove_name: &str,
    add_name: Option<&str>,
    called_this: &mut Vec<String>,
) -> Option<Span> {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => {
                if let Some(sp) = find_reentrant_call_in_expr(&es.expression, remove_name, add_name, called_this) {
                    return Some(sp);
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(sp) = find_reentrant_call_in_stmts(&b.body, remove_name, add_name, called_this) {
                    return Some(sp);
                }
            }
            Statement::IfStatement(i) => {
                if let Some(sp) = find_reentrant_call_in_stmts(std::slice::from_ref(&i.consequent), remove_name, add_name, called_this) {
                    return Some(sp);
                }
                if let Some(alt) = &i.alternate
                    && let Some(sp) = find_reentrant_call_in_stmts(std::slice::from_ref(alt), remove_name, add_name, called_this)
                {
                    return Some(sp);
                }
            }
            Statement::TryStatement(t) => {
                if let Some(sp) = find_reentrant_call_in_stmts(&t.block.body, remove_name, add_name, called_this) {
                    return Some(sp);
                }
            }
            _ => {}
        }
    }
    None
}

fn find_reentrant_call_in_expr(
    expr: &Expression<'_>,
    remove_name: &str,
    add_name: Option<&str>,
    called_this: &mut Vec<String>,
) -> Option<Span> {
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression() {
                let mname = mem.property.name.as_str();
                if matches!(mem.object.get_inner_expression(), Expression::ThisExpression(_)) {
                    called_this.push(mname.to_string());
                } else if mname == remove_name || Some(mname) == add_name || matches!(mname, "delete" | "set" | "clear") {
                    let passes_this_or_key = call.arguments.iter().any(|a| {
                        a.as_expression().is_some_and(|e| match e.get_inner_expression() {
                            Expression::ThisExpression(_) => true,
                            Expression::StaticMemberExpression(m) => {
                                matches!(m.object.get_inner_expression(), Expression::ThisExpression(_))
                            }
                            _ => false,
                        })
                    });
                    if passes_this_or_key || mname == remove_name || Some(mname) == add_name || mname == "clear" {
                        return Some(call.span);
                    }
                }
            }
            None
        }
        Expression::ChainExpression(ch) => match &ch.expression {
            ChainElement::CallExpression(call) => {
                if let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression() {
                    let mname = mem.property.name.as_str();
                    if !matches!(mem.object.get_inner_expression(), Expression::ThisExpression(_))
                        && (mname == remove_name || Some(mname) == add_name || matches!(mname, "delete" | "set" | "clear"))
                    {
                        return Some(call.span);
                    }
                }
                None
            }
            _ => None,
        },
        _ => None,
    }
}

/// Resolves an imported handle class in another source file in `program` to check for
/// mutable handle key fields or reentrant destructors across module boundaries.
fn inspect_external_handle_class(program: &Program, import_map: &BTreeMap<String, (FileId, String)>, reg: &mut HandleRegistryIr) {
    let Some(ref b) = reg.build_method else { return };
    let Some(ref hclass_name) = b.constructed_class else { return };
    let Some((tid, exported_name)) = import_map.get(hclass_name) else { return };
    let Some(target_file) = program.files.get(*tid) else { return };
    let target_path = target_file.path.as_str();
    let Some(target_text) = program.snapshot.text(&target_file.path) else { return };

    let allocator = Allocator::default();
    let source_type = SourceType::from_path(target_path).unwrap_or_default();
    let parsed = Parser::new(&allocator, target_text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return;
    }
    let lines = LineIndex::new(target_text);
    let ctx = LocalCtx { path: target_path, text: target_text, lines: &lines };
    let mut classes = Vec::new();
    collect_classes(&parsed.program.body, &mut classes);

    let Some((_, hclass)) =
        classes.iter().find(|(n, _)| n == exported_name || (exported_name == "default" && n == "DefaultExportClass") || n == hclass_name)
    else {
        return;
    };
    push_unique_digest(&mut reg.source_digests, target_path, &digest_text(target_text));

    let destroy_names: Vec<(String, bool)> = reg
        .remove_method
        .effects
        .iter()
        .filter_map(|e| match &e.kind {
            RemovalEffectKind::Destroy { method_name, .. } => Some((method_name.clone(), false)),
            _ => None,
        })
        .collect();

    inspect_handle_class(
        &ctx,
        hclass,
        &reg.key_field,
        &destroy_names,
        &reg.remove_method.method_name,
        reg.add_method.as_ref().map(|a| a.method_name.as_str()),
        &mut reg.blocking_reasons,
        &mut reg.extra_sites,
    );
}

// ---------------------------------------------------------------------------
// Low-Level AST Pattern Helpers
// ---------------------------------------------------------------------------

fn classify_store_initializer(expr: &Expression<'_>) -> Option<StoreBackingKind> {
    match expr.get_inner_expression() {
        Expression::NewExpression(ne) => match ne.callee.get_inner_expression() {
            Expression::Identifier(id) if id.name == "Map" => Some(StoreBackingKind::Map),
            Expression::Identifier(id) if id.name == "WeakMap" => Some(StoreBackingKind::WeakMap),
            _ => None,
        },
        Expression::ObjectExpression(obj) if obj.properties.is_empty() => Some(StoreBackingKind::RecordObject),
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression()
                && matches!(mem.object.get_inner_expression(), Expression::Identifier(id) if id.name == "Object")
                && mem.property.name == "create"
                && call.arguments.len() == 1
                && call.arguments[0].as_expression().is_some_and(|a| matches!(a.get_inner_expression(), Expression::NullLiteral(_)))
            {
                return Some(StoreBackingKind::RecordObject);
            }
            None
        }
        _ => None,
    }
}

fn prop_key_to_store_ref(key: &PropertyKey<'_>) -> Option<StoreRef> {
    match key {
        PropertyKey::PrivateIdentifier(id) => Some(StoreRef::ThisPrivate(id.name.to_string())),
        other => other.static_name().and_then(|n| n.as_str().map(|s| StoreRef::ThisProp(s.to_string()))),
    }
}

fn assign_target_to_store_ref(target: &AssignmentTarget<'_>) -> Option<StoreRef> {
    match target {
        AssignmentTarget::PrivateFieldExpression(pf) if matches!(pf.object.get_inner_expression(), Expression::ThisExpression(_)) => {
            Some(StoreRef::ThisPrivate(pf.field.name.to_string()))
        }
        AssignmentTarget::StaticMemberExpression(m) if matches!(m.object.get_inner_expression(), Expression::ThisExpression(_)) => {
            Some(StoreRef::ThisProp(m.property.name.to_string()))
        }
        _ => None,
    }
}

fn property_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::PrivateIdentifier(id) => Some(format!("#{}", id.name)),
        other => other.static_name().and_then(|s| s.as_str().map(String::from)),
    }
}

fn first_param_name(params: &FormalParameters<'_>) -> Option<String> {
    let first = params.items.first()?;
    match &first.pattern {
        BindingPattern::BindingIdentifier(id) => Some(id.name.to_string()),
        BindingPattern::AssignmentPattern(ap) => match &ap.left {
            BindingPattern::BindingIdentifier(id) => Some(id.name.to_string()),
            _ => None,
        },
        _ => None,
    }
}

fn single_return_expr<'a>(body: &'a FunctionBody<'a>) -> Option<&'a Expression<'a>> {
    if body.statements.len() != 1 {
        return None;
    }
    match &body.statements[0] {
        Statement::ReturnStatement(ret) => ret.argument.as_ref(),
        _ => None,
    }
}

fn matches_store_ref(expr: &Expression<'_>, store: &StoreRef) -> bool {
    match (expr.get_inner_expression(), store) {
        (Expression::PrivateFieldExpression(pf), StoreRef::ThisPrivate(name)) => {
            matches!(pf.object.get_inner_expression(), Expression::ThisExpression(_)) && pf.field.name == name.as_str()
        }
        (Expression::StaticMemberExpression(m), StoreRef::ThisProp(name)) => {
            matches!(m.object.get_inner_expression(), Expression::ThisExpression(_)) && m.property.name == name.as_str()
        }
        (Expression::Identifier(id), StoreRef::LocalVar(name)) => id.name == name.as_str(),
        _ => false,
    }
}

fn is_store_get(expr: &Expression<'_>, store: &StoreRef, mut key_pred: impl FnMut(&Expression<'_>) -> bool) -> bool {
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression()
                && mem.property.name == "get"
                && matches_store_ref(&mem.object, store)
                && call.arguments.len() == 1
                && let Some(arg) = call.arguments[0].as_expression()
            {
                return key_pred(arg);
            }
            false
        }
        Expression::ComputedMemberExpression(cm) => matches_store_ref(&cm.object, store) && key_pred(&cm.expression),
        _ => false,
    }
}

fn is_store_has(expr: &Expression<'_>, store: &StoreRef, mut key_pred: impl FnMut(&Expression<'_>) -> bool) -> bool {
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression()
                && mem.property.name == "has"
                && matches_store_ref(&mem.object, store)
                && call.arguments.len() == 1
                && let Some(arg) = call.arguments[0].as_expression()
            {
                return key_pred(arg);
            }
            if let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression()
                && matches!(mem.object.get_inner_expression(), Expression::Identifier(id) if id.name == "Object")
                && mem.property.name == "hasOwn"
                && call.arguments.len() == 2
                && let (Some(a0), Some(a1)) = (call.arguments[0].as_expression(), call.arguments[1].as_expression())
            {
                return matches_store_ref(a0, store) && key_pred(a1);
            }
            false
        }
        Expression::BinaryExpression(bin) if bin.operator == BinaryOperator::In => {
            matches_store_ref(&bin.right, store) && key_pred(&bin.left)
        }
        _ => false,
    }
}

fn is_this_helper_call(expr: &Expression<'_>, helpers: &BTreeSet<String>, mut key_pred: impl FnMut(&Expression<'_>) -> bool) -> bool {
    let Expression::CallExpression(call) = expr.get_inner_expression() else { return false };
    if call.arguments.len() != 1 {
        return false;
    }
    let Some(arg) = call.arguments[0].as_expression() else { return false };
    let name_matches = match call.callee.get_inner_expression() {
        Expression::StaticMemberExpression(mem) if matches!(mem.object.get_inner_expression(), Expression::ThisExpression(_)) => {
            helpers.contains(mem.property.name.as_str())
        }
        Expression::Identifier(id) => helpers.contains(id.name.as_str()),
        _ => false,
    };
    name_matches && key_pred(arg)
}

fn extract_member_prop_on_ident(expr: &Expression<'_>, ident: &str) -> Option<String> {
    let Expression::StaticMemberExpression(mem) = expr.get_inner_expression() else { return None };
    if is_ident(&mem.object, ident) { Some(mem.property.name.to_string()) } else { None }
}

fn resolve_handle_key_expr(expr: &Expression<'_>, handle_param: &str, key_aliases: &BTreeMap<String, String>) -> Option<String> {
    if let Some(prop) = extract_member_prop_on_ident(expr, handle_param) {
        return Some(prop);
    }
    if let Expression::Identifier(id) = expr.get_inner_expression()
        && let Some(prop) = key_aliases.get(id.name.as_str())
    {
        return Some(prop.clone());
    }
    None
}

fn is_ident(expr: &Expression<'_>, name: &str) -> bool {
    matches!(expr.get_inner_expression(), Expression::Identifier(id) if id.name == name)
}

fn is_ident_present(expr: &Expression<'_>, name: &str) -> bool {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => id.name == name,
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality) => {
            (is_ident(&b.left, name) && is_null_or_undefined(&b.right)) || (is_null_or_undefined(&b.left) && is_ident(&b.right, name))
        }
        _ => false,
    }
}

fn is_ident_absent(expr: &Expression<'_>, name: &str) -> bool {
    match expr.get_inner_expression() {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => is_ident(&u.argument, name),
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            (is_ident(&b.left, name) && is_null_or_undefined(&b.right)) || (is_null_or_undefined(&b.left) && is_ident(&b.right, name))
        }
        _ => false,
    }
}

fn stmt_returns_ident(stmt: &Statement<'_>, name: &str) -> bool {
    match stmt {
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|a| is_ident(a, name)),
        Statement::BlockStatement(b) => b.body.len() == 1 && stmt_returns_ident(&b.body[0], name),
        _ => false,
    }
}

fn simple_callee_name(call: &CallExpression<'_>) -> Option<String> {
    match call.callee.get_inner_expression() {
        Expression::StaticMemberExpression(mem) if matches!(mem.object.get_inner_expression(), Expression::ThisExpression(_)) => {
            Some(mem.property.name.to_string())
        }
        Expression::Identifier(id) => Some(id.name.to_string()),
        _ => None,
    }
}

fn extract_sync_batch_callback<'a>(call: &'a CallExpression<'a>) -> Option<&'a [Statement<'a>]> {
    if call.arguments.len() != 1 {
        return None;
    }
    if let Some(name) = match call.callee.get_inner_expression() {
        Expression::Identifier(id) => Some(id.name.as_str()),
        Expression::StaticMemberExpression(m) => Some(m.property.name.as_str()),
        _ => None,
    } && matches!(
        name,
        "setTimeout" | "setInterval" | "queueMicrotask" | "requestAnimationFrame" | "then" | "catch" | "finally" | "forEach"
    ) {
        return None;
    }
    match call.arguments[0].as_expression()?.get_inner_expression() {
        Expression::ArrowFunctionExpression(af) if !af.r#async && af.params.items.is_empty() => match &af.body {
            ArrowFunctionBody::FunctionBody(b) => Some(&b.statements),
            _ => None,
        },
        Expression::FunctionExpression(fe) if !fe.r#async && fe.params.items.is_empty() => {
            fe.body.as_ref().map(|b| b.statements.as_slice())
        }
        _ => None,
    }
}
