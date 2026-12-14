//! Front-end Oxc AST extractor for `--study upsert` (SQL Upsert Conflict-Action Prover).
//!
//! Extracts fluent SQL query-builder classes and factory objects with two or more chainable
//! conflict-handling methods writing into a shared config slot (`this.config.<slot> = ...`
//! overwrite vs guarded array init + `.push(...)` / spread append / `.unshift(...)`), resolves
//! their paired dialect/formatter consumer (`getSQL` -> `dialect.buildInsertQuery` or direct
//! self-formatting), detects unmodeled SQL/API premises, and emits a parser-free
//! `UpsertProgramIr` for `src/study/upsert.rs`.

use crate::front::local::LineIndex;
use crate::model::{FileKind, Program};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrayExpressionElement, ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern,
    CallExpression, ChainElement, Class, ClassElement, Declaration, ExportDefaultDeclarationKind, Expression, FormalParameters,
    FunctionBody, ImportDeclarationSpecifier, LogicalOperator, MethodDefinitionKind, ObjectExpression, ObjectPropertyKind, PropertyKey,
    Statement, TSType, UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_TARGETS: usize = 8;
pub const MAX_CLAUSES: usize = 16;

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

// ---------------------------------------------------------------------------
// Public Parser-Free IR
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UpsertSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ConflictActionKind {
    Ignore,
    Update,
}

impl ConflictActionKind {
    pub fn label(self) -> &'static str {
        match self {
            Self::Ignore => "ignore",
            Self::Update => "update",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum SlotWriteMode {
    Overwrite,
    Append,
    Prepend,
}

impl SlotWriteMode {
    pub fn label(self) -> &'static str {
        match self {
            Self::Overwrite => "overwrite",
            Self::Append => "append",
            Self::Prepend => "prepend",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum FormatterJoinMode {
    SingleSlot,
    OrderedJoin,
    ReversedTargetedJoin,
    ReversedAllJoin,
    Missing,
    Opaque,
}

impl FormatterJoinMode {
    pub fn label(self) -> &'static str {
        match self {
            Self::SingleSlot => "single slot",
            Self::OrderedJoin => "ordered join",
            Self::ReversedTargetedJoin => "reversed targeted join",
            Self::ReversedAllJoin => "reversed join",
            Self::Missing => "missing formatter",
            Self::Opaque => "opaque formatter",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClauseWriteIr {
    pub action: ConflictActionKind,
    pub targeted: bool,
    pub write_mode: SlotWriteMode,
    pub has_guarded_init: bool,
    pub site: UpsertSite,
    pub unmodeled_reasons: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConflictMethodIr {
    pub name: String,
    pub is_chainable: bool,
    pub is_deliberate_replace: bool,
    pub writes: Vec<ClauseWriteIr>,
    pub site: UpsertSite,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FormatterIr {
    pub path: String,
    pub digest: String,
    pub owner_name: String,
    pub method_name: String,
    pub join_mode: FormatterJoinMode,
    pub site: UpsertSite,
    pub unmodeled_reasons: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConcreteClauseCall {
    pub method_name: String,
    pub action: ConflictActionKind,
    pub targets: Option<Vec<String>>,
    pub payload_key: Option<String>,
    pub unmodeled_reason: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConcreteChainIr {
    pub path: String,
    pub digest: String,
    pub site: UpsertSite,
    pub calls: Vec<ConcreteClauseCall>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UpsertBuilderIr {
    pub path: String,
    pub builder_name: String,
    pub slot_path: Vec<String>,
    pub fallback_slot_path: Option<Vec<String>>,
    pub methods: Vec<ConflictMethodIr>,
    pub delegation_site: Option<UpsertSite>,
    pub formatter: Option<FormatterIr>,
    pub concrete_chains: Vec<ConcreteChainIr>,
    pub source_digests: Vec<(String, String)>,
    pub unknown_reasons: Vec<String>,
}

impl UpsertBuilderIr {
    pub fn slot_display(&self) -> String {
        self.slot_path.join(".")
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct UpsertProgramIr {
    pub builders: Vec<UpsertBuilderIr>,
}

// ---------------------------------------------------------------------------
// Entry Point
// ---------------------------------------------------------------------------

/// Extracts all fluent SQL upsert conflict-clause builders and their formatters deterministically.
pub fn extract_program(program: &Program) -> UpsertProgramIr {
    let mut file_texts: BTreeMap<String, (String, String)> = BTreeMap::new();
    for file in &program.files {
        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        file_texts.insert(file.path.as_str().to_string(), (text.to_string(), digest_text(text)));
    }

    // Pass 1: extract candidate builder definitions from files containing conflict keywords.
    let mut raw_builders: Vec<RawBuilder> = Vec::new();
    for (path, (text, digest)) in &file_texts {
        if !looks_like_upsert_builder_file(text) {
            continue;
        }
        raw_builders.extend(extract_builders_in_file(path, text, digest, &file_texts));
    }

    if raw_builders.is_empty() {
        return UpsertProgramIr::default();
    }

    // Pass 2: collect all callable formatter candidates across the workspace (classes & functions)
    // that touch any extracted builder's slot name.
    let needed_slots: BTreeSet<String> = raw_builders
        .iter()
        .filter_map(|b| b.slot_path.last().cloned())
        .chain(raw_builders.iter().filter_map(|b| b.fallback_slot_path.as_ref().and_then(|p| p.last().cloned())))
        .collect();
    let needed_methods: BTreeSet<String> = raw_builders.iter().filter_map(|b| b.delegate.as_ref().map(|d| d.method_name.clone())).collect();

    let mut formatter_candidates: Vec<FormatterCandidate> = Vec::new();
    for (path, (text, digest)) in &file_texts {
        let touches_slot = needed_slots.iter().any(|s| text.contains(s.as_str()));
        let touches_method = needed_methods.iter().any(|m| text.contains(m.as_str()));
        if !touches_slot && !touches_method {
            continue;
        }
        formatter_candidates.extend(extract_formatters_in_file(path, text, digest, &needed_slots));
    }

    // Pass 3: pair each builder with its formatter (self or cross-file) and extract concrete chains.
    let mut builders: Vec<UpsertBuilderIr> = Vec::new();
    for rb in raw_builders {
        let formatter = resolve_formatter(&rb, &formatter_candidates);
        let mut digests: BTreeMap<String, String> = BTreeMap::new();
        digests.insert(rb.path.clone(), rb.digest.clone());
        if let Some(ref fmt) = formatter {
            digests.insert(fmt.path.clone(), fmt.digest.clone());
        }

        let concrete_chains = extract_concrete_chains_for_builder(&rb, &file_texts, &mut digests);
        let source_digests: Vec<(String, String)> = digests.into_iter().collect();

        builders.push(UpsertBuilderIr {
            path: rb.path,
            builder_name: rb.builder_name,
            slot_path: rb.slot_path,
            fallback_slot_path: rb.fallback_slot_path,
            methods: rb.methods,
            delegation_site: rb.delegation_site,
            formatter,
            concrete_chains,
            source_digests,
            unknown_reasons: rb.unknown_reasons,
        });
    }

    builders
        .sort_by(|a, b| a.path.cmp(&b.path).then_with(|| a.builder_name.cmp(&b.builder_name)).then_with(|| a.slot_path.cmp(&b.slot_path)));
    UpsertProgramIr { builders }
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn looks_like_upsert_builder_file(text: &str) -> bool {
    let lower = text.to_ascii_lowercase();
    lower.contains("do nothing")
        || lower.contains("do update")
        || lower.contains("on duplicate key")
        || lower.contains("or ignore")
        || lower.contains("do ignore")
        || (lower.contains("conflict") && (lower.contains("update") || lower.contains("nothing") || lower.contains("ignore")))
}

fn digest_text(text: &str) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    format!("fnv1a:{hash:016x}")
}

// ---------------------------------------------------------------------------
// Internal Extraction Structs
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct DelegateHint {
    method_name: String,
    target_class: Option<String>,
    target_path: Option<String>,
    config_type_name: Option<String>,
}

#[derive(Debug, Clone)]
struct RawBuilder {
    path: String,
    digest: String,
    builder_name: String,
    slot_path: Vec<String>,
    fallback_slot_path: Option<Vec<String>>,
    methods: Vec<ConflictMethodIr>,
    delegation_site: Option<UpsertSite>,
    delegate: Option<DelegateHint>,
    self_formatter: Option<FormatterIr>,
    unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone)]
struct FormatterCandidate {
    path: String,
    digest: String,
    owner_name: String,
    method_name: String,
    param_type_names: Vec<String>,
    slot_name: String,
    join_mode: FormatterJoinMode,
    site: UpsertSite,
    unmodeled_reasons: Vec<String>,
}

#[derive(Debug, Clone, Default)]
struct FileImports {
    /// Local identifier -> `(resolved_path, exported_name)`.
    named: BTreeMap<String, (String, String)>,
}

#[derive(Debug, Clone, Default)]
struct ExprSummary {
    sql_parts: Vec<String>,
    has_interpolated_target: bool,
    has_any_interpolation: bool,
    has_set_payload: bool,
    structured_action: Option<ConflictActionKind>,
    structured_has_target: bool,
    unmodeled_reasons: Vec<String>,
}

impl ExprSummary {
    fn merged_sql_lower(&self) -> String {
        self.sql_parts.join(" ").to_ascii_lowercase()
    }

    fn extend_from(&mut self, other: &Self) {
        self.sql_parts.extend(other.sql_parts.iter().cloned());
        self.has_interpolated_target |= other.has_interpolated_target;
        self.has_any_interpolation |= other.has_any_interpolation;
        self.has_set_payload |= other.has_set_payload;
        if self.structured_action.is_none() {
            self.structured_action = other.structured_action;
        }
        self.structured_has_target |= other.structured_has_target;
        for r in &other.unmodeled_reasons {
            if !self.unmodeled_reasons.contains(r) {
                self.unmodeled_reasons.push(r.clone());
            }
        }
    }
}

struct FileCtx<'a> {
    path: &'a str,
    text: &'a str,
    digest: &'a str,
    lines: &'a LineIndex<'a>,
    imports: &'a FileImports,
}

impl<'a> FileCtx<'a> {
    fn site(&self, span: Span, label: impl Into<String>) -> UpsertSite {
        let sp = self.lines.span(span.start, span.end);
        let raw = span_text(self.text, span);
        UpsertSite {
            path: self.path.to_string(),
            line: sp.line,
            column: sp.column,
            label: label.into(),
            excerpt: compact_excerpt(raw, 120),
        }
    }
}

// ---------------------------------------------------------------------------
// Pass 1: Builder Extraction (Classes and Object Factories)
// ---------------------------------------------------------------------------

fn extract_builders_in_file(path: &str, text: &str, digest: &str, all_files: &BTreeMap<String, (String, String)>) -> Vec<RawBuilder> {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return Vec::new();
    }
    let lines = LineIndex::new(text);
    let imports = collect_imports(path, &parsed.program.body, all_files);
    let ctx = FileCtx { path, text, digest, lines: &lines, imports: &imports };

    let mut out = Vec::new();
    for stmt in &parsed.program.body {
        visit_stmt_for_builders(&ctx, stmt, &mut out);
    }
    out
}

fn collect_imports(path: &str, body: &[Statement<'_>], all_files: &BTreeMap<String, (String, String)>) -> FileImports {
    let mut table = FileImports::default();
    for stmt in body {
        let Statement::ImportDeclaration(imp) = stmt else { continue };
        let Some(src) = imp.source.value.as_str() else { continue };
        if !src.starts_with('.') {
            continue;
        }
        let Some(resolved) = resolve_relative_module(path, src, all_files) else { continue };
        let Some(specifiers) = &imp.specifiers else { continue };
        for spec in specifiers {
            match spec {
                ImportDeclarationSpecifier::ImportSpecifier(s) => {
                    table.named.insert(s.local.name.to_string(), (resolved.clone(), s.imported.name().to_string()));
                }
                ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                    table.named.insert(s.local.name.to_string(), (resolved.clone(), "default".to_string()));
                }
                ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => {
                    table.named.insert(s.local.name.to_string(), (resolved.clone(), "*".to_string()));
                }
            }
        }
    }
    table
}

fn resolve_relative_module(current_path: &str, specifier: &str, all_files: &BTreeMap<String, (String, String)>) -> Option<String> {
    let base_dir = current_path.rsplit_once('/').map_or("", |(d, _)| d);
    let mut parts: Vec<&str> = if base_dir.is_empty() { Vec::new() } else { base_dir.split('/').collect() };
    for seg in specifier.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            other => parts.push(other),
        }
    }
    let joined = parts.join("/");
    let stem = joined
        .strip_suffix(".js")
        .or_else(|| joined.strip_suffix(".mjs"))
        .or_else(|| joined.strip_suffix(".cjs"))
        .or_else(|| joined.strip_suffix(".ts"))
        .or_else(|| joined.strip_suffix(".mts"))
        .unwrap_or(&joined);
    let candidates = [
        joined.clone(),
        format!("{stem}.ts"),
        format!("{stem}.tsx"),
        format!("{stem}.mts"),
        format!("{stem}.js"),
        format!("{stem}.mjs"),
        format!("{stem}/index.ts"),
        format!("{stem}/index.js"),
    ];
    candidates.into_iter().find(|cand| all_files.contains_key(cand))
}

fn visit_stmt_for_builders(ctx: &FileCtx<'_>, stmt: &Statement<'_>, out: &mut Vec<RawBuilder>) {
    match stmt {
        Statement::ClassDeclaration(cls) => analyze_class_builder(ctx, cls, None, out),
        Statement::ExportDeclaration(exp) => match &exp.declaration {
            Declaration::ClassDeclaration(cls) => analyze_class_builder(ctx, cls, None, out),
            Declaration::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    let fn_name = f.id.as_ref().map_or_else(|| "<factory>".to_string(), |i| i.name.to_string());
                    analyze_factory_body(ctx, &fn_name, &f.params, body, out);
                }
            }
            Declaration::VariableDeclaration(v) => visit_var_decl_for_builders(ctx, v, out),
            _ => {}
        },
        Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
            ExportDefaultDeclarationKind::ClassDeclaration(cls) => analyze_class_builder(ctx, cls, Some("default"), out),
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    let fn_name = f.id.as_ref().map_or_else(|| "default".to_string(), |i| i.name.to_string());
                    analyze_factory_body(ctx, &fn_name, &f.params, body, out);
                }
            }
            _ => {
                if let Some(expr) = exp.declaration.as_expression() {
                    visit_expr_for_builders(ctx, "default", expr, out);
                }
            }
        },
        Statement::FunctionDeclaration(f) => {
            if let Some(body) = &f.body {
                let fn_name = f.id.as_ref().map_or_else(|| "<factory>".to_string(), |i| i.name.to_string());
                analyze_factory_body(ctx, &fn_name, &f.params, body, out);
            }
        }
        Statement::VariableDeclaration(v) => visit_var_decl_for_builders(ctx, v, out),
        _ => {}
    }
}

fn visit_var_decl_for_builders(ctx: &FileCtx<'_>, v: &VariableDeclaration<'_>, out: &mut Vec<RawBuilder>) {
    for decl in &v.declarations {
        let Some(name) = binding_ident_name(&decl.id) else { continue };
        let Some(init) = &decl.init else { continue };
        visit_expr_for_builders(ctx, &name, init, out);
    }
}

fn visit_expr_for_builders(ctx: &FileCtx<'_>, name: &str, expr: &Expression<'_>, out: &mut Vec<RawBuilder>) {
    match unwrap_expr(expr) {
        Expression::ClassExpression(cls) => analyze_class_builder(ctx, cls, Some(name), out),
        Expression::ObjectExpression(obj) => analyze_object_builder(ctx, name, obj, &BTreeMap::new(), &BTreeMap::new(), out),
        Expression::ArrowFunctionExpression(arrow) => {
            if let ArrowFunctionBody::FunctionBody(body) = &arrow.body {
                analyze_factory_body(ctx, name, &arrow.params, body, out);
            }
        }
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                analyze_factory_body(ctx, name, &f.params, body, out);
            }
        }
        _ => {}
    }
}

fn analyze_factory_body(
    ctx: &FileCtx<'_>,
    factory_name: &str,
    params: &FormalParameters<'_>,
    body: &FunctionBody<'_>,
    out: &mut Vec<RawBuilder>,
) {
    let mut param_types: BTreeMap<String, String> = BTreeMap::new();
    for item in &params.items {
        if let Some(name) = binding_ident_name(&item.pattern)
            && let Some(ty) = item.type_annotation.as_ref().and_then(|ta| extract_type_ref_name(&ta.type_annotation))
        {
            param_types.insert(name, ty);
        }
    }
    let mut local_containers: BTreeMap<String, String> = BTreeMap::new();
    for stmt in &body.statements {
        match stmt {
            Statement::VariableDeclaration(v) => {
                for decl in &v.declarations {
                    let Some(var_name) = binding_ident_name(&decl.id) else { continue };
                    let Some(init) = &decl.init else { continue };
                    if let Some(ty) = decl.type_annotation.as_ref().and_then(|ta| extract_type_ref_name(&ta.type_annotation)) {
                        param_types.insert(var_name.clone(), ty);
                    }
                    match unwrap_expr(init) {
                        Expression::ObjectExpression(obj) => {
                            if has_method_properties(obj) {
                                let bname = format!("{factory_name}.{var_name}");
                                analyze_object_builder(ctx, &bname, obj, &param_types, &local_containers, out);
                            } else {
                                local_containers.insert(var_name.clone(), var_name);
                            }
                        }
                        Expression::ClassExpression(cls) => analyze_class_builder(ctx, cls, Some(&var_name), out),
                        _ => {}
                    }
                }
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument
                    && let Expression::ObjectExpression(obj) = unwrap_expr(arg)
                {
                    analyze_object_builder(ctx, factory_name, obj, &param_types, &local_containers, out);
                }
            }
            _ => {}
        }
    }
}

fn has_method_properties(obj: &ObjectExpression<'_>) -> bool {
    obj.properties.iter().any(|p| match p {
        ObjectPropertyKind::MethodProperty(_) => true,
        ObjectPropertyKind::ObjectProperty(prop) => {
            matches!(unwrap_expr(&prop.value), Expression::FunctionExpression(_) | Expression::ArrowFunctionExpression(_))
        }
        ObjectPropertyKind::SpreadProperty(_) => false,
    })
}

fn analyze_class_builder(ctx: &FileCtx<'_>, cls: &Class<'_>, fallback_name: Option<&str>, out: &mut Vec<RawBuilder>) {
    let builder_name = cls
        .id
        .as_ref()
        .map(|i| i.name.to_string())
        .or_else(|| fallback_name.map(str::to_string))
        .unwrap_or_else(|| "<anonymous class>".to_string());

    // Collect field and constructor parameter type annotations (e.g., `dialect: SQLiteSyncDialect`, `config: SQLiteInsertConfig`).
    let mut field_types: BTreeMap<String, String> = BTreeMap::new();
    for elem in &cls.body.body {
        match elem {
            ClassElement::PropertyDefinition(prop) => {
                if let Some(name) = prop_key_name(&prop.key)
                    && let Some(ty) = prop.type_annotation.as_ref().and_then(|ta| extract_type_ref_name(&ta.type_annotation))
                {
                    field_types.insert(name, ty);
                }
            }
            ClassElement::MethodDefinition(m) if m.kind == MethodDefinitionKind::Constructor => {
                for item in &m.value.params.items {
                    if let Some(name) = binding_ident_name(&item.pattern)
                        && let Some(ty) = item.type_annotation.as_ref().and_then(|ta| extract_type_ref_name(&ta.type_annotation))
                    {
                        field_types.insert(name, ty);
                    }
                }
                if let Some(body) = &m.value.body {
                    collect_ctor_field_types(body, &mut field_types);
                }
            }
            _ => {}
        }
    }

    // Analyze each method for conflict-clause slot writes.
    let mut writes_by_slot: BTreeMap<Vec<String>, Vec<ConflictMethodIr>> = BTreeMap::new();
    let mut dynamic_slot_unknowns: Vec<String> = Vec::new();
    let mut all_methods: Vec<(String, &oxc_ast::ast::Function<'_>, Span)> = Vec::new();

    for elem in &cls.body.body {
        let ClassElement::MethodDefinition(m) = elem else { continue };
        if m.kind != MethodDefinitionKind::Method || m.r#static {
            continue;
        }
        let Some(name) = prop_key_name(&m.key) else { continue };
        let Some(body) = &m.value.body else { continue };
        all_methods.push((name.clone(), &m.value, m.span));

        let analysis = analyze_method_slot_writes(ctx, &name, &m.value.params, body, m.span, None, &BTreeMap::new());
        for reason in analysis.dynamic_slot_reasons {
            if !dynamic_slot_unknowns.contains(&reason) {
                dynamic_slot_unknowns.push(reason);
            }
        }
        for (slot, writes) in analysis.writes_by_slot {
            writes_by_slot.entry(slot).or_default().push(ConflictMethodIr {
                name: name.clone(),
                is_chainable: analysis.is_chainable,
                is_deliberate_replace: is_deliberate_replace_name(&name),
                writes,
                site: ctx.site(m.span, format!("conflict method `{name}`")),
            });
        }
    }

    finalize_builder_slots(ctx, &builder_name, writes_by_slot, dynamic_slot_unknowns, &field_types, &all_methods, out);
}

fn analyze_object_builder(
    ctx: &FileCtx<'_>,
    builder_name: &str,
    obj: &ObjectExpression<'_>,
    outer_types: &BTreeMap<String, String>,
    local_containers: &BTreeMap<String, String>,
    out: &mut Vec<RawBuilder>,
) {
    let self_var = builder_name.rsplit_once('.').map(|(_, v)| v);
    let mut writes_by_slot: BTreeMap<Vec<String>, Vec<ConflictMethodIr>> = BTreeMap::new();
    let mut dynamic_slot_unknowns: Vec<String> = Vec::new();
    let mut all_methods: Vec<(String, &oxc_ast::ast::Function<'_>, Span)> = Vec::new();

    for prop_kind in &obj.properties {
        let (name, func, span) = match prop_kind {
            ObjectPropertyKind::MethodProperty(m) => {
                let Some(name) = prop_key_name(&m.key) else { continue };
                (name, &*m.value, m.span)
            }
            ObjectPropertyKind::ObjectProperty(prop) => {
                let Some(name) = prop_key_name(&prop.key) else { continue };
                let Expression::FunctionExpression(f) = unwrap_expr(&prop.value) else { continue };
                (name, &**f, prop.span)
            }
            ObjectPropertyKind::SpreadProperty(_) => continue,
        };
        if let Some(body) = &func.body {
            all_methods.push((name.clone(), func, span));
            let analysis = analyze_method_slot_writes(ctx, &name, &func.params, body, span, self_var, local_containers);
            for reason in analysis.dynamic_slot_reasons {
                if !dynamic_slot_unknowns.contains(&reason) {
                    dynamic_slot_unknowns.push(reason);
                }
            }
            for (slot, writes) in analysis.writes_by_slot {
                writes_by_slot.entry(slot).or_default().push(ConflictMethodIr {
                    name: name.clone(),
                    is_chainable: analysis.is_chainable,
                    is_deliberate_replace: is_deliberate_replace_name(&name),
                    writes,
                    site: ctx.site(span, format!("conflict method `{name}`")),
                });
            }
        }
    }

    finalize_builder_slots(ctx, builder_name, writes_by_slot, dynamic_slot_unknowns, outer_types, &all_methods, out);
}

fn finalize_builder_slots(
    ctx: &FileCtx<'_>,
    builder_name: &str,
    mut writes_by_slot: BTreeMap<Vec<String>, Vec<ConflictMethodIr>>,
    dynamic_slot_unknowns: Vec<String>,
    field_types: &BTreeMap<String, String>,
    all_methods: &[(String, &oxc_ast::ast::Function<'_>, Span)],
    out: &mut Vec<RawBuilder>,
) {
    // Detect optional secondary fallback slot (e.g. targetless ignore written to `config.onConflictFallback`
    // while targeted clauses write to `config.onConflict`).
    let mut merged_fallbacks: BTreeMap<Vec<String>, (Vec<String>, Vec<ConflictMethodIr>)> = BTreeMap::new();
    let slot_keys: Vec<Vec<String>> = writes_by_slot.keys().cloned().collect();
    if slot_keys.len() == 2 {
        let a = &slot_keys[0];
        let b = &slot_keys[1];
        if a.len() == b.len() && a[..a.len() - 1] == b[..b.len() - 1] {
            let a_methods = &writes_by_slot[a];
            let b_methods = &writes_by_slot[b];
            let a_only_targetless = a_methods.iter().all(|m| m.writes.iter().all(|w| !w.targeted));
            let b_only_targetless = b_methods.iter().all(|m| m.writes.iter().all(|w| !w.targeted));
            if b_only_targetless && !a_only_targetless {
                let fb_methods = writes_by_slot.remove(b).unwrap_or_default();
                merged_fallbacks.insert(a.clone(), (b.clone(), fb_methods));
            } else if a_only_targetless && !b_only_targetless {
                let fb_methods = writes_by_slot.remove(a).unwrap_or_default();
                merged_fallbacks.insert(b.clone(), (a.clone(), fb_methods));
            }
        }
    }

    for (slot_path, mut methods) in writes_by_slot {
        let mut fallback_slot_path = None;
        if let Some((fb_path, fb_methods)) = merged_fallbacks.remove(&slot_path) {
            fallback_slot_path = Some(fb_path);
            for fm in fb_methods {
                if let Some(existing) = methods.iter_mut().find(|m| m.name == fm.name) {
                    existing.writes.extend(fm.writes);
                } else {
                    methods.push(fm);
                }
            }
        }

        // Require at least 2 conflict-handling methods sharing the slot.
        if methods.len() < 2 {
            continue;
        }

        let any_chainable = methods.iter().any(|m| m.is_chainable);
        let any_deliberate_replace = methods.iter().any(|m| m.is_deliberate_replace);
        // Non-chainable void mutators (that aren't even fluent) are ignored cleanly unless
        // explicitly flagged as a chainable deliberate replacement API.
        if !any_chainable {
            continue;
        }

        let mut unknown_reasons = dynamic_slot_unknowns.clone();
        if any_deliberate_replace {
            let names: Vec<&str> = methods.iter().filter(|m| m.is_deliberate_replace).map(|m| m.name.as_str()).collect();
            unknown_reasons.push(format!(
                "deliberate replacement API ({}): slot overwrite may be intentional rather than a stacking bug",
                names.join(", ")
            ));
        }

        // Look for a delegation method (e.g. `getSQL() { return this.dialect.buildInsertQuery(this.config); }`)
        // or a self-formatting method directly consuming the slot.
        let container_name = if slot_path.len() >= 2 { Some(slot_path[0].as_str()) } else { None };
        let fb_leaf = fallback_slot_path.as_ref().and_then(|p| p.last().map(String::as_str));

        let (delegation_site, delegate) = find_delegation_in_methods(ctx, all_methods, container_name, field_types);
        let self_formatter = find_self_formatter(ctx, builder_name, all_methods, &slot_path, fb_leaf);

        out.push(RawBuilder {
            path: ctx.path.to_string(),
            digest: ctx.digest.to_string(),
            builder_name: builder_name.to_string(),
            slot_path,
            fallback_slot_path,
            methods,
            delegation_site,
            delegate,
            self_formatter,
            unknown_reasons,
        });
    }
}

fn collect_ctor_field_types(body: &FunctionBody<'_>, field_types: &mut BTreeMap<String, String>) {
    for stmt in &body.statements {
        if let Statement::ExpressionStatement(es) = stmt
            && let Expression::AssignmentExpression(assign) = unwrap_expr(&es.expression)
            && let Some(path) = assignment_this_path(&assign.left)
            && path.len() == 1
            && let Expression::Identifier(id) = unwrap_expr(&assign.right)
            && let Some(ty) = field_types.get(id.name.as_str()).cloned()
        {
            field_types.insert(path[0].clone(), ty);
        }
    }
}

// ---------------------------------------------------------------------------
// Method Slot-Write Analysis
// ---------------------------------------------------------------------------

struct MethodWriteAnalysis {
    is_chainable: bool,
    writes_by_slot: BTreeMap<Vec<String>, Vec<ClauseWriteIr>>,
    dynamic_slot_reasons: Vec<String>,
}

struct MethodEnv<'a> {
    ctx: &'a FileCtx<'a>,
    self_aliases: BTreeSet<String>,
    /// Local variable -> `this.<prefix>` container alias (e.g. `const cfg = this.config`).
    container_aliases: BTreeMap<String, Vec<String>>,
    /// Parameter names (for detecting target references & raw passthrough).
    param_names: BTreeSet<String>,
    /// Local variable summaries (SQL parts, target refs, unmodeled markers).
    locals: BTreeMap<String, ExprSummary>,
    /// Slots initialized with a guard (`if (!slot) slot = []`, `slot ??= []`).
    guarded_inits: BTreeSet<Vec<String>>,
    /// Slots unconditionally reset (`slot = []` outside guard).
    unconditional_resets: BTreeSet<Vec<String>>,
    writes_by_slot: BTreeMap<Vec<String>, Vec<ClauseWriteIr>>,
    dynamic_slot_reasons: Vec<String>,
}

fn analyze_method_slot_writes(
    ctx: &FileCtx<'_>,
    _method_name: &str,
    params: &FormalParameters<'_>,
    body: &FunctionBody<'_>,
    _method_span: Span,
    self_var: Option<&str>,
    local_containers: &BTreeMap<String, String>,
) -> MethodWriteAnalysis {
    let mut self_aliases = BTreeSet::new();
    if let Some(sv) = self_var {
        self_aliases.insert(sv.to_string());
    }
    let mut param_names = BTreeSet::new();
    for item in &params.items {
        collect_binding_names(&item.pattern, &mut param_names);
    }

    let mut container_aliases: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (local, cname) in local_containers {
        container_aliases.insert(local.clone(), vec![cname.clone()]);
    }

    let mut env = MethodEnv {
        ctx,
        self_aliases,
        container_aliases,
        param_names,
        locals: BTreeMap::new(),
        guarded_inits: BTreeSet::new(),
        unconditional_resets: BTreeSet::new(),
        writes_by_slot: BTreeMap::new(),
        dynamic_slot_reasons: Vec::new(),
    };

    let mut has_return_this = false;
    let mut has_non_this_return = false;
    scan_return_stmts(&body.statements, &env.self_aliases, &mut has_return_this, &mut has_non_this_return);
    let is_chainable = has_return_this && !has_non_this_return;

    env.walk_stmts(&body.statements, None);

    MethodWriteAnalysis { is_chainable, writes_by_slot: env.writes_by_slot, dynamic_slot_reasons: env.dynamic_slot_reasons }
}

fn scan_return_stmts(stmts: &[Statement<'_>], self_aliases: &BTreeSet<String>, has_this: &mut bool, has_other: &mut bool) {
    for stmt in stmts {
        match stmt {
            Statement::ReturnStatement(ret) => match &ret.argument {
                Some(arg) if is_this_or_alias(unwrap_expr(arg), self_aliases) => *has_this = true,
                _ => *has_other = true,
            },
            Statement::BlockStatement(b) => scan_return_stmts(&b.body, self_aliases, has_this, has_other),
            Statement::IfStatement(i) => {
                scan_return_stmts(std::slice::from_ref(&i.consequent), self_aliases, has_this, has_other);
                if let Some(alt) = &i.alternate {
                    scan_return_stmts(std::slice::from_ref(alt), self_aliases, has_this, has_other);
                }
            }
            Statement::TryStatement(t) => {
                scan_return_stmts(&t.block.body, self_aliases, has_this, has_other);
                if let Some(h) = &t.handler {
                    scan_return_stmts(&h.body.body, self_aliases, has_this, has_other);
                }
                if let Some(f) = &t.finalizer {
                    scan_return_stmts(&f.body, self_aliases, has_this, has_other);
                }
            }
            Statement::SwitchStatement(sw) => {
                for case in &sw.cases {
                    scan_return_stmts(&case.consequent, self_aliases, has_this, has_other);
                }
            }
            _ => {}
        }
    }
}

fn is_this_or_alias(expr: &Expression<'_>, self_aliases: &BTreeSet<String>) -> bool {
    match expr {
        Expression::ThisExpression(_) => true,
        Expression::Identifier(id) => self_aliases.contains(id.name.as_str()),
        _ => false,
    }
}

impl<'a> MethodEnv<'a> {
    fn walk_stmts(&mut self, stmts: &[Statement<'_>], branch_target_absent: Option<bool>) {
        for stmt in stmts {
            self.walk_stmt(stmt, branch_target_absent);
        }
    }

    fn walk_stmt(&mut self, stmt: &Statement<'_>, branch_target_absent: Option<bool>) {
        match stmt {
            Statement::BlockStatement(b) => self.walk_stmts(&b.body, branch_target_absent),
            Statement::VariableDeclaration(v) => {
                for decl in &v.declarations {
                    let Some(init) = &decl.init else { continue };
                    let inner = unwrap_expr(init);
                    if let BindingPattern::BindingIdentifier(id) = &decl.id {
                        let name = id.name.to_string();
                        if is_this_or_alias(inner, &self.self_aliases) {
                            self.self_aliases.insert(name);
                            continue;
                        }
                        if let Some(path) = self.expr_slot_path(inner) {
                            self.container_aliases.insert(name.clone(), path);
                        }
                        let summary = self.summarize_expr(inner);
                        self.locals.insert(name, summary);
                    } else if let BindingPattern::ObjectPattern(obj) = &decl.id
                        && is_this_or_alias(inner, &self.self_aliases)
                    {
                        for prop in &obj.properties {
                            if let Some(key) = prop_key_name(&prop.key)
                                && let Some(local) = binding_ident_name(&prop.value)
                            {
                                self.container_aliases.insert(local, vec![key]);
                            }
                        }
                    }
                }
            }
            Statement::IfStatement(if_stmt) => {
                // Check for guarded array init: `if (!this.config.onConflict) this.config.onConflict = [];`
                if let Some(slot) = extract_guarded_array_init(self, if_stmt) {
                    self.guarded_inits.insert(slot);
                    if let Some(alt) = &if_stmt.alternate {
                        self.walk_stmt(alt, branch_target_absent);
                    }
                    return;
                }
                let cond_target_absent = test_checks_target_absent(&if_stmt.test);
                let cons_flag = cond_target_absent.or(branch_target_absent);
                let alt_flag = cond_target_absent.map(|b| !b).or(branch_target_absent);
                self.walk_stmt(&if_stmt.consequent, cons_flag);
                if let Some(alt) = &if_stmt.alternate {
                    self.walk_stmt(alt, alt_flag);
                }
            }
            Statement::ExpressionStatement(es) => {
                self.walk_expr_stmt(unwrap_expr(&es.expression), branch_target_absent);
            }
            Statement::TryStatement(t) => {
                self.walk_stmts(&t.block.body, branch_target_absent);
                if let Some(h) = &t.handler {
                    self.walk_stmts(&h.body.body, branch_target_absent);
                }
                if let Some(f) = &t.finalizer {
                    self.walk_stmts(&f.body, branch_target_absent);
                }
            }
            Statement::SwitchStatement(sw) => {
                for case in &sw.cases {
                    self.walk_stmts(&case.consequent, branch_target_absent);
                }
            }
            _ => {}
        }
    }

    fn walk_expr_stmt(&mut self, expr: &Expression<'_>, branch_target_absent: Option<bool>) {
        match expr {
            Expression::AssignmentExpression(assign) => {
                self.handle_assignment(assign, branch_target_absent);
            }
            Expression::CallExpression(call) => {
                self.handle_call_write(call, branch_target_absent);
            }
            Expression::ChainExpression(chain) => {
                if let ChainElement::CallExpression(call) = &chain.expression {
                    self.handle_call_write(call, branch_target_absent);
                }
            }
            Expression::LogicalExpression(log) => {
                self.walk_expr_stmt(unwrap_expr(&log.left), branch_target_absent);
                self.walk_expr_stmt(unwrap_expr(&log.right), branch_target_absent);
            }
            Expression::ConditionalExpression(cond) => {
                let cond_absent = test_checks_target_absent(&cond.test);
                self.walk_expr_stmt(unwrap_expr(&cond.consequent), cond_absent.or(branch_target_absent));
                self.walk_expr_stmt(unwrap_expr(&cond.alternate), cond_absent.map(|b| !b).or(branch_target_absent));
            }
            _ => {}
        }
    }

    fn handle_assignment(&mut self, assign: &oxc_ast::ast::AssignmentExpression<'_>, branch_target_absent: Option<bool>) {
        // Check for dynamic computed slot write: `this.config[key] = <conflict_clause>`.
        if is_dynamic_computed_this_target(&assign.left, &self.self_aliases, &self.container_aliases) {
            let summary = self.summarize_expr(&assign.right);
            if detect_conflict_action(&summary).is_some() {
                self.dynamic_slot_reasons.push("dynamic computed config slot prevents sound transfer analysis".to_string());
            }
            return;
        }

        let Some(slot) = self.target_slot_path(&assign.left) else {
            // Track local variable reassignment.
            if let AssignmentTarget::AssignmentTargetIdentifier(id) = &assign.left {
                let summary = self.summarize_expr(&assign.right);
                self.locals.insert(id.name.to_string(), summary);
            }
            return;
        };

        let rhs = unwrap_expr(&assign.right);

        // Guarded nullish/logical init: `this.config.onConflict ??= []` or `this.config.onConflict = this.config.onConflict ?? []`.
        if matches!(assign.operator, AssignmentOperator::LogicalNullish | AssignmentOperator::LogicalOr) && is_empty_array_expr(rhs) {
            self.guarded_inits.insert(slot);
            return;
        }
        if assign.operator == AssignmentOperator::Assign && is_self_fallback_empty_array(self, &slot, rhs) {
            self.guarded_inits.insert(slot);
            return;
        }

        // Unconditional reset to empty array (`this.config.onConflict = []`).
        if assign.operator == AssignmentOperator::Assign && is_empty_array_expr(rhs) {
            self.unconditional_resets.insert(slot);
            return;
        }

        // Spread/concat append or prepend: `slot = [...(slot ?? []), frag]` or `slot = [frag, ...(slot ?? [])]`.
        if let Some((mode, frag_expr)) = detect_array_update_expr(self, &slot, rhs) {
            self.record_clause_write(slot, mode, frag_expr, assign.span, branch_target_absent);
            return;
        }

        // Single-element array overwrite: `slot = [frag]` (drops previous elements!).
        if let Expression::ArrayExpression(arr) = rhs
            && arr.elements.len() == 1
            && let Some(first) = arr.elements[0].as_expression()
        {
            self.record_clause_write(slot, SlotWriteMode::Overwrite, first, assign.span, branch_target_absent);
            return;
        }

        // Ternary assignment (`slot = target === undefined ? frag1 : frag2`): split branches!
        if let Expression::ConditionalExpression(cond) = rhs {
            let cond_absent = test_checks_target_absent(&cond.test);
            self.record_clause_write(
                slot.clone(),
                SlotWriteMode::Overwrite,
                unwrap_expr(&cond.consequent),
                assign.span,
                cond_absent.or(branch_target_absent),
            );
            self.record_clause_write(
                slot,
                SlotWriteMode::Overwrite,
                unwrap_expr(&cond.alternate),
                assign.span,
                cond_absent.map(|b| !b).or(branch_target_absent),
            );
            return;
        }

        // Direct overwrite: `slot = frag`.
        self.record_clause_write(slot, SlotWriteMode::Overwrite, rhs, assign.span, branch_target_absent);
    }

    fn handle_call_write(&mut self, call: &CallExpression<'_>, branch_target_absent: Option<bool>) {
        let Some((recv_expr, method)) = call_member_receiver(&call.callee) else { return };
        let mode = match method {
            "push" => SlotWriteMode::Append,
            "unshift" => SlotWriteMode::Prepend,
            _ => return,
        };

        // Handle `(this.config.onConflict ??= []).push(frag)`.
        let slot = if let Expression::AssignmentExpression(a) = unwrap_expr(recv_expr)
            && matches!(a.operator, AssignmentOperator::LogicalNullish | AssignmentOperator::LogicalOr)
            && is_empty_array_expr(unwrap_expr(&a.right))
        {
            let Some(s) = self.target_slot_path(&a.left) else { return };
            self.guarded_inits.insert(s.clone());
            s
        } else {
            let Some(s) = self.expr_slot_path(unwrap_expr(recv_expr)) else { return };
            s
        };

        let effective_mode = if self.unconditional_resets.contains(&slot) { SlotWriteMode::Overwrite } else { mode };
        for arg in &call.arguments {
            if let Some(arg_expr) = arg.as_expression() {
                self.record_clause_write(slot.clone(), effective_mode, arg_expr, call.span, branch_target_absent);
            }
        }
    }

    fn record_clause_write(
        &mut self,
        slot: Vec<String>,
        write_mode: SlotWriteMode,
        frag_expr: &Expression<'_>,
        span: Span,
        branch_target_absent: Option<bool>,
    ) {
        let summary = self.summarize_expr(frag_expr);
        let Some(action) = detect_conflict_action(&summary) else { return };

        let targeted = match branch_target_absent {
            Some(true) => false,
            Some(false) => true,
            None => infer_targeted(&summary, action),
        };

        let sql_lower = summary.merged_sql_lower();
        let mut unmodeled_reasons = summary.unmodeled_reasons;
        check_unmodeled_sql_features(&sql_lower, &mut unmodeled_reasons);

        let write_ir = ClauseWriteIr {
            action,
            targeted,
            write_mode,
            has_guarded_init: self.guarded_inits.contains(&slot),
            site: self.ctx.site(span, format!("{} {} clause ({})", write_mode.label(), action.label(), slot.join("."))),
            unmodeled_reasons,
        };
        self.writes_by_slot.entry(slot).or_default().push(write_ir);
    }

    fn expr_slot_path(&self, expr: &Expression<'_>) -> Option<Vec<String>> {
        match unwrap_expr(expr) {
            Expression::Identifier(id) => self.container_aliases.get(id.name.as_str()).cloned(),
            Expression::StaticMemberExpression(m) => {
                if is_this_or_alias(unwrap_expr(&m.object), &self.self_aliases) {
                    return Some(vec![m.property.name.to_string()]);
                }
                let mut base = self.expr_slot_path(&m.object)?;
                base.push(m.property.name.to_string());
                Some(base)
            }
            Expression::PrivateFieldExpression(p) => {
                if is_this_or_alias(unwrap_expr(&p.object), &self.self_aliases) {
                    return Some(vec![format!("#{}", p.field.name)]);
                }
                let mut base = self.expr_slot_path(&p.object)?;
                base.push(format!("#{}", p.field.name));
                Some(base)
            }
            Expression::ChainExpression(c) => match &c.expression {
                ChainElement::StaticMemberExpression(m) => {
                    if is_this_or_alias(unwrap_expr(&m.object), &self.self_aliases) {
                        return Some(vec![m.property.name.to_string()]);
                    }
                    let mut base = self.expr_slot_path(&m.object)?;
                    base.push(m.property.name.to_string());
                    Some(base)
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn target_slot_path(&self, target: &AssignmentTarget<'_>) -> Option<Vec<String>> {
        match target {
            AssignmentTarget::StaticMemberExpression(m) => {
                if is_this_or_alias(unwrap_expr(&m.object), &self.self_aliases) {
                    return Some(vec![m.property.name.to_string()]);
                }
                let mut base = self.expr_slot_path(&m.object)?;
                base.push(m.property.name.to_string());
                Some(base)
            }
            AssignmentTarget::PrivateFieldExpression(p) => {
                if is_this_or_alias(unwrap_expr(&p.object), &self.self_aliases) {
                    return Some(vec![format!("#{}", p.field.name)]);
                }
                let mut base = self.expr_slot_path(&p.object)?;
                base.push(format!("#{}", p.field.name));
                Some(base)
            }
            _ => None,
        }
    }

    fn summarize_expr(&self, expr: &Expression<'_>) -> ExprSummary {
        let mut out = ExprSummary::default();
        self.collect_expr_summary(unwrap_expr(expr), &mut out, 0);
        out
    }

    fn collect_expr_summary(&self, expr: &Expression<'_>, out: &mut ExprSummary, depth: usize) {
        if depth > 12 {
            return;
        }
        match expr {
            Expression::StringLiteral(s) => {
                if let Some(val) = s.value.as_str() {
                    out.sql_parts.push(val.to_string());
                }
            }
            Expression::TemplateLiteral(tpl) => {
                self.summarize_template(tpl, false, out, depth + 1);
            }
            Expression::TaggedTemplateExpression(tagged) => {
                let is_raw_tag = is_raw_sql_callee(&tagged.tag);
                self.summarize_template(&tagged.quasi, is_raw_tag, out, depth + 1);
            }
            Expression::Identifier(id) => {
                let name = id.name.as_str();
                if let Some(local) = self.locals.get(name) {
                    out.extend_from(local);
                } else if self.param_names.contains(name) {
                    out.has_any_interpolation = true;
                    if looks_like_target_name(name) {
                        out.has_interpolated_target = true;
                    }
                    if looks_like_raw_sql_param(name) {
                        push_unique(&mut out.unmodeled_reasons, format!("uncontrolled raw SQL parameter `{name}`"));
                    }
                }
            }
            Expression::StaticMemberExpression(m) => {
                let prop = m.property.name.as_str();
                if looks_like_target_name(prop) {
                    out.has_interpolated_target = true;
                }
                if prop.eq_ignore_ascii_case("set") || prop.eq_ignore_ascii_case("values") || prop.eq_ignore_ascii_case("update") {
                    out.has_set_payload = true;
                }
                if looks_like_raw_sql_param(prop) {
                    push_unique(&mut out.unmodeled_reasons, format!("uncontrolled raw SQL field `.{prop}`"));
                }
                self.collect_expr_summary(unwrap_expr(&m.object), out, depth + 1);
            }
            Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
                self.collect_expr_summary(unwrap_expr(&b.left), out, depth + 1);
                self.collect_expr_summary(unwrap_expr(&b.right), out, depth + 1);
            }
            Expression::ConditionalExpression(c) => {
                if test_mentions_target(&c.test) {
                    out.has_interpolated_target = true;
                }
                self.collect_expr_summary(unwrap_expr(&c.consequent), out, depth + 1);
                self.collect_expr_summary(unwrap_expr(&c.alternate), out, depth + 1);
            }
            Expression::LogicalExpression(l) => {
                self.collect_expr_summary(unwrap_expr(&l.left), out, depth + 1);
                self.collect_expr_summary(unwrap_expr(&l.right), out, depth + 1);
            }
            Expression::CallExpression(call) => {
                if is_raw_sql_callee(&call.callee) {
                    let has_dynamic = call.arguments.iter().any(|a| a.as_expression().is_some_and(expr_has_dynamic_interpolation));
                    if has_dynamic {
                        push_unique(&mut out.unmodeled_reasons, "uncontrolled raw SQL interpolation in conflict clause".to_string());
                    }
                }
                for arg in &call.arguments {
                    if let Some(ae) = arg.as_expression() {
                        self.collect_expr_summary(unwrap_expr(ae), out, depth + 1);
                    }
                }
            }
            Expression::ObjectExpression(obj) => {
                for prop_kind in &obj.properties {
                    let ObjectPropertyKind::ObjectProperty(prop) = prop_kind else { continue };
                    let Some(k) = prop_key_name(&prop.key) else { continue };
                    let kl = k.to_ascii_lowercase();
                    let val = unwrap_expr(&prop.value);
                    if kl == "action" || kl == "kind" || kl == "type" || kl == "op" {
                        if let Expression::StringLiteral(s) = val
                            && let Some(sv) = s.value.as_str()
                        {
                            let svl = sv.to_ascii_lowercase();
                            if svl.contains("nothing") || svl.contains("ignore") {
                                out.structured_action = Some(ConflictActionKind::Ignore);
                            } else if svl.contains("update") || svl.contains("merge") {
                                out.structured_action = Some(ConflictActionKind::Update);
                            }
                        }
                    } else if looks_like_target_name(&k) {
                        if !matches!(val, Expression::NullLiteral(_)) && !matches!(val, Expression::Identifier(i) if i.name == "undefined")
                        {
                            out.structured_has_target = true;
                        }
                    } else if kl == "set" || kl == "update" || kl == "payload" {
                        out.has_set_payload = true;
                    }
                    self.collect_expr_summary(val, out, depth + 1);
                }
            }
            Expression::ArrayExpression(arr) => {
                for el in &arr.elements {
                    if let Some(e) = el.as_expression() {
                        self.collect_expr_summary(unwrap_expr(e), out, depth + 1);
                    }
                }
            }
            _ => {}
        }
    }

    fn summarize_template(&self, tpl: &oxc_ast::ast::TemplateLiteral<'_>, is_raw_tag: bool, out: &mut ExprSummary, depth: usize) {
        let mut seen_action_kw = false;
        for (idx, quasi) in tpl.quasis.iter().enumerate() {
            let text = quasi.value.cooked.as_ref().and_then(|c| c.as_str()).unwrap_or(quasi.value.raw.as_str());
            out.sql_parts.push(text.to_string());
            let lower = text.to_ascii_lowercase();
            if lower.contains("do nothing") || lower.contains("do update") || lower.contains("do ignore") {
                seen_action_kw = true;
            }
            if let Some(expr) = tpl.expressions.get(idx) {
                out.has_any_interpolation = true;
                if is_raw_tag {
                    push_unique(&mut out.unmodeled_reasons, "uncontrolled raw SQL template interpolation in conflict clause".to_string());
                }
                let inner = unwrap_expr(expr);
                let mut sub = ExprSummary::default();
                self.collect_expr_summary(inner, &mut sub, depth + 1);
                // An expression interpolated before `do nothing` / `do update` (e.g. `${targetSql}`) is target evidence.
                if !seen_action_kw && !is_empty_sql_expr(inner) && !sub.has_set_payload {
                    out.has_interpolated_target = true;
                }
                out.extend_from(&sub);
            }
        }
    }
}

fn is_empty_sql_expr(expr: &Expression<'_>) -> bool {
    matches!(expr, Expression::StringLiteral(s) if s.value.as_str().is_some_and(str::is_empty))
}

fn is_dynamic_computed_this_target(
    target: &AssignmentTarget<'_>,
    self_aliases: &BTreeSet<String>,
    container_aliases: &BTreeMap<String, Vec<String>>,
) -> bool {
    let AssignmentTarget::ComputedMemberExpression(cm) = target else { return false };
    if matches!(unwrap_expr(&cm.expression), Expression::StringLiteral(_)) {
        return false;
    }
    match unwrap_expr(&cm.object) {
        Expression::ThisExpression(_) => true,
        Expression::Identifier(id) => self_aliases.contains(id.name.as_str()) || container_aliases.contains_key(id.name.as_str()),
        Expression::StaticMemberExpression(m) => is_this_or_alias(unwrap_expr(&m.object), self_aliases),
        _ => false,
    }
}

fn extract_guarded_array_init(env: &MethodEnv<'_>, if_stmt: &oxc_ast::ast::IfStatement<'_>) -> Option<Vec<String>> {
    let tested_slot = test_checks_slot_missing(env, &if_stmt.test)?;
    let stmt = match &if_stmt.consequent {
        Statement::BlockStatement(b) if b.body.len() == 1 => &b.body[0],
        other => other,
    };
    let Statement::ExpressionStatement(es) = stmt else { return None };
    let Expression::AssignmentExpression(assign) = unwrap_expr(&es.expression) else { return None };
    if assign.operator != AssignmentOperator::Assign || !is_empty_array_expr(unwrap_expr(&assign.right)) {
        return None;
    }
    let assigned_slot = env.target_slot_path(&assign.left)?;
    (assigned_slot == tested_slot).then_some(tested_slot)
}

fn test_checks_slot_missing(env: &MethodEnv<'_>, test: &Expression<'_>) -> Option<Vec<String>> {
    match unwrap_expr(test) {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            if let Expression::CallExpression(call) = unwrap_expr(&u.argument)
                && let Some((recv, "isArray")) = call_member_receiver(&call.callee)
                && matches!(unwrap_expr(recv), Expression::Identifier(i) if i.name == "Array")
                && let Some(first) = call.arguments.first().and_then(Argument::as_expression)
            {
                return env.expr_slot_path(first);
            }
            env.expr_slot_path(&u.argument)
        }
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            if is_nullish_expr(unwrap_expr(&b.right)) {
                env.expr_slot_path(&b.left)
            } else if is_nullish_expr(unwrap_expr(&b.left)) {
                env.expr_slot_path(&b.right)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn is_self_fallback_empty_array(env: &MethodEnv<'_>, slot: &[String], rhs: &Expression<'_>) -> bool {
    let Expression::LogicalExpression(l) = rhs else { return false };
    matches!(l.operator, LogicalOperator::Coalesce | LogicalOperator::Or)
        && env.expr_slot_path(&l.left).as_deref() == Some(slot)
        && is_empty_array_expr(unwrap_expr(&l.right))
}

fn detect_array_update_expr<'a>(
    env: &MethodEnv<'_>,
    slot: &[String],
    rhs: &'a Expression<'a>,
) -> Option<(SlotWriteMode, &'a Expression<'a>)> {
    match rhs {
        // `[...(slot ?? []), frag]` or `[frag, ...(slot ?? [])]`
        Expression::ArrayExpression(arr) if arr.elements.len() == 2 => {
            let first_spread = spread_references_slot(env, slot, &arr.elements[0]);
            let second_spread = spread_references_slot(env, slot, &arr.elements[1]);
            if first_spread && let Some(frag) = arr.elements[1].as_expression() {
                return Some((SlotWriteMode::Append, frag));
            }
            if second_spread && let Some(frag) = arr.elements[0].as_expression() {
                return Some((SlotWriteMode::Prepend, frag));
            }
            None
        }
        // `(slot ?? []).concat(frag)`
        Expression::CallExpression(call) => {
            let (recv, method) = call_member_receiver(&call.callee)?;
            if method == "concat" && expr_references_slot_or_fallback(env, slot, recv) {
                let first = call.arguments.first()?.as_expression()?;
                return Some((SlotWriteMode::Append, first));
            }
            None
        }
        // `slot ? [...slot, frag] : [frag]`
        Expression::ConditionalExpression(cond) => detect_array_update_expr(env, slot, unwrap_expr(&cond.consequent)),
        _ => None,
    }
}

fn spread_references_slot(env: &MethodEnv<'_>, slot: &[String], elem: &ArrayExpressionElement<'_>) -> bool {
    let ArrayExpressionElement::SpreadElement(sp) = elem else { return false };
    expr_references_slot_or_fallback(env, slot, &sp.argument)
}

fn expr_references_slot_or_fallback(env: &MethodEnv<'_>, slot: &[String], expr: &Expression<'_>) -> bool {
    let inner = unwrap_expr(expr);
    if env.expr_slot_path(inner).as_deref() == Some(slot) {
        return true;
    }
    if let Expression::LogicalExpression(l) = inner
        && matches!(l.operator, LogicalOperator::Coalesce | LogicalOperator::Or)
    {
        return env.expr_slot_path(&l.left).as_deref() == Some(slot);
    }
    false
}

fn test_checks_target_absent(test: &Expression<'_>) -> Option<bool> {
    match unwrap_expr(test) {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => test_mentions_target(&u.argument).then_some(true),
        Expression::BinaryExpression(b) => {
            let mentions = test_mentions_target(&b.left) || test_mentions_target(&b.right);
            if !mentions {
                return None;
            }
            let compares_nullish = is_nullish_expr(unwrap_expr(&b.left)) || is_nullish_expr(unwrap_expr(&b.right));
            if !compares_nullish {
                return None;
            }
            match b.operator {
                BinaryOperator::StrictEquality | BinaryOperator::Equality => Some(true),
                BinaryOperator::StrictInequality | BinaryOperator::Inequality => Some(false),
                _ => None,
            }
        }
        other if test_mentions_target(other) => Some(false),
        _ => None,
    }
}

fn test_mentions_target(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => looks_like_target_name(id.name.as_str()),
        Expression::StaticMemberExpression(m) => looks_like_target_name(m.property.name.as_str()),
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::StaticMemberExpression(m) => looks_like_target_name(m.property.name.as_str()),
            _ => false,
        },
        _ => false,
    }
}

fn looks_like_target_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    lower == "target"
        || lower == "targets"
        || lower == "columns"
        || lower == "cols"
        || lower == "keys"
        || lower == "key"
        || lower == "index"
        || lower == "conflict_target"
        || lower == "conflicttarget"
        || lower.ends_with("target")
        || lower.ends_with("targets")
        || lower.ends_with("columns")
}

fn looks_like_raw_sql_param(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    lower == "rawsql" || lower == "raw_sql" || lower == "rawclause" || lower == "raw_clause" || lower == "unsafesql"
}

fn is_deliberate_replace_name(name: &str) -> bool {
    for prefix in ["set", "replace", "override", "reset", "overwrite"] {
        if let Some(rest) = name.strip_prefix(prefix)
            && (rest.is_empty() || rest.starts_with('_') || rest.chars().next().is_some_and(|c| c.is_ascii_uppercase()))
        {
            return true;
        }
        let lower = name.to_ascii_lowercase();
        if lower.starts_with(&format!("{prefix}_")) {
            return true;
        }
    }
    false
}

fn detect_conflict_action(summary: &ExprSummary) -> Option<ConflictActionKind> {
    if let Some(act) = summary.structured_action {
        return Some(act);
    }
    let sql = summary.merged_sql_lower();
    if contains_sql_phrase(&sql, "do update") || contains_sql_phrase(&sql, "on duplicate key update") {
        Some(ConflictActionKind::Update)
    } else if contains_sql_phrase(&sql, "do nothing") || contains_sql_phrase(&sql, "or ignore") || contains_sql_phrase(&sql, "do ignore") {
        Some(ConflictActionKind::Ignore)
    } else {
        None
    }
}

fn infer_targeted(summary: &ExprSummary, action: ConflictActionKind) -> bool {
    if summary.structured_has_target || summary.has_interpolated_target {
        return true;
    }
    // `do update` in SQL upsert syntax typically requires a conflict target unless explicitly targetless.
    if action == ConflictActionKind::Update && summary.has_any_interpolation {
        return true;
    }
    false
}

fn check_unmodeled_sql_features(sql_lower: &str, reasons: &mut Vec<String>) {
    if contains_sql_phrase(sql_lower, "on constraint") {
        push_unique(reasons, "named constraint target (`ON CONSTRAINT`) may overlap multiple unique indexes".to_string());
    }
    if contains_sql_phrase(sql_lower, "collate") {
        push_unique(reasons, "collation-dependent conflict target (`COLLATE`) is unmodeled".to_string());
    }
    if contains_sql_phrase(sql_lower, "nulls not distinct") {
        push_unique(reasons, "nullable unique key semantics (`NULLS NOT DISTINCT`) are unmodeled".to_string());
    }
    if contains_sql_phrase(sql_lower, "before insert")
        || contains_sql_phrase(sql_lower, "instead of")
        || contains_sql_phrase(sql_lower, "create trigger")
    {
        push_unique(reasons, "trigger-mediated conflict resolution is unmodeled".to_string());
    }
}

fn contains_sql_phrase(haystack: &str, phrase: &str) -> bool {
    let mut start = 0usize;
    while let Some(pos) = haystack[start..].find(phrase) {
        let abs = start + pos;
        let end = abs + phrase.len();
        let before_ok = abs == 0 || !haystack.as_bytes()[abs - 1].is_ascii_alphanumeric();
        let after_ok = end == haystack.len() || !haystack.as_bytes()[end].is_ascii_alphanumeric();
        if before_ok && after_ok {
            return true;
        }
        start = abs + 1;
    }
    false
}

fn is_raw_sql_callee(callee: &Expression<'_>) -> bool {
    match unwrap_expr(callee) {
        Expression::StaticMemberExpression(m) => matches!(m.property.name.as_str(), "raw" | "unsafe" | "unsafeRaw"),
        Expression::Identifier(i) => matches!(i.name.as_str(), "rawSql" | "unsafeSql" | "raw"),
        _ => false,
    }
}

fn expr_has_dynamic_interpolation(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::TemplateLiteral(t) => !t.expressions.is_empty(),
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
            !matches!(unwrap_expr(&b.left), Expression::StringLiteral(_)) || !matches!(unwrap_expr(&b.right), Expression::StringLiteral(_))
        }
        Expression::Identifier(_) | Expression::StaticMemberExpression(_) | Expression::CallExpression(_) => true,
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Delegation & Self-Formatter Detection
// ---------------------------------------------------------------------------

fn find_delegation_in_methods(
    ctx: &FileCtx<'_>,
    methods: &[(String, &oxc_ast::ast::Function<'_>, Span)],
    container_name: Option<&str>,
    field_types: &BTreeMap<String, String>,
) -> (Option<UpsertSite>, Option<DelegateHint>) {
    let config_type_name = container_name.and_then(|c| field_types.get(c).cloned());

    for (mname, func, _) in methods {
        let Some(body) = &func.body else { continue };
        if let Some((site, call_method, delegate_field)) = find_container_delegation_call(ctx, mname, &body.statements, container_name) {
            let target_class = delegate_field.as_ref().and_then(|f| field_types.get(f).cloned());
            let target_path = target_class
                .as_ref()
                .and_then(|cls| ctx.imports.named.get(cls).map(|(p, _)| p.clone()))
                .or_else(|| ctx.imports.named.get(&call_method).map(|(p, _)| p.clone()));
            return (Some(site), Some(DelegateHint { method_name: call_method, target_class, target_path, config_type_name }));
        }
    }
    (
        None,
        config_type_name.map(|ct| DelegateHint {
            method_name: String::new(),
            target_class: None,
            target_path: None,
            config_type_name: Some(ct),
        }),
    )
}

fn find_container_delegation_call(
    ctx: &FileCtx<'_>,
    caller_name: &str,
    stmts: &[Statement<'_>],
    container_name: Option<&str>,
) -> Option<(UpsertSite, String, Option<String>)> {
    for stmt in stmts {
        match stmt {
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument
                    && let Some(found) = check_delegation_expr(ctx, caller_name, unwrap_expr(arg), container_name)
                {
                    return Some(found);
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Some(found) = check_delegation_expr(ctx, caller_name, unwrap_expr(&es.expression), container_name) {
                    return Some(found);
                }
            }
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(init) = &d.init
                        && let Some(found) = check_delegation_expr(ctx, caller_name, unwrap_expr(init), container_name)
                    {
                        return Some(found);
                    }
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(found) = find_container_delegation_call(ctx, caller_name, &b.body, container_name) {
                    return Some(found);
                }
            }
            _ => {}
        }
    }
    None
}

fn check_delegation_expr(
    ctx: &FileCtx<'_>,
    caller_name: &str,
    expr: &Expression<'_>,
    container_name: Option<&str>,
) -> Option<(UpsertSite, String, Option<String>)> {
    let Expression::CallExpression(call) = expr else { return None };
    let passes_container = call.arguments.iter().any(|arg| {
        let Some(ae) = arg.as_expression() else { return false };
        match (unwrap_expr(ae), container_name) {
            (Expression::StaticMemberExpression(m), Some(cname)) => {
                matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) && m.property.name == cname
            }
            (Expression::Identifier(id), Some(cname)) => id.name == cname,
            (Expression::ThisExpression(_), None) => true,
            _ => false,
        }
    });
    if !passes_container {
        return None;
    }

    match unwrap_expr(&call.callee) {
        Expression::StaticMemberExpression(m) => {
            let delegate_field = match unwrap_expr(&m.object) {
                Expression::StaticMemberExpression(inner) if matches!(unwrap_expr(&inner.object), Expression::ThisExpression(_)) => {
                    Some(inner.property.name.to_string())
                }
                Expression::Identifier(id) => Some(id.name.to_string()),
                _ => None,
            };
            let site = ctx.site(call.span, format!("builder `{caller_name}` delegates to `{}`", m.property.name));
            Some((site, m.property.name.to_string(), delegate_field))
        }
        Expression::Identifier(id) => {
            let site = ctx.site(call.span, format!("builder `{caller_name}` delegates to `{}`", id.name));
            Some((site, id.name.to_string(), None))
        }
        _ => None,
    }
}

fn find_self_formatter(
    ctx: &FileCtx<'_>,
    builder_name: &str,
    methods: &[(String, &oxc_ast::ast::Function<'_>, Span)],
    slot_path: &[String],
    fb_leaf: Option<&str>,
) -> Option<FormatterIr> {
    let slot_leaf = slot_path.last()?.as_str();
    let container = (slot_path.len() >= 2).then_some(slot_path[0].as_str());
    for (mname, func, span) in methods {
        let Some(body) = &func.body else { continue };
        // Skip methods that write to the conflict slot; look for methods that read & format it.
        if let Some((join_mode, emit_span, unmodeled_reasons)) =
            analyze_formatter_body(body, &func.params, slot_leaf, fb_leaf, container, true)
        {
            return Some(FormatterIr {
                path: ctx.path.to_string(),
                digest: ctx.digest.to_string(),
                owner_name: builder_name.to_string(),
                method_name: mname.clone(),
                join_mode,
                site: ctx.site(emit_span.unwrap_or(*span), format!("formatter `{builder_name}.{mname}`")),
                unmodeled_reasons,
            });
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Pass 2: Cross-File Formatter Extraction
// ---------------------------------------------------------------------------

fn extract_formatters_in_file(path: &str, text: &str, digest: &str, needed_slots: &BTreeSet<String>) -> Vec<FormatterCandidate> {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return Vec::new();
    }
    let lines = LineIndex::new(text);
    let imports = FileImports::default();
    let ctx = FileCtx { path, text, digest, lines: &lines, imports: &imports };

    let mut out = Vec::new();
    for stmt in &parsed.program.body {
        visit_stmt_for_formatters(&ctx, stmt, needed_slots, &mut out);
    }
    out
}

fn visit_stmt_for_formatters(ctx: &FileCtx<'_>, stmt: &Statement<'_>, needed_slots: &BTreeSet<String>, out: &mut Vec<FormatterCandidate>) {
    match stmt {
        Statement::ClassDeclaration(cls) => collect_class_formatters(ctx, cls, needed_slots, out),
        Statement::FunctionDeclaration(f) => {
            collect_fn_formatter(ctx, "<module>", f.id.as_ref().map(|i| i.name.as_str()), f, f.span, needed_slots, out)
        }
        Statement::ExportDeclaration(exp) => match &exp.declaration {
            Declaration::ClassDeclaration(cls) => collect_class_formatters(ctx, cls, needed_slots, out),
            Declaration::FunctionDeclaration(f) => {
                collect_fn_formatter(ctx, "<module>", f.id.as_ref().map(|i| i.name.as_str()), f, f.span, needed_slots, out);
            }
            Declaration::VariableDeclaration(v) => collect_var_formatters(ctx, v, needed_slots, out),
            _ => {}
        },
        Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
            ExportDefaultDeclarationKind::ClassDeclaration(cls) => collect_class_formatters(ctx, cls, needed_slots, out),
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                collect_fn_formatter(
                    ctx,
                    "<module>",
                    f.id.as_ref().map(|i| i.name.as_str()).or(Some("default")),
                    f,
                    f.span,
                    needed_slots,
                    out,
                );
            }
            _ => {}
        },
        Statement::VariableDeclaration(v) => collect_var_formatters(ctx, v, needed_slots, out),
        _ => {}
    }
}

fn collect_var_formatters(
    ctx: &FileCtx<'_>,
    v: &VariableDeclaration<'_>,
    needed_slots: &BTreeSet<String>,
    out: &mut Vec<FormatterCandidate>,
) {
    for decl in &v.declarations {
        let Some(name) = binding_ident_name(&decl.id) else { continue };
        let Some(init) = &decl.init else { continue };
        match unwrap_expr(init) {
            Expression::ClassExpression(cls) => collect_class_formatters(ctx, cls, needed_slots, out),
            Expression::FunctionExpression(f) => collect_fn_formatter(ctx, "<module>", Some(&name), f, decl.span, needed_slots, out),
            Expression::ArrowFunctionExpression(arrow) => {
                if let ArrowFunctionBody::FunctionBody(body) = &arrow.body {
                    collect_body_formatter(ctx, ("<module>", &name), &arrow.params, body, decl.span, needed_slots, out);
                }
            }
            Expression::ObjectExpression(obj) => {
                for pk in &obj.properties {
                    match pk {
                        ObjectPropertyKind::MethodProperty(m) => {
                            if let Some(mname) = prop_key_name(&m.key) {
                                collect_fn_formatter(ctx, &name, Some(&mname), &m.value, m.span, needed_slots, out);
                            }
                        }
                        ObjectPropertyKind::ObjectProperty(prop) => {
                            if let Some(mname) = prop_key_name(&prop.key)
                                && let Expression::FunctionExpression(f) = unwrap_expr(&prop.value)
                            {
                                collect_fn_formatter(ctx, &name, Some(&mname), f, prop.span, needed_slots, out);
                            }
                        }
                        ObjectPropertyKind::SpreadProperty(_) => {}
                    }
                }
            }
            _ => {}
        }
    }
}

fn collect_class_formatters(ctx: &FileCtx<'_>, cls: &Class<'_>, needed_slots: &BTreeSet<String>, out: &mut Vec<FormatterCandidate>) {
    let owner = cls.id.as_ref().map_or("<class>", |i| i.name.as_str());
    for elem in &cls.body.body {
        let ClassElement::MethodDefinition(m) = elem else { continue };
        if m.kind != MethodDefinitionKind::Method {
            continue;
        }
        let Some(mname) = prop_key_name(&m.key) else { continue };
        collect_fn_formatter(ctx, owner, Some(&mname), &m.value, m.span, needed_slots, out);
    }
}

fn collect_fn_formatter(
    ctx: &FileCtx<'_>,
    owner: &str,
    name: Option<&str>,
    f: &oxc_ast::ast::Function<'_>,
    span: Span,
    needed_slots: &BTreeSet<String>,
    out: &mut Vec<FormatterCandidate>,
) {
    let Some(body) = &f.body else { return };
    let mname = name.unwrap_or("<anonymous>");
    collect_body_formatter(ctx, (owner, mname), &f.params, body, span, needed_slots, out);
}

fn collect_body_formatter(
    ctx: &FileCtx<'_>,
    owner_and_name: (&str, &str),
    params: &FormalParameters<'_>,
    body: &FunctionBody<'_>,
    span: Span,
    needed_slots: &BTreeSet<String>,
    out: &mut Vec<FormatterCandidate>,
) {
    let (owner, mname) = owner_and_name;
    let param_types: Vec<String> =
        params.items.iter().filter_map(|p| p.type_annotation.as_ref().and_then(|ta| extract_type_ref_name(&ta.type_annotation))).collect();

    for slot in needed_slots {
        if let Some((join_mode, emit_span, unmodeled_reasons)) = analyze_formatter_body(body, params, slot, None, None, false) {
            out.push(FormatterCandidate {
                path: ctx.path.to_string(),
                digest: ctx.digest.to_string(),
                owner_name: owner.to_string(),
                method_name: mname.to_string(),
                param_type_names: param_types.clone(),
                slot_name: slot.clone(),
                join_mode,
                site: ctx.site(emit_span.unwrap_or(span), format!("dialect/formatter `{owner}.{mname}`")),
                unmodeled_reasons,
            });
        }
    }
}

// ---------------------------------------------------------------------------
// Formatter Body Slot-Consumption Analyzer
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Default)]
struct SlotFlowState {
    /// Local variable names holding the raw conflict slot (or a direct alias).
    slot_vars: BTreeSet<String>,
    /// Local variable names holding the reversed conflict array (all elements).
    reversed_all_vars: BTreeSet<String>,
    /// Local variable names holding a reversed targeted-only subset (fallback kept separate/last).
    reversed_targeted_vars: BTreeSet<String>,
    /// Local variable names holding a filtered/partitioned targeted subset.
    targeted_subset_vars: BTreeSet<String>,
    /// Local variable names holding a filtered/partitioned fallback subset.
    fallback_subset_vars: BTreeSet<String>,
    /// Local variable names holding a combined ordered array `[...reversed_targeted, ...fallback]`.
    reordered_targeted_final_vars: BTreeSet<String>,
    /// Parameter names that hold the config container object (e.g. `config` in `buildInsertQuery(config)`).
    config_params: BTreeSet<String>,
    slot_name: String,
    fallback_slot_name: Option<String>,
    allow_this_slot: bool,
    found_single_slot: Option<Span>,
    found_ordered_join: Option<Span>,
    found_reversed_targeted: Option<Span>,
    found_reversed_all: Option<Span>,
    found_opaque: Option<Span>,
    unmodeled_reasons: Vec<String>,
}

fn analyze_formatter_body(
    body: &FunctionBody<'_>,
    params: &FormalParameters<'_>,
    slot_name: &str,
    fallback_slot_name: Option<&str>,
    outer_container: Option<&str>,
    allow_this_slot: bool,
) -> Option<(FormatterJoinMode, Option<Span>, Vec<String>)> {
    let mut state = SlotFlowState {
        slot_name: slot_name.to_string(),
        fallback_slot_name: fallback_slot_name.map(str::to_string),
        allow_this_slot,
        ..Default::default()
    };
    if let Some(oc) = outer_container {
        state.config_params.insert(oc.to_string());
    }

    // Inspect parameters: destructuring `{ onConflict }` or `{ onConflict: local }` or whole `config`.
    for item in &params.items {
        collect_param_slot_bindings(&item.pattern, slot_name, fallback_slot_name, &mut state);
    }

    // Walk statements to track how the slot flows into SQL emission or array join.
    for stmt in &body.statements {
        state.walk_stmt(stmt);
    }

    if let Some(sp) = state.found_reversed_targeted {
        return Some((FormatterJoinMode::ReversedTargetedJoin, Some(sp), state.unmodeled_reasons));
    }
    if let Some(sp) = state.found_reversed_all {
        // If there is a separate fallback slot emitted alongside the reversed targeted slot,
        // the net behavior reverses only targeted clauses while keeping fallback last!
        let mode =
            if state.fallback_slot_name.is_some() { FormatterJoinMode::ReversedTargetedJoin } else { FormatterJoinMode::ReversedAllJoin };
        return Some((mode, Some(sp), state.unmodeled_reasons));
    }
    if let Some(sp) = state.found_ordered_join {
        return Some((FormatterJoinMode::OrderedJoin, Some(sp), state.unmodeled_reasons));
    }
    if let Some(sp) = state.found_single_slot {
        return Some((FormatterJoinMode::SingleSlot, Some(sp), state.unmodeled_reasons));
    }
    if let Some(sp) = state.found_opaque {
        return Some((FormatterJoinMode::Opaque, Some(sp), state.unmodeled_reasons));
    }
    None
}

fn collect_param_slot_bindings(pat: &BindingPattern<'_>, slot_name: &str, fallback_slot_name: Option<&str>, state: &mut SlotFlowState) {
    match pat {
        BindingPattern::BindingIdentifier(id) => {
            state.config_params.insert(id.name.to_string());
        }
        BindingPattern::ObjectPattern(obj) => {
            for prop in &obj.properties {
                if let Some(key) = prop_key_name(&prop.key)
                    && let Some(local) = binding_ident_name(&prop.value)
                {
                    if key == slot_name {
                        state.slot_vars.insert(local);
                    } else if fallback_slot_name.is_some_and(|fb| key == fb) {
                        state.fallback_subset_vars.insert(local);
                    }
                }
            }
        }
        BindingPattern::AssignmentPattern(assign) => {
            collect_param_slot_bindings(&assign.left, slot_name, fallback_slot_name, state);
        }
        _ => {}
    }
}

impl SlotFlowState {
    fn is_slot_expr(&self, expr: &Expression<'_>) -> bool {
        match unwrap_expr(expr) {
            Expression::Identifier(id) => self.slot_vars.contains(id.name.as_str()),
            Expression::StaticMemberExpression(m) => {
                if m.property.name.as_str() == self.slot_name.as_str() {
                    match unwrap_expr(&m.object) {
                        Expression::Identifier(id) => self.config_params.contains(id.name.as_str()),
                        Expression::ThisExpression(_) => self.allow_this_slot,
                        Expression::StaticMemberExpression(inner) => {
                            self.allow_this_slot && matches!(unwrap_expr(&inner.object), Expression::ThisExpression(_))
                        }
                        _ => false,
                    }
                } else {
                    false
                }
            }
            Expression::ChainExpression(c) => match &c.expression {
                ChainElement::StaticMemberExpression(m) => {
                    m.property.name.as_str() == self.slot_name.as_str()
                        && matches!(unwrap_expr(&m.object), Expression::Identifier(id) if self.config_params.contains(id.name.as_str()))
                }
                _ => false,
            },
            _ => false,
        }
    }

    fn is_reversed_all_expr(&self, expr: &Expression<'_>) -> bool {
        let inner = unwrap_expr(expr);
        if let Expression::Identifier(id) = inner
            && self.reversed_all_vars.contains(id.name.as_str())
        {
            return true;
        }
        // `[...slot].reverse()` / `slot.slice().reverse()` / `slot.toReversed()` / `slot.reverse()` / `Array.from(slot).reverse()`
        if let Expression::CallExpression(call) = inner
            && let Some((recv, mname)) = call_member_receiver(&call.callee)
            && (mname == "reverse" || mname == "toReversed")
        {
            return self.is_slot_or_copy_of(recv, |s, e| s.is_slot_expr(e));
        }
        false
    }

    fn is_reversed_targeted_expr(&self, expr: &Expression<'_>) -> bool {
        let inner = unwrap_expr(expr);
        if let Expression::Identifier(id) = inner
            && (self.reordered_targeted_final_vars.contains(id.name.as_str()) || self.reversed_targeted_vars.contains(id.name.as_str()))
        {
            return true;
        }
        // `[...targetedReversed, ...fallback]` or `[...targeted.reverse(), fallback]` or `targetedReversed.concat(fallback)`
        if self.is_targeted_plus_fallback_array(inner) {
            return true;
        }
        // `slot.filter(...).reverse()` when fallback is handled separately
        if let Expression::CallExpression(call) = inner
            && let Some((recv, mname)) = call_member_receiver(&call.callee)
            && (mname == "reverse" || mname == "toReversed")
            && self.is_slot_or_copy_of(recv, |s, e| s.is_targeted_subset_expr(e))
        {
            return true;
        }
        false
    }

    fn is_targeted_subset_expr(&self, expr: &Expression<'_>) -> bool {
        let inner = unwrap_expr(expr);
        if let Expression::Identifier(id) = inner
            && self.targeted_subset_vars.contains(id.name.as_str())
        {
            return true;
        }
        if let Expression::CallExpression(call) = inner
            && let Some((recv, mname)) = call_member_receiver(&call.callee)
            && mname == "filter"
            && self.is_slot_expr(recv)
        {
            return true;
        }
        false
    }

    fn is_fallback_expr(&self, expr: &Expression<'_>) -> bool {
        let inner = unwrap_expr(expr);
        if let Expression::Identifier(id) = inner
            && self.fallback_subset_vars.contains(id.name.as_str())
        {
            return true;
        }
        if let Some(ref fb) = self.fallback_slot_name
            && let Expression::StaticMemberExpression(m) = inner
            && m.property.name == fb.as_str()
        {
            return true;
        }
        if let Expression::CallExpression(call) = inner
            && let Some((recv, mname)) = call_member_receiver(&call.callee)
            && (mname == "filter" || mname == "find")
            && self.is_slot_expr(recv)
        {
            return true;
        }
        false
    }

    fn is_targeted_plus_fallback_array(&self, expr: &Expression<'_>) -> bool {
        match unwrap_expr(expr) {
            Expression::ArrayExpression(arr) if arr.elements.len() >= 2 => {
                let first_rev_targeted = match &arr.elements[0] {
                    ArrayExpressionElement::SpreadElement(sp) => self.is_reversed_targeted_expr(&sp.argument),
                    other => other.as_expression().is_some_and(|e| self.is_reversed_targeted_expr(e)),
                };
                let rest_has_fb = arr.elements[1..].iter().any(|el| match el {
                    ArrayExpressionElement::SpreadElement(sp) => self.is_fallback_expr(&sp.argument),
                    other => other.as_expression().is_some_and(|e| self.is_fallback_expr(e)),
                });
                first_rev_targeted && rest_has_fb
            }
            Expression::CallExpression(call) => {
                if let Some((recv, "concat")) = call_member_receiver(&call.callee) {
                    return self.is_reversed_targeted_expr(recv)
                        && call.arguments.iter().any(|a| a.as_expression().is_some_and(|e| self.is_fallback_expr(e)));
                }
                false
            }
            Expression::ConditionalExpression(c) => {
                self.is_targeted_plus_fallback_array(&c.consequent) || self.is_targeted_plus_fallback_array(&c.alternate)
            }
            _ => false,
        }
    }

    fn is_slot_or_copy_of(&self, expr: &Expression<'_>, pred: fn(&Self, &Expression<'_>) -> bool) -> bool {
        let inner = unwrap_expr(expr);
        if pred(self, inner) {
            return true;
        }
        match inner {
            Expression::ArrayExpression(arr) if arr.elements.len() == 1 => {
                matches!(&arr.elements[0], ArrayExpressionElement::SpreadElement(sp) if pred(self, &sp.argument))
            }
            Expression::CallExpression(call) => {
                if let Some((recv, "slice")) = call_member_receiver(&call.callee) {
                    return pred(self, recv);
                }
                if let Some((recv, "from")) = call_member_receiver(&call.callee)
                    && matches!(unwrap_expr(recv), Expression::Identifier(i) if i.name == "Array")
                    && let Some(first) = call.arguments.first().and_then(Argument::as_expression)
                {
                    return pred(self, first);
                }
                false
            }
            _ => false,
        }
    }

    fn walk_stmt(&mut self, stmt: &Statement<'_>) {
        match stmt {
            Statement::BlockStatement(b) => {
                for s in &b.body {
                    self.walk_stmt(s);
                }
            }
            Statement::VariableDeclaration(v) => {
                for decl in &v.declarations {
                    let Some(init) = &decl.init else { continue };
                    let inner = unwrap_expr(init);
                    if let BindingPattern::BindingIdentifier(id) = &decl.id {
                        self.record_local_binding(id.name.as_str(), inner);
                    } else if let BindingPattern::ObjectPattern(obj) = &decl.id {
                        for prop in &obj.properties {
                            if let Some(key) = prop_key_name(&prop.key)
                                && let Some(local) = binding_ident_name(&prop.value)
                            {
                                if key == self.slot_name {
                                    self.slot_vars.insert(local);
                                } else if self.fallback_slot_name.as_deref() == Some(key.as_str()) {
                                    self.fallback_subset_vars.insert(local);
                                }
                            }
                        }
                    }
                    self.inspect_expr(inner);
                }
            }
            Statement::ExpressionStatement(es) => {
                let inner = unwrap_expr(&es.expression);
                if let Expression::AssignmentExpression(assign) = inner
                    && let AssignmentTarget::AssignmentTargetIdentifier(id) = &assign.left
                {
                    self.record_local_binding(id.name.as_str(), unwrap_expr(&assign.right));
                }
                // In-place `.reverse()` call on slot or targeted subset.
                if let Expression::CallExpression(call) = inner
                    && let Some((recv, "reverse")) = call_member_receiver(&call.callee)
                    && let Expression::Identifier(id) = unwrap_expr(recv)
                {
                    if self.targeted_subset_vars.contains(id.name.as_str()) {
                        self.reversed_targeted_vars.insert(id.name.to_string());
                    } else if self.slot_vars.contains(id.name.as_str()) {
                        self.reversed_all_vars.insert(id.name.to_string());
                    }
                }
                self.inspect_expr(inner);
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    self.inspect_expr(unwrap_expr(arg));
                }
            }
            Statement::IfStatement(i) => {
                self.inspect_expr(unwrap_expr(&i.test));
                self.walk_stmt(&i.consequent);
                if let Some(alt) = &i.alternate {
                    self.walk_stmt(alt);
                }
            }
            Statement::ForOfStatement(fo) => {
                if self.is_reversed_targeted_expr(&fo.right) {
                    self.found_reversed_targeted.get_or_insert(fo.span);
                } else if self.is_reversed_all_expr(&fo.right) {
                    self.found_reversed_all.get_or_insert(fo.span);
                } else if self.is_slot_expr(&fo.right) {
                    self.found_ordered_join.get_or_insert(fo.span);
                }
                self.walk_stmt(&fo.body);
            }
            Statement::ForStatement(f) => {
                if let Some(mode) = classify_for_loop_over_slot(self, f) {
                    match mode {
                        FormatterJoinMode::OrderedJoin => {
                            self.found_ordered_join.get_or_insert(f.span);
                        }
                        FormatterJoinMode::ReversedAllJoin => {
                            self.found_reversed_all.get_or_insert(f.span);
                        }
                        FormatterJoinMode::ReversedTargetedJoin => {
                            self.found_reversed_targeted.get_or_insert(f.span);
                        }
                        _ => {}
                    }
                }
                self.walk_stmt(&f.body);
            }
            _ => {}
        }
    }

    fn record_local_binding(&mut self, name: &str, inner: &Expression<'_>) {
        let name = name.to_string();
        if self.is_slot_expr(inner) {
            self.slot_vars.insert(name);
        } else if self.is_targeted_plus_fallback_array(inner) {
            self.reordered_targeted_final_vars.insert(name);
        } else if self.is_reversed_targeted_expr(inner) {
            self.reversed_targeted_vars.insert(name);
        } else if self.is_reversed_all_expr(inner) {
            self.reversed_all_vars.insert(name);
        } else if self.is_targeted_subset_expr(inner) {
            let nl = name.to_ascii_lowercase();
            if nl.contains("fallback") || nl.contains("targetless") || nl.contains("default") {
                self.fallback_subset_vars.insert(name);
            } else {
                self.targeted_subset_vars.insert(name);
            }
        } else if self.is_fallback_expr(inner) {
            self.fallback_subset_vars.insert(name);
        }
    }

    fn inspect_expr(&mut self, expr: &Expression<'_>) {
        match expr {
            Expression::AssignmentExpression(a) => {
                self.inspect_expr(unwrap_expr(&a.right));
            }
            Expression::ConditionalExpression(c) => {
                self.inspect_expr(unwrap_expr(&c.consequent));
                self.inspect_expr(unwrap_expr(&c.alternate));
            }
            Expression::LogicalExpression(l) => {
                self.inspect_expr(unwrap_expr(&l.left));
                self.inspect_expr(unwrap_expr(&l.right));
            }
            Expression::CallExpression(call) => {
                if is_raw_sql_callee(&call.callee)
                    && call.arguments.iter().any(|a| a.as_expression().is_some_and(|e| self.expr_contains_slot(e)))
                {
                    push_unique(&mut self.unmodeled_reasons, "uncontrolled raw SQL interpolation in formatter".to_string());
                }
                // Check `*.join(slot, ...)`, `slot.join(...)`, `slot.map(...)`, `slot.reduce(...)`, `slot.forEach(...)`.
                if let Some((recv, method)) = call_member_receiver(&call.callee) {
                    if method == "join" {
                        if self.is_reversed_targeted_expr(recv)
                            || call.arguments.first().and_then(Argument::as_expression).is_some_and(|a| self.is_reversed_targeted_expr(a))
                        {
                            self.found_reversed_targeted.get_or_insert(call.span);
                            return;
                        }
                        if self.is_reversed_all_expr(recv)
                            || call.arguments.first().and_then(Argument::as_expression).is_some_and(|a| self.is_reversed_all_expr(a))
                        {
                            self.found_reversed_all.get_or_insert(call.span);
                            return;
                        }
                        if self.is_slot_expr(recv)
                            || call.arguments.first().and_then(Argument::as_expression).is_some_and(|a| self.is_slot_expr(a))
                        {
                            self.found_ordered_join.get_or_insert(call.span);
                            return;
                        }
                    } else if matches!(method, "map" | "forEach" | "reduce") {
                        if self.is_reversed_targeted_expr(recv) {
                            self.found_reversed_targeted.get_or_insert(call.span);
                            return;
                        }
                        if self.is_reversed_all_expr(recv) {
                            self.found_reversed_all.get_or_insert(call.span);
                            return;
                        }
                        if self.is_slot_expr(recv) {
                            self.found_ordered_join.get_or_insert(call.span);
                            return;
                        }
                    } else if method == "reduceRight" && self.is_slot_expr(recv) {
                        self.found_reversed_all.get_or_insert(call.span);
                        return;
                    }
                } else if let Expression::Identifier(id) = unwrap_expr(&call.callee) {
                    let fname = id.name.to_ascii_lowercase();
                    if fname.contains("join") || fname.contains("concat") {
                        if let Some(first) = call.arguments.first().and_then(Argument::as_expression) {
                            if self.is_reversed_targeted_expr(first) {
                                self.found_reversed_targeted.get_or_insert(call.span);
                                return;
                            }
                            if self.is_reversed_all_expr(first) {
                                self.found_reversed_all.get_or_insert(call.span);
                                return;
                            }
                            if self.is_slot_expr(first) {
                                self.found_ordered_join.get_or_insert(call.span);
                                return;
                            }
                        }
                    } else if call.arguments.iter().any(|a| a.as_expression().is_some_and(|e| self.is_slot_expr(e))) {
                        self.found_opaque.get_or_insert(call.span);
                    }
                }
                for arg in &call.arguments {
                    if let Some(ae) = arg.as_expression() {
                        self.inspect_expr(unwrap_expr(ae));
                    }
                }
            }
            Expression::TaggedTemplateExpression(tagged) => {
                let is_raw = is_raw_sql_callee(&tagged.tag);
                for ex in &tagged.quasi.expressions {
                    let inner = unwrap_expr(ex);
                    if self.is_slot_expr(inner) {
                        if is_raw {
                            push_unique(
                                &mut self.unmodeled_reasons,
                                "uncontrolled raw SQL template interpolation in formatter".to_string(),
                            );
                        }
                        self.found_single_slot.get_or_insert(tagged.span);
                    } else {
                        self.inspect_expr(inner);
                    }
                }
            }
            Expression::TemplateLiteral(tpl) => {
                for ex in &tpl.expressions {
                    let inner = unwrap_expr(ex);
                    if self.is_slot_expr(inner) {
                        self.found_single_slot.get_or_insert(tpl.span);
                    } else {
                        self.inspect_expr(inner);
                    }
                }
            }
            Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
                let left = unwrap_expr(&b.left);
                let right = unwrap_expr(&b.right);
                if self.is_slot_expr(left) || self.is_slot_expr(right) {
                    self.found_single_slot.get_or_insert(b.span);
                } else {
                    self.inspect_expr(left);
                    self.inspect_expr(right);
                }
            }
            _ => {}
        }
    }

    fn expr_contains_slot(&self, expr: &Expression<'_>) -> bool {
        let inner = unwrap_expr(expr);
        if self.is_slot_expr(inner) {
            return true;
        }
        match inner {
            Expression::TemplateLiteral(t) => t.expressions.iter().any(|e| self.expr_contains_slot(e)),
            Expression::TaggedTemplateExpression(t) => t.quasi.expressions.iter().any(|e| self.expr_contains_slot(e)),
            Expression::BinaryExpression(b) => self.expr_contains_slot(&b.left) || self.expr_contains_slot(&b.right),
            Expression::CallExpression(c) => c.arguments.iter().any(|a| a.as_expression().is_some_and(|e| self.expr_contains_slot(e))),
            _ => false,
        }
    }
}

fn classify_for_loop_over_slot(state: &SlotFlowState, f: &oxc_ast::ast::ForStatement<'_>) -> Option<FormatterJoinMode> {
    // Check reverse loop: `for (let i = slot.length - 1; i >= 0; i--)`
    if let Some(oxc_ast::ast::ForStatementInit::VariableDeclaration(v)) = &f.init
        && let Some(decl) = v.declarations.first()
        && let Some(init) = &decl.init
        && let Expression::BinaryExpression(b) = unwrap_expr(init)
        && b.operator == BinaryOperator::Subtraction
        && let Expression::StaticMemberExpression(m) = unwrap_expr(&b.left)
        && m.property.name == "length"
    {
        if state.is_targeted_subset_expr(&m.object) {
            return Some(FormatterJoinMode::ReversedTargetedJoin);
        }
        if state.is_slot_expr(&m.object) {
            return Some(FormatterJoinMode::ReversedAllJoin);
        }
    }
    // Check forward loop: `for (let i = 0; i < slot.length; i++)`
    if let Some(Expression::BinaryExpression(test)) = f.test.as_ref().map(unwrap_expr)
        && test.operator == BinaryOperator::LessThan
        && let Expression::StaticMemberExpression(m) = unwrap_expr(&test.right)
        && m.property.name == "length"
    {
        if state.is_reversed_targeted_expr(&m.object) {
            return Some(FormatterJoinMode::ReversedTargetedJoin);
        }
        if state.is_reversed_all_expr(&m.object) {
            return Some(FormatterJoinMode::ReversedAllJoin);
        }
        if state.is_slot_expr(&m.object) {
            return Some(FormatterJoinMode::OrderedJoin);
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Pass 3: Pairing Builder with Formatter & Extracting Concrete Chains
// ---------------------------------------------------------------------------

fn resolve_formatter(rb: &RawBuilder, candidates: &[FormatterCandidate]) -> Option<FormatterIr> {
    if let Some(ref self_fmt) = rb.self_formatter {
        return Some(self_fmt.clone());
    }
    let slot_leaf = rb.slot_path.last()?.as_str();
    let matching: Vec<&FormatterCandidate> = candidates.iter().filter(|c| c.slot_name == slot_leaf).collect();
    if matching.is_empty() {
        return None;
    }

    let builder_dir = rb.path.rsplit_once('/').map_or("", |(d, _)| d);
    let mut best: Option<(i32, &FormatterCandidate)> = None;
    for cand in matching {
        let mut score = 0i32;
        if let Some(ref del) = rb.delegate {
            if !del.method_name.is_empty() && cand.method_name == del.method_name {
                score += 100;
            }
            if del.target_class.as_deref() == Some(cand.owner_name.as_str()) {
                score += 80;
            }
            if del.target_path.as_deref() == Some(cand.path.as_str()) {
                score += 60;
            }
            if let Some(ref ct) = del.config_type_name
                && cand.param_type_names.iter().any(|pt| pt == ct)
            {
                score += 50;
            }
        }
        let cand_dir = cand.path.rsplit_once('/').map_or("", |(d, _)| d);
        if cand_dir == builder_dir || builder_dir.starts_with(cand_dir) || cand_dir.starts_with(builder_dir) {
            score += 20;
        }
        let better = match best {
            None => true,
            Some((best_score, best_cand)) => {
                score > best_score
                    || (score == best_score
                        && (cand.path.as_str(), cand.site.line, cand.site.column)
                            < (best_cand.path.as_str(), best_cand.site.line, best_cand.site.column))
            }
        };
        if better {
            best = Some((score, cand));
        }
    }

    let (_, chosen) = best?;
    let mut join_mode = chosen.join_mode;
    if join_mode == FormatterJoinMode::ReversedAllJoin && rb.fallback_slot_path.is_some() {
        join_mode = FormatterJoinMode::ReversedTargetedJoin;
    }
    Some(FormatterIr {
        path: chosen.path.clone(),
        digest: chosen.digest.clone(),
        owner_name: chosen.owner_name.clone(),
        method_name: chosen.method_name.clone(),
        join_mode,
        site: chosen.site.clone(),
        unmodeled_reasons: chosen.unmodeled_reasons.clone(),
    })
}

fn extract_concrete_chains_for_builder(
    rb: &RawBuilder,
    file_texts: &BTreeMap<String, (String, String)>,
    digests: &mut BTreeMap<String, String>,
) -> Vec<ConcreteChainIr> {
    let method_actions: BTreeMap<&str, ConflictActionKind> =
        rb.methods.iter().filter_map(|m| m.writes.first().map(|w| (m.name.as_str(), w.action))).collect();
    if method_actions.is_empty() {
        return Vec::new();
    }

    let mut out = Vec::new();
    for (path, (text, digest)) in file_texts {
        if !method_actions.keys().any(|m| text.contains(&format!(".{m}("))) {
            continue;
        }
        let allocator = Allocator::default();
        let source_type = SourceType::from_path(path).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let lines = LineIndex::new(text);
        let mut found_in_file = Vec::new();
        collect_chains_in_stmts(&parsed.program.body, path, text, digest, &lines, &method_actions, &mut found_in_file);
        if !found_in_file.is_empty() {
            digests.insert(path.clone(), digest.clone());
            out.extend(found_in_file);
        }
    }
    out.sort_by(|a, b| a.path.cmp(&b.path).then_with(|| a.site.line.cmp(&b.site.line)).then_with(|| a.site.column.cmp(&b.site.column)));
    out
}

fn collect_chains_in_stmts(
    stmts: &[Statement<'_>],
    path: &str,
    text: &str,
    digest: &str,
    lines: &LineIndex<'_>,
    method_actions: &BTreeMap<&str, ConflictActionKind>,
    out: &mut Vec<ConcreteChainIr>,
) {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(es) => collect_chains_in_expr(&es.expression, path, text, digest, lines, method_actions, out),
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    collect_chains_in_expr(arg, path, text, digest, lines, method_actions, out);
                }
            }
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(init) = &d.init {
                        collect_chains_in_expr(init, path, text, digest, lines, method_actions, out);
                    }
                }
            }
            Statement::BlockStatement(b) => collect_chains_in_stmts(&b.body, path, text, digest, lines, method_actions, out),
            Statement::FunctionDeclaration(f) => {
                if let Some(b) = &f.body {
                    collect_chains_in_stmts(&b.statements, path, text, digest, lines, method_actions, out);
                }
            }
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(b) = &f.body {
                        collect_chains_in_stmts(&b.statements, path, text, digest, lines, method_actions, out);
                    }
                }
                Declaration::VariableDeclaration(v) => {
                    for d in &v.declarations {
                        if let Some(init) = &d.init {
                            collect_chains_in_expr(init, path, text, digest, lines, method_actions, out);
                        }
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
}

fn collect_chains_in_expr(
    expr: &Expression<'_>,
    path: &str,
    text: &str,
    digest: &str,
    lines: &LineIndex<'_>,
    method_actions: &BTreeMap<&str, ConflictActionKind>,
    out: &mut Vec<ConcreteChainIr>,
) {
    match unwrap_expr(expr) {
        Expression::AwaitExpression(a) => collect_chains_in_expr(&a.argument, path, text, digest, lines, method_actions, out),
        Expression::CallExpression(call) => {
            let mut calls = Vec::new();
            let mut cur: &Expression<'_> = expr;
            while let Expression::CallExpression(c) = unwrap_expr(cur) {
                if let Some((recv, mname)) = call_member_receiver(&c.callee) {
                    if let Some(&action) = method_actions.get(mname) {
                        calls.push(parse_concrete_clause_call(text, mname, action, c));
                    }
                    cur = recv;
                } else {
                    break;
                }
            }
            calls.reverse();
            if calls.len() >= 2 {
                let sp = lines.span(call.span.start, call.span.end);
                out.push(ConcreteChainIr {
                    path: path.to_string(),
                    digest: digest.to_string(),
                    site: UpsertSite {
                        path: path.to_string(),
                        line: sp.line,
                        column: sp.column,
                        label: format!("concrete fluent chain ({} conflict clauses)", calls.len()),
                        excerpt: compact_excerpt(span_text(text, call.span), 120),
                    },
                    calls,
                });
            }
        }
        Expression::ArrowFunctionExpression(arrow) => {
            if let ArrowFunctionBody::FunctionBody(b) = &arrow.body {
                collect_chains_in_stmts(&b.statements, path, text, digest, lines, method_actions, out);
            }
        }
        Expression::FunctionExpression(f) => {
            if let Some(b) = &f.body {
                collect_chains_in_stmts(&b.statements, path, text, digest, lines, method_actions, out);
            }
        }
        _ => {}
    }
}

fn parse_concrete_clause_call(text: &str, mname: &str, action: ConflictActionKind, call: &CallExpression<'_>) -> ConcreteClauseCall {
    let Some(first) = call.arguments.first().and_then(Argument::as_expression) else {
        return ConcreteClauseCall { method_name: mname.to_string(), action, targets: None, payload_key: None, unmodeled_reason: None };
    };
    let Expression::ObjectExpression(obj) = unwrap_expr(first) else {
        return ConcreteClauseCall { method_name: mname.to_string(), action, targets: None, payload_key: None, unmodeled_reason: None };
    };
    let mut targets: Option<Vec<String>> = None;
    let mut payload_key: Option<String> = None;
    let mut unmodeled_reason: Option<String> = None;

    for pk in &obj.properties {
        let ObjectPropertyKind::ObjectProperty(prop) = pk else { continue };
        let Some(k) = prop_key_name(&prop.key) else { continue };
        let kl = k.to_ascii_lowercase();
        let val = unwrap_expr(&prop.value);
        if looks_like_target_name(&k) {
            let mut list = Vec::new();
            match val {
                Expression::ArrayExpression(arr) => {
                    for el in &arr.elements {
                        if let Some(e) = el.as_expression() {
                            list.push(compact_excerpt(span_text(text, e.span()), 60));
                        }
                    }
                }
                _ => list.push(compact_excerpt(span_text(text, val.span()), 60)),
            }
            if !list.is_empty() {
                targets = Some(list);
            }
        } else if kl == "set" || kl == "update" || kl == "payload" {
            payload_key = Some(compact_excerpt(span_text(text, val.span()), 80));
        } else if kl == "where" || kl == "targetwhere" || kl == "setwhere" {
            unmodeled_reason = Some(format!("partial conflict predicate `{k}` is unmodeled"));
        }
    }
    ConcreteClauseCall { method_name: mname.to_string(), action, targets, payload_key, unmodeled_reason }
}

// ---------------------------------------------------------------------------
// Generic AST Utilities
// ---------------------------------------------------------------------------

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(a) => expr = &a.expression,
            Expression::TSNonNullExpression(n) => expr = &n.expression,
            Expression::TSSatisfiesExpression(s) => expr = &s.expression,
            Expression::TSTypeAssertion(a) => expr = &a.expression,
            _ => return expr,
        }
    }
}

fn call_member_receiver<'a>(callee: &'a Expression<'a>) -> Option<(&'a Expression<'a>, &'a str)> {
    match unwrap_expr(callee) {
        Expression::StaticMemberExpression(m) => Some((&m.object, m.property.name.as_str())),
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::StaticMemberExpression(m) => Some((&m.object, m.property.name.as_str())),
            _ => None,
        },
        _ => None,
    }
}

fn assignment_this_path(target: &AssignmentTarget<'_>) -> Option<Vec<String>> {
    match target {
        AssignmentTarget::StaticMemberExpression(m) if matches!(unwrap_expr(&m.object), Expression::ThisExpression(_)) => {
            Some(vec![m.property.name.to_string()])
        }
        AssignmentTarget::PrivateFieldExpression(p) if matches!(unwrap_expr(&p.object), Expression::ThisExpression(_)) => {
            Some(vec![format!("#{}", p.field.name)])
        }
        _ => None,
    }
}

fn is_empty_array_expr(expr: &Expression<'_>) -> bool {
    matches!(expr, Expression::ArrayExpression(a) if a.elements.is_empty())
}

fn is_nullish_expr(expr: &Expression<'_>) -> bool {
    matches!(expr, Expression::NullLiteral(_)) || matches!(expr, Expression::Identifier(i) if i.name == "undefined")
}

fn prop_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(i) => Some(i.name.to_string()),
        PropertyKey::PrivateIdentifier(i) => Some(format!("#{}", i.name)),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_string),
        _ => None,
    }
}

fn binding_ident_name(pat: &BindingPattern<'_>) -> Option<String> {
    match pat {
        BindingPattern::BindingIdentifier(id) => Some(id.name.to_string()),
        BindingPattern::AssignmentPattern(a) => binding_ident_name(&a.left),
        _ => None,
    }
}

fn collect_binding_names(pat: &BindingPattern<'_>, out: &mut BTreeSet<String>) {
    match pat {
        BindingPattern::BindingIdentifier(id) => {
            out.insert(id.name.to_string());
        }
        BindingPattern::ObjectPattern(obj) => {
            for prop in &obj.properties {
                collect_binding_names(&prop.value, out);
            }
        }
        BindingPattern::ArrayPattern(arr) => {
            for el in &arr.elements {
                if let Some(bp) = el.as_binding_pattern() {
                    collect_binding_names(bp, out);
                }
            }
        }
        BindingPattern::AssignmentPattern(a) => collect_binding_names(&a.left, out),
    }
}

fn extract_type_ref_name(ty: &TSType<'_>) -> Option<String> {
    match ty {
        TSType::TSTypeReference(r) => match &r.type_name {
            oxc_ast::ast::TSTypeName::IdentifierReference(id) => Some(id.name.to_string()),
            oxc_ast::ast::TSTypeName::QualifiedName(q) => Some(q.right.name.to_string()),
            oxc_ast::ast::TSTypeName::ThisExpression(_) => None,
        },
        TSType::TSUnionType(u) => u.types.iter().find_map(extract_type_ref_name),
        _ => None,
    }
}

fn span_text(text: &str, span: Span) -> &str {
    let start = (span.start as usize).min(text.len());
    let end = (span.end as usize).min(text.len());
    if start <= end && text.is_char_boundary(start) && text.is_char_boundary(end) { &text[start..end] } else { "" }
}

fn compact_excerpt(raw: &str, max_len: usize) -> String {
    let collapsed: String = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if collapsed.len() <= max_len {
        return collapsed;
    }
    let mut end = max_len.saturating_sub(3);
    while end > 0 && !collapsed.is_char_boundary(end) {
        end -= 1;
    }
    format!("{}...", &collapsed[..end])
}

fn push_unique(vec: &mut Vec<String>, item: String) {
    if !vec.contains(&item) {
        vec.push(item);
    }
}
