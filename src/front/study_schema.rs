//! Front-end Oxc AST extractor for `--study schema` (Schema Composition Acceptance-Boundary
//! Prover). Extracts declarative `allOf` schema importers, runtime intersection validators
//! (including `unrecognized_keys` merging and independence guards), and reachable JSON Schema
//! exporters as parser-free plain data. All Oxc inspection stays strictly inside `src/front/`.

use crate::front::local::{LineIndex, callee_name, key_name};
use crate::model::{ExportSource, FileId, FileKind, Program, Resolution};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, ChainElement, Class, ClassElement,
    Declaration, ExportDefaultDeclarationKind, Expression, Function, ImportDeclarationSpecifier, LogicalOperator, ObjectPropertyKind,
    Statement, UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

const DIALECT_MARKERS: &[(&str, &str)] = &[
    ("2020-12", "JSON Schema 2020-12"),
    ("2019-09", "JSON Schema 2019-09"),
    ("draft-07", "JSON Schema Draft-07"),
    ("draft-04", "JSON Schema Draft-04"),
    ("openapi-3.1", "OpenAPI 3.1"),
    ("openapi-3.0", "OpenAPI 3.0"),
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SchemaSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GuardValue {
    Bool(bool),
    Str(String),
}

impl GuardValue {
    fn display_str(&self) -> String {
        match self {
            Self::Bool(b) => b.to_string(),
            Self::Str(s) => format!("\"{s}\""),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BypassGuard {
    PropEquals { prop: String, expected: GuardValue },
    ParamEquals { index: usize, expected: GuardValue },
}

impl BypassGuard {
    fn describe(&self) -> String {
        match self {
            Self::PropEquals { prop, expected } => format!("{prop} == {}", expected.display_str()),
            Self::ParamEquals { index, expected } => format!("arg[{index}] == {}", expected.display_str()),
        }
    }

    fn is_satisfied_by(&self, options: &BTreeMap<String, GuardValue>, positional: &[(usize, GuardValue)]) -> bool {
        match self {
            Self::PropEquals { prop, expected } => options.get(prop).is_some_and(|v| v == expected),
            Self::ParamEquals { index, expected } => positional.iter().any(|(i, v)| i == index && v == expected),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ObjectPolicySupport {
    /// Importer constructs both closed (`additionalProperties: false`) and open object schemas.
    ClosedAndOpen,
    /// Importer only constructs open objects (never enforces `additionalProperties: false`).
    OpenOnly,
    /// Importer only constructs closed/strict objects (no open object branch).
    ClosedOnly,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntersectionIssuePolicy {
    /// Preserves every member's rejections (`L OR R`), including `unrecognized_keys`.
    IndependentConjunction,
    /// Filters `unrecognized_keys` to keys rejected by both branches (`L AND R`), or suppresses
    /// `unrecognized_keys` when the sibling branch accepts the key / has no key rejection.
    IntersectUnrecognizedKeys,
    /// Conditional `L AND R` filter guarded by an independence flag; `flag_enabled_by_importer`
    /// records whether the linked `allOf` importer satisfies that guard.
    IntersectUnlessIndependent { flag_enabled_by_importer: bool },
    /// Merges both branches' allowed key sets into one shape before validating extra keys.
    MergedAllowedKeys,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExporterPolicy {
    /// No reachable schema exporter found.
    None,
    /// Emits `{ allOf: [export(left), export(right)] }` preserving each member's closed/open policy.
    PreserveAllOf,
    /// Emits `allOf` but strips/omits `additionalProperties: false` on intersection members.
    StripMemberClosedInAllOf,
    /// Flattens intersection objects into a single merged object whose `additionalProperties` is open
    /// whenever either operand is open.
    FlattenOpenObject,
    /// Flattens intersection objects into a single closed object with merged `properties`
    /// (`K_closed ∪ K_open`, `additionalProperties: false`).
    FlattenClosedMergedProperties,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SchemaOpaqueBlockerKind {
    DynamicCodegen,
    OpaqueRefinement,
    UnsupportedDialect,
    UnresolvedCombinator,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SchemaOpaqueBlocker {
    pub kind: SchemaOpaqueBlockerKind,
    pub site: SchemaSite,
    pub detail: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SchemaCompositionIr {
    pub id_key: String,
    pub importer_path: String,
    pub importer_name: String,
    pub importer_digest: String,
    pub validator_path: String,
    pub validator_name: String,
    pub validator_digest: String,
    pub exporter_path: Option<String>,
    pub exporter_name: Option<String>,
    pub exporter_digest: Option<String>,

    pub dialect: String,
    pub object_policy: ObjectPolicySupport,
    pub importer_sets_independent: bool,
    pub importer_flag_detail: Option<String>,
    pub validator_policy: IntersectionIssuePolicy,
    pub validator_rejects_wrong_kind: bool,
    pub validator_detail: String,
    pub exporter_policy: ExporterPolicy,
    pub exporter_detail: Option<String>,

    pub importer_site: SchemaSite,
    pub allof_fold_site: SchemaSite,
    pub validator_site: SchemaSite,
    pub issue_merge_site: Option<SchemaSite>,
    pub exporter_site: Option<SchemaSite>,
    pub opaque_blocker: Option<SchemaOpaqueBlocker>,
}

/// Extracts all declarative `allOf` schema importer -> runtime intersection validator -> reachable
/// exporter pipelines from `program`.
pub fn extract_program(program: &Program) -> Vec<SchemaCompositionIr> {
    let mut path_to_id: BTreeMap<&str, FileId> = BTreeMap::new();
    for (idx, file) in program.files.iter().enumerate() {
        path_to_id.insert(file.path.as_str(), idx);
    }

    // Pass 1: extract declarative `allOf` importers from eligible source files.
    let mut importers: Vec<ImporterDef> = Vec::new();
    for (idx, file) in program.files.iter().enumerate() {
        if !is_eligible_file(file.kind, file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        if !text.contains("allOf") {
            continue;
        }
        extract_file_importers(idx, file.path.as_str(), text, &mut importers);
    }

    if importers.is_empty() {
        return Vec::new();
    }

    let mut candidate_files: BTreeSet<FileId> = BTreeSet::new();
    for imp in &importers {
        collect_reachable_files(program, imp.file_id, &path_to_id, 3, &mut candidate_files);
    }

    // Pass 2 & Pass 3: extract runtime intersection validators, forwarding wrappers, and exporters.
    let mut validators: Vec<ValidatorDef> = Vec::new();
    let mut wrappers: Vec<WrapperDef> = Vec::new();
    let mut exporters: Vec<ExporterDef> = Vec::new();

    for (idx, file) in program.files.iter().enumerate() {
        if !is_eligible_file(file.kind, file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        let in_import_graph = candidate_files.contains(&idx);
        let looks_like_validator =
            text.contains("unrecognized") || text.contains("issues") || text.contains("extra_keys") || text.contains("intersection");
        let looks_like_exporter = (text.contains("allOf") || text.contains("additionalProperties")) && text.contains("properties");
        if !in_import_graph && !looks_like_validator && !looks_like_exporter {
            continue;
        }
        extract_file_validators_and_exporters(idx, file.path.as_str(), text, &mut validators, &mut wrappers, &mut exporters);
    }

    let mut val_by_export: BTreeMap<(FileId, String), usize> = BTreeMap::new();
    let mut val_by_local: BTreeMap<(FileId, String), usize> = BTreeMap::new();
    for (idx, v) in validators.iter().enumerate() {
        val_by_local.entry((v.file_id, v.local_name.clone())).or_insert(idx);
        for exp in &v.exported_names {
            val_by_export.entry((v.file_id, exp.clone())).or_insert(idx);
        }
    }

    let mut wrap_by_export: BTreeMap<(FileId, String), usize> = BTreeMap::new();
    let mut wrap_by_local: BTreeMap<(FileId, String), usize> = BTreeMap::new();
    for (idx, w) in wrappers.iter().enumerate() {
        wrap_by_local.entry((w.file_id, w.local_name.clone())).or_insert(idx);
        for exp in &w.exported_names {
            wrap_by_export.entry((w.file_id, exp.clone())).or_insert(idx);
        }
    }

    // Pass 4: link each importer to its resolved validator and nearest reachable exporter.
    let mut results: Vec<SchemaCompositionIr> = Vec::new();
    let mut seen_keys: BTreeSet<String> = BTreeSet::new();

    for imp in &importers {
        let ir = link_importer(
            program,
            imp,
            &path_to_id,
            &validators,
            &val_by_local,
            &val_by_export,
            &wrappers,
            &wrap_by_local,
            &wrap_by_export,
            &exporters,
        );
        if seen_keys.insert(ir.id_key.clone()) {
            results.push(ir);
        }
    }

    results.sort_by(|a, b| a.id_key.cmp(&b.id_key));
    results
}

fn is_eligible_file(kind: FileKind, path: &str) -> bool {
    if kind != FileKind::Source {
        return false;
    }
    !path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn collect_reachable_files(
    program: &Program,
    file_id: FileId,
    path_to_id: &BTreeMap<&str, FileId>,
    depth: usize,
    out: &mut BTreeSet<FileId>,
) {
    if !out.insert(file_id) || depth == 0 {
        return;
    }
    let resolutions = &program.resolutions[file_id];
    for res in resolutions {
        if let Resolution::File(next_path) = res
            && let Some(&next_id) = path_to_id.get(next_path.as_str())
        {
            collect_reachable_files(program, next_id, path_to_id, depth - 1, out);
        }
    }
}

// ---------------------------------------------------------------------------
// Internal IR structures
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum CombinatorCallRef {
    Ident(String),
    Member { object: String, property: String },
    Method(String),
}

impl CombinatorCallRef {
    fn display_name(&self) -> String {
        match self {
            Self::Ident(name) => name.clone(),
            Self::Member { object, property } => format!("{object}.{property}"),
            Self::Method(method) => format!(".{method}()"),
        }
    }
}

#[derive(Debug, Clone)]
struct ImportBinding {
    specifier: String,
    imported_name: String,
}

#[derive(Debug, Clone)]
struct ImporterDef {
    file_id: FileId,
    path: String,
    digest: String,
    local_name: String,
    dialect: String,
    object_policy: ObjectPolicySupport,
    combinator: Option<CombinatorCallRef>,
    passed_options: BTreeMap<String, GuardValue>,
    passed_positional: Vec<(usize, GuardValue)>,
    imports: BTreeMap<String, ImportBinding>,
    importer_site: SchemaSite,
    allof_fold_site: SchemaSite,
    opaque_blocker: Option<SchemaOpaqueBlocker>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RawValidatorKind {
    IndependentConjunction,
    IntersectUnrecognizedKeys,
    MergedAllowedKeys,
}

#[derive(Debug, Clone)]
struct ValidatorDef {
    file_id: FileId,
    path: String,
    digest: String,
    local_name: String,
    exported_names: Vec<String>,
    is_method: bool,
    kind: RawValidatorKind,
    bypass_guard: Option<BypassGuard>,
    rejects_wrong_kind: bool,
    detail: String,
    decl_site: SchemaSite,
    issue_merge_site: Option<SchemaSite>,
    opaque_blocker: Option<SchemaOpaqueBlocker>,
}

#[derive(Debug, Clone)]
struct WrapperDef {
    file_id: FileId,
    local_name: String,
    exported_names: Vec<String>,
    target: CombinatorCallRef,
    injected_options: BTreeMap<String, GuardValue>,
    injected_positional: Vec<(usize, GuardValue)>,
    imports: BTreeMap<String, ImportBinding>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RawExporterKind {
    PreserveAllOf,
    StripMemberClosedInAllOf,
    FlattenOpenObject,
    FlattenClosedMergedProperties,
}

#[derive(Debug, Clone)]
struct ExporterDef {
    file_id: FileId,
    path: String,
    digest: String,
    local_name: String,
    kind: RawExporterKind,
    bypass_guard: Option<BypassGuard>,
    detail: String,
    site: SchemaSite,
}

// ---------------------------------------------------------------------------
// Pass 1: Importer extraction
// ---------------------------------------------------------------------------

fn extract_file_importers(file_id: FileId, path: &str, text: &str, out: &mut Vec<ImporterDef>) {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return;
    }
    let lines = LineIndex::new(text);
    let digest = digest_text(text);
    let imports = collect_file_imports(&parsed.program.body);
    let file_dialect = detect_dialect_in_stmts(&parsed.program.body);
    let file_object_policy = detect_file_object_policy(&parsed.program.body);

    let mut units: Vec<(String, Span, UnitBody<'_>)> = Vec::new();
    collect_callable_units(&parsed.program.body, &mut units);

    let mut helper_combinators: BTreeMap<String, AllOfFoldFacts> = BTreeMap::new();
    for (name, _, body) in &units {
        let facts = scan_unit_allof_fold(body, path, text, &lines, &imports);
        if facts.combinator.is_some() {
            helper_combinators.insert(name.clone(), facts);
        }
    }

    for (name, decl_span, body) in &units {
        let mut facts = scan_unit_allof_fold(body, path, text, &lines, &imports);
        if !facts.references_allof {
            continue;
        }
        if facts.combinator.is_none() {
            for callee in &facts.called_helpers {
                if let Some(hf) = helper_combinators.get(callee)
                    && hf.combinator.is_some()
                {
                    facts.combinator = hf.combinator.clone();
                    facts.fold_span = facts.fold_span.or(hf.fold_span);
                    for (k, v) in &hf.passed_options {
                        facts.passed_options.entry(k.clone()).or_insert_with(|| v.clone());
                    }
                    for p in &hf.passed_positional {
                        if !facts.passed_positional.iter().any(|(i, _)| *i == p.0) {
                            facts.passed_positional.push(p.clone());
                        }
                    }
                    if facts.opaque_blocker.is_none() {
                        facts.opaque_blocker = hf.opaque_blocker.clone();
                    }
                    break;
                }
            }
        }
        if facts.combinator.is_none() && facts.opaque_blocker.is_none() {
            continue;
        }
        if !facts.reads_allof_input {
            continue;
        }

        let fold_span = facts.fold_span.unwrap_or(*decl_span);
        let obj_policy = match (facts.local_object_policy, file_object_policy) {
            (Some(ObjectPolicySupport::ClosedAndOpen), _) | (_, ObjectPolicySupport::ClosedAndOpen) => ObjectPolicySupport::ClosedAndOpen,
            (Some(local), _) => local,
            (None, file_p) => file_p,
        };
        let importer_site = make_site(path, text, &lines, *decl_span, "schema importer");
        let allof_fold_site = make_site(path, text, &lines, fold_span, "allOf fold");
        out.push(ImporterDef {
            file_id,
            path: path.to_string(),
            digest: digest.clone(),
            local_name: name.clone(),
            dialect: file_dialect.clone(),
            object_policy: obj_policy,
            combinator: facts.combinator,
            passed_options: facts.passed_options,
            passed_positional: facts.passed_positional,
            imports: imports.clone(),
            importer_site,
            allof_fold_site,
            opaque_blocker: facts.opaque_blocker,
        });
    }
}

#[derive(Default, Clone)]
struct AllOfFoldFacts {
    references_allof: bool,
    reads_allof_input: bool,
    fold_span: Option<Span>,
    combinator: Option<CombinatorCallRef>,
    passed_options: BTreeMap<String, GuardValue>,
    passed_positional: Vec<(usize, GuardValue)>,
    called_helpers: Vec<String>,
    local_object_policy: Option<ObjectPolicySupport>,
    opaque_blocker: Option<SchemaOpaqueBlocker>,
}

struct AllOfScanner<'a> {
    path: &'a str,
    text: &'a str,
    lines: &'a LineIndex<'a>,
    imports: &'a BTreeMap<String, ImportBinding>,
    allof_vars: BTreeSet<String>,
    acc_vars: BTreeSet<String>,
    in_allof_context: usize,
    facts: AllOfFoldFacts,
}

fn scan_unit_allof_fold(
    body: &UnitBody<'_>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    imports: &BTreeMap<String, ImportBinding>,
) -> AllOfFoldFacts {
    let mut scanner = AllOfScanner {
        path,
        text,
        lines,
        imports,
        allof_vars: BTreeSet::new(),
        acc_vars: BTreeSet::new(),
        in_allof_context: 0,
        facts: AllOfFoldFacts::default(),
    };
    let mut obj_scan = ObjectPolicyScan::default();
    match body {
        UnitBody::Stmts(stmts) => {
            for stmt in *stmts {
                scanner.visit_stmt(stmt);
                obj_scan.visit_stmt(stmt);
            }
        }
        UnitBody::Expr(expr) => {
            scanner.visit_expr(expr);
            obj_scan.visit_expr(expr);
        }
    }
    scanner.facts.local_object_policy = obj_scan.into_policy();
    scanner.facts
}

impl<'a> AllOfScanner<'a> {
    fn visit_stmt(&mut self, stmt: &Statement<'_>) {
        match stmt {
            Statement::VariableDeclaration(decl) => self.visit_var_decl(decl),
            Statement::ExpressionStatement(es) => self.visit_expr(&es.expression),
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    self.visit_expr(arg);
                }
            }
            Statement::BlockStatement(block) => {
                for s in &block.body {
                    self.visit_stmt(s);
                }
            }
            Statement::IfStatement(if_s) => {
                let test_has_allof = expr_reads_allof(&if_s.test, &self.allof_vars);
                self.visit_expr(&if_s.test);
                if test_has_allof {
                    self.facts.references_allof = true;
                    self.facts.reads_allof_input = true;
                    self.in_allof_context += 1;
                    self.visit_stmt(&if_s.consequent);
                    if self.facts.combinator.is_none()
                        && self.facts.opaque_blocker.is_none()
                        && stmt_unconditionally_throws(&if_s.consequent)
                    {
                        self.facts.opaque_blocker = Some(SchemaOpaqueBlocker {
                            kind: SchemaOpaqueBlockerKind::UnsupportedDialect,
                            site: make_site(self.path, self.text, self.lines, if_s.span, "unsupported allOf"),
                            detail: "importer rejects allOf schemas as unsupported in this dialect".to_string(),
                        });
                    }
                    self.in_allof_context -= 1;
                } else {
                    self.visit_stmt(&if_s.consequent);
                }
                if let Some(alt) = &if_s.alternate {
                    self.visit_stmt(alt);
                }
            }
            Statement::ForOfStatement(for_of) => {
                let iterates_allof = expr_reads_allof(&for_of.right, &self.allof_vars);
                self.visit_expr(&for_of.right);
                if iterates_allof {
                    self.facts.references_allof = true;
                    self.facts.reads_allof_input = true;
                    self.in_allof_context += 1;
                    self.visit_stmt(&for_of.body);
                    self.in_allof_context -= 1;
                } else {
                    self.visit_stmt(&for_of.body);
                }
            }
            Statement::ForStatement(for_s) => {
                let test_allof = for_s.test.as_ref().is_some_and(|e| expr_reads_allof(e, &self.allof_vars));
                if let Some(test) = &for_s.test {
                    self.visit_expr(test);
                }
                if test_allof {
                    self.facts.references_allof = true;
                    self.facts.reads_allof_input = true;
                    self.in_allof_context += 1;
                    self.visit_stmt(&for_s.body);
                    self.in_allof_context -= 1;
                } else {
                    self.visit_stmt(&for_s.body);
                }
            }
            Statement::SwitchStatement(sw) => {
                self.visit_expr(&sw.discriminant);
                for case in &sw.cases {
                    for s in &case.consequent {
                        self.visit_stmt(s);
                    }
                }
            }
            Statement::TryStatement(tr) => {
                for s in &tr.block.body {
                    self.visit_stmt(s);
                }
                if let Some(h) = &tr.handler {
                    for s in &h.body.body {
                        self.visit_stmt(s);
                    }
                }
                if let Some(f) = &tr.finalizer {
                    for s in &f.body {
                        self.visit_stmt(s);
                    }
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    for s in &body.statements {
                        self.visit_stmt(s);
                    }
                }
            }
            _ => {}
        }
    }

    fn visit_var_decl(&mut self, decl: &VariableDeclaration<'_>) {
        for d in &decl.declarations {
            if let BindingPattern::ObjectPattern(obj_pat) = &d.id {
                for prop in &obj_pat.properties {
                    if key_name(&prop.key) == Some("allOf") {
                        self.facts.references_allof = true;
                        self.facts.reads_allof_input = true;
                        if let BindingPattern::BindingIdentifier(id) = &prop.value {
                            self.allof_vars.insert(id.name.to_string());
                        }
                    }
                }
            }
            if let Some(init) = &d.init {
                let init_reads_allof = expr_reads_allof(init, &self.allof_vars);
                if init_reads_allof {
                    self.facts.references_allof = true;
                    self.facts.reads_allof_input = true;
                    if let BindingPattern::BindingIdentifier(id) = &d.id {
                        self.allof_vars.insert(id.name.to_string());
                    }
                }
                if self.in_allof_context > 0
                    && let BindingPattern::BindingIdentifier(id) = &d.id
                {
                    self.acc_vars.insert(id.name.to_string());
                }
                self.visit_expr(init);
            }
        }
    }

    fn visit_expr(&mut self, expr: &Expression<'_>) {
        match expr.get_inner_expression() {
            Expression::StaticMemberExpression(m) => {
                if m.property.name.as_str() == "allOf" {
                    self.facts.references_allof = true;
                    self.facts.reads_allof_input = true;
                }
                self.visit_expr(&m.object);
            }
            Expression::ComputedMemberExpression(m) => {
                if string_literal_value(&m.expression) == Some("allOf") {
                    self.facts.references_allof = true;
                    self.facts.reads_allof_input = true;
                }
                self.visit_expr(&m.object);
                self.visit_expr(&m.expression);
            }
            Expression::CallExpression(call) => self.visit_call(call),
            Expression::NewExpression(ne) => {
                if let Expression::Identifier(id) = ne.callee.get_inner_expression() {
                    if id.name.as_str() == "Function" {
                        self.record_blocker(
                            SchemaOpaqueBlockerKind::DynamicCodegen,
                            ne.span,
                            "dynamic Function(...) code generation in schema importer cannot be statically proved",
                        );
                    } else if id.name.as_str() == "Proxy" {
                        self.record_blocker(
                            SchemaOpaqueBlockerKind::OpaqueRefinement,
                            ne.span,
                            "Proxy wrapper in schema importer cannot be statically proved",
                        );
                    } else if self.in_allof_context > 0 && !ne.arguments.is_empty() {
                        self.record_combinator_call(CombinatorCallRef::Ident(id.name.to_string()), ne.span, &ne.arguments);
                    }
                }
                for arg in &ne.arguments {
                    if let Some(e) = arg.as_expression() {
                        self.visit_expr(e);
                    }
                }
            }
            Expression::AssignmentExpression(assign) => {
                if self.in_allof_context > 0
                    && let Some((root, prop)) = assignment_target_root_and_leaf(&assign.left)
                    && (self.acc_vars.contains(root) || self.facts.combinator.is_some())
                    && let Some(val) = const_guard_value(&assign.right)
                {
                    self.facts.passed_options.insert(prop.to_string(), val);
                }
                if let AssignmentTarget::AssignmentTargetIdentifier(id) = &assign.left
                    && self.in_allof_context > 0
                {
                    self.acc_vars.insert(id.name.to_string());
                }
                self.visit_expr(&assign.right);
            }
            Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
                ArrowFunctionBody::FunctionBody(b) => {
                    for s in &b.statements {
                        self.visit_stmt(s);
                    }
                }
                other => {
                    if let Some(e) = other.as_expression() {
                        self.visit_expr(e);
                    }
                }
            },
            Expression::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    for s in &body.statements {
                        self.visit_stmt(s);
                    }
                }
            }
            Expression::ConditionalExpression(c) => {
                self.visit_expr(&c.test);
                self.visit_expr(&c.consequent);
                self.visit_expr(&c.alternate);
            }
            Expression::LogicalExpression(l) => {
                self.visit_expr(&l.left);
                self.visit_expr(&l.right);
            }
            Expression::BinaryExpression(b) => {
                self.visit_expr(&b.left);
                self.visit_expr(&b.right);
            }
            Expression::UnaryExpression(u) => self.visit_expr(&u.argument),
            Expression::ChainExpression(ch) => match &ch.expression {
                ChainElement::CallExpression(c) => self.visit_call(c),
                ChainElement::StaticMemberExpression(m) => {
                    if m.property.name.as_str() == "allOf" {
                        self.facts.references_allof = true;
                        self.facts.reads_allof_input = true;
                    }
                    self.visit_expr(&m.object);
                }
                ChainElement::ComputedMemberExpression(m) => {
                    self.visit_expr(&m.object);
                    self.visit_expr(&m.expression);
                }
                _ => {}
            },
            Expression::ObjectExpression(obj) => {
                for p in &obj.properties {
                    match p {
                        ObjectPropertyKind::ObjectProperty(op) => self.visit_expr(&op.value),
                        ObjectPropertyKind::SpreadProperty(sp) => self.visit_expr(&sp.argument),
                        ObjectPropertyKind::MethodProperty(m) => {
                            if let Some(body) = &m.value.body {
                                for s in &body.statements {
                                    self.visit_stmt(s);
                                }
                            }
                        }
                    }
                }
            }
            Expression::ArrayExpression(arr) => {
                for el in &arr.elements {
                    if let Some(e) = el.as_expression() {
                        self.visit_expr(e);
                    }
                }
            }
            Expression::AwaitExpression(aw) => self.visit_expr(&aw.argument),
            Expression::SequenceExpression(seq) => {
                for e in &seq.expressions {
                    self.visit_expr(e);
                }
            }
            _ => {}
        }
    }

    fn visit_call(&mut self, call: &CallExpression<'_>) {
        if let Expression::Identifier(id) = call.callee.get_inner_expression()
            && id.name.as_str() == "eval"
        {
            self.record_blocker(
                SchemaOpaqueBlockerKind::DynamicCodegen,
                call.span,
                "eval(...) in schema importer cannot be statically proved",
            );
            return;
        }

        if let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression() {
            let method = mem.property.name.as_str();
            if method == "reduce" && expr_reads_allof(&mem.object, &self.allof_vars) {
                self.facts.references_allof = true;
                self.facts.reads_allof_input = true;
                self.visit_expr(&mem.object);
                self.in_allof_context += 1;
                for arg in &call.arguments {
                    if let Some(e) = arg.as_expression() {
                        self.visit_expr(e);
                    }
                }
                self.in_allof_context -= 1;
                return;
            }
            if self.in_allof_context > 0 && (method == "refine" || method == "superRefine") {
                self.record_blocker(
                    SchemaOpaqueBlockerKind::OpaqueRefinement,
                    call.span,
                    "opaque user refinement attached to allOf composition cannot be statically proved",
                );
            }
        }

        if self.in_allof_context > 0
            && let Some(comb_ref) = self.classify_combinator_call(call)
        {
            self.record_combinator_call(comb_ref, call.span, &call.arguments);
        }

        if let Expression::Identifier(id) = call.callee.get_inner_expression()
            && call.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_reads_allof(e, &self.allof_vars)))
        {
            self.facts.called_helpers.push(id.name.to_string());
        }

        self.visit_expr(&call.callee);
        for arg in &call.arguments {
            if let Some(e) = arg.as_expression() {
                self.visit_expr(e);
            }
        }
    }

    fn classify_combinator_call(&self, call: &CallExpression<'_>) -> Option<CombinatorCallRef> {
        match call.callee.get_inner_expression() {
            Expression::Identifier(id) => {
                let name = id.name.as_str();
                if call.arguments.len() >= 2 && !is_builtin_non_combinator(name) {
                    Some(CombinatorCallRef::Ident(name.to_string()))
                } else {
                    None
                }
            }
            Expression::StaticMemberExpression(mem) => {
                let method = mem.property.name.as_str();
                if is_array_or_builtin_method(method) {
                    return None;
                }
                if let Expression::Identifier(obj_id) = mem.object.get_inner_expression() {
                    let obj_name = obj_id.name.as_str();
                    if self.imports.contains_key(obj_name) && call.arguments.len() >= 2 {
                        return Some(CombinatorCallRef::Member { object: obj_name.to_string(), property: method.to_string() });
                    }
                }
                if matches!(mem.object.get_inner_expression(), Expression::ThisExpression(_)) && call.arguments.len() >= 2 {
                    return Some(CombinatorCallRef::Method(method.to_string()));
                }
                if !call.arguments.is_empty() && !matches!(method, "refine" | "superRefine") {
                    return Some(CombinatorCallRef::Method(method.to_string()));
                }
                None
            }
            _ => None,
        }
    }

    fn record_combinator_call(&mut self, comb_ref: CombinatorCallRef, span: Span, args: &[Argument<'_>]) {
        if self.facts.combinator.is_none() {
            self.facts.combinator = Some(comb_ref);
            self.facts.fold_span = Some(span);
        }
        extract_call_options_and_positionals(args, &mut self.facts.passed_options, &mut self.facts.passed_positional);
    }

    fn record_blocker(&mut self, kind: SchemaOpaqueBlockerKind, span: Span, detail: &str) {
        if self.facts.opaque_blocker.is_none() {
            self.facts.opaque_blocker = Some(SchemaOpaqueBlocker {
                kind,
                site: make_site(self.path, self.text, self.lines, span, "opaque schema construct"),
                detail: detail.to_string(),
            });
        }
    }
}

fn is_builtin_non_combinator(name: &str) -> bool {
    matches!(name, "Boolean" | "String" | "Number" | "Object" | "Array" | "Error" | "TypeError" | "parseInt" | "parseFloat")
}

fn is_array_or_builtin_method(method: &str) -> bool {
    matches!(
        method,
        "map"
            | "filter"
            | "reduce"
            | "forEach"
            | "slice"
            | "push"
            | "pop"
            | "concat"
            | "join"
            | "keys"
            | "values"
            | "entries"
            | "hasOwn"
            | "isArray"
            | "assign"
            | "has"
            | "get"
            | "set"
            | "includes"
            | "some"
            | "every"
            | "find"
            | "flatMap"
            | "freeze"
    )
}

fn expr_reads_allof(expr: &Expression<'_>, allof_vars: &BTreeSet<String>) -> bool {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => allof_vars.contains(id.name.as_str()),
        Expression::StaticMemberExpression(m) => m.property.name.as_str() == "allOf" || expr_reads_allof(&m.object, allof_vars),
        Expression::ComputedMemberExpression(m) => {
            string_literal_value(&m.expression) == Some("allOf") || expr_reads_allof(&m.object, allof_vars)
        }
        Expression::CallExpression(c) => {
            expr_reads_allof(&c.callee, allof_vars)
                || c.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_reads_allof(e, allof_vars)))
        }
        Expression::BinaryExpression(b) => expr_reads_allof(&b.left, allof_vars) || expr_reads_allof(&b.right, allof_vars),
        Expression::LogicalExpression(l) => expr_reads_allof(&l.left, allof_vars) || expr_reads_allof(&l.right, allof_vars),
        Expression::UnaryExpression(u) => expr_reads_allof(&u.argument, allof_vars),
        Expression::ChainExpression(ch) => match &ch.expression {
            ChainElement::StaticMemberExpression(m) => m.property.name.as_str() == "allOf" || expr_reads_allof(&m.object, allof_vars),
            ChainElement::CallExpression(c) => expr_reads_allof(&c.callee, allof_vars),
            _ => false,
        },
        _ => false,
    }
}

fn stmt_unconditionally_throws(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ThrowStatement(_) => true,
        Statement::BlockStatement(b) => b.body.iter().any(|s| matches!(s, Statement::ThrowStatement(_))),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Object policy detection (ClosedAndOpen vs OpenOnly vs ClosedOnly)
// ---------------------------------------------------------------------------

#[derive(Default)]
struct ObjectPolicyScan {
    reads_properties: bool,
    checks_additional_properties_false: bool,
    has_closed_branch: bool,
    unconditional_strict: bool,
}

impl ObjectPolicyScan {
    fn visit_stmt(&mut self, stmt: &Statement<'_>) {
        match stmt {
            Statement::VariableDeclaration(d) => {
                for decl in &d.declarations {
                    if let Some(init) = &decl.init {
                        self.visit_expr(init);
                    }
                }
            }
            Statement::ExpressionStatement(e) => self.visit_expr(&e.expression),
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    self.visit_expr(arg);
                }
            }
            Statement::BlockStatement(b) => {
                for s in &b.body {
                    self.visit_stmt(s);
                }
            }
            Statement::IfStatement(i) => {
                if expr_checks_additional_properties_false(&i.test) {
                    self.checks_additional_properties_false = true;
                    self.has_closed_branch = true;
                }
                self.visit_expr(&i.test);
                self.visit_stmt(&i.consequent);
                if let Some(alt) = &i.alternate {
                    self.visit_stmt(alt);
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    for s in &body.statements {
                        self.visit_stmt(s);
                    }
                }
            }
            Statement::ExportDeclaration(e) => {
                self.visit_decl(&e.declaration);
            }
            Statement::ExportDefaultDeclaration(e) => match &e.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    if let Some(body) = &f.body {
                        for s in &body.statements {
                            self.visit_stmt(s);
                        }
                    }
                }
                _ => {
                    if let Some(expr) = e.declaration.as_expression() {
                        self.visit_expr(expr);
                    }
                }
            },
            Statement::ForOfStatement(f) => {
                self.visit_expr(&f.right);
                self.visit_stmt(&f.body);
            }
            Statement::ForStatement(f) => {
                self.visit_stmt(&f.body);
            }
            Statement::SwitchStatement(sw) => {
                self.visit_expr(&sw.discriminant);
                for c in &sw.cases {
                    for s in &c.consequent {
                        self.visit_stmt(s);
                    }
                }
            }
            _ => {}
        }
    }

    fn visit_decl(&mut self, decl: &Declaration<'_>) {
        match decl {
            Declaration::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    for s in &body.statements {
                        self.visit_stmt(s);
                    }
                }
            }
            Declaration::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(init) = &d.init {
                        self.visit_expr(init);
                    }
                }
            }
            _ => {}
        }
    }

    fn visit_expr(&mut self, expr: &Expression<'_>) {
        match expr.get_inner_expression() {
            Expression::StaticMemberExpression(m) => {
                if m.property.name.as_str() == "properties" {
                    self.reads_properties = true;
                }
                self.visit_expr(&m.object);
            }
            Expression::ConditionalExpression(c) => {
                if expr_checks_additional_properties_false(&c.test) {
                    self.checks_additional_properties_false = true;
                    self.has_closed_branch = true;
                }
                self.visit_expr(&c.test);
                self.visit_expr(&c.consequent);
                self.visit_expr(&c.alternate);
            }
            Expression::BinaryExpression(b) => {
                if expr_checks_additional_properties_false(expr) {
                    self.checks_additional_properties_false = true;
                    self.has_closed_branch = true;
                }
                self.visit_expr(&b.left);
                self.visit_expr(&b.right);
            }
            Expression::CallExpression(c) => {
                if let Some(name) = callee_name(&c.callee) {
                    let low = name.to_ascii_lowercase();
                    if low.contains("strict") || low.contains("closed") {
                        self.unconditional_strict = true;
                    }
                }
                self.visit_expr(&c.callee);
                for a in &c.arguments {
                    if let Some(e) = a.as_expression() {
                        self.visit_expr(e);
                    }
                }
            }
            Expression::ObjectExpression(o) => {
                for p in &o.properties {
                    if let ObjectPropertyKind::ObjectProperty(op) = p {
                        if let Some(k) = key_name(&op.key)
                            && (k == "strict" || k == "closed")
                            && expr_checks_additional_properties_false(&op.value)
                        {
                            self.checks_additional_properties_false = true;
                            self.has_closed_branch = true;
                        }
                        self.visit_expr(&op.value);
                    }
                }
            }
            Expression::ArrowFunctionExpression(a) => match &a.body {
                ArrowFunctionBody::FunctionBody(b) => {
                    for s in &b.statements {
                        self.visit_stmt(s);
                    }
                }
                other => {
                    if let Some(e) = other.as_expression() {
                        self.visit_expr(e);
                    }
                }
            },
            Expression::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    for s in &body.statements {
                        self.visit_stmt(s);
                    }
                }
            }
            Expression::LogicalExpression(l) => {
                self.visit_expr(&l.left);
                self.visit_expr(&l.right);
            }
            _ => {}
        }
    }

    fn into_policy(self) -> Option<ObjectPolicySupport> {
        if self.checks_additional_properties_false && self.has_closed_branch {
            Some(ObjectPolicySupport::ClosedAndOpen)
        } else if self.reads_properties && self.unconditional_strict {
            Some(ObjectPolicySupport::ClosedOnly)
        } else if self.reads_properties {
            Some(ObjectPolicySupport::OpenOnly)
        } else {
            None
        }
    }
}

fn detect_file_object_policy(stmts: &[Statement<'_>]) -> ObjectPolicySupport {
    let mut scan = ObjectPolicyScan::default();
    for s in stmts {
        scan.visit_stmt(s);
    }
    scan.into_policy().unwrap_or(ObjectPolicySupport::ClosedAndOpen)
}

fn expr_checks_additional_properties_false(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::BinaryExpression(b) => {
            let is_eq = matches!(
                b.operator,
                BinaryOperator::StrictEquality | BinaryOperator::Equality | BinaryOperator::StrictInequality | BinaryOperator::Inequality
            );
            is_eq
                && ((expr_mentions_additional_properties(&b.left) && is_bool_literal(&b.right, false))
                    || (expr_mentions_additional_properties(&b.right) && is_bool_literal(&b.left, false)))
        }
        Expression::LogicalExpression(l) => {
            expr_checks_additional_properties_false(&l.left) || expr_checks_additional_properties_false(&l.right)
        }
        Expression::UnaryExpression(u) => expr_checks_additional_properties_false(&u.argument),
        _ => false,
    }
}

fn expr_mentions_additional_properties(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::StaticMemberExpression(m) => m.property.name.as_str() == "additionalProperties",
        Expression::ComputedMemberExpression(m) => string_literal_value(&m.expression) == Some("additionalProperties"),
        Expression::Identifier(id) => id.name.as_str() == "additionalProperties",
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::StaticMemberExpression(m) => m.property.name.as_str() == "additionalProperties",
            _ => false,
        },
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Pass 2 & 3: Validator, Wrapper, and Exporter extraction
// ---------------------------------------------------------------------------

fn extract_file_validators_and_exporters(
    file_id: FileId,
    path: &str,
    text: &str,
    validators: &mut Vec<ValidatorDef>,
    wrappers: &mut Vec<WrapperDef>,
    exporters: &mut Vec<ExporterDef>,
) {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return;
    }
    let lines = LineIndex::new(text);
    let digest = digest_text(text);
    let imports = collect_file_imports(&parsed.program.body);
    let exports_map = collect_local_export_names(&parsed.program.body);

    let mut units: Vec<(String, Span, UnitBody<'_>, Vec<ParamInfo>, bool)> = Vec::new();
    collect_callable_units_with_params(&parsed.program.body, &mut units);

    let mut helper_suppression: BTreeMap<String, (RawValidatorKind, Span, String)> = BTreeMap::new();
    for (name, _, body, params, _) in &units {
        let scan = scan_validator_body(body, params, path, text, &lines, &BTreeMap::new());
        if let Some((kind, span, detail)) = scan.suppression_hit
            && scan.bypass_guard.is_none()
        {
            helper_suppression.insert(name.clone(), (kind, span, detail));
        }
    }

    for (name, decl_span, body, params, is_method) in &units {
        let exported_names = exports_map.get(name).cloned().unwrap_or_default();

        if let Some(wrap) = detect_forwarding_wrapper(file_id, name, &exported_names, body, &imports) {
            wrappers.push(wrap);
        }

        let val_scan = scan_validator_body(body, params, path, text, &lines, &helper_suppression);
        if val_scan.is_validator_candidate() {
            let (kind, issue_merge_site, detail) = if let Some((k, span, det)) = val_scan.suppression_hit {
                (k, Some(make_site(path, text, &lines, span, "intersection issue merge")), det)
            } else {
                (
                    RawValidatorKind::IndependentConjunction,
                    val_scan.independent_merge_span.map(|sp| make_site(path, text, &lines, sp, "independent issue merge")),
                    "combines both members' issues without suppressing unrecognized_keys (L OR R)".to_string(),
                )
            };
            validators.push(ValidatorDef {
                file_id,
                path: path.to_string(),
                digest: digest.clone(),
                local_name: name.clone(),
                exported_names: exported_names.clone(),
                is_method: *is_method,
                kind,
                bypass_guard: val_scan.bypass_guard,
                rejects_wrong_kind: val_scan.rejects_wrong_kind,
                detail,
                decl_site: make_site(path, text, &lines, *decl_span, "intersection validator"),
                issue_merge_site,
                opaque_blocker: val_scan.opaque_blocker,
            });
        }

        if let Some(exp_scan) = scan_exporter_body(body, params, text) {
            exporters.push(ExporterDef {
                file_id,
                path: path.to_string(),
                digest: digest.clone(),
                local_name: name.clone(),
                kind: exp_scan.kind,
                bypass_guard: exp_scan.bypass_guard,
                detail: exp_scan.detail,
                site: make_site(path, text, &lines, exp_scan.branch_span.unwrap_or(*decl_span), "schema exporter"),
            });
        }
    }
}

#[derive(Debug, Clone)]
struct ParamInfo {
    index: usize,
    name: Option<String>,
    destructured_props: BTreeMap<String, String>,
}

struct ValidatorScan {
    evaluates_two_branches: bool,
    merges_issues: bool,
    rejects_wrong_kind: bool,
    suppression_hit: Option<(RawValidatorKind, Span, String)>,
    independent_merge_span: Option<Span>,
    bypass_guard: Option<BypassGuard>,
    opaque_blocker: Option<SchemaOpaqueBlocker>,
}

impl ValidatorScan {
    fn is_validator_candidate(&self) -> bool {
        self.suppression_hit.is_some() || self.opaque_blocker.is_some() || (self.evaluates_two_branches && self.merges_issues)
    }
}

struct ValidatorScanner<'a> {
    path: &'a str,
    text: &'a str,
    lines: &'a LineIndex<'a>,
    helper_suppression: &'a BTreeMap<String, (RawValidatorKind, Span, String)>,
    local_prop_aliases: BTreeMap<String, String>,
    param_indices: BTreeMap<String, usize>,
    active_guards: Vec<BypassGuard>,
    mentions_unrecognized_tag: bool,
    saw_left_eval: bool,
    saw_right_eval: bool,
    scan: ValidatorScan,
}

fn scan_validator_body(
    body: &UnitBody<'_>,
    params: &[ParamInfo],
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    helper_suppression: &BTreeMap<String, (RawValidatorKind, Span, String)>,
) -> ValidatorScan {
    let mut local_prop_aliases = BTreeMap::new();
    let mut param_indices = BTreeMap::new();
    for p in params {
        if let Some(n) = &p.name {
            param_indices.insert(n.clone(), p.index);
        }
        for (local, prop) in &p.destructured_props {
            local_prop_aliases.insert(local.clone(), prop.clone());
        }
    }

    let mut scanner = ValidatorScanner {
        path,
        text,
        lines,
        helper_suppression,
        local_prop_aliases,
        param_indices,
        active_guards: Vec::new(),
        mentions_unrecognized_tag: false,
        saw_left_eval: false,
        saw_right_eval: false,
        scan: ValidatorScan {
            evaluates_two_branches: false,
            merges_issues: false,
            rejects_wrong_kind: true,
            suppression_hit: None,
            independent_merge_span: None,
            bypass_guard: None,
            opaque_blocker: None,
        },
    };
    match body {
        UnitBody::Stmts(stmts) => scanner.visit_block_stmts(stmts),
        UnitBody::Expr(expr) => scanner.visit_expr(expr),
    }
    if scanner.saw_left_eval && scanner.saw_right_eval {
        scanner.scan.evaluates_two_branches = true;
    }
    scanner.scan
}

impl<'a> ValidatorScanner<'a> {
    fn visit_block_stmts(&mut self, stmts: &[Statement<'_>]) {
        let initial_guards = self.active_guards.len();
        for stmt in stmts {
            if let Statement::IfStatement(if_s) = stmt
                && if_s.alternate.is_none()
                && stmt_always_returns(&if_s.consequent)
                && !stmt_has_unrecognized_filter(&if_s.consequent)
                && let Some(guard) = self.extract_guard(&if_s.test, true)
            {
                self.visit_stmt(&if_s.consequent);
                self.active_guards.push(guard);
                continue;
            }
            self.visit_stmt(stmt);
        }
        self.active_guards.truncate(initial_guards);
    }

    fn visit_stmt(&mut self, stmt: &Statement<'_>) {
        match stmt {
            Statement::VariableDeclaration(decl) => {
                for d in &decl.declarations {
                    self.record_binding_aliases(&d.id, d.init.as_ref());
                    if let Some(init) = &d.init {
                        self.visit_expr(init);
                    }
                }
            }
            Statement::ExpressionStatement(e) => self.visit_expr(&e.expression),
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    self.visit_expr(arg);
                }
            }
            Statement::BlockStatement(b) => self.visit_block_stmts(&b.body),
            Statement::IfStatement(if_s) => {
                self.visit_expr(&if_s.test);
                let guard_bypass_consequent = self.extract_guard(&if_s.test, false);
                if let Some(g) = &guard_bypass_consequent {
                    self.active_guards.push(g.clone());
                }
                self.visit_stmt(&if_s.consequent);
                if guard_bypass_consequent.is_some() {
                    self.active_guards.pop();
                }

                if let Some(alt) = &if_s.alternate {
                    let guard_bypass_alt = self.extract_guard(&if_s.test, true);
                    if let Some(g) = &guard_bypass_alt {
                        self.active_guards.push(g.clone());
                    }
                    self.visit_stmt(alt);
                    if guard_bypass_alt.is_some() {
                        self.active_guards.pop();
                    }
                }
            }
            Statement::ForOfStatement(f) => {
                self.visit_expr(&f.right);
                self.visit_stmt(&f.body);
            }
            Statement::ForStatement(f) => {
                if let Some(test) = &f.test {
                    self.visit_expr(test);
                }
                self.visit_stmt(&f.body);
            }
            Statement::SwitchStatement(sw) => {
                self.visit_expr(&sw.discriminant);
                for c in &sw.cases {
                    self.visit_block_stmts(&c.consequent);
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    self.visit_block_stmts(&body.statements);
                }
            }
            _ => {}
        }
    }

    fn record_binding_aliases(&mut self, pat: &BindingPattern<'_>, init: Option<&Expression<'_>>) {
        match pat {
            BindingPattern::ObjectPattern(obj) => {
                for prop in &obj.properties {
                    if let Some(k) = key_name(&prop.key)
                        && let BindingPattern::BindingIdentifier(id) = &prop.value
                    {
                        self.local_prop_aliases.insert(id.name.to_string(), k.to_string());
                    }
                }
            }
            BindingPattern::BindingIdentifier(id) => {
                if let Some(init_expr) = init
                    && let Some(prop) = init_expr_prop_alias(init_expr)
                {
                    self.local_prop_aliases.insert(id.name.to_string(), prop.to_string());
                }
            }
            _ => {}
        }
    }

    fn visit_expr(&mut self, expr: &Expression<'_>) {
        match expr.get_inner_expression() {
            Expression::StringLiteral(s) => {
                if let Some(raw) = s.value.as_str() {
                    let low = raw.to_ascii_lowercase();
                    if low.contains("unrecognized") || low.contains("extra_key") || low.contains("unknown_key") {
                        self.mentions_unrecognized_tag = true;
                    }
                }
            }
            Expression::CallExpression(call) => {
                self.check_call_semantics(call);
                self.visit_expr(&call.callee);
                for a in &call.arguments {
                    if let Some(e) = a.as_expression() {
                        self.visit_expr(e);
                    }
                }
            }
            Expression::NewExpression(ne) => {
                if let Expression::Identifier(id) = ne.callee.get_inner_expression()
                    && (id.name.as_str() == "Function" || id.name.as_str() == "Proxy")
                {
                    let kind = if id.name.as_str() == "Function" {
                        SchemaOpaqueBlockerKind::DynamicCodegen
                    } else {
                        SchemaOpaqueBlockerKind::OpaqueRefinement
                    };
                    self.scan.opaque_blocker.get_or_insert_with(|| SchemaOpaqueBlocker {
                        kind,
                        site: make_site(self.path, self.text, self.lines, ne.span, "opaque validator"),
                        detail: format!("{} constructor inside intersection validator cannot be statically proved", id.name),
                    });
                }
                for a in &ne.arguments {
                    if let Some(e) = a.as_expression() {
                        self.visit_expr(e);
                    }
                }
            }
            Expression::ConditionalExpression(c) => {
                self.visit_expr(&c.test);
                let g_cons = self.extract_guard(&c.test, false);
                if let Some(g) = &g_cons {
                    self.active_guards.push(g.clone());
                }
                self.visit_expr(&c.consequent);
                if g_cons.is_some() {
                    self.active_guards.pop();
                }

                let g_alt = self.extract_guard(&c.test, true);
                if let Some(g) = &g_alt {
                    self.active_guards.push(g.clone());
                }
                self.visit_expr(&c.alternate);
                if g_alt.is_some() {
                    self.active_guards.pop();
                }
            }
            Expression::ObjectExpression(obj) => {
                if is_merged_shape_object_literal(obj) {
                    self.record_suppression(
                        RawValidatorKind::MergedAllowedKeys,
                        obj.span,
                        "merges left and right object shapes into a single allowed-key map",
                    );
                }
                for p in &obj.properties {
                    match p {
                        ObjectPropertyKind::ObjectProperty(op) => {
                            if key_name(&op.key) == Some("issues") {
                                self.scan.merges_issues = true;
                                self.scan.independent_merge_span.get_or_insert(op.span);
                            }
                            self.visit_expr(&op.value);
                        }
                        ObjectPropertyKind::SpreadProperty(sp) => self.visit_expr(&sp.argument),
                        ObjectPropertyKind::MethodProperty(m) => {
                            if let Some(body) = &m.value.body {
                                self.visit_block_stmts(&body.statements);
                            }
                        }
                    }
                }
            }
            Expression::ArrayExpression(arr) => {
                let spread_count =
                    arr.elements.iter().filter(|e| matches!(e, oxc_ast::ast::ArrayExpressionElement::SpreadElement(_))).count();
                if spread_count >= 2 && expr_slice_mentions_issues(self.text, arr.span) {
                    self.scan.merges_issues = true;
                    self.scan.independent_merge_span.get_or_insert(arr.span);
                }
                for el in &arr.elements {
                    if let Some(e) = el.as_expression() {
                        self.visit_expr(e);
                    }
                }
            }
            Expression::StaticMemberExpression(m) => {
                let prop = m.property.name.as_str();
                if prop == "issues" || prop == "errors" {
                    self.scan.merges_issues = true;
                    self.scan.independent_merge_span.get_or_insert(m.span);
                }
                self.visit_expr(&m.object);
            }
            Expression::ArrowFunctionExpression(a) => match &a.body {
                ArrowFunctionBody::FunctionBody(b) => self.visit_block_stmts(&b.statements),
                other => {
                    if let Some(e) = other.as_expression() {
                        self.visit_expr(e);
                    }
                }
            },
            Expression::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    self.visit_block_stmts(&body.statements);
                }
            }
            Expression::BinaryExpression(b) => {
                self.visit_expr(&b.left);
                self.visit_expr(&b.right);
            }
            Expression::LogicalExpression(l) => {
                self.visit_expr(&l.left);
                self.visit_expr(&l.right);
            }
            Expression::UnaryExpression(u) => self.visit_expr(&u.argument),
            Expression::AssignmentExpression(a) => self.visit_expr(&a.right),
            Expression::AwaitExpression(a) => self.visit_expr(&a.argument),
            Expression::ChainExpression(c) => match &c.expression {
                ChainElement::CallExpression(call) => {
                    self.check_call_semantics(call);
                    self.visit_expr(&call.callee);
                }
                ChainElement::StaticMemberExpression(m) => self.visit_expr(&m.object),
                _ => {}
            },
            _ => {}
        }
    }

    fn check_call_semantics(&mut self, call: &CallExpression<'_>) {
        if let Some(root) = call_receiver_or_callee_root(call) {
            let low = root.to_ascii_lowercase();
            if low == "left" || low == "a" || low == "first" || low == "lhs" {
                self.saw_left_eval = true;
            } else if low == "right" || low == "b" || low == "second" || low == "rhs" {
                self.saw_right_eval = true;
            }
        }

        if let Expression::Identifier(id) = call.callee.get_inner_expression() {
            if id.name.as_str() == "eval" {
                self.scan.opaque_blocker.get_or_insert_with(|| SchemaOpaqueBlocker {
                    kind: SchemaOpaqueBlockerKind::DynamicCodegen,
                    site: make_site(self.path, self.text, self.lines, call.span, "opaque validator"),
                    detail: "eval(...) inside intersection validator cannot be statically proved".to_string(),
                });
                return;
            }
            if let Some((kind, _, detail)) = self.helper_suppression.get(id.name.as_str()) {
                self.record_suppression(*kind, call.span, detail);
                return;
            }
        }

        if let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression()
            && mem.property.name.as_str() == "assign"
            && call.arguments.len() >= 3
            && call.arguments.iter().filter(|a| a.as_expression().is_some_and(expr_is_shape_or_properties)).count() >= 2
        {
            self.record_suppression(
                RawValidatorKind::MergedAllowedKeys,
                call.span,
                "Object.assign merges left and right object shapes into one allowed-key set",
            );
            return;
        }

        if let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression()
            && mem.property.name.as_str() == "filter"
            && let Some(cb_arg) = call.arguments.first().and_then(Argument::as_expression)
        {
            let target_is_keys_or_issues = expr_mentions_keys_or_unrecognized(&mem.object, self.text) || self.mentions_unrecognized_tag;
            if target_is_keys_or_issues && callback_intersects_or_subtracts_keys(cb_arg, self.text) {
                self.record_suppression(
                    RawValidatorKind::IntersectUnrecognizedKeys,
                    call.span,
                    "filters unrecognized_keys against sibling branch (keeps key rejection only under L AND R)",
                );
            }
        }

        if let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression()
            && matches!(mem.property.name.as_str(), "push" | "concat")
            && expr_slice_mentions_issues(self.text, call.span)
        {
            self.scan.merges_issues = true;
            self.scan.independent_merge_span.get_or_insert(call.span);
        }
    }

    fn record_suppression(&mut self, kind: RawValidatorKind, span: Span, detail: &str) {
        if self.scan.suppression_hit.is_none() {
            self.scan.suppression_hit = Some((kind, span, detail.to_string()));
            self.scan.bypass_guard = self.active_guards.last().cloned();
            self.scan.merges_issues = true;
        }
    }

    fn extract_guard(&self, expr: &Expression<'_>, need_truthy: bool) -> Option<BypassGuard> {
        extract_bypass_guard(expr, need_truthy, &self.local_prop_aliases, &self.param_indices)
    }
}

fn extract_bypass_guard(
    expr: &Expression<'_>,
    need_truthy: bool,
    local_prop_aliases: &BTreeMap<String, String>,
    param_indices: &BTreeMap<String, usize>,
) -> Option<BypassGuard> {
    match expr.get_inner_expression() {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            extract_bypass_guard(&u.argument, !need_truthy, local_prop_aliases, param_indices)
        }
        Expression::LogicalExpression(l) => match l.operator {
            LogicalOperator::And if !need_truthy => extract_bypass_guard(&l.left, false, local_prop_aliases, param_indices)
                .or_else(|| extract_bypass_guard(&l.right, false, local_prop_aliases, param_indices)),
            LogicalOperator::Or if need_truthy => extract_bypass_guard(&l.left, true, local_prop_aliases, param_indices)
                .or_else(|| extract_bypass_guard(&l.right, true, local_prop_aliases, param_indices)),
            _ => None,
        },
        Expression::BinaryExpression(b) => {
            let eq = matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality);
            let neq = matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality);
            if !eq && !neq {
                return None;
            }
            let effective_eq = if need_truthy { eq } else { neq };
            if let Some(bv) = bool_literal_value(&b.right) {
                let target_bool = if effective_eq { bv } else { !bv };
                return target_to_guard(&b.left, GuardValue::Bool(target_bool), local_prop_aliases, param_indices);
            }
            if let Some(bv) = bool_literal_value(&b.left) {
                let target_bool = if effective_eq { bv } else { !bv };
                return target_to_guard(&b.right, GuardValue::Bool(target_bool), local_prop_aliases, param_indices);
            }
            if effective_eq {
                if let Some(sv) = string_literal_value(&b.right) {
                    return target_to_guard(&b.left, GuardValue::Str(sv.to_string()), local_prop_aliases, param_indices);
                }
                if let Some(sv) = string_literal_value(&b.left) {
                    return target_to_guard(&b.right, GuardValue::Str(sv.to_string()), local_prop_aliases, param_indices);
                }
            }
            None
        }
        _ => target_to_guard(expr, GuardValue::Bool(need_truthy), local_prop_aliases, param_indices),
    }
}

fn target_to_guard(
    expr: &Expression<'_>,
    expected: GuardValue,
    local_prop_aliases: &BTreeMap<String, String>,
    param_indices: &BTreeMap<String, usize>,
) -> Option<BypassGuard> {
    if let Some(prop) = leaf_member_prop(expr) {
        if !is_non_flag_member(prop) {
            return Some(BypassGuard::PropEquals { prop: prop.to_string(), expected });
        }
        return None;
    }
    if let Expression::Identifier(id) = expr.get_inner_expression() {
        let name = id.name.as_str();
        if let Some(prop) = local_prop_aliases.get(name)
            && !is_non_flag_member(prop)
        {
            return Some(BypassGuard::PropEquals { prop: prop.clone(), expected });
        }
        if let Some(&idx) = param_indices.get(name)
            && idx >= 2
        {
            return Some(BypassGuard::ParamEquals { index: idx, expected });
        }
    }
    None
}

fn is_non_flag_member(prop: &str) -> bool {
    matches!(prop, "length" | "size" | "code" | "keys" | "issues" | "errors" | "value" | "ok" | "success" | "type" | "properties")
}

fn stmt_always_returns(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(_) => true,
        Statement::BlockStatement(b) => b.body.last().is_some_and(stmt_always_returns),
        _ => false,
    }
}

fn stmt_has_unrecognized_filter(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::BlockStatement(b) => b.body.iter().any(stmt_has_unrecognized_filter),
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(expr_contains_filter_call),
        Statement::ExpressionStatement(e) => expr_contains_filter_call(&e.expression),
        Statement::VariableDeclaration(d) => d.declarations.iter().any(|x| x.init.as_ref().is_some_and(expr_contains_filter_call)),
        _ => false,
    }
}

fn expr_contains_filter_call(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::CallExpression(c) => {
            if let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression()
                && m.property.name.as_str() == "filter"
            {
                return true;
            }
            c.arguments.iter().any(|a| a.as_expression().is_some_and(expr_contains_filter_call))
        }
        _ => false,
    }
}

fn callback_intersects_or_subtracts_keys(cb: &Expression<'_>, text: &str) -> bool {
    let slice = text.get(cb.span().start as usize..cb.span().end as usize).unwrap_or("");
    let checks_membership = slice.contains(".has(")
        || slice.contains(".includes(")
        || slice.contains(" in ")
        || slice.contains("hasOwn(")
        || slice.contains("hasOwnProperty(");
    let checks_unrec_drop = slice.contains("unrecognized") || slice.contains("extra_key") || slice.contains("unknown_key");
    checks_membership || checks_unrec_drop
}

fn expr_mentions_keys_or_unrecognized(expr: &Expression<'_>, text: &str) -> bool {
    let slice = text.get(expr.span().start as usize..expr.span().end as usize).unwrap_or("");
    let low = slice.to_ascii_lowercase();
    low.contains("key") || low.contains("unrecognized") || low.contains("issue") || low.contains("extra")
}

fn expr_slice_mentions_issues(text: &str, span: Span) -> bool {
    let slice = text.get(span.start as usize..span.end as usize).unwrap_or("");
    let low = slice.to_ascii_lowercase();
    low.contains("issue") || low.contains("error")
}

fn expr_is_shape_or_properties(expr: &Expression<'_>) -> bool {
    matches!(leaf_member_prop(expr), Some("shape" | "properties" | "fields" | "entries"))
}

fn is_merged_shape_object_literal(obj: &oxc_ast::ast::ObjectExpression<'_>) -> bool {
    let shape_spreads = obj
        .properties
        .iter()
        .filter(|p| matches!(p, ObjectPropertyKind::SpreadProperty(sp) if expr_is_shape_or_properties(&sp.argument)))
        .count();
    shape_spreads >= 2
}

fn call_receiver_or_callee_root<'a>(call: &'a CallExpression<'a>) -> Option<&'a str> {
    match call.callee.get_inner_expression() {
        Expression::Identifier(id) => Some(id.name.as_str()),
        Expression::StaticMemberExpression(m) => {
            if let Some(prop) = leaf_member_prop(&m.object) {
                Some(prop)
            } else if let Expression::Identifier(id) = m.object.get_inner_expression() {
                Some(id.name.as_str())
            } else {
                None
            }
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Forwarding wrapper detection
// ---------------------------------------------------------------------------

fn detect_forwarding_wrapper(
    file_id: FileId,
    name: &str,
    exported_names: &[String],
    body: &UnitBody<'_>,
    imports: &BTreeMap<String, ImportBinding>,
) -> Option<WrapperDef> {
    let ret_expr = match body {
        UnitBody::Expr(e) => *e,
        UnitBody::Stmts(stmts) if stmts.len() == 1 => match &stmts[0] {
            Statement::ReturnStatement(r) => r.argument.as_ref()?,
            _ => return None,
        },
        _ => return None,
    };
    let (target, args) = match ret_expr.get_inner_expression() {
        Expression::CallExpression(c) if c.arguments.len() >= 2 => {
            let t = match c.callee.get_inner_expression() {
                Expression::Identifier(id) => CombinatorCallRef::Ident(id.name.to_string()),
                Expression::StaticMemberExpression(m) => {
                    if let Expression::Identifier(obj) = m.object.get_inner_expression() {
                        CombinatorCallRef::Member { object: obj.name.to_string(), property: m.property.name.to_string() }
                    } else {
                        return None;
                    }
                }
                _ => return None,
            };
            (t, &c.arguments)
        }
        Expression::NewExpression(ne) if !ne.arguments.is_empty() => {
            if let Expression::Identifier(id) = ne.callee.get_inner_expression() {
                (CombinatorCallRef::Ident(id.name.to_string()), &ne.arguments)
            } else {
                return None;
            }
        }
        _ => return None,
    };
    let mut injected_options = BTreeMap::new();
    let mut injected_positional = Vec::new();
    extract_call_options_and_positionals(args, &mut injected_options, &mut injected_positional);
    Some(WrapperDef {
        file_id,
        local_name: name.to_string(),
        exported_names: exported_names.to_vec(),
        target,
        injected_options,
        injected_positional,
        imports: imports.clone(),
    })
}

// ---------------------------------------------------------------------------
// Pass 3: Exporter scanner
// ---------------------------------------------------------------------------

struct ExporterScanResult {
    kind: RawExporterKind,
    bypass_guard: Option<BypassGuard>,
    detail: String,
    branch_span: Option<Span>,
}

struct ExporterScanner<'a> {
    text: &'a str,
    local_prop_aliases: BTreeMap<String, String>,
    param_indices: BTreeMap<String, usize>,
    active_guards: Vec<BypassGuard>,
    in_intersection_branch: usize,
    branch_span: Option<Span>,
    emits_allof: bool,
    strips_additional_properties: Option<(Span, Option<BypassGuard>)>,
    flattens_properties: Option<(Span, bool, Option<BypassGuard>)>,
}

fn scan_exporter_body(body: &UnitBody<'_>, params: &[ParamInfo], text: &str) -> Option<ExporterScanResult> {
    let mut local_prop_aliases = BTreeMap::new();
    let mut param_indices = BTreeMap::new();
    for p in params {
        if let Some(n) = &p.name {
            param_indices.insert(n.clone(), p.index);
        }
        for (local, prop) in &p.destructured_props {
            local_prop_aliases.insert(local.clone(), prop.clone());
        }
    }

    let mut scanner = ExporterScanner {
        text,
        local_prop_aliases,
        param_indices,
        active_guards: Vec::new(),
        in_intersection_branch: 0,
        branch_span: None,
        emits_allof: false,
        strips_additional_properties: None,
        flattens_properties: None,
    };
    match body {
        UnitBody::Stmts(stmts) => scanner.visit_block_stmts(stmts),
        UnitBody::Expr(expr) => scanner.visit_expr(expr),
    }

    if scanner.branch_span.is_none() || (!scanner.emits_allof && scanner.flattens_properties.is_none()) {
        return None;
    }

    if let Some((span, keeps_closed, guard)) = scanner.flattens_properties {
        let (kind, detail) = if keeps_closed {
            (
                RawExporterKind::FlattenClosedMergedProperties,
                "flattens intersection object properties into one closed schema (widens allowed keys to K_closed ∪ K_open)".to_string(),
            )
        } else {
            (
                RawExporterKind::FlattenOpenObject,
                "flattens intersection objects into one open schema (drops closed member's additionalProperties: false)".to_string(),
            )
        };
        return Some(ExporterScanResult { kind, bypass_guard: guard, detail, branch_span: Some(span) });
    }

    if let Some((span, guard)) = scanner.strips_additional_properties {
        return Some(ExporterScanResult {
            kind: RawExporterKind::StripMemberClosedInAllOf,
            bypass_guard: guard,
            detail: "strips additionalProperties: false from intersection members when exporting allOf".to_string(),
            branch_span: Some(span),
        });
    }

    Some(ExporterScanResult {
        kind: RawExporterKind::PreserveAllOf,
        bypass_guard: None,
        detail: "exports intersection as allOf preserving each member's additionalProperties policy".to_string(),
        branch_span: scanner.branch_span,
    })
}

impl<'a> ExporterScanner<'a> {
    fn visit_block_stmts(&mut self, stmts: &[Statement<'_>]) {
        let initial_guards = self.active_guards.len();
        for stmt in stmts {
            if self.in_intersection_branch > 0
                && let Statement::IfStatement(if_s) = stmt
                && if_s.alternate.is_none()
                && stmt_always_returns(&if_s.consequent)
                && !stmt_strips_or_flattens(&if_s.consequent, self.text)
                && let Some(guard) = extract_bypass_guard(&if_s.test, true, &self.local_prop_aliases, &self.param_indices)
            {
                self.visit_stmt(&if_s.consequent);
                self.active_guards.push(guard);
                continue;
            }
            self.visit_stmt(stmt);
        }
        self.active_guards.truncate(initial_guards);
    }

    fn visit_stmt(&mut self, stmt: &Statement<'_>) {
        match stmt {
            Statement::SwitchStatement(sw) => {
                for case in &sw.cases {
                    let is_inter = case.test.as_ref().is_some_and(is_intersection_tag_literal);
                    if is_inter {
                        self.in_intersection_branch += 1;
                        self.branch_span.get_or_insert(case.span);
                        self.visit_block_stmts(&case.consequent);
                        self.in_intersection_branch -= 1;
                    } else {
                        self.visit_block_stmts(&case.consequent);
                    }
                }
            }
            Statement::IfStatement(if_s) => {
                if expr_checks_intersection_tag(&if_s.test) {
                    self.in_intersection_branch += 1;
                    self.branch_span.get_or_insert(if_s.span);
                    self.visit_stmt(&if_s.consequent);
                    self.in_intersection_branch -= 1;
                    if let Some(alt) = &if_s.alternate {
                        self.visit_stmt(alt);
                    }
                    return;
                }
                let g_cons = if self.in_intersection_branch > 0 {
                    extract_bypass_guard(&if_s.test, false, &self.local_prop_aliases, &self.param_indices)
                } else {
                    None
                };
                if let Some(g) = &g_cons {
                    self.active_guards.push(g.clone());
                }
                self.visit_stmt(&if_s.consequent);
                if g_cons.is_some() {
                    self.active_guards.pop();
                }

                if let Some(alt) = &if_s.alternate {
                    let g_alt = if self.in_intersection_branch > 0 {
                        extract_bypass_guard(&if_s.test, true, &self.local_prop_aliases, &self.param_indices)
                    } else {
                        None
                    };
                    if let Some(g) = &g_alt {
                        self.active_guards.push(g.clone());
                    }
                    self.visit_stmt(alt);
                    if g_alt.is_some() {
                        self.active_guards.pop();
                    }
                }
            }
            Statement::BlockStatement(b) => self.visit_block_stmts(&b.body),
            Statement::VariableDeclaration(d) => {
                for decl in &d.declarations {
                    if let BindingPattern::ObjectPattern(obj) = &decl.id {
                        for prop in &obj.properties {
                            if let Some(k) = key_name(&prop.key)
                                && let BindingPattern::BindingIdentifier(id) = &prop.value
                            {
                                self.local_prop_aliases.insert(id.name.to_string(), k.to_string());
                            }
                        }
                    }
                    if let BindingPattern::BindingIdentifier(id) = &decl.id
                        && let Some(init) = &decl.init
                        && let Some(prop) = init_expr_prop_alias(init)
                    {
                        self.local_prop_aliases.insert(id.name.to_string(), prop.to_string());
                    }
                    if let Some(init) = &decl.init {
                        self.visit_expr(init);
                    }
                }
            }
            Statement::ExpressionStatement(e) => self.visit_expr(&e.expression),
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    self.visit_expr(arg);
                }
            }
            Statement::ForOfStatement(f) => {
                self.visit_expr(&f.right);
                self.visit_stmt(&f.body);
            }
            _ => {}
        }
    }

    fn visit_expr(&mut self, expr: &Expression<'_>) {
        match expr.get_inner_expression() {
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::Delete => {
                if self.in_intersection_branch > 0 && expr_mentions_additional_properties(&u.argument) {
                    self.strips_additional_properties.get_or_insert((u.span, self.active_guards.last().cloned()));
                }
            }
            Expression::AssignmentExpression(a) => {
                if self.in_intersection_branch > 0 {
                    let slice = self.text.get(a.span.start as usize..a.span.end as usize).unwrap_or("");
                    if slice.contains("additionalProperties") && (slice.contains("undefined") || slice.contains("true")) {
                        self.strips_additional_properties.get_or_insert((a.span, self.active_guards.last().cloned()));
                    }
                    if slice.contains(".allOf") {
                        self.emits_allof = true;
                    }
                }
                self.visit_expr(&a.right);
            }
            Expression::ObjectExpression(obj) => {
                if self.in_intersection_branch > 0 {
                    let mut has_merged_props = false;
                    let mut keeps_closed_on_either = false;
                    for p in &obj.properties {
                        if let ObjectPropertyKind::ObjectProperty(op) = p {
                            let k = key_name(&op.key);
                            if k == Some("allOf") {
                                self.emits_allof = true;
                            }
                            if k == Some("properties") && expr_merges_two_properties(&op.value) {
                                has_merged_props = true;
                            }
                            if k == Some("additionalProperties") && expr_sets_closed_on_either(&op.value, self.text) {
                                keeps_closed_on_either = true;
                            }
                        }
                    }
                    if has_merged_props {
                        self.flattens_properties.get_or_insert((obj.span, keeps_closed_on_either, self.active_guards.last().cloned()));
                    }
                }
                for p in &obj.properties {
                    match p {
                        ObjectPropertyKind::ObjectProperty(op) => self.visit_expr(&op.value),
                        ObjectPropertyKind::SpreadProperty(sp) => self.visit_expr(&sp.argument),
                        ObjectPropertyKind::MethodProperty(m) => {
                            if let Some(body) = &m.value.body {
                                for s in &body.statements {
                                    self.visit_stmt(s);
                                }
                            }
                        }
                    }
                }
            }
            Expression::CallExpression(call) => {
                if self.in_intersection_branch > 0 {
                    let slice = self.text.get(call.span.start as usize..call.span.end as usize).unwrap_or("");
                    if slice.contains("stripAdditionalProperties")
                        || slice.contains("inIntersection")
                        || slice.contains("omitAdditionalProperties")
                    {
                        self.strips_additional_properties.get_or_insert((call.span, self.active_guards.last().cloned()));
                    }
                }
                self.visit_expr(&call.callee);
                for a in &call.arguments {
                    if let Some(e) = a.as_expression() {
                        self.visit_expr(e);
                    }
                }
            }
            Expression::ConditionalExpression(c) => {
                self.visit_expr(&c.test);
                let g_cons = if self.in_intersection_branch > 0 {
                    extract_bypass_guard(&c.test, false, &self.local_prop_aliases, &self.param_indices)
                } else {
                    None
                };
                if let Some(g) = &g_cons {
                    self.active_guards.push(g.clone());
                }
                self.visit_expr(&c.consequent);
                if g_cons.is_some() {
                    self.active_guards.pop();
                }

                let g_alt = if self.in_intersection_branch > 0 {
                    extract_bypass_guard(&c.test, true, &self.local_prop_aliases, &self.param_indices)
                } else {
                    None
                };
                if let Some(g) = &g_alt {
                    self.active_guards.push(g.clone());
                }
                self.visit_expr(&c.alternate);
                if g_alt.is_some() {
                    self.active_guards.pop();
                }
            }
            Expression::ArrowFunctionExpression(a) => match &a.body {
                ArrowFunctionBody::FunctionBody(b) => self.visit_block_stmts(&b.statements),
                other => {
                    if let Some(e) = other.as_expression() {
                        self.visit_expr(e);
                    }
                }
            },
            Expression::FunctionExpression(f) => {
                if let Some(body) = &f.body {
                    self.visit_block_stmts(&body.statements);
                }
            }
            Expression::ArrayExpression(arr) => {
                for el in &arr.elements {
                    if let Some(e) = el.as_expression() {
                        self.visit_expr(e);
                    }
                }
            }
            _ => {}
        }
    }
}

fn is_intersection_tag_literal(expr: &Expression<'_>) -> bool {
    string_literal_value(expr).is_some_and(|s| {
        let low = s.to_ascii_lowercase();
        low == "intersection" || low == "intersect" || low == "and" || low == "combine" || low == "allof"
    })
}

fn expr_checks_intersection_tag(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::BinaryExpression(b) => {
            matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality)
                && (is_intersection_tag_literal(&b.left) || is_intersection_tag_literal(&b.right))
        }
        Expression::LogicalExpression(l) => expr_checks_intersection_tag(&l.left) || expr_checks_intersection_tag(&l.right),
        _ => false,
    }
}

fn stmt_strips_or_flattens(stmt: &Statement<'_>, text: &str) -> bool {
    let slice = text.get(stmt.span().start as usize..stmt.span().end as usize).unwrap_or("");
    (slice.contains("delete ") && slice.contains("additionalProperties"))
        || (slice.contains("...left") && slice.contains("properties"))
        || (slice.contains("Object.assign") && slice.contains("properties"))
}

fn expr_merges_two_properties(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::ObjectExpression(o) => {
            o.properties
                .iter()
                .filter(|p| matches!(p, ObjectPropertyKind::SpreadProperty(sp) if leaf_member_prop(&sp.argument) == Some("properties")))
                .count()
                >= 2
        }
        Expression::CallExpression(c) => {
            if let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression()
                && m.property.name.as_str() == "assign"
            {
                c.arguments.iter().filter(|a| a.as_expression().is_some_and(|e| leaf_member_prop(e) == Some("properties"))).count() >= 2
            } else {
                false
            }
        }
        _ => false,
    }
}

fn expr_sets_closed_on_either(expr: &Expression<'_>, text: &str) -> bool {
    if is_bool_literal(expr, false) {
        return true;
    }
    let slice = text.get(expr.span().start as usize..expr.span().end as usize).unwrap_or("");
    slice.contains("additionalProperties === false") && slice.contains("||")
}

// ---------------------------------------------------------------------------
// Pass 4: Linking Importer -> Validator -> Exporter
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn link_importer(
    program: &Program,
    imp: &ImporterDef,
    path_to_id: &BTreeMap<&str, FileId>,
    validators: &[ValidatorDef],
    val_by_local: &BTreeMap<(FileId, String), usize>,
    val_by_export: &BTreeMap<(FileId, String), usize>,
    wrappers: &[WrapperDef],
    wrap_by_local: &BTreeMap<(FileId, String), usize>,
    wrap_by_export: &BTreeMap<(FileId, String), usize>,
    exporters: &[ExporterDef],
) -> SchemaCompositionIr {
    let mut combined_options = imp.passed_options.clone();
    let mut combined_positional = imp.passed_positional.clone();

    if let Some(blocker) = &imp.opaque_blocker {
        return build_blocked_ir(imp, blocker.clone());
    }

    let resolved_val = imp.combinator.as_ref().and_then(|comb| {
        resolve_combinator_to_validator(
            program,
            imp.file_id,
            comb,
            &imp.imports,
            path_to_id,
            validators,
            val_by_local,
            val_by_export,
            wrappers,
            wrap_by_local,
            wrap_by_export,
            &mut combined_options,
            &mut combined_positional,
            3,
        )
    });

    let Some(val_idx) = resolved_val else {
        let detail = match &imp.combinator {
            Some(c) => format!("combinator `{}` could not be resolved to an in-repo validator implementation", c.display_name()),
            None => "allOf fold combinator could not be statically resolved".to_string(),
        };
        return build_blocked_ir(
            imp,
            SchemaOpaqueBlocker { kind: SchemaOpaqueBlockerKind::UnresolvedCombinator, site: imp.allof_fold_site.clone(), detail },
        );
    };

    let val = &validators[val_idx];
    if let Some(blocker) = &val.opaque_blocker {
        return build_blocked_ir(imp, blocker.clone());
    }

    let (validator_policy, importer_sets_independent, importer_flag_detail) = match val.kind {
        RawValidatorKind::IndependentConjunction => (IntersectionIssuePolicy::IndependentConjunction, false, None),
        RawValidatorKind::MergedAllowedKeys => {
            if let Some(guard) = &val.bypass_guard {
                let satisfied = guard.is_satisfied_by(&combined_options, &combined_positional);
                (
                    IntersectionIssuePolicy::IntersectUnlessIndependent { flag_enabled_by_importer: satisfied },
                    satisfied,
                    Some(format!("{} ({})", guard.describe(), if satisfied { "set by importer" } else { "not set by importer" })),
                )
            } else {
                (IntersectionIssuePolicy::MergedAllowedKeys, false, None)
            }
        }
        RawValidatorKind::IntersectUnrecognizedKeys => {
            if let Some(guard) = &val.bypass_guard {
                let satisfied = guard.is_satisfied_by(&combined_options, &combined_positional);
                (
                    IntersectionIssuePolicy::IntersectUnlessIndependent { flag_enabled_by_importer: satisfied },
                    satisfied,
                    Some(format!("{} ({})", guard.describe(), if satisfied { "set by importer" } else { "not set by importer" })),
                )
            } else {
                (IntersectionIssuePolicy::IntersectUnrecognizedKeys, false, None)
            }
        }
    };

    let matched_exporter = find_matching_exporter(program, imp, val, path_to_id, exporters);
    let (exporter_policy, exporter_detail, exporter_path, exporter_name, exporter_digest, exporter_site) = if let Some(exp) =
        matched_exporter
    {
        let eff_policy = match exp.kind {
            RawExporterKind::PreserveAllOf => ExporterPolicy::PreserveAllOf,
            RawExporterKind::StripMemberClosedInAllOf => {
                if exp.bypass_guard.as_ref().is_some_and(|g| g.is_satisfied_by(&combined_options, &combined_positional)) {
                    ExporterPolicy::PreserveAllOf
                } else {
                    ExporterPolicy::StripMemberClosedInAllOf
                }
            }
            RawExporterKind::FlattenOpenObject => {
                if exp.bypass_guard.as_ref().is_some_and(|g| g.is_satisfied_by(&combined_options, &combined_positional)) {
                    ExporterPolicy::PreserveAllOf
                } else {
                    ExporterPolicy::FlattenOpenObject
                }
            }
            RawExporterKind::FlattenClosedMergedProperties => {
                if exp.bypass_guard.as_ref().is_some_and(|g| g.is_satisfied_by(&combined_options, &combined_positional)) {
                    ExporterPolicy::PreserveAllOf
                } else {
                    ExporterPolicy::FlattenClosedMergedProperties
                }
            }
        };
        let detail = if eff_policy == ExporterPolicy::PreserveAllOf && exp.kind != RawExporterKind::PreserveAllOf {
            format!(
                "preserves per-member allOf boundaries because importer satisfies {}",
                exp.bypass_guard.as_ref().map_or_else(|| "independence guard".to_string(), BypassGuard::describe),
            )
        } else {
            exp.detail.clone()
        };
        (eff_policy, Some(detail), Some(exp.path.clone()), Some(exp.local_name.clone()), Some(exp.digest.clone()), Some(exp.site.clone()))
    } else {
        (ExporterPolicy::None, None, None, None, None, None)
    };

    let id_key = format!("{}::{}->{}::{}", imp.path, imp.local_name, val.path, val.local_name);
    SchemaCompositionIr {
        id_key,
        importer_path: imp.path.clone(),
        importer_name: imp.local_name.clone(),
        importer_digest: imp.digest.clone(),
        validator_path: val.path.clone(),
        validator_name: val.local_name.clone(),
        validator_digest: val.digest.clone(),
        exporter_path,
        exporter_name,
        exporter_digest,
        dialect: imp.dialect.clone(),
        object_policy: imp.object_policy,
        importer_sets_independent,
        importer_flag_detail,
        validator_policy,
        validator_rejects_wrong_kind: val.rejects_wrong_kind,
        validator_detail: val.detail.clone(),
        exporter_policy,
        exporter_detail,
        importer_site: imp.importer_site.clone(),
        allof_fold_site: imp.allof_fold_site.clone(),
        validator_site: val.decl_site.clone(),
        issue_merge_site: val.issue_merge_site.clone(),
        exporter_site,
        opaque_blocker: None,
    }
}

fn build_blocked_ir(imp: &ImporterDef, blocker: SchemaOpaqueBlocker) -> SchemaCompositionIr {
    let id_key = format!("{}::{}->unknown", imp.path, imp.local_name);
    SchemaCompositionIr {
        id_key,
        importer_path: imp.path.clone(),
        importer_name: imp.local_name.clone(),
        importer_digest: imp.digest.clone(),
        validator_path: imp.path.clone(),
        validator_name: imp.combinator.as_ref().map_or_else(|| "unknown".to_string(), CombinatorCallRef::display_name),
        validator_digest: imp.digest.clone(),
        exporter_path: None,
        exporter_name: None,
        exporter_digest: None,
        dialect: imp.dialect.clone(),
        object_policy: imp.object_policy,
        importer_sets_independent: false,
        importer_flag_detail: None,
        validator_policy: IntersectionIssuePolicy::IndependentConjunction,
        validator_rejects_wrong_kind: true,
        validator_detail: blocker.detail.clone(),
        exporter_policy: ExporterPolicy::None,
        exporter_detail: None,
        importer_site: imp.importer_site.clone(),
        allof_fold_site: imp.allof_fold_site.clone(),
        validator_site: blocker.site.clone(),
        issue_merge_site: None,
        exporter_site: None,
        opaque_blocker: Some(blocker),
    }
}

#[allow(clippy::too_many_arguments)]
fn resolve_combinator_to_validator(
    program: &Program,
    from_file: FileId,
    comb: &CombinatorCallRef,
    imports: &BTreeMap<String, ImportBinding>,
    path_to_id: &BTreeMap<&str, FileId>,
    validators: &[ValidatorDef],
    val_by_local: &BTreeMap<(FileId, String), usize>,
    val_by_export: &BTreeMap<(FileId, String), usize>,
    wrappers: &[WrapperDef],
    wrap_by_local: &BTreeMap<(FileId, String), usize>,
    wrap_by_export: &BTreeMap<(FileId, String), usize>,
    options: &mut BTreeMap<String, GuardValue>,
    positional: &mut Vec<(usize, GuardValue)>,
    depth: usize,
) -> Option<usize> {
    if depth == 0 {
        return None;
    }

    match comb {
        CombinatorCallRef::Ident(name) => {
            if let Some(&idx) = val_by_local.get(&(from_file, name.clone())) {
                return Some(idx);
            }
            if let Some(&w_idx) = wrap_by_local.get(&(from_file, name.clone())) {
                let w = &wrappers[w_idx];
                merge_wrapper_options(w, options, positional);
                return resolve_combinator_to_validator(
                    program,
                    w.file_id,
                    &w.target,
                    &w.imports,
                    path_to_id,
                    validators,
                    val_by_local,
                    val_by_export,
                    wrappers,
                    wrap_by_local,
                    wrap_by_export,
                    options,
                    positional,
                    depth - 1,
                );
            }
            if let Some(binding) = imports.get(name)
                && let Some(target_file) = resolve_import_specifier(program, from_file, &binding.specifier, path_to_id)
            {
                if let Some(v_idx) = follow_reexport(program, target_file, &binding.imported_name, path_to_id, val_by_export, 3) {
                    return Some(v_idx);
                }
                if let Some(w_idx) = follow_reexport(program, target_file, &binding.imported_name, path_to_id, wrap_by_export, 3) {
                    let w = &wrappers[w_idx];
                    merge_wrapper_options(w, options, positional);
                    return resolve_combinator_to_validator(
                        program,
                        w.file_id,
                        &w.target,
                        &w.imports,
                        path_to_id,
                        validators,
                        val_by_local,
                        val_by_export,
                        wrappers,
                        wrap_by_local,
                        wrap_by_export,
                        options,
                        positional,
                        depth - 1,
                    );
                }
            }
            None
        }
        CombinatorCallRef::Member { object, property } => {
            if let Some(binding) = imports.get(object)
                && let Some(target_file) = resolve_import_specifier(program, from_file, &binding.specifier, path_to_id)
            {
                if let Some(v_idx) = follow_reexport(program, target_file, property, path_to_id, val_by_export, 3) {
                    return Some(v_idx);
                }
                if let Some(w_idx) = follow_reexport(program, target_file, property, path_to_id, wrap_by_export, 3) {
                    let w = &wrappers[w_idx];
                    merge_wrapper_options(w, options, positional);
                    return resolve_combinator_to_validator(
                        program,
                        w.file_id,
                        &w.target,
                        &w.imports,
                        path_to_id,
                        validators,
                        val_by_local,
                        val_by_export,
                        wrappers,
                        wrap_by_local,
                        wrap_by_export,
                        options,
                        positional,
                        depth - 1,
                    );
                }
            }
            resolve_combinator_to_validator(
                program,
                from_file,
                &CombinatorCallRef::Method(property.clone()),
                imports,
                path_to_id,
                validators,
                val_by_local,
                val_by_export,
                wrappers,
                wrap_by_local,
                wrap_by_export,
                options,
                positional,
                depth - 1,
            )
        }
        CombinatorCallRef::Method(method) => {
            if let Some(&idx) = val_by_local.get(&(from_file, method.clone())) {
                return Some(idx);
            }
            let mut imported_files = BTreeSet::new();
            collect_reachable_files(program, from_file, path_to_id, 2, &mut imported_files);
            for (idx, v) in validators.iter().enumerate() {
                if imported_files.contains(&v.file_id) && (v.local_name == *method || (v.is_method && v.local_name == *method)) {
                    return Some(idx);
                }
            }
            for w in wrappers {
                if imported_files.contains(&w.file_id) && w.local_name == *method {
                    merge_wrapper_options(w, options, positional);
                    return resolve_combinator_to_validator(
                        program,
                        w.file_id,
                        &w.target,
                        &w.imports,
                        path_to_id,
                        validators,
                        val_by_local,
                        val_by_export,
                        wrappers,
                        wrap_by_local,
                        wrap_by_export,
                        options,
                        positional,
                        depth - 1,
                    );
                }
            }
            None
        }
    }
}

fn merge_wrapper_options(wrapper: &WrapperDef, options: &mut BTreeMap<String, GuardValue>, positional: &mut Vec<(usize, GuardValue)>) {
    for (k, v) in &wrapper.injected_options {
        options.entry(k.clone()).or_insert_with(|| v.clone());
    }
    for p in &wrapper.injected_positional {
        if !positional.iter().any(|(i, _)| *i == p.0) {
            positional.push(p.clone());
        }
    }
}

fn find_matching_exporter<'a>(
    program: &Program,
    imp: &ImporterDef,
    val: &ValidatorDef,
    path_to_id: &BTreeMap<&str, FileId>,
    exporters: &'a [ExporterDef],
) -> Option<&'a ExporterDef> {
    if exporters.is_empty() {
        return None;
    }
    if let Some(e) = exporters.iter().find(|e| e.file_id == imp.file_id || e.file_id == val.file_id) {
        return Some(e);
    }
    for exp in exporters {
        let mut reachable = BTreeSet::new();
        collect_reachable_files(program, exp.file_id, path_to_id, 2, &mut reachable);
        if reachable.contains(&val.file_id) || reachable.contains(&imp.file_id) {
            return Some(exp);
        }
    }
    let imp_dir = parent_dir(&imp.path);
    let val_dir = parent_dir(&val.path);
    exporters
        .iter()
        .filter(|e| {
            let e_dir = parent_dir(&e.path);
            e_dir == imp_dir || e_dir == val_dir || common_dir_depth(&e.path, &val.path) >= 1
        })
        .max_by_key(|e| common_dir_depth(&e.path, &val.path))
}

fn parent_dir(path: &str) -> &str {
    path.rsplit_once('/').map_or("", |(dir, _)| dir)
}

fn common_dir_depth(a: &str, b: &str) -> usize {
    a.split('/').zip(b.split('/')).take_while(|(x, y)| x == y).count()
}

fn resolve_import_specifier(program: &Program, file_id: FileId, specifier: &str, path_to_id: &BTreeMap<&str, FileId>) -> Option<FileId> {
    let file = &program.files[file_id];
    let resolutions = &program.resolutions[file_id];
    for (imp, res) in file.imports.iter().zip(resolutions.iter()) {
        if imp.specifier == specifier
            && let Resolution::File(target_path) = res
        {
            return path_to_id.get(target_path.as_str()).copied();
        }
    }
    None
}

fn follow_reexport(
    program: &Program,
    file_id: FileId,
    export_name: &str,
    path_to_id: &BTreeMap<&str, FileId>,
    by_file_export: &BTreeMap<(FileId, String), usize>,
    depth: usize,
) -> Option<usize> {
    if let Some(&idx) = by_file_export.get(&(file_id, export_name.to_string())) {
        return Some(idx);
    }
    if depth == 0 {
        return None;
    }
    let file = &program.files[file_id];
    let resolutions = &program.resolutions[file_id];
    for exp in &file.exports {
        if exp.name != export_name {
            continue;
        }
        if let ExportSource::Reexport { import, name } = &exp.source
            && let Some(Resolution::File(next_path)) = resolutions.get(*import)
            && let Some(&next_id) = path_to_id.get(next_path.as_str())
        {
            return follow_reexport(program, next_id, name.as_str(), path_to_id, by_file_export, depth - 1);
        }
    }
    for &star_import in &file.stars {
        if let Some(Resolution::File(next_path)) = resolutions.get(star_import)
            && let Some(&next_id) = path_to_id.get(next_path.as_str())
            && let Some(idx) = follow_reexport(program, next_id, export_name, path_to_id, by_file_export, depth - 1)
        {
            return Some(idx);
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Generic AST helpers
// ---------------------------------------------------------------------------

enum UnitBody<'a> {
    Stmts(&'a [Statement<'a>]),
    Expr(&'a Expression<'a>),
}

fn collect_callable_units<'a>(stmts: &'a [Statement<'a>], out: &mut Vec<(String, Span, UnitBody<'a>)>) {
    let mut with_params = Vec::new();
    collect_callable_units_with_params(stmts, &mut with_params);
    for (name, span, body, _, _) in with_params {
        out.push((name, span, body));
    }
}

fn collect_callable_units_with_params<'a>(stmts: &'a [Statement<'a>], out: &mut Vec<(String, Span, UnitBody<'a>, Vec<ParamInfo>, bool)>) {
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(f) => push_fn_unit(f, None, false, out),
            Statement::VariableDeclaration(v) => push_var_units(v, out),
            Statement::ClassDeclaration(c) => push_class_units(c, out),
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::FunctionDeclaration(f) => push_fn_unit(f, None, false, out),
                Declaration::VariableDeclaration(v) => push_var_units(v, out),
                Declaration::ClassDeclaration(c) => push_class_units(c, out),
                _ => {}
            },
            Statement::ExportDefaultDeclaration(e) => match &e.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => push_fn_unit(f, Some("default"), false, out),
                ExportDefaultDeclarationKind::ClassDeclaration(c) => push_class_units(c, out),
                _ => {
                    if let Some(expr) = e.declaration.as_expression() {
                        push_expr_unit("default", e.span, expr, false, out);
                    }
                }
            },
            _ => {}
        }
    }
}

fn push_fn_unit<'a>(
    f: &'a Function<'a>,
    fallback_name: Option<&str>,
    is_method: bool,
    out: &mut Vec<(String, Span, UnitBody<'a>, Vec<ParamInfo>, bool)>,
) {
    let Some(body) = &f.body else { return };
    let name = f.id.as_ref().map(|id| id.name.to_string()).or_else(|| fallback_name.map(String::from));
    let Some(name) = name else { return };
    out.push((name, f.span, UnitBody::Stmts(&body.statements), extract_params(&f.params.items), is_method));
}

fn push_var_units<'a>(v: &'a VariableDeclaration<'a>, out: &mut Vec<(String, Span, UnitBody<'a>, Vec<ParamInfo>, bool)>) {
    for d in &v.declarations {
        if let BindingPattern::BindingIdentifier(id) = &d.id
            && let Some(init) = &d.init
        {
            push_expr_unit(id.name.as_str(), d.span, init, false, out);
        }
    }
}

fn push_expr_unit<'a>(
    name: &str,
    span: Span,
    expr: &'a Expression<'a>,
    is_method: bool,
    out: &mut Vec<(String, Span, UnitBody<'a>, Vec<ParamInfo>, bool)>,
) {
    match expr.get_inner_expression() {
        Expression::ArrowFunctionExpression(a) => {
            if let Some(body) = arrow_unit_body(&a.body) {
                out.push((name.to_string(), span, body, extract_params(&a.params.items), is_method));
            }
        }
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                out.push((name.to_string(), span, UnitBody::Stmts(&body.statements), extract_params(&f.params.items), is_method));
            }
        }
        Expression::CallExpression(c) => {
            for arg in &c.arguments {
                if let Some(arg_expr) = arg.as_expression()
                    && matches!(arg_expr.get_inner_expression(), Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
                {
                    push_expr_unit(name, span, arg_expr, is_method, out);
                }
            }
        }
        _ => {}
    }
}

fn arrow_unit_body<'a>(body: &'a ArrowFunctionBody<'a>) -> Option<UnitBody<'a>> {
    match body {
        ArrowFunctionBody::FunctionBody(b) => Some(UnitBody::Stmts(&b.statements)),
        other => other.as_expression().map(UnitBody::Expr),
    }
}

fn push_class_units<'a>(c: &'a Class<'a>, out: &mut Vec<(String, Span, UnitBody<'a>, Vec<ParamInfo>, bool)>) {
    let class_name = c.id.as_ref().map(|id| id.name.to_string());
    let mut class_method_bodies: Vec<(&'a [Statement<'a>], Vec<ParamInfo>, Span, String)> = Vec::new();
    for el in &c.body.body {
        if let ClassElement::MethodDefinition(m) = el
            && let Some(body) = &m.value.body
            && let Some(mname) = key_name(&m.key)
        {
            let params = extract_params(&m.value.params.items);
            out.push((mname.to_string(), m.span, UnitBody::Stmts(&body.statements), params.clone(), true));
            class_method_bodies.push((&body.statements, params, m.span, mname.to_string()));
        }
    }
    if let Some(cname) = class_name
        && let Some((stmts, params, span, _)) = class_method_bodies
            .iter()
            .find(|(_, _, _, mn)| matches!(mn.as_str(), "run" | "parse" | "_parse" | "validate" | "check" | "safeParse"))
            .or_else(|| class_method_bodies.first())
    {
        out.push((cname, *span, UnitBody::Stmts(stmts), params.clone(), false));
    }
}

fn extract_params(items: &[oxc_ast::ast::FormalParameter<'_>]) -> Vec<ParamInfo> {
    items
        .iter()
        .enumerate()
        .map(|(index, param)| {
            let mut info = ParamInfo { index, name: None, destructured_props: BTreeMap::new() };
            extract_pattern_info(&param.pattern, &mut info);
            info
        })
        .collect()
}

fn extract_pattern_info(pat: &BindingPattern<'_>, info: &mut ParamInfo) {
    match pat {
        BindingPattern::BindingIdentifier(id) => info.name = Some(id.name.to_string()),
        BindingPattern::AssignmentPattern(ap) => extract_pattern_info(&ap.left, info),
        BindingPattern::ObjectPattern(obj) => {
            for prop in &obj.properties {
                if let Some(k) = key_name(&prop.key)
                    && let BindingPattern::BindingIdentifier(id) = &prop.value
                {
                    info.destructured_props.insert(id.name.to_string(), k.to_string());
                }
            }
        }
        _ => {}
    }
}

fn collect_file_imports(stmts: &[Statement<'_>]) -> BTreeMap<String, ImportBinding> {
    let mut out = BTreeMap::new();
    for stmt in stmts {
        let Statement::ImportDeclaration(imp) = stmt else { continue };
        let Some(spec) = imp.source.value.as_str() else { continue };
        let Some(specs) = &imp.specifiers else { continue };
        for s in specs {
            match s {
                ImportDeclarationSpecifier::ImportSpecifier(named) => {
                    out.insert(
                        named.local.name.to_string(),
                        ImportBinding { specifier: spec.to_string(), imported_name: named.imported.name().to_string() },
                    );
                }
                ImportDeclarationSpecifier::ImportDefaultSpecifier(def) => {
                    out.insert(
                        def.local.name.to_string(),
                        ImportBinding { specifier: spec.to_string(), imported_name: "default".to_string() },
                    );
                }
                ImportDeclarationSpecifier::ImportNamespaceSpecifier(ns) => {
                    out.insert(ns.local.name.to_string(), ImportBinding { specifier: spec.to_string(), imported_name: "*".to_string() });
                }
            }
        }
    }
    out
}

fn collect_local_export_names(stmts: &[Statement<'_>]) -> BTreeMap<String, Vec<String>> {
    let mut out: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for stmt in stmts {
        match stmt {
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id {
                        out.entry(id.name.to_string()).or_default().push(id.name.to_string());
                    }
                }
                Declaration::VariableDeclaration(v) => {
                    for d in &v.declarations {
                        if let BindingPattern::BindingIdentifier(id) = &d.id {
                            out.entry(id.name.to_string()).or_default().push(id.name.to_string());
                        }
                    }
                }
                Declaration::ClassDeclaration(c) => {
                    if let Some(id) = &c.id {
                        out.entry(id.name.to_string()).or_default().push(id.name.to_string());
                    }
                }
                _ => {}
            },
            Statement::ExportNamedDeclaration(e) => {
                for spec in &e.specifiers {
                    out.entry(spec.local.name().to_string()).or_default().push(spec.exported.name().to_string());
                }
            }
            Statement::ExportDefaultDeclaration(e) => match &e.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    let local = f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.to_string());
                    out.entry(local).or_default().push("default".to_string());
                }
                ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                    let local = c.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.to_string());
                    out.entry(local).or_default().push("default".to_string());
                }
                ExportDefaultDeclarationKind::Identifier(id) => {
                    out.entry(id.name.to_string()).or_default().push("default".to_string());
                }
                _ => {
                    out.entry("default".to_string()).or_default().push("default".to_string());
                }
            },
            _ => {}
        }
    }
    out
}

fn extract_call_options_and_positionals(
    args: &[Argument<'_>],
    options: &mut BTreeMap<String, GuardValue>,
    positional: &mut Vec<(usize, GuardValue)>,
) {
    for (idx, arg) in args.iter().enumerate() {
        let Some(expr) = arg.as_expression() else { continue };
        match expr.get_inner_expression() {
            Expression::ObjectExpression(obj) => {
                for p in &obj.properties {
                    if let ObjectPropertyKind::ObjectProperty(op) = p
                        && let Some(k) = key_name(&op.key)
                        && let Some(val) = const_guard_value(&op.value)
                    {
                        options.insert(k.to_string(), val);
                    }
                }
            }
            other => {
                if idx >= 2
                    && let Some(val) = const_guard_value(other)
                {
                    positional.push((idx, val));
                }
            }
        }
    }
}

fn const_guard_value(expr: &Expression<'_>) -> Option<GuardValue> {
    if let Some(b) = bool_literal_value(expr) {
        return Some(GuardValue::Bool(b));
    }
    if let Some(s) = string_literal_value(expr) {
        return Some(GuardValue::Str(s.to_string()));
    }
    None
}

fn bool_literal_value(expr: &Expression<'_>) -> Option<bool> {
    match expr.get_inner_expression() {
        Expression::BooleanLiteral(b) => Some(b.value),
        _ => None,
    }
}

fn is_bool_literal(expr: &Expression<'_>, expected: bool) -> bool {
    bool_literal_value(expr) == Some(expected)
}

fn string_literal_value<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match expr.get_inner_expression() {
        Expression::StringLiteral(s) => s.value.as_str(),
        _ => None,
    }
}

fn init_expr_prop_alias<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    if let Some(prop) = leaf_member_prop(expr) {
        return Some(prop);
    }
    match expr.get_inner_expression() {
        Expression::BinaryExpression(b) => {
            if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality)
                && (is_bool_literal(&b.right, true) || is_bool_literal(&b.left, true))
            {
                return leaf_member_prop(&b.left).or_else(|| leaf_member_prop(&b.right));
            }
            None
        }
        Expression::LogicalExpression(l) => init_expr_prop_alias(&l.left).or_else(|| init_expr_prop_alias(&l.right)),
        Expression::CallExpression(c) => {
            if let Expression::Identifier(id) = c.callee.get_inner_expression()
                && id.name.as_str() == "Boolean"
                && let Some(arg) = c.arguments.first().and_then(Argument::as_expression)
            {
                return init_expr_prop_alias(arg);
            }
            None
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            if let Expression::UnaryExpression(inner) = u.argument.get_inner_expression()
                && inner.operator == UnaryOperator::LogicalNot
            {
                return init_expr_prop_alias(&inner.argument);
            }
            None
        }
        _ => None,
    }
}

fn leaf_member_prop<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match expr.get_inner_expression() {
        Expression::StaticMemberExpression(m) => Some(m.property.name.as_str()),
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::StaticMemberExpression(m) => Some(m.property.name.as_str()),
            _ => None,
        },
        _ => None,
    }
}

fn assignment_target_root_and_leaf<'a>(target: &'a AssignmentTarget<'a>) -> Option<(&'a str, &'a str)> {
    match target {
        AssignmentTarget::StaticMemberExpression(m) => Some((expr_root_ident(&m.object)?, m.property.name.as_str())),
        _ => None,
    }
}

fn expr_root_ident<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => Some(id.name.as_str()),
        Expression::StaticMemberExpression(m) => expr_root_ident(&m.object),
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::StaticMemberExpression(m) => expr_root_ident(&m.object),
            _ => None,
        },
        _ => None,
    }
}

fn detect_dialect_in_stmts(stmts: &[Statement<'_>]) -> String {
    let mut found: Option<&'static str> = None;
    for stmt in stmts {
        find_dialect_stmt(stmt, &mut found);
        if found.is_some() {
            break;
        }
    }
    found.unwrap_or("JSON Schema 2020-12 (inferred default)").to_string()
}

fn find_dialect_stmt(stmt: &Statement<'_>, found: &mut Option<&'static str>) {
    if found.is_some() {
        return;
    }
    match stmt {
        Statement::VariableDeclaration(d) => {
            for decl in &d.declarations {
                if let Some(init) = &decl.init {
                    find_dialect_expr(init, found);
                }
            }
        }
        Statement::ExpressionStatement(e) => find_dialect_expr(&e.expression, found),
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                find_dialect_expr(arg, found);
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                find_dialect_stmt(s, found);
            }
        }
        Statement::FunctionDeclaration(f) => {
            if let Some(b) = &f.body {
                for s in &b.statements {
                    find_dialect_stmt(s, found);
                }
            }
        }
        Statement::ExportDeclaration(e) => {
            if let Declaration::FunctionDeclaration(f) = &e.declaration
                && let Some(b) = &f.body
            {
                for s in &b.statements {
                    find_dialect_stmt(s, found);
                }
            }
        }
        _ => {}
    }
}

fn find_dialect_expr(expr: &Expression<'_>, found: &mut Option<&'static str>) {
    if found.is_some() {
        return;
    }
    match expr.get_inner_expression() {
        Expression::StringLiteral(s) => {
            if let Some(raw) = s.value.as_str() {
                for (needle, label) in DIALECT_MARKERS {
                    if raw.contains(needle) {
                        *found = Some(label);
                        return;
                    }
                }
            }
        }
        Expression::ObjectExpression(o) => {
            for p in &o.properties {
                if let ObjectPropertyKind::ObjectProperty(op) = p {
                    find_dialect_expr(&op.value, found);
                }
            }
        }
        Expression::BinaryExpression(b) => {
            find_dialect_expr(&b.left, found);
            find_dialect_expr(&b.right, found);
        }
        _ => {}
    }
}

fn digest_text(text: &str) -> String {
    format!("xxh3:{:016x}", xxhash_rust::xxh3::xxh3_64(text.as_bytes()))
}

fn make_site(path: &str, text: &str, lines: &LineIndex<'_>, span: Span, label: &str) -> SchemaSite {
    let loc = lines.span(span.start, span.end);
    let raw = text.get(span.start as usize..span.end as usize).unwrap_or("");
    SchemaSite { path: path.to_string(), line: loc.line, column: loc.column, label: label.to_string(), excerpt: compact_excerpt(raw) }
}

fn compact_excerpt(raw: &str) -> String {
    let first_line = raw.lines().next().unwrap_or("").trim();
    let mut out = String::new();
    for ch in first_line.chars().take(120) {
        out.push(ch);
    }
    if first_line.chars().count() > 120 {
        out.push_str("...");
    }
    out
}
