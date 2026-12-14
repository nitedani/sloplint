//! Front-end Oxc AST extractor for `--study limits`: extracts SQL query builders and dialect
//! serializers that conditionally emit `LIMIT` / `OFFSET` clauses into simple `SELECT` or
//! compound (`UNION ALL`) query blocks, along with parser-free guard expressions, parameter
//! origins, inner subquery nesting, and independent presence checks.

use crate::front::local::LineIndex;
use crate::model::{FileKind, Program};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern, Class, ClassElement, Declaration,
    ExportDefaultDeclarationKind, Expression, FormalParameters, FunctionBody, LogicalOperator, PropertyKey, Statement, TSType,
    UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_NESTED_BLOCKS: usize = 8;
pub const MAX_FRAGMENTS: usize = 32;
pub const MAX_GUARD_PARTITIONS: usize = 64;

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LimitSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LogicalOp {
    And,
    Or,
    NullishCoalesce,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CmpOp {
    StrictEq,
    StrictNeq,
    LooseEq,
    LooseNeq,
    Gt,
    Ge,
    Lt,
    Le,
}

/// Parser-free guard expression IR over a clause's numeric/optional argument.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GuardExpr {
    Param,
    ParamPresent,
    OtherIdent(String),
    Number(i64),
    Str(String),
    Bool(bool),
    Null,
    Undefined,
    TypeOf(Box<GuardExpr>),
    Not(Box<GuardExpr>),
    Logical { op: LogicalOp, left: Box<GuardExpr>, right: Box<GuardExpr> },
    Binary { op: CmpOp, left: Box<GuardExpr>, right: Box<GuardExpr> },
    Conditional { test: Box<GuardExpr>, consequent: Box<GuardExpr>, alternate: Box<GuardExpr> },
    ObjectPredicate,
    IsFiniteNumber(Box<GuardExpr>),
    IsNaN { global: bool, arg: Box<GuardExpr> },
    Opaque(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClauseKind {
    Limit,
    Offset,
}

impl ClauseKind {
    pub fn keyword(self) -> &'static str {
        match self {
            Self::Limit => "LIMIT",
            Self::Offset => "OFFSET",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ClauseValue {
    Literal(i64),
    Param {
        name: String,
        root: Option<String>,
        optional: bool,
        default_value: Option<i64>,
        coercion: Option<String>,
        explicit_zero_sentinel: bool,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClauseIr {
    pub kind: ClauseKind,
    pub guard: GuardExpr,
    pub value: ClauseValue,
    pub site: LimitSite,
    pub guard_excerpt: String,
    pub fragment_var: Option<String>,
    pub tag_name: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum QueryBlockKind {
    SimpleSelect,
    CompoundUnionAll,
    UnsupportedSetOp(String),
}

impl QueryBlockKind {
    pub fn label(&self) -> String {
        match self {
            Self::SimpleSelect => "simple select".to_string(),
            Self::CompoundUnionAll => "compound select (UNION ALL)".to_string(),
            Self::UnsupportedSetOp(op) => format!("unsupported set operation ({op})"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QueryBlockIr {
    pub kind: QueryBlockKind,
    pub limit: Option<ClauseIr>,
    pub offset: Option<ClauseIr>,
    pub inner: Option<Box<QueryBlockIr>>,
    pub left: Option<Box<QueryBlockIr>>,
    pub right: Option<Box<QueryBlockIr>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LimitQueryIr {
    pub path: String,
    pub source_digest: String,
    pub fn_name: String,
    pub assembly_site: LimitSite,
    pub block: QueryBlockIr,
    pub fragment_count: usize,
    pub nesting_depth: usize,
    pub independent_presence_site: Option<LimitSite>,
    pub unknown_reason: Option<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LimitProgramIr {
    pub queries: Vec<LimitQueryIr>,
}

/// Extracts all SQL pagination (`LIMIT`/`OFFSET`) query builders from `program` deterministically.
pub fn extract_program(program: &Program) -> LimitProgramIr {
    let mut queries = Vec::new();
    for file in &program.files {
        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        if !looks_like_sql_limit_candidate(text) {
            continue;
        }
        queries.extend(extract_file_queries(file.path.as_str(), text));
    }
    queries.sort_by(|a, b| {
        a.path
            .cmp(&b.path)
            .then_with(|| a.assembly_site.line.cmp(&b.assembly_site.line))
            .then_with(|| a.assembly_site.column.cmp(&b.assembly_site.column))
            .then_with(|| a.fn_name.cmp(&b.fn_name))
    });
    LimitProgramIr { queries }
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn looks_like_sql_limit_candidate(text: &str) -> bool {
    let lower = text.to_ascii_lowercase();
    (lower.contains("limit") || lower.contains("offset") || lower.contains("fetch first") || lower.contains("fetch next"))
        && (lower.contains('`') || lower.contains("select") || lower.contains("union") || lower.contains("limit"))
}

fn extract_file_queries(path: &str, text: &str) -> Vec<LimitQueryIr> {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return Vec::new();
    }
    let lines = LineIndex::new(text);
    let digest = digest_text(text);

    // Pre-scan file for independent presence checks (e.g. `config.limit !== undefined`)
    // and simple clause-returning helpers (`function buildLimit(limit?: number) { return ... }`).
    let mut presence_checks: BTreeMap<String, Vec<LimitSite>> = BTreeMap::new();
    let mut clause_helpers: BTreeMap<String, HelperClauseSummary> = BTreeMap::new();
    for stmt in &parsed.program.body {
        collect_file_context(stmt, path, text, &lines, &mut presence_checks, &mut clause_helpers);
    }

    let mut out = Vec::new();
    for stmt in &parsed.program.body {
        visit_top_stmt(stmt, None, path, text, &lines, &digest, &presence_checks, &clause_helpers, &mut out);
    }
    out
}

#[derive(Debug, Clone)]
struct HelperClauseSummary {
    kind: ClauseKind,
    guard: GuardExpr,
    site: LimitSite,
    guard_excerpt: String,
    tag_name: Option<String>,
    coercion: Option<String>,
    explicit_zero_sentinel: bool,
}

fn collect_file_context(
    stmt: &Statement<'_>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    presence_checks: &mut BTreeMap<String, Vec<LimitSite>>,
    clause_helpers: &mut BTreeMap<String, HelperClauseSummary>,
) {
    match stmt {
        Statement::FunctionDeclaration(f) => {
            if let Some(id) = &f.id {
                try_record_clause_helper(id.name.as_str(), &f.params, f.body.as_deref(), path, text, lines, clause_helpers);
            }
            if let Some(body) = &f.body {
                scan_stmts_for_presence(&body.statements, path, text, lines, presence_checks);
            }
        }
        Statement::ExportDeclaration(e) => {
            collect_decl_context(&e.declaration, path, text, lines, presence_checks, clause_helpers);
        }
        Statement::ExportDefaultDeclaration(e) => match &e.declaration {
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    scan_stmts_for_presence(&body.statements, path, text, lines, presence_checks);
                }
            }
            ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                collect_class_context(c, path, text, lines, presence_checks, clause_helpers);
            }
            _ => {}
        },
        Statement::ClassDeclaration(c) => collect_class_context(c, path, text, lines, presence_checks, clause_helpers),
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(init) = &d.init {
                    if let BindingPattern::BindingIdentifier(id) = &d.id
                        && let Expression::ArrowFunctionExpression(arrow) = unwrap_expr(init)
                    {
                        try_record_arrow_clause_helper(id.name.as_str(), &arrow.params, &arrow.body, path, text, lines, clause_helpers);
                    }
                    scan_expr_for_presence(init, path, text, lines, presence_checks);
                }
            }
        }
        _ => {}
    }
}

fn collect_decl_context(
    decl: &Declaration<'_>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    presence_checks: &mut BTreeMap<String, Vec<LimitSite>>,
    clause_helpers: &mut BTreeMap<String, HelperClauseSummary>,
) {
    match decl {
        Declaration::FunctionDeclaration(f) => {
            if let Some(id) = &f.id {
                try_record_clause_helper(id.name.as_str(), &f.params, f.body.as_deref(), path, text, lines, clause_helpers);
            }
            if let Some(body) = &f.body {
                scan_stmts_for_presence(&body.statements, path, text, lines, presence_checks);
            }
        }
        Declaration::ClassDeclaration(c) => collect_class_context(c, path, text, lines, presence_checks, clause_helpers),
        Declaration::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(init) = &d.init {
                    if let BindingPattern::BindingIdentifier(id) = &d.id
                        && let Expression::ArrowFunctionExpression(arrow) = unwrap_expr(init)
                    {
                        try_record_arrow_clause_helper(id.name.as_str(), &arrow.params, &arrow.body, path, text, lines, clause_helpers);
                    }
                    scan_expr_for_presence(init, path, text, lines, presence_checks);
                }
            }
        }
        _ => {}
    }
}

fn collect_class_context(
    class: &Class<'_>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    presence_checks: &mut BTreeMap<String, Vec<LimitSite>>,
    clause_helpers: &mut BTreeMap<String, HelperClauseSummary>,
) {
    for elem in &class.body.body {
        if let ClassElement::MethodDefinition(m) = elem {
            if let Some(name) = prop_key_name(&m.key) {
                try_record_clause_helper(&name, &m.value.params, m.value.body.as_deref(), path, text, lines, clause_helpers);
            }
            if let Some(body) = &m.value.body {
                scan_stmts_for_presence(&body.statements, path, text, lines, presence_checks);
            }
        }
    }
}

fn try_record_arrow_clause_helper(
    name: &str,
    params: &FormalParameters<'_>,
    body: &ArrowFunctionBody<'_>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    clause_helpers: &mut BTreeMap<String, HelperClauseSummary>,
) {
    match body {
        ArrowFunctionBody::FunctionBody(fb) => try_record_clause_helper(name, params, Some(fb), path, text, lines, clause_helpers),
        other => {
            let Some(expr) = other.as_expression() else { return };
            if params.items.len() != 1 || !matches!(&params.items[0].pattern, BindingPattern::BindingIdentifier(_)) {
                return;
            }
            let empty = BTreeMap::new();
            let mut analyzer = FnAnalyzer::new(params, path, text, lines, &empty);
            analyzer.analyze_return(expr, expr.span(), &GuardExpr::Bool(true));
            if let Some(clause) = analyzer.returned_clause {
                let (coercion, explicit_zero_sentinel) = match &clause.value {
                    ClauseValue::Param { coercion, explicit_zero_sentinel, .. } => (coercion.clone(), *explicit_zero_sentinel),
                    ClauseValue::Literal(_) => (None, false),
                };
                clause_helpers.insert(
                    name.to_string(),
                    HelperClauseSummary {
                        kind: clause.kind,
                        guard: clause.guard,
                        site: clause.site,
                        guard_excerpt: clause.guard_excerpt,
                        tag_name: clause.tag_name,
                        coercion,
                        explicit_zero_sentinel,
                    },
                );
            }
        }
    }
}

fn try_record_clause_helper(
    name: &str,
    params: &FormalParameters<'_>,
    body: Option<&FunctionBody<'_>>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    clause_helpers: &mut BTreeMap<String, HelperClauseSummary>,
) {
    let Some(body) = body else { return };
    if params.items.len() != 1 {
        return;
    }
    if !matches!(&params.items[0].pattern, BindingPattern::BindingIdentifier(_)) {
        return;
    }
    let empty = BTreeMap::new();
    let mut analyzer = FnAnalyzer::new(params, path, text, lines, &empty);
    analyzer.analyze_statements(&body.statements, &GuardExpr::Bool(true));
    if let Some(clause) = analyzer.returned_clause {
        let (coercion, explicit_zero_sentinel) = match &clause.value {
            ClauseValue::Param { coercion, explicit_zero_sentinel, .. } => (coercion.clone(), *explicit_zero_sentinel),
            ClauseValue::Literal(_) => (None, false),
        };
        clause_helpers.insert(
            name.to_string(),
            HelperClauseSummary {
                kind: clause.kind,
                guard: clause.guard,
                site: clause.site,
                guard_excerpt: clause.guard_excerpt,
                tag_name: clause.tag_name,
                coercion,
                explicit_zero_sentinel,
            },
        );
    }
}

fn scan_stmts_for_presence(
    stmts: &[Statement<'_>],
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    out: &mut BTreeMap<String, Vec<LimitSite>>,
) {
    for stmt in stmts {
        match stmt {
            Statement::IfStatement(s) => {
                scan_expr_for_presence(&s.test, path, text, lines, out);
                scan_stmts_for_presence(std::slice::from_ref(&s.consequent), path, text, lines, out);
                if let Some(alt) = &s.alternate {
                    scan_stmts_for_presence(std::slice::from_ref(alt), path, text, lines, out);
                }
            }
            Statement::BlockStatement(b) => scan_stmts_for_presence(&b.body, path, text, lines, out),
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(init) = &d.init {
                        scan_expr_for_presence(init, path, text, lines, out);
                    }
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    scan_expr_for_presence(arg, path, text, lines, out);
                }
            }
            Statement::ExpressionStatement(e) => scan_expr_for_presence(&e.expression, path, text, lines, out),
            Statement::ForStatement(f) => scan_stmts_for_presence(std::slice::from_ref(&f.body), path, text, lines, out),
            Statement::ForOfStatement(f) => scan_stmts_for_presence(std::slice::from_ref(&f.body), path, text, lines, out),
            Statement::ForInStatement(f) => scan_stmts_for_presence(std::slice::from_ref(&f.body), path, text, lines, out),
            Statement::TryStatement(t) => {
                scan_stmts_for_presence(&t.block.body, path, text, lines, out);
                if let Some(h) = &t.handler {
                    scan_stmts_for_presence(&h.body.body, path, text, lines, out);
                }
            }
            _ => {}
        }
    }
}

fn scan_expr_for_presence(
    expr: &Expression<'_>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    out: &mut BTreeMap<String, Vec<LimitSite>>,
) {
    let e = unwrap_expr(expr);
    match e {
        Expression::BinaryExpression(b) => {
            if matches!(
                b.operator,
                BinaryOperator::StrictInequality | BinaryOperator::StrictEquality | BinaryOperator::Inequality | BinaryOperator::Equality
            ) {
                let prop = if is_nullish_lit(&b.right) {
                    extract_prop_or_ident_name(&b.left)
                } else if is_nullish_lit(&b.left) {
                    extract_prop_or_ident_name(&b.right)
                } else {
                    None
                };
                if let Some(name) = prop {
                    record_presence(out, name, make_site(path, text, lines, b.span, "independent presence check"));
                }
            } else if b.operator == BinaryOperator::In
                && let Expression::StringLiteral(s) = unwrap_expr(&b.left)
                && let Some(key) = s.value.as_str()
            {
                record_presence(out, key.to_string(), make_site(path, text, lines, b.span, "independent presence check"));
            }
            scan_expr_for_presence(&b.left, path, text, lines, out);
            scan_expr_for_presence(&b.right, path, text, lines, out);
        }
        Expression::LogicalExpression(l) => {
            scan_expr_for_presence(&l.left, path, text, lines, out);
            scan_expr_for_presence(&l.right, path, text, lines, out);
        }
        Expression::ConditionalExpression(c) => {
            scan_expr_for_presence(&c.test, path, text, lines, out);
            scan_expr_for_presence(&c.consequent, path, text, lines, out);
            scan_expr_for_presence(&c.alternate, path, text, lines, out);
        }
        Expression::CallExpression(c) => {
            for arg in &c.arguments {
                if let Some(ae) = arg.as_expression() {
                    scan_expr_for_presence(ae, path, text, lines, out);
                }
            }
        }
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(body) => scan_stmts_for_presence(&body.statements, path, text, lines, out),
            other => {
                if let Some(expr) = other.as_expression() {
                    scan_expr_for_presence(expr, path, text, lines, out);
                }
            }
        },
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                scan_stmts_for_presence(&body.statements, path, text, lines, out);
            }
        }
        _ => {}
    }
}

fn record_presence(out: &mut BTreeMap<String, Vec<LimitSite>>, name: String, site: LimitSite) {
    let entry = out.entry(name).or_default();
    if entry.len() < 4 {
        entry.push(site);
    }
}

fn extract_prop_or_ident_name(expr: &Expression<'_>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => Some(id.name.to_string()),
        Expression::StaticMemberExpression(m) => Some(m.property.name.to_string()),
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn visit_top_stmt(
    stmt: &Statement<'_>,
    owner_prefix: Option<&str>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    digest: &str,
    presence_checks: &BTreeMap<String, Vec<LimitSite>>,
    clause_helpers: &BTreeMap<String, HelperClauseSummary>,
    out: &mut Vec<LimitQueryIr>,
) {
    match stmt {
        Statement::FunctionDeclaration(f) => {
            let fn_name = f.id.as_ref().map_or_else(|| "<anonymous>".to_string(), |id| qualify(owner_prefix, id.name.as_str()));
            analyze_function(&fn_name, &f.params, f.body.as_deref(), path, text, lines, digest, presence_checks, clause_helpers, out);
        }
        Statement::ClassDeclaration(c) => {
            visit_class(c, path, text, lines, digest, presence_checks, clause_helpers, out);
        }
        Statement::ExportDeclaration(e) => {
            visit_decl(&e.declaration, owner_prefix, path, text, lines, digest, presence_checks, clause_helpers, out);
        }
        Statement::ExportDefaultDeclaration(e) => match &e.declaration {
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                let fn_name = f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.to_string());
                analyze_function(&fn_name, &f.params, f.body.as_deref(), path, text, lines, digest, presence_checks, clause_helpers, out);
            }
            ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                visit_class(c, path, text, lines, digest, presence_checks, clause_helpers, out);
            }
            _ => {}
        },
        Statement::VariableDeclaration(v) => {
            visit_var_functions(v, owner_prefix, path, text, lines, digest, presence_checks, clause_helpers, out);
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn visit_decl(
    decl: &Declaration<'_>,
    owner_prefix: Option<&str>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    digest: &str,
    presence_checks: &BTreeMap<String, Vec<LimitSite>>,
    clause_helpers: &BTreeMap<String, HelperClauseSummary>,
    out: &mut Vec<LimitQueryIr>,
) {
    match decl {
        Declaration::FunctionDeclaration(f) => {
            let fn_name = f.id.as_ref().map_or_else(|| "<anonymous>".to_string(), |id| qualify(owner_prefix, id.name.as_str()));
            analyze_function(&fn_name, &f.params, f.body.as_deref(), path, text, lines, digest, presence_checks, clause_helpers, out);
        }
        Declaration::ClassDeclaration(c) => visit_class(c, path, text, lines, digest, presence_checks, clause_helpers, out),
        Declaration::VariableDeclaration(v) => {
            visit_var_functions(v, owner_prefix, path, text, lines, digest, presence_checks, clause_helpers, out);
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn visit_var_functions(
    decl: &VariableDeclaration<'_>,
    owner_prefix: Option<&str>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    digest: &str,
    presence_checks: &BTreeMap<String, Vec<LimitSite>>,
    clause_helpers: &BTreeMap<String, HelperClauseSummary>,
    out: &mut Vec<LimitQueryIr>,
) {
    for d in &decl.declarations {
        let Some(init) = &d.init else { continue };
        let name = match &d.id {
            BindingPattern::BindingIdentifier(id) => qualify(owner_prefix, id.name.as_str()),
            _ => "<anonymous>".to_string(),
        };
        match unwrap_expr(init) {
            Expression::ArrowFunctionExpression(arrow) => {
                analyze_arrow_function(&name, &arrow.params, &arrow.body, path, text, lines, digest, presence_checks, clause_helpers, out);
            }
            Expression::FunctionExpression(f) => {
                analyze_function(&name, &f.params, f.body.as_deref(), path, text, lines, digest, presence_checks, clause_helpers, out);
            }
            Expression::ObjectExpression(obj) => {
                for prop in &obj.properties {
                    if let oxc_ast::ast::ObjectPropertyKind::ObjectProperty(p) = prop
                        && let Some(key) = prop_key_name(&p.key)
                    {
                        let qualified = qualify(Some(&name), &key);
                        match unwrap_expr(&p.value) {
                            Expression::ArrowFunctionExpression(a) => analyze_arrow_function(
                                &qualified,
                                &a.params,
                                &a.body,
                                path,
                                text,
                                lines,
                                digest,
                                presence_checks,
                                clause_helpers,
                                out,
                            ),
                            Expression::FunctionExpression(f) => analyze_function(
                                &qualified,
                                &f.params,
                                f.body.as_deref(),
                                path,
                                text,
                                lines,
                                digest,
                                presence_checks,
                                clause_helpers,
                                out,
                            ),
                            _ => {}
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn visit_class(
    class: &Class<'_>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    digest: &str,
    presence_checks: &BTreeMap<String, Vec<LimitSite>>,
    clause_helpers: &BTreeMap<String, HelperClauseSummary>,
    out: &mut Vec<LimitQueryIr>,
) {
    let class_name = class.id.as_ref().map(|id| id.name.as_str());
    for elem in &class.body.body {
        match elem {
            ClassElement::MethodDefinition(m) => {
                if let Some(mname) = prop_key_name(&m.key) {
                    let full = qualify(class_name, &mname);
                    analyze_function(
                        &full,
                        &m.value.params,
                        m.value.body.as_deref(),
                        path,
                        text,
                        lines,
                        digest,
                        presence_checks,
                        clause_helpers,
                        out,
                    );
                }
            }
            ClassElement::PropertyDefinition(p) => {
                if let (Some(pname), Some(val)) = (prop_key_name(&p.key), &p.value) {
                    let full = qualify(class_name, &pname);
                    match unwrap_expr(val) {
                        Expression::ArrowFunctionExpression(a) => analyze_arrow_function(
                            &full,
                            &a.params,
                            &a.body,
                            path,
                            text,
                            lines,
                            digest,
                            presence_checks,
                            clause_helpers,
                            out,
                        ),
                        Expression::FunctionExpression(f) => analyze_function(
                            &full,
                            &f.params,
                            f.body.as_deref(),
                            path,
                            text,
                            lines,
                            digest,
                            presence_checks,
                            clause_helpers,
                            out,
                        ),
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
}

fn qualify(prefix: Option<&str>, name: &str) -> String {
    match prefix {
        Some(p) if !p.is_empty() => format!("{p}.{name}"),
        _ => name.to_string(),
    }
}

fn prop_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(ToString::to_string),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Per-function SQL fragment & query-block extractor
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct ParamInfo {
    name: String,
    root: Option<String>,
    optional: bool,
    default_value: Option<i64>,
    coercion: Option<String>,
    explicit_zero_sentinel: bool,
    aliases: BTreeSet<String>,
    member_key: Option<(String, String)>,
}

#[derive(Debug, Clone)]
enum FragmentBinding {
    Clause(Box<ClauseIr>),
    Query(Box<QueryBlockIr>, Option<String>),
    StaticSql(Vec<SqlTok>),
    RawSqlHole(String),
    UnsupportedClause(String),
}

#[derive(Debug, Clone, Default)]
struct BuilderState {
    tokens: Vec<SqlTok>,
    limit: Option<ClauseIr>,
    offset: Option<ClauseIr>,
    inner_queries: Vec<QueryBlockIr>,
    unknown_reason: Option<String>,
    expr_count: usize,
    saw_clause: bool,
    raw_hole_after_clause: Option<String>,
    site: Option<LimitSite>,
}

struct FnAnalyzer<'a> {
    path: &'a str,
    text: &'a str,
    lines: &'a LineIndex<'a>,
    clause_helpers: &'a BTreeMap<String, HelperClauseSummary>,
    params: BTreeMap<String, ParamInfo>,
    fragments: BTreeMap<String, FragmentBinding>,
    builders: BTreeMap<String, BuilderState>,
    fragment_count: usize,
    returned_clause: Option<ClauseIr>,
    assemblies: Vec<(QueryBlockIr, LimitSite, usize, Option<String>)>,
    fn_mentions_union_all: bool,
    fn_mentions_distinct_setop: Option<String>,
}

#[allow(clippy::too_many_arguments)]
fn analyze_arrow_function(
    fn_name: &str,
    params: &FormalParameters<'_>,
    body: &ArrowFunctionBody<'_>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    digest: &str,
    presence_checks: &BTreeMap<String, Vec<LimitSite>>,
    clause_helpers: &BTreeMap<String, HelperClauseSummary>,
    out: &mut Vec<LimitQueryIr>,
) {
    match body {
        ArrowFunctionBody::FunctionBody(fb) => {
            analyze_function(fn_name, params, Some(fb), path, text, lines, digest, presence_checks, clause_helpers, out);
        }
        other => {
            let Some(expr) = other.as_expression() else { return };
            let mut analyzer = FnAnalyzer::new(params, path, text, lines, clause_helpers);
            analyzer.analyze_return(expr, expr.span(), &GuardExpr::Bool(true));
            emit_analyzer_assemblies(analyzer, fn_name, path, digest, presence_checks, out);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_function(
    fn_name: &str,
    params: &FormalParameters<'_>,
    body: Option<&FunctionBody<'_>>,
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    digest: &str,
    presence_checks: &BTreeMap<String, Vec<LimitSite>>,
    clause_helpers: &BTreeMap<String, HelperClauseSummary>,
    out: &mut Vec<LimitQueryIr>,
) {
    let Some(body) = body else { return };
    let mut analyzer = FnAnalyzer::new(params, path, text, lines, clause_helpers);
    analyzer.prescan_setop_hints(&body.statements);
    analyzer.analyze_statements(&body.statements, &GuardExpr::Bool(true));
    emit_analyzer_assemblies(analyzer, fn_name, path, digest, presence_checks, out);
}

fn emit_analyzer_assemblies(
    mut analyzer: FnAnalyzer<'_>,
    fn_name: &str,
    path: &str,
    digest: &str,
    presence_checks: &BTreeMap<String, Vec<LimitSite>>,
    out: &mut Vec<LimitQueryIr>,
) {
    // Fall back to builder variables only when no explicit return assembly was extracted.
    if analyzer.assemblies.is_empty() {
        let builder_names: Vec<String> = analyzer.builders.keys().cloned().collect();
        for bname in builder_names {
            if let Some(b) = analyzer.builders.get(&bname).cloned()
                && (b.limit.is_some() || b.offset.is_some() || b.unknown_reason.is_some())
                && let Some(site) = b.site.clone()
                && let Some((block, depth, unknown)) = analyzer.finalize_builder(&b)
            {
                analyzer.assemblies.push((block, site, depth, unknown));
            }
        }
    }

    for (block, assembly_site, nesting_depth, mut unknown_reason) in analyzer.assemblies {
        if analyzer.fragment_count > MAX_FRAGMENTS && unknown_reason.is_none() {
            unknown_reason = Some(format!("exceeded bounded fragment limit ({} > {MAX_FRAGMENTS})", analyzer.fragment_count));
        }
        if nesting_depth > MAX_NESTED_BLOCKS && unknown_reason.is_none() {
            unknown_reason = Some(format!("exceeded bounded nested-block limit ({nesting_depth} > {MAX_NESTED_BLOCKS})"));
        }

        let independent_presence_site = find_independent_presence(&block, presence_checks);

        out.push(LimitQueryIr {
            path: path.to_string(),
            source_digest: digest.to_string(),
            fn_name: fn_name.to_string(),
            assembly_site,
            block,
            fragment_count: analyzer.fragment_count,
            nesting_depth,
            independent_presence_site,
            unknown_reason,
        });
    }
}

fn find_independent_presence(block: &QueryBlockIr, presence_checks: &BTreeMap<String, Vec<LimitSite>>) -> Option<LimitSite> {
    let limit = block.limit.as_ref()?;
    let ClauseValue::Param { name, .. } = &limit.value else { return None };
    let sites = presence_checks.get(name)?;
    sites.iter().find(|s| s.line != limit.site.line || s.column != limit.site.column).cloned()
}

impl<'a> FnAnalyzer<'a> {
    fn new(
        params: &FormalParameters<'_>,
        path: &'a str,
        text: &'a str,
        lines: &'a LineIndex<'a>,
        clause_helpers: &'a BTreeMap<String, HelperClauseSummary>,
    ) -> Self {
        let mut this = Self {
            path,
            text,
            lines,
            clause_helpers,
            params: BTreeMap::new(),
            fragments: BTreeMap::new(),
            builders: BTreeMap::new(),
            fragment_count: 0,
            returned_clause: None,
            assemblies: Vec::new(),
            fn_mentions_union_all: false,
            fn_mentions_distinct_setop: None,
        };
        this.register_params(params);
        this
    }

    fn register_params(&mut self, params: &FormalParameters<'_>) {
        for item in &params.items {
            self.register_binding_pattern(&item.pattern, None, item.optional, item.type_annotation.as_deref(), item.initializer.as_deref());
        }
    }

    fn register_binding_pattern(
        &mut self,
        pat: &BindingPattern<'_>,
        root: Option<&str>,
        optional_flag: bool,
        type_ann: Option<&oxc_ast::ast::TSTypeAnnotation<'_>>,
        default_init: Option<&Expression<'_>>,
    ) {
        let default_num = default_init.and_then(eval_const_int);
        let type_allows_absent = type_ann.is_none_or(|ta| ts_type_allows_absent(&ta.type_annotation));
        let optional = optional_flag || root.is_some() || type_allows_absent;
        match pat {
            BindingPattern::BindingIdentifier(id) => {
                let name = id.name.to_string();
                let member_key = root.map(|r| (r.to_string(), name.clone()));
                self.params.insert(
                    name.clone(),
                    ParamInfo {
                        name,
                        root: root.map(ToString::to_string),
                        optional,
                        default_value: default_num,
                        coercion: None,
                        explicit_zero_sentinel: default_num == Some(0),
                        aliases: BTreeSet::new(),
                        member_key,
                    },
                );
            }
            BindingPattern::AssignmentPattern(ap) => {
                self.register_binding_pattern(&ap.left, root, true, type_ann, Some(&ap.right));
            }
            BindingPattern::ObjectPattern(obj) => {
                let obj_root = root.unwrap_or("<destructured>");
                for prop in &obj.properties {
                    let key = prop_key_name(&prop.key);
                    match &prop.value {
                        BindingPattern::BindingIdentifier(id) => {
                            let local = id.name.to_string();
                            let prop_name = key.unwrap_or_else(|| local.clone());
                            self.params.insert(
                                local.clone(),
                                ParamInfo {
                                    name: prop_name.clone(),
                                    root: Some(obj_root.to_string()),
                                    optional: true,
                                    default_value: None,
                                    coercion: None,
                                    explicit_zero_sentinel: false,
                                    aliases: BTreeSet::new(),
                                    member_key: Some((obj_root.to_string(), prop_name)),
                                },
                            );
                        }
                        BindingPattern::AssignmentPattern(ap) => {
                            if let BindingPattern::BindingIdentifier(id) = &ap.left {
                                let local = id.name.to_string();
                                let prop_name = key.unwrap_or_else(|| local.clone());
                                let dval = eval_const_int(&ap.right);
                                self.params.insert(
                                    local.clone(),
                                    ParamInfo {
                                        name: prop_name.clone(),
                                        root: Some(obj_root.to_string()),
                                        optional: true,
                                        default_value: dval,
                                        coercion: None,
                                        explicit_zero_sentinel: dval == Some(0),
                                        aliases: BTreeSet::new(),
                                        member_key: Some((obj_root.to_string(), prop_name)),
                                    },
                                );
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    fn prescan_setop_hints(&mut self, stmts: &[Statement<'_>]) {
        for stmt in stmts {
            let span = stmt.span();
            if let Some(src) = self.text.get(span.start as usize..span.end as usize) {
                let lower = src.to_ascii_lowercase();
                if lower.contains("union all")
                    || (lower.contains("union") && (lower.contains("' all'") || lower.contains("\" all\"") || lower.contains(" all")))
                {
                    self.fn_mentions_union_all = true;
                }
                if !self.fn_mentions_union_all {
                    if lower.contains("intersect") {
                        self.fn_mentions_distinct_setop = Some("INTERSECT".to_string());
                    } else if lower.contains("except") {
                        self.fn_mentions_distinct_setop = Some("EXCEPT".to_string());
                    }
                }
            }
        }
    }

    fn analyze_statements(&mut self, stmts: &[Statement<'_>], path_guard: &GuardExpr) {
        for stmt in stmts {
            self.analyze_stmt(stmt, path_guard);
        }
    }

    fn analyze_stmt(&mut self, stmt: &Statement<'_>, path_guard: &GuardExpr) {
        match stmt {
            Statement::VariableDeclaration(decl) => {
                for d in &decl.declarations {
                    self.analyze_declarator(d, path_guard);
                }
            }
            Statement::ExpressionStatement(es) => {
                self.analyze_expr_stmt(&es.expression, path_guard);
            }
            Statement::IfStatement(if_stmt) => {
                self.analyze_if(if_stmt, path_guard);
            }
            Statement::BlockStatement(block) => {
                self.analyze_statements(&block.body, path_guard);
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    self.analyze_return(arg, ret.span, path_guard);
                }
            }
            Statement::TryStatement(t) => {
                self.analyze_statements(&t.block.body, path_guard);
            }
            _ => {}
        }
    }

    fn analyze_declarator(&mut self, d: &oxc_ast::ast::VariableDeclarator<'_>, path_guard: &GuardExpr) {
        let Some(init) = &d.init else { return };
        let init_e = unwrap_expr(init);

        // 1. Destructuring from a parameter / config object: `const { limit, offset } = config;`
        if let BindingPattern::ObjectPattern(obj) = &d.id {
            let root_name = expr_path_name(init_e);
            for prop in &obj.properties {
                let key = prop_key_name(&prop.key);
                let (local, default_val) = match &prop.value {
                    BindingPattern::BindingIdentifier(id) => (id.name.to_string(), None),
                    BindingPattern::AssignmentPattern(ap) => {
                        let BindingPattern::BindingIdentifier(id) = &ap.left else { continue };
                        (id.name.to_string(), eval_const_int(&ap.right))
                    }
                    _ => continue,
                };
                let prop_name = key.unwrap_or_else(|| local.clone());
                self.params.insert(
                    local.clone(),
                    ParamInfo {
                        name: prop_name.clone(),
                        root: root_name.clone(),
                        optional: true,
                        default_value: default_val,
                        coercion: None,
                        explicit_zero_sentinel: default_val == Some(0),
                        aliases: BTreeSet::new(),
                        member_key: root_name.clone().map(|r| (r, prop_name)),
                    },
                );
            }
            return;
        }

        let BindingPattern::BindingIdentifier(id) = &d.id else { return };
        let var_name = id.name.to_string();

        // 2. Builder initialization: `const chunks = [...]`, `let query = 'SELECT ...'`, `const q = sql`SELECT ...``
        if let Expression::ArrayExpression(arr) = init_e {
            let mut b =
                BuilderState { site: Some(make_site(self.path, self.text, self.lines, d.span, "query builder")), ..Default::default() };
            for elem in &arr.elements {
                if let Some(el_expr) = elem.as_expression() {
                    self.accumulate_into_builder(&mut b, el_expr, path_guard);
                }
            }
            self.builders.insert(var_name, b);
            return;
        }

        // 3. Explicit zero-as-unlimited normalization: `const eff = limit === 0 ? undefined : limit`
        if let Some((orig, sentinel_info)) = self.try_extract_sentinel_alias(init_e) {
            let mut info = orig;
            info.explicit_zero_sentinel = true;
            if let Some(c) = sentinel_info {
                info.coercion = Some(c);
            }
            self.params.insert(var_name, info);
            return;
        }

        // 4. Direct alias or coerced alias of a parameter/config property:
        //    `const n = config.limit;` or `const n = Number(limit);`
        if let Some(info) = self.try_extract_param_alias(init_e) {
            self.params.insert(var_name, info);
            return;
        }

        // 5. Try to classify as a conditional or unconditional SQL clause fragment:
        if let Some(binding) = self.try_extract_fragment(init_e, Some(&var_name), path_guard, d.span) {
            self.fragment_count += 1;
            if let FragmentBinding::Query(ref qb, _) = binding {
                // Also allow `.append(...)` / `+=` mutations on this query variable later.
                let mut b = BuilderState {
                    limit: qb.limit.clone(),
                    offset: qb.offset.clone(),
                    site: Some(make_site(self.path, self.text, self.lines, d.span, "query assembly")),
                    ..Default::default()
                };
                match qb.kind {
                    QueryBlockKind::SimpleSelect => b.tokens.push(SqlTok::Select),
                    QueryBlockKind::CompoundUnionAll => {
                        b.tokens.push(SqlTok::Union);
                        b.tokens.push(SqlTok::All);
                    }
                    QueryBlockKind::UnsupportedSetOp(_) => {}
                }
                self.builders.insert(var_name.clone(), b);
            }
            self.fragments.insert(var_name, binding);
            return;
        }

        // 6. Initialize a string/sql builder variable if it starts with SQL or empty string.
        if is_empty_sql_expr(init_e) || is_nullish_lit(init_e) {
            self.builders.insert(var_name, BuilderState::default());
        }
    }

    fn analyze_expr_stmt(&mut self, expr: &Expression<'_>, path_guard: &GuardExpr) {
        let e = unwrap_expr(expr);
        match e {
            Expression::AssignmentExpression(assign) => {
                let AssignmentTarget::AssignmentTargetIdentifier(target) = &assign.left else { return };
                let var = target.name.to_string();
                match assign.operator {
                    AssignmentOperator::Assign => {
                        if let Some(binding) = self.try_extract_fragment(&assign.right, Some(&var), path_guard, assign.span) {
                            self.fragment_count += 1;
                            self.fragments.insert(var, binding);
                        } else if let Some(info) = self.try_extract_param_alias(&assign.right) {
                            self.params.insert(var, info);
                        }
                    }
                    AssignmentOperator::Addition => {
                        let mut b = self.take_or_seed_builder(&var);
                        if b.site.is_none() {
                            b.site = Some(make_site(self.path, self.text, self.lines, assign.span, "query assembly"));
                        }
                        self.accumulate_into_builder(&mut b, &assign.right, path_guard);
                        self.builders.insert(var, b);
                    }
                    _ => {}
                }
            }
            Expression::CallExpression(call) => {
                // Handle `chunks.push(expr)` and `query.append(expr)`
                if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
                    && let Expression::Identifier(obj) = unwrap_expr(&mem.object)
                    && matches!(mem.property.name.as_str(), "push" | "append")
                {
                    let var = obj.name.to_string();
                    let mut b = self.take_or_seed_builder(&var);
                    if b.site.is_none() {
                        b.site = Some(make_site(self.path, self.text, self.lines, call.span, "query assembly"));
                    }
                    for arg in &call.arguments {
                        if let Some(ae) = arg.as_expression() {
                            self.accumulate_into_builder(&mut b, ae, path_guard);
                        }
                    }
                    self.builders.insert(var, b);
                }
            }
            _ => {}
        }
    }

    fn take_or_seed_builder(&mut self, var: &str) -> BuilderState {
        if let Some(b) = self.builders.remove(var) {
            return b;
        }
        let mut b = BuilderState::default();
        if let Some(frag) = self.fragments.remove(var) {
            self.merge_fragment_into_builder(&mut b, frag, &GuardExpr::Bool(true));
        }
        b
    }

    fn analyze_if(&mut self, if_stmt: &oxc_ast::ast::IfStatement<'_>, path_guard: &GuardExpr) {
        // Detect explicit early-exit zero sentinel: `if (limit === 0) limit = undefined;`
        if let Some(param_name) = self.is_zero_equality_test(&if_stmt.test)
            && branch_clears_or_returns(&if_stmt.consequent, &param_name)
            && let Some(info) = self.params.get_mut(&param_name)
        {
            info.explicit_zero_sentinel = true;
        }

        // To lower `if_stmt.test` accurately, determine which parameter is guarded inside the branch!
        let conseq_target = self.guess_guarded_param_in_stmt(&if_stmt.consequent);
        let alt_target = if_stmt.alternate.as_ref().and_then(|a| self.guess_guarded_param_in_stmt(a));
        let target_param = conseq_target.or(alt_target);

        let branch_guard = if let Some(ref target) = target_param {
            self.lower_guard(&if_stmt.test, target)
        } else {
            GuardExpr::Opaque("unreferenced branch guard".to_string())
        };
        let combined_then = conjoin_guard(path_guard.clone(), branch_guard.clone());
        self.analyze_stmt(&if_stmt.consequent, &combined_then);

        if let Some(alt) = &if_stmt.alternate {
            let combined_else = conjoin_guard(path_guard.clone(), GuardExpr::Not(Box::new(branch_guard)));
            self.analyze_stmt(alt, &combined_else);
        }
    }

    fn analyze_return(&mut self, arg: &Expression<'_>, span: Span, path_guard: &GuardExpr) {
        let e = unwrap_expr(arg);

        // Returning a builder call like `chunks.join(' ')` or `sql.join(chunks, ...)` or builder var `return query`
        if let Some(bname) = extract_joined_builder_var(e)
            && let Some(b) = self.builders.get(&bname).cloned()
            && (b.limit.is_some() || b.offset.is_some() || b.unknown_reason.is_some())
            && let Some((block, depth, unknown)) = self.finalize_builder(&b)
        {
            let site = make_site(self.path, self.text, self.lines, span, "query assembly");
            self.assemblies.push((block, site, depth, unknown));
            return;
        }

        // Direct query assembly expression (tagged template, template literal, concatenation)
        if let Some((block, depth, unknown)) = self.try_extract_query_assembly(e, path_guard)
            && (block.limit.is_some()
                || block.offset.is_some()
                || block.inner.as_ref().is_some_and(|i| i.limit.is_some() || i.offset.is_some())
                || unknown.is_some())
        {
            let site = make_site(self.path, self.text, self.lines, span, "query assembly");
            self.assemblies.push((block, site, depth, unknown));
            return;
        }

        // Standalone clause helper return (used for same-file helper inlining)
        if let Some(FragmentBinding::Clause(c)) = self.try_extract_fragment(e, None, path_guard, span) {
            self.returned_clause = Some(*c);
        }
    }

    fn try_extract_sentinel_alias(&self, expr: &Expression<'_>) -> Option<(ParamInfo, Option<String>)> {
        let Expression::ConditionalExpression(c) = unwrap_expr(expr) else { return None };
        let test = unwrap_expr(&c.test);
        let param_name = self.is_zero_equality_test(test)?;
        let orig = self.params.get(&param_name)?.clone();
        if is_nullish_lit(&c.consequent) && expr_matches_var(&c.alternate, &param_name) {
            return Some((orig, None));
        }
        if is_nullish_lit(&c.alternate) && expr_matches_var(&c.consequent, &param_name) {
            return Some((orig, None));
        }
        None
    }

    fn is_zero_equality_test(&self, expr: &Expression<'_>) -> Option<String> {
        let Expression::BinaryExpression(b) = unwrap_expr(expr) else { return None };
        if !matches!(
            b.operator,
            BinaryOperator::StrictEquality
                | BinaryOperator::Equality
                | BinaryOperator::LessEqualThan
                | BinaryOperator::StrictInequality
                | BinaryOperator::Inequality
        ) {
            return None;
        }
        if eval_const_int(&b.right) == Some(0) {
            return expr_path_name(&b.left).filter(|n| self.params.contains_key(n));
        }
        if eval_const_int(&b.left) == Some(0) {
            return expr_path_name(&b.right).filter(|n| self.params.contains_key(n));
        }
        None
    }

    fn try_extract_param_alias(&self, expr: &Expression<'_>) -> Option<ParamInfo> {
        let e = unwrap_expr(expr);
        // Direct identifier alias: `const n = limit;`
        if let Expression::Identifier(id) = e
            && let Some(orig) = self.params.get(id.name.as_str())
        {
            let mut copy = orig.clone();
            copy.aliases.insert(id.name.to_string());
            return Some(copy);
        }
        // Member access alias: `const n = config.limit;`
        if let Expression::StaticMemberExpression(m) = e
            && let Some(base) = expr_path_name(&m.object)
            && self.params.contains_key(&base)
        {
            let prop = m.property.name.to_string();
            return Some(ParamInfo {
                name: prop.clone(),
                root: Some(base.clone()),
                optional: true,
                default_value: None,
                coercion: None,
                explicit_zero_sentinel: false,
                aliases: BTreeSet::new(),
                member_key: Some((base, prop)),
            });
        }
        // Coerced alias: `const n = Number(limit)` / `parseInt(limit, 10)` / `+limit` / `Math.floor(limit)`
        if let Some((coercion_label, inner_expr)) = detect_coercion(e) {
            let mut base_info = self.resolve_expr_param(inner_expr).unwrap_or(ParamInfo {
                name: expr_path_name(inner_expr).unwrap_or_else(|| "coerced".to_string()),
                root: None,
                optional: true,
                default_value: None,
                coercion: None,
                explicit_zero_sentinel: false,
                aliases: BTreeSet::new(),
                member_key: None,
            });
            base_info.coercion = Some(coercion_label);
            return Some(base_info);
        }
        None
    }

    fn resolve_expr_param(&self, expr: &Expression<'_>) -> Option<ParamInfo> {
        let e = unwrap_expr(expr);
        if let Expression::LogicalExpression(l) = e {
            return self.resolve_expr_param(&l.left).or_else(|| self.resolve_expr_param(&l.right));
        }
        if let Expression::Identifier(id) = e {
            return self.params.get(id.name.as_str()).cloned();
        }
        if let Expression::StaticMemberExpression(m) = e
            && let Some(base) = expr_path_name(&m.object)
            && (self.params.contains_key(&base) || base == "this" || base.starts_with("this."))
        {
            let prop = m.property.name.to_string();
            return Some(ParamInfo {
                name: prop.clone(),
                root: Some(base.clone()),
                optional: true,
                default_value: None,
                coercion: None,
                explicit_zero_sentinel: false,
                aliases: BTreeSet::new(),
                member_key: Some((base, prop)),
            });
        }
        None
    }

    fn guess_guarded_param_in_stmt(&self, stmt: &Statement<'_>) -> Option<ParamTarget> {
        match stmt {
            Statement::BlockStatement(b) => b.body.iter().find_map(|s| self.guess_guarded_param_in_stmt(s)),
            Statement::ExpressionStatement(es) => self.guess_guarded_param_in_expr(&es.expression),
            Statement::VariableDeclaration(v) => {
                v.declarations.iter().find_map(|d| d.init.as_ref().and_then(|e| self.guess_guarded_param_in_expr(e)))
            }
            Statement::ReturnStatement(r) => r.argument.as_ref().and_then(|e| self.guess_guarded_param_in_expr(e)),
            Statement::IfStatement(i) => self
                .guess_guarded_param_in_stmt(&i.consequent)
                .or_else(|| i.alternate.as_ref().and_then(|a| self.guess_guarded_param_in_stmt(a))),
            _ => None,
        }
    }

    fn guess_guarded_param_in_expr(&self, expr: &Expression<'_>) -> Option<ParamTarget> {
        let e = unwrap_expr(expr);
        match e {
            Expression::AssignmentExpression(a) => self.guess_guarded_param_in_expr(&a.right),
            Expression::CallExpression(c) => {
                for arg in &c.arguments {
                    if let Some(ae) = arg.as_expression()
                        && let Some(t) = self.guess_guarded_param_in_expr(ae)
                    {
                        return Some(t);
                    }
                }
                None
            }
            Expression::TaggedTemplateExpression(t) => self.find_clause_target_in_template(&t.quasi, Some(&t.tag)),
            Expression::TemplateLiteral(t) => self.find_clause_target_in_template(t, None),
            Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => self.find_clause_target_in_concat(b),
            _ => None,
        }
    }

    fn find_clause_target_in_template(&self, tpl: &oxc_ast::ast::TemplateLiteral<'_>, tag: Option<&Expression<'_>>) -> Option<ParamTarget> {
        let tag_root = tag.and_then(expr_path_name);
        for (idx, expr) in tpl.expressions.iter().enumerate() {
            let quasi = tpl.quasis.get(idx).map_or("", |q| q.value.raw.as_str());
            let toks = lex_sql(quasi);
            if matches!(toks.last(), Some(SqlTok::Limit | SqlTok::Offset)) {
                let inner = unwrap_param_wrapper(expr, tag_root.as_deref());
                return self.target_from_expr(inner);
            }
        }
        None
    }

    fn find_clause_target_in_concat(&self, bin: &oxc_ast::ast::BinaryExpression<'_>) -> Option<ParamTarget> {
        let mut parts = Vec::new();
        flatten_concat(bin, &mut parts);
        for pair in parts.windows(2) {
            if let Expression::StringLiteral(s) = unwrap_expr(pair[0])
                && let Some(raw) = s.value.as_str()
            {
                let toks = lex_sql(raw);
                if matches!(toks.last(), Some(SqlTok::Limit | SqlTok::Offset)) {
                    return self.target_from_expr(pair[1]);
                }
            }
        }
        None
    }

    fn target_from_expr(&self, expr: &Expression<'_>) -> Option<ParamTarget> {
        let e = unwrap_expr(expr);
        if let Expression::Identifier(id) = e {
            let name = id.name.to_string();
            let member = self.params.get(&name).and_then(|p| p.member_key.clone());
            let aliases = self.params.get(&name).map(|p| p.aliases.clone()).unwrap_or_default();
            return Some(ParamTarget { expr_key: name, member_key: member, aliases });
        }
        if let Expression::StaticMemberExpression(m) = e
            && let Some(base) = expr_path_name(&m.object)
        {
            let prop = m.property.name.to_string();
            let full = format!("{base}.{prop}");
            return Some(ParamTarget { expr_key: full, member_key: Some((base, prop)), aliases: BTreeSet::new() });
        }
        None
    }

    fn try_extract_fragment(
        &mut self,
        expr: &Expression<'_>,
        var_name: Option<&str>,
        path_guard: &GuardExpr,
        span: Span,
    ) -> Option<FragmentBinding> {
        let e = unwrap_expr(expr);

        // 1. Call to a same-file clause helper: `const limitChunk = buildLimit(limit);`
        if let Expression::CallExpression(call) = e {
            let callee_name = match unwrap_expr(&call.callee) {
                Expression::Identifier(id) => Some(id.name.as_str()),
                Expression::StaticMemberExpression(m) => Some(m.property.name.as_str()),
                _ => None,
            };
            if let Some(cname) = callee_name
                && let Some(helper) = self.clause_helpers.get(cname).cloned()
                && call.arguments.len() == 1
                && let Some(arg_expr) = call.arguments[0].as_expression()
            {
                let value = self.clause_value_from_expr(arg_expr, None, helper.coercion.clone(), helper.explicit_zero_sentinel)?;
                let guard = conjoin_guard(path_guard.clone(), helper.guard.clone());
                return Some(FragmentBinding::Clause(Box::new(ClauseIr {
                    kind: helper.kind,
                    guard,
                    value,
                    site: helper.site,
                    guard_excerpt: helper.guard_excerpt,
                    fragment_var: var_name.map(ToString::to_string),
                    tag_name: helper.tag_name,
                })));
            }
            // Check for `sql.raw(...)`
            if let Some(raw_binding) = self.try_extract_raw_call(call) {
                return Some(raw_binding);
            }
        }

        // 2. Conditional ternary: `guard ? sql` limit ${limit}` : undefined`
        if let Expression::ConditionalExpression(cond) = e {
            let cons = unwrap_expr(&cond.consequent);
            let alt = unwrap_expr(&cond.alternate);
            if is_empty_sql_expr(alt) || is_nullish_lit(alt) {
                if let Some(mut clause) = self.extract_direct_clause(cons, var_name, cond.span) {
                    let guard_expr = self.lower_guard_for_clause(&cond.test, &clause, cons);
                    clause.guard = conjoin_guard(path_guard.clone(), guard_expr);
                    clause.guard_excerpt = slice_span(self.text, cond.test.span());
                    return Some(FragmentBinding::Clause(Box::new(clause)));
                }
                if let Some(reason) = detect_unsupported_clause(cons) {
                    return Some(FragmentBinding::UnsupportedClause(reason));
                }
            } else if is_empty_sql_expr(cons) || is_nullish_lit(cons) {
                if let Some(mut clause) = self.extract_direct_clause(alt, var_name, cond.span) {
                    let guard_expr = GuardExpr::Not(Box::new(self.lower_guard_for_clause(&cond.test, &clause, alt)));
                    clause.guard = conjoin_guard(path_guard.clone(), guard_expr);
                    clause.guard_excerpt = format!("!({})", slice_span(self.text, cond.test.span()));
                    return Some(FragmentBinding::Clause(Box::new(clause)));
                }
                if let Some(reason) = detect_unsupported_clause(alt) {
                    return Some(FragmentBinding::UnsupportedClause(reason));
                }
            }
        }

        // 3. Logical short-circuit: `limit && sql` limit ${limit}`` or `(limit && ...) || ''`
        if let Expression::LogicalExpression(log) = e {
            if log.operator == LogicalOperator::And {
                if let Some(mut clause) = self.extract_direct_clause(&log.right, var_name, log.span) {
                    let guard_expr = self.lower_guard_for_clause(&log.left, &clause, &log.right);
                    clause.guard = conjoin_guard(path_guard.clone(), guard_expr);
                    clause.guard_excerpt = slice_span(self.text, log.left.span());
                    return Some(FragmentBinding::Clause(Box::new(clause)));
                }
            } else if matches!(log.operator, LogicalOperator::Or | LogicalOperator::Coalesce)
                && (is_empty_sql_expr(&log.right) || is_nullish_lit(&log.right))
            {
                return self.try_extract_fragment(&log.left, var_name, path_guard, span);
            }
        }

        // 4. Direct clause fragment (possibly inside an `if (guard)` block):
        if let Some(mut clause) = self.extract_direct_clause(e, var_name, span) {
            clause.guard = path_guard.clone();
            if clause.guard_excerpt.is_empty() {
                clause.guard_excerpt =
                    if *path_guard == GuardExpr::Bool(true) { "unconditional".to_string() } else { slice_span(self.text, span) };
            }
            return Some(FragmentBinding::Clause(Box::new(clause)));
        }
        if let Some(reason) = detect_unsupported_clause(e) {
            return Some(FragmentBinding::UnsupportedClause(reason));
        }

        // 5. Query block fragment (e.g. inner subquery `const inner = sql`SELECT * FROM t LIMIT 0``)
        if let Some((block, _depth, unknown)) = self.try_extract_query_assembly(e, path_guard) {
            return Some(FragmentBinding::Query(Box::new(block), unknown));
        }

        // 6. Static SQL fragment (e.g. `const op = sql` union all `` or `const op = ' UNION ALL '`)
        if let Some(toks) = extract_static_sql_tokens(e)
            && !toks.is_empty()
        {
            return Some(FragmentBinding::StaticSql(toks));
        }

        None
    }

    fn try_extract_raw_call(&self, call: &oxc_ast::ast::CallExpression<'_>) -> Option<FragmentBinding> {
        let is_raw = match unwrap_expr(&call.callee) {
            Expression::StaticMemberExpression(m) => m.property.name.as_str() == "raw",
            _ => false,
        };
        if !is_raw || call.arguments.len() != 1 {
            return None;
        }
        let arg = call.arguments[0].as_expression()?;
        if let Some(toks) = extract_static_sql_tokens(arg) {
            return Some(FragmentBinding::StaticSql(toks));
        }
        Some(FragmentBinding::RawSqlHole(format!("unmodeled dynamic raw SQL fragment `{}`", slice_span(self.text, call.span))))
    }

    fn extract_direct_clause(&self, expr: &Expression<'_>, var_name: Option<&str>, site_span: Span) -> Option<ClauseIr> {
        let e = unwrap_expr(expr);
        match e {
            Expression::TaggedTemplateExpression(t) => {
                let tag_name = expr_path_name(&t.tag);
                self.extract_clause_from_template(&t.quasi, tag_name, var_name, site_span)
            }
            Expression::TemplateLiteral(t) => self.extract_clause_from_template(t, None, var_name, site_span),
            Expression::BinaryExpression(b) if b.operator == BinaryOperator::Addition => {
                self.extract_clause_from_concat(b, var_name, site_span)
            }
            Expression::StringLiteral(s) => s.value.as_str().and_then(|raw| self.extract_literal_clause_from_str(raw, var_name, site_span)),
            _ => None,
        }
    }

    fn extract_clause_from_template(
        &self,
        tpl: &oxc_ast::ast::TemplateLiteral<'_>,
        tag_name: Option<String>,
        var_name: Option<&str>,
        site_span: Span,
    ) -> Option<ClauseIr> {
        // Must be a pure clause fragment (not a full SELECT / UNION query).
        let all_raw: String = tpl.quasis.iter().map(|q| q.value.raw.as_str()).collect::<Vec<_>>().join(" ");
        let all_toks = lex_sql(&all_raw);
        if all_toks.contains(&SqlTok::Select) || all_toks.contains(&SqlTok::Union) {
            return None;
        }
        if tpl.expressions.is_empty() {
            return self.extract_literal_clause_from_str(&all_raw, var_name, site_span);
        }
        if tpl.expressions.len() != 1 {
            return None;
        }
        let q0 = tpl.quasis.first().map_or("", |q| q.value.raw.as_str());
        let toks = lex_sql(q0);
        let kind = match toks.last() {
            Some(SqlTok::Limit) => ClauseKind::Limit,
            Some(SqlTok::Offset) => ClauseKind::Offset,
            _ => return None,
        };
        let arg = &tpl.expressions[0];
        let value = self.clause_value_from_expr(arg, tag_name.as_deref(), None, false)?;
        let label = format!("conditional {} clause", kind.keyword());
        Some(ClauseIr {
            kind,
            guard: GuardExpr::Bool(true),
            value,
            site: make_site(self.path, self.text, self.lines, site_span, &label),
            guard_excerpt: String::new(),
            fragment_var: var_name.map(ToString::to_string),
            tag_name,
        })
    }

    fn extract_clause_from_concat(
        &self,
        bin: &oxc_ast::ast::BinaryExpression<'_>,
        var_name: Option<&str>,
        site_span: Span,
    ) -> Option<ClauseIr> {
        let mut parts = Vec::new();
        flatten_concat(bin, &mut parts);
        // Must not be a full SELECT query.
        for p in &parts {
            if let Expression::StringLiteral(s) = unwrap_expr(p)
                && let Some(raw) = s.value.as_str()
            {
                let toks = lex_sql(raw);
                if toks.contains(&SqlTok::Select) || toks.contains(&SqlTok::Union) {
                    return None;
                }
            }
        }
        if parts.len() != 2 {
            return None;
        }
        let Expression::StringLiteral(s) = unwrap_expr(parts[0]) else { return None };
        let toks = lex_sql(s.value.as_str()?);
        let kind = match toks.last() {
            Some(SqlTok::Limit) => ClauseKind::Limit,
            Some(SqlTok::Offset) => ClauseKind::Offset,
            _ => return None,
        };
        let value = self.clause_value_from_expr(parts[1], None, None, false)?;
        let label = format!("conditional {} clause", kind.keyword());
        Some(ClauseIr {
            kind,
            guard: GuardExpr::Bool(true),
            value,
            site: make_site(self.path, self.text, self.lines, site_span, &label),
            guard_excerpt: String::new(),
            fragment_var: var_name.map(ToString::to_string),
            tag_name: None,
        })
    }

    fn extract_literal_clause_from_str(&self, raw: &str, var_name: Option<&str>, site_span: Span) -> Option<ClauseIr> {
        let toks = lex_sql(raw);
        if toks.contains(&SqlTok::Select) || toks.contains(&SqlTok::Union) {
            return None;
        }
        for pair in toks.windows(2) {
            let kind = match pair[0] {
                SqlTok::Limit => ClauseKind::Limit,
                SqlTok::Offset => ClauseKind::Offset,
                _ => continue,
            };
            if let SqlTok::Number(n) = pair[1] {
                let label = format!("literal {} clause", kind.keyword());
                return Some(ClauseIr {
                    kind,
                    guard: GuardExpr::Bool(true),
                    value: ClauseValue::Literal(n),
                    site: make_site(self.path, self.text, self.lines, site_span, &label),
                    guard_excerpt: "unconditional".to_string(),
                    fragment_var: var_name.map(ToString::to_string),
                    tag_name: None,
                });
            }
        }
        None
    }

    fn clause_value_from_expr(
        &self,
        expr: &Expression<'_>,
        tag_name: Option<&str>,
        extra_coercion: Option<String>,
        extra_zero_sentinel: bool,
    ) -> Option<ClauseValue> {
        let e = unwrap_expr(expr);
        if let Some(n) = eval_const_int(e) {
            return Some(ClauseValue::Literal(n));
        }

        // Check for raw SQL call inside the limit value slot (e.g. `sql` limit ${sql.raw(x)}``).
        if let Expression::CallExpression(c) = e
            && let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee)
            && m.property.name.as_str() == "raw"
        {
            return Some(ClauseValue::Param {
                name: slice_span(self.text, e.span()),
                root: None,
                optional: true,
                default_value: None,
                coercion: Some("raw SQL expression inside LIMIT/OFFSET value slot".to_string()),
                explicit_zero_sentinel: false,
            });
        }

        // Check for numeric coercion inside `${...}`: e.g. `Number(limit)`, `parseInt(limit, 10)`, `transform(limit)`
        if let Some((coercion_label, inner)) = detect_coercion(e) {
            if let Some(info) = self.resolve_expr_param(inner) {
                return Some(ClauseValue::Param {
                    name: info.name,
                    root: info.root,
                    optional: info.optional,
                    default_value: info.default_value,
                    coercion: Some(coercion_label),
                    explicit_zero_sentinel: info.explicit_zero_sentinel || extra_zero_sentinel,
                });
            }
            return Some(ClauseValue::Param {
                name: slice_span(self.text, inner.span()),
                root: None,
                optional: true,
                default_value: None,
                coercion: Some(coercion_label),
                explicit_zero_sentinel: extra_zero_sentinel,
            });
        }

        // Unwrap safe parameter-binding wrapper like `sql.param(limit)` or `new Param(limit)`.
        let unwrapped = unwrap_param_wrapper(e, tag_name);
        if let Some(info) = self.resolve_expr_param(unwrapped) {
            return Some(ClauseValue::Param {
                name: info.name,
                root: info.root,
                optional: info.optional,
                default_value: info.default_value,
                coercion: extra_coercion.or(info.coercion),
                explicit_zero_sentinel: info.explicit_zero_sentinel || extra_zero_sentinel,
            });
        }

        // Arbitrary unknown call inside `${...}` is an unmodeled coercion.
        if let Expression::CallExpression(c) = e {
            let arg_name =
                c.arguments.first().and_then(|a| a.as_expression()).and_then(expr_path_name).unwrap_or_else(|| "arg".to_string());
            return Some(ClauseValue::Param {
                name: arg_name,
                root: None,
                optional: true,
                default_value: None,
                coercion: Some(format!("unmodeled call `{}` in clause argument", slice_span(self.text, c.span))),
                explicit_zero_sentinel: extra_zero_sentinel,
            });
        }

        // Fallback for an unbound local identifier in clause position
        if let Some(name) = expr_path_name(unwrapped) {
            return Some(ClauseValue::Param {
                name,
                root: None,
                optional: true,
                default_value: None,
                coercion: extra_coercion,
                explicit_zero_sentinel: extra_zero_sentinel,
            });
        }

        None
    }

    fn lower_guard_for_clause(&self, test: &Expression<'_>, clause: &ClauseIr, clause_expr: &Expression<'_>) -> GuardExpr {
        let target = self.guess_guarded_param_in_expr(clause_expr).or_else(|| match &clause.value {
            ClauseValue::Param { name, root, .. } => Some(ParamTarget {
                expr_key: name.clone(),
                member_key: root.clone().map(|r| (r, name.clone())),
                aliases: self.params.get(name).map(|p| p.aliases.clone()).unwrap_or_default(),
            }),
            ClauseValue::Literal(_) => None,
        });
        match target {
            Some(t) => self.lower_guard(test, &t),
            None => GuardExpr::Opaque("guard does not bind a clause parameter".to_string()),
        }
    }

    fn lower_guard(&self, expr: &Expression<'_>, target: &ParamTarget) -> GuardExpr {
        let e = unwrap_expr(expr);
        if target.matches(e) {
            return GuardExpr::Param;
        }
        match e {
            Expression::NumericLiteral(n) => {
                if n.value.fract() == 0.0 && n.value >= (i64::MIN as f64) && n.value <= (i64::MAX as f64) {
                    GuardExpr::Number(n.value as i64)
                } else {
                    GuardExpr::Opaque(format!("non-integer numeric literal `{}`", n.value))
                }
            }
            Expression::StringLiteral(s) => match s.value.as_str() {
                Some(raw) => GuardExpr::Str(raw.to_string()),
                None => GuardExpr::Opaque("non-UTF-8 string literal".to_string()),
            },
            Expression::BooleanLiteral(b) => GuardExpr::Bool(b.value),
            Expression::NullLiteral(_) => GuardExpr::Null,
            Expression::Identifier(id) => {
                if id.name.as_str() == "undefined" {
                    GuardExpr::Undefined
                } else {
                    GuardExpr::OtherIdent(id.name.to_string())
                }
            }
            Expression::UnaryExpression(u) => match u.operator {
                UnaryOperator::Typeof => GuardExpr::TypeOf(Box::new(self.lower_guard(&u.argument, target))),
                UnaryOperator::LogicalNot => GuardExpr::Not(Box::new(self.lower_guard(&u.argument, target))),
                UnaryOperator::Void => GuardExpr::Undefined,
                UnaryOperator::UnaryNegation => {
                    if let Expression::NumericLiteral(n) = unwrap_expr(&u.argument)
                        && n.value.fract() == 0.0
                    {
                        GuardExpr::Number(-(n.value as i64))
                    } else {
                        GuardExpr::Opaque(format!("unmodeled unary negation `{}`", slice_span(self.text, u.span)))
                    }
                }
                UnaryOperator::UnaryPlus => GuardExpr::Opaque(format!("unmodeled unary `+` coercion `{}`", slice_span(self.text, u.span))),
                _ => GuardExpr::Opaque(format!("unmodeled unary operator in `{}`", slice_span(self.text, u.span))),
            },
            Expression::LogicalExpression(l) => {
                let op = match l.operator {
                    LogicalOperator::And => LogicalOp::And,
                    LogicalOperator::Or => LogicalOp::Or,
                    LogicalOperator::Coalesce => LogicalOp::NullishCoalesce,
                };
                GuardExpr::Logical {
                    op,
                    left: Box::new(self.lower_guard(&l.left, target)),
                    right: Box::new(self.lower_guard(&l.right, target)),
                }
            }
            Expression::BinaryExpression(b) => match b.operator {
                BinaryOperator::In => {
                    if let Expression::StringLiteral(k) = unwrap_expr(&b.left)
                        && let Some(key) = k.value.as_str()
                        && target.matches_in_check(key, &b.right)
                    {
                        GuardExpr::ParamPresent
                    } else {
                        GuardExpr::Opaque(format!("unmodeled `in` check `{}`", slice_span(self.text, b.span)))
                    }
                }
                BinaryOperator::Instanceof => {
                    if target.matches(&b.left) {
                        GuardExpr::ObjectPredicate
                    } else {
                        GuardExpr::Opaque(format!("unmodeled `instanceof` check `{}`", slice_span(self.text, b.span)))
                    }
                }
                op => {
                    let cmp = match op {
                        BinaryOperator::StrictEquality => CmpOp::StrictEq,
                        BinaryOperator::StrictInequality => CmpOp::StrictNeq,
                        BinaryOperator::Equality => CmpOp::LooseEq,
                        BinaryOperator::Inequality => CmpOp::LooseNeq,
                        BinaryOperator::GreaterThan => CmpOp::Gt,
                        BinaryOperator::GreaterEqualThan => CmpOp::Ge,
                        BinaryOperator::LessThan => CmpOp::Lt,
                        BinaryOperator::LessEqualThan => CmpOp::Le,
                        _ => return GuardExpr::Opaque(format!("unmodeled binary operator in `{}`", slice_span(self.text, b.span))),
                    };
                    GuardExpr::Binary {
                        op: cmp,
                        left: Box::new(self.lower_guard(&b.left, target)),
                        right: Box::new(self.lower_guard(&b.right, target)),
                    }
                }
            },
            Expression::ConditionalExpression(c) => GuardExpr::Conditional {
                test: Box::new(self.lower_guard(&c.test, target)),
                consequent: Box::new(self.lower_guard(&c.consequent, target)),
                alternate: Box::new(self.lower_guard(&c.alternate, target)),
            },
            Expression::CallExpression(c) => self.lower_guard_call(c, target),
            Expression::StaticMemberExpression(m) => {
                GuardExpr::OtherIdent(format!("{}.{}", expr_path_name(&m.object).unwrap_or_else(|| "?".to_string()), m.property.name))
            }
            _ => GuardExpr::Opaque(format!("unmodeled guard expression `{}`", slice_span(self.text, e.span()))),
        }
    }

    fn lower_guard_call(&self, call: &oxc_ast::ast::CallExpression<'_>, target: &ParamTarget) -> GuardExpr {
        // `Boolean(x)` -> `!!x`
        if let Expression::Identifier(id) = unwrap_expr(&call.callee) {
            if id.name.as_str() == "Boolean"
                && call.arguments.len() == 1
                && let Some(arg) = call.arguments[0].as_expression()
            {
                return GuardExpr::Not(Box::new(GuardExpr::Not(Box::new(self.lower_guard(arg, target)))));
            }
            if id.name.as_str() == "isNaN"
                && call.arguments.len() == 1
                && let Some(arg) = call.arguments[0].as_expression()
            {
                return GuardExpr::IsNaN { global: true, arg: Box::new(self.lower_guard(arg, target)) };
            }
            if id.name.as_str() == "isFinite"
                && call.arguments.len() == 1
                && let Some(arg) = call.arguments[0].as_expression()
            {
                return GuardExpr::IsFiniteNumber(Box::new(self.lower_guard(arg, target)));
            }
        }
        // `Number.isFinite(x)`, `Number.isInteger(x)`, `Number.isSafeInteger(x)`, `Number.isNaN(x)`
        if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
            && let Expression::Identifier(obj) = unwrap_expr(&m.object)
            && obj.name.as_str() == "Number"
            && call.arguments.len() == 1
            && let Some(arg) = call.arguments[0].as_expression()
        {
            match m.property.name.as_str() {
                "isFinite" | "isInteger" | "isSafeInteger" => {
                    return GuardExpr::IsFiniteNumber(Box::new(self.lower_guard(arg, target)));
                }
                "isNaN" => {
                    return GuardExpr::IsNaN { global: false, arg: Box::new(self.lower_guard(arg, target)) };
                }
                _ => {}
            }
        }
        // `Object.hasOwn(obj, 'limit')` (2-arg form)
        if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
            && let Expression::Identifier(obj) = unwrap_expr(&m.object)
            && obj.name.as_str() == "Object"
            && m.property.name.as_str() == "hasOwn"
            && call.arguments.len() == 2
            && let (Some(o), Some(k)) = (call.arguments[0].as_expression(), call.arguments[1].as_expression())
            && let Expression::StringLiteral(s) = unwrap_expr(k)
            && let Some(key) = s.value.as_str()
            && target.matches_in_check(key, o)
        {
            return GuardExpr::ParamPresent;
        }
        // Two-argument class-instance type guard like `is(limit, Placeholder)` where arg[0] is target and arg[1] is a class/constructor identifier (PascalCase).
        if call.arguments.len() == 2
            && let (Some(a0), Some(a1)) = (call.arguments[0].as_expression(), call.arguments[1].as_expression())
            && target.matches(a0)
            && let Expression::Identifier(ctor) = unwrap_expr(a1)
            && ctor.name.as_str().chars().next().is_some_and(|c| c.is_ascii_uppercase())
        {
            return GuardExpr::ObjectPredicate;
        }
        GuardExpr::Opaque(format!("unmodeled guard call `{}`", slice_span(self.text, call.span)))
    }

    fn accumulate_into_builder(&mut self, b: &mut BuilderState, expr: &Expression<'_>, path_guard: &GuardExpr) {
        let e = unwrap_expr(expr);
        b.expr_count += 1;

        // Check if `expr` is a reference to a previously extracted fragment variable.
        if let Expression::Identifier(id) = e {
            if let Some(frag) = self.fragments.get(id.name.as_str()).cloned() {
                self.merge_fragment_into_builder(b, frag, path_guard);
                return;
            }
            if let Some(other_b) = self.builders.get(id.name.as_str()).cloned() {
                if let Some((inner_qb, _d, inner_unk)) = self.finalize_builder(&other_b) {
                    if b.unknown_reason.is_none() {
                        b.unknown_reason = inner_unk;
                    }
                    b.inner_queries.push(inner_qb);
                }
                return;
            }
        }

        // Direct conditional or unconditional clause fragment inline.
        if let Some(frag) = self.try_extract_fragment(e, None, path_guard, e.span()) {
            self.fragment_count += 1;
            self.merge_fragment_into_builder(b, frag, path_guard);
            return;
        }

        // Static SQL tokens in string / template literal / tagged template.
        if let Some(toks) = extract_static_sql_tokens(e) {
            if let Some(inner_sub) = parse_inline_subquery_block(&toks) {
                b.inner_queries.push(inner_sub);
            }
            b.tokens.extend(toks);
        }
    }

    fn merge_fragment_into_builder(&mut self, b: &mut BuilderState, frag: FragmentBinding, path_guard: &GuardExpr) {
        match frag {
            FragmentBinding::Clause(mut c) => {
                c.guard = conjoin_guard(path_guard.clone(), c.guard);
                b.saw_clause = true;
                match c.kind {
                    ClauseKind::Limit => b.limit = Some(*c),
                    ClauseKind::Offset => b.offset = Some(*c),
                }
            }
            FragmentBinding::Query(qb, unk) => {
                if b.unknown_reason.is_none() {
                    b.unknown_reason = unk;
                }
                b.inner_queries.push(*qb);
            }
            FragmentBinding::StaticSql(toks) => {
                b.tokens.extend(toks);
            }
            FragmentBinding::RawSqlHole(reason) => {
                if b.saw_clause {
                    b.raw_hole_after_clause = Some(reason);
                }
            }
            FragmentBinding::UnsupportedClause(reason) => {
                if b.unknown_reason.is_none() {
                    b.unknown_reason = Some(reason);
                }
            }
        }
    }

    fn try_extract_query_assembly(
        &mut self,
        expr: &Expression<'_>,
        path_guard: &GuardExpr,
    ) -> Option<(QueryBlockIr, usize, Option<String>)> {
        let e = unwrap_expr(expr);
        let mut b = BuilderState::default();

        match e {
            Expression::TaggedTemplateExpression(t) => {
                self.collect_template_into_builder(&mut b, &t.quasi, Some(&t.tag), path_guard);
            }
            Expression::TemplateLiteral(t) => {
                self.collect_template_into_builder(&mut b, t, None, path_guard);
            }
            Expression::BinaryExpression(bin) if bin.operator == BinaryOperator::Addition => {
                let mut parts = Vec::new();
                flatten_concat(bin, &mut parts);
                for part in parts {
                    self.accumulate_into_builder(&mut b, part, path_guard);
                }
            }
            Expression::CallExpression(call) => {
                // `sql.join([a, b, limitChunk, offsetChunk])` or `[...].join(' ')`
                if let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
                    && m.property.name.as_str() == "join"
                {
                    if let Expression::ArrayExpression(arr) = unwrap_expr(&m.object) {
                        for elem in &arr.elements {
                            if let Some(el) = elem.as_expression() {
                                self.accumulate_into_builder(&mut b, el, path_guard);
                            }
                        }
                    } else if let Some(first_arg) = call.arguments.first().and_then(|a| a.as_expression())
                        && let Expression::ArrayExpression(arr) = unwrap_expr(first_arg)
                    {
                        for elem in &arr.elements {
                            if let Some(el) = elem.as_expression() {
                                self.accumulate_into_builder(&mut b, el, path_guard);
                            }
                        }
                    } else {
                        return None;
                    }
                } else {
                    return None;
                }
            }
            _ => return None,
        }

        self.finalize_builder(&b)
    }

    fn collect_template_into_builder(
        &mut self,
        b: &mut BuilderState,
        tpl: &oxc_ast::ast::TemplateLiteral<'_>,
        tag: Option<&Expression<'_>>,
        path_guard: &GuardExpr,
    ) {
        let tag_name = tag.and_then(expr_path_name);
        for (idx, quasi) in tpl.quasis.iter().enumerate() {
            let raw = quasi.value.raw.as_str();
            let toks = lex_sql(raw);
            if let Some(inner_sub) = parse_inline_subquery_block(&toks) {
                b.inner_queries.push(inner_sub);
            }
            // Check for inline literal `LIMIT N` / `OFFSET N` directly in the top-level quasi (outside parens).
            for (kind, lit) in top_level_literal_clauses(&toks) {
                let c = ClauseIr {
                    kind,
                    guard: GuardExpr::Bool(true),
                    value: ClauseValue::Literal(lit),
                    site: make_site(self.path, self.text, self.lines, quasi.span, "literal clause"),
                    guard_excerpt: "unconditional".to_string(),
                    fragment_var: None,
                    tag_name: tag_name.clone(),
                };
                match kind {
                    ClauseKind::Limit if b.limit.is_none() => {
                        b.saw_clause = true;
                        b.limit = Some(c);
                    }
                    ClauseKind::Offset if b.offset.is_none() => {
                        b.saw_clause = true;
                        b.offset = Some(c);
                    }
                    _ => {}
                }
            }
            // Detect unsupported syntax like `TOP` or `FETCH FIRST` directly in quasis.
            if let Some(unsup) = detect_unsupported_tokens(&toks)
                && b.unknown_reason.is_none()
            {
                b.unknown_reason = Some(unsup);
            }
            b.tokens.extend(toks.iter().cloned());

            if let Some(expr) = tpl.expressions.get(idx) {
                // Check for two-argument MySQL `LIMIT ${offset}, ${limit}`
                if matches!(toks.last(), Some(SqlTok::Limit)) {
                    let next_quasi = tpl.quasis.get(idx + 1).map_or("", |q| q.value.raw.as_str().trim());
                    if next_quasi == "," && idx + 1 < tpl.expressions.len() {
                        b.unknown_reason =
                            Some("two-argument `LIMIT offset, count` syntax is outside the single-argument prover scope".to_string());
                        b.saw_clause = true;
                        continue;
                    }
                    if let Some(val) = self.clause_value_from_expr(expr, tag_name.as_deref(), None, false) {
                        b.saw_clause = true;
                        b.limit = Some(ClauseIr {
                            kind: ClauseKind::Limit,
                            guard: path_guard.clone(),
                            value: val,
                            site: make_site(self.path, self.text, self.lines, expr.span(), "inline LIMIT clause"),
                            guard_excerpt: "unconditional".to_string(),
                            fragment_var: None,
                            tag_name: tag_name.clone(),
                        });
                        continue;
                    }
                } else if matches!(toks.last(), Some(SqlTok::Offset))
                    && let Some(val) = self.clause_value_from_expr(expr, tag_name.as_deref(), None, false)
                {
                    b.saw_clause = true;
                    b.offset = Some(ClauseIr {
                        kind: ClauseKind::Offset,
                        guard: path_guard.clone(),
                        value: val,
                        site: make_site(self.path, self.text, self.lines, expr.span(), "inline OFFSET clause"),
                        guard_excerpt: "unconditional".to_string(),
                        fragment_var: None,
                        tag_name: tag_name.clone(),
                    });
                    continue;
                }
                self.accumulate_into_builder(b, expr, path_guard);
            }
        }
    }

    fn finalize_builder(&self, b: &BuilderState) -> Option<(QueryBlockIr, usize, Option<String>)> {
        let has_select = b.tokens.contains(&SqlTok::Select);
        let top_setop = classify_top_level_setop(&b.tokens);
        let has_clause = b.limit.is_some() || b.offset.is_some();

        let kind = match top_setop {
            Some(TopSetOp::UnionAll) => QueryBlockKind::CompoundUnionAll,
            Some(TopSetOp::Other(name)) => QueryBlockKind::UnsupportedSetOp(name),
            None if has_select => QueryBlockKind::SimpleSelect,
            None if has_clause && b.expr_count >= 4 => {
                // Compound set-operation query assembly without top-level `SELECT`, e.g.
                // `sql`${left}${op}${right}${orderBy}${limitChunk}${offsetChunk}``
                if let Some(ref distinct) = self.fn_mentions_distinct_setop {
                    QueryBlockKind::UnsupportedSetOp(distinct.clone())
                } else {
                    QueryBlockKind::CompoundUnionAll
                }
            }
            None if has_clause && b.inner_queries.len() >= 2 => {
                if let Some(ref distinct) = self.fn_mentions_distinct_setop {
                    QueryBlockKind::UnsupportedSetOp(distinct.clone())
                } else {
                    QueryBlockKind::CompoundUnionAll
                }
            }
            _ => {
                if b.unknown_reason.is_some() && (has_select || self.fn_mentions_union_all) {
                    QueryBlockKind::SimpleSelect
                } else {
                    return None;
                }
            }
        };

        let mut unknown = b.unknown_reason.clone().or_else(|| b.raw_hole_after_clause.clone());
        if let QueryBlockKind::UnsupportedSetOp(ref op) = kind
            && unknown.is_none()
        {
            unknown = Some(format!("unsupported set operation `{op}` (first release models simple SELECT and UNION ALL only)"));
        }

        let (inner, left, right) = match kind {
            QueryBlockKind::CompoundUnionAll => {
                let mut it = b.inner_queries.iter().cloned();
                let l = it.next().map(Box::new);
                let r = it.next().map(Box::new);
                (None, l, r)
            }
            _ => (b.inner_queries.first().cloned().map(Box::new), None, None),
        };

        let block = QueryBlockIr { kind, limit: b.limit.clone(), offset: b.offset.clone(), inner, left, right };
        let depth = block_depth(&block);
        Some((block, depth, unknown))
    }
}

fn block_depth(block: &QueryBlockIr) -> usize {
    let child = block
        .inner
        .as_deref()
        .map_or(0, block_depth)
        .max(block.left.as_deref().map_or(0, block_depth))
        .max(block.right.as_deref().map_or(0, block_depth));
    1 + child
}

#[derive(Debug, Clone)]
struct ParamTarget {
    expr_key: String,
    member_key: Option<(String, String)>,
    aliases: BTreeSet<String>,
}

impl ParamTarget {
    fn matches(&self, expr: &Expression<'_>) -> bool {
        let e = unwrap_expr(expr);
        if let Some(p) = expr_path_name(e) {
            if p == self.expr_key || self.aliases.contains(&p) {
                return true;
            }
            if let Some((base, prop)) = &self.member_key
                && p == format!("{base}.{prop}")
            {
                return true;
            }
        }
        false
    }

    fn matches_in_check(&self, key: &str, obj: &Expression<'_>) -> bool {
        let Some((base, prop)) = &self.member_key else {
            return key == self.expr_key;
        };
        if key != prop {
            return false;
        }
        expr_path_name(unwrap_expr(obj)).is_some_and(|o| o == *base || base == "<destructured>")
    }
}

// ---------------------------------------------------------------------------
// SQL lexical helper & AST utilities
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum SqlTok {
    Select,
    From,
    Limit,
    Offset,
    Union,
    All,
    Intersect,
    Except,
    Fetch,
    First,
    Next,
    Top,
    LParen,
    RParen,
    Number(i64),
    Word,
}

fn lex_sql(raw: &str) -> Vec<SqlTok> {
    let mut toks = Vec::new();
    let bytes = raw.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        // Skip SQL line comment `-- ...`
        if b == b'-' && i + 1 < bytes.len() && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Skip SQL block comment `/* ... */`
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                i += 1;
            }
            i = (i + 2).min(bytes.len());
            continue;
        }
        if b == b'(' {
            toks.push(SqlTok::LParen);
            i += 1;
            continue;
        }
        if b == b')' {
            toks.push(SqlTok::RParen);
            i += 1;
            continue;
        }
        if b.is_ascii_digit() {
            let start = i;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            if let Ok(n) = raw[start..i].parse::<i64>() {
                toks.push(SqlTok::Number(n));
            }
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let word = &raw[start..i];
            let tok = match word.to_ascii_lowercase().as_str() {
                "select" => SqlTok::Select,
                "from" => SqlTok::From,
                "limit" => SqlTok::Limit,
                "offset" => SqlTok::Offset,
                "union" => SqlTok::Union,
                "all" => SqlTok::All,
                "intersect" => SqlTok::Intersect,
                "except" => SqlTok::Except,
                "fetch" => SqlTok::Fetch,
                "first" => SqlTok::First,
                "next" => SqlTok::Next,
                "top" => SqlTok::Top,
                _ => SqlTok::Word,
            };
            toks.push(tok);
            continue;
        }
        i += 1;
    }
    toks
}

enum TopSetOp {
    UnionAll,
    Other(String),
}

fn classify_top_level_setop(toks: &[SqlTok]) -> Option<TopSetOp> {
    let mut depth = 0usize;
    let mut i = 0;
    while i < toks.len() {
        match toks[i] {
            SqlTok::LParen => depth += 1,
            SqlTok::RParen => depth = depth.saturating_sub(1),
            SqlTok::Union if depth == 0 => {
                if matches!(toks.get(i + 1), Some(SqlTok::All)) {
                    return Some(TopSetOp::UnionAll);
                }
                return Some(TopSetOp::Other("UNION".to_string()));
            }
            SqlTok::Intersect if depth == 0 => return Some(TopSetOp::Other("INTERSECT".to_string())),
            SqlTok::Except if depth == 0 => return Some(TopSetOp::Other("EXCEPT".to_string())),
            _ => {}
        }
        i += 1;
    }
    None
}

fn top_level_literal_clauses(toks: &[SqlTok]) -> Vec<(ClauseKind, i64)> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    for i in 0..toks.len() {
        match toks[i] {
            SqlTok::LParen => depth += 1,
            SqlTok::RParen => depth = depth.saturating_sub(1),
            SqlTok::Limit if depth == 0 => {
                if let Some(SqlTok::Number(n)) = toks.get(i + 1) {
                    out.push((ClauseKind::Limit, *n));
                }
            }
            SqlTok::Offset if depth == 0 => {
                if let Some(SqlTok::Number(n)) = toks.get(i + 1) {
                    out.push((ClauseKind::Offset, *n));
                }
            }
            _ => {}
        }
    }
    out
}

/// Parses an inline parenthesized subquery like `FROM (SELECT * FROM items LIMIT 0)`.
fn parse_inline_subquery_block(toks: &[SqlTok]) -> Option<QueryBlockIr> {
    let mut i = 0;
    while i < toks.len() {
        if toks[i] == SqlTok::LParen && matches!(toks.get(i + 1), Some(SqlTok::Select)) {
            let start = i + 1;
            let mut depth = 1usize;
            let mut j = start;
            while j < toks.len() && depth > 0 {
                match toks[j] {
                    SqlTok::LParen => depth += 1,
                    SqlTok::RParen => depth -= 1,
                    _ => {}
                }
                if depth > 0 {
                    j += 1;
                }
            }
            if depth == 0 {
                let inner_slice = &toks[start..j];
                let mut limit = None;
                let mut offset = None;
                for (kind, n) in top_level_literal_clauses(inner_slice) {
                    let c = ClauseIr {
                        kind,
                        guard: GuardExpr::Bool(true),
                        value: ClauseValue::Literal(n),
                        site: LimitSite {
                            path: String::new(),
                            line: 0,
                            column: 0,
                            label: format!("inner literal {} {}", kind.keyword(), n),
                            excerpt: format!("{} {n}", kind.keyword()),
                        },
                        guard_excerpt: "unconditional".to_string(),
                        fragment_var: None,
                        tag_name: None,
                    };
                    match kind {
                        ClauseKind::Limit => limit = Some(c),
                        ClauseKind::Offset => offset = Some(c),
                    }
                }
                let nested = parse_inline_subquery_block(inner_slice).map(Box::new);
                let kind = match classify_top_level_setop(inner_slice) {
                    Some(TopSetOp::UnionAll) => QueryBlockKind::CompoundUnionAll,
                    Some(TopSetOp::Other(op)) => QueryBlockKind::UnsupportedSetOp(op),
                    None => QueryBlockKind::SimpleSelect,
                };
                return Some(QueryBlockIr { kind, limit, offset, inner: nested, left: None, right: None });
            }
        }
        i += 1;
    }
    None
}

fn detect_unsupported_tokens(toks: &[SqlTok]) -> Option<String> {
    for pair in toks.windows(2) {
        if pair[0] == SqlTok::Fetch && matches!(pair[1], SqlTok::First | SqlTok::Next) {
            return Some("unsupported SQL pagination syntax `FETCH FIRST/NEXT` (outside LIMIT/OFFSET scope)".to_string());
        }
        if pair[0] == SqlTok::Select && pair[1] == SqlTok::Top {
            return Some("unsupported SQL pagination syntax `SELECT TOP` (outside LIMIT/OFFSET scope)".to_string());
        }
    }
    None
}

fn detect_unsupported_clause(expr: &Expression<'_>) -> Option<String> {
    let toks = match unwrap_expr(expr) {
        Expression::TaggedTemplateExpression(t) => {
            let joined: String = t.quasi.quasis.iter().map(|q| q.value.raw.as_str()).collect::<Vec<_>>().join(" ");
            lex_sql(&joined)
        }
        Expression::TemplateLiteral(t) => {
            let joined: String = t.quasis.iter().map(|q| q.value.raw.as_str()).collect::<Vec<_>>().join(" ");
            lex_sql(&joined)
        }
        Expression::StringLiteral(s) => lex_sql(s.value.as_str()?),
        _ => return None,
    };
    detect_unsupported_tokens(&toks)
}

fn extract_static_sql_tokens(expr: &Expression<'_>) -> Option<Vec<SqlTok>> {
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => Some(lex_sql(s.value.as_str()?)),
        Expression::TemplateLiteral(t) if t.expressions.is_empty() => {
            let raw = t.quasis.first().map_or("", |q| q.value.raw.as_str());
            Some(lex_sql(raw))
        }
        Expression::TaggedTemplateExpression(t) if t.quasi.expressions.is_empty() => {
            let raw = t.quasi.quasis.first().map_or("", |q| q.value.raw.as_str());
            Some(lex_sql(raw))
        }
        _ => None,
    }
}

fn detect_coercion<'a>(expr: &'a Expression<'a>) -> Option<(String, &'a Expression<'a>)> {
    let e = unwrap_expr(expr);
    match e {
        Expression::CallExpression(c) => {
            if let Expression::Identifier(id) = unwrap_expr(&c.callee)
                && matches!(id.name.as_str(), "Number" | "parseInt" | "parseFloat" | "BigInt" | "String" | "Boolean")
                && let Some(arg) = c.arguments.first().and_then(|a| a.as_expression())
            {
                return Some((format!("`{}(...)` coercion", id.name), arg));
            }
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee)
                && let Expression::Identifier(obj) = unwrap_expr(&m.object)
                && obj.name.as_str() == "Math"
                && let Some(arg) = c.arguments.first().and_then(|a| a.as_expression())
            {
                return Some((format!("`Math.{}(...)` coercion", m.property.name), arg));
            }
            None
        }
        Expression::UnaryExpression(u) if matches!(u.operator, UnaryOperator::UnaryPlus | UnaryOperator::BitwiseNot) => {
            Some(("unary numeric/bitwise coercion".to_string(), &u.argument))
        }
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::BitwiseOR | BinaryOperator::ShiftRight) => {
            Some(("bitwise numeric coercion".to_string(), &b.left))
        }
        _ => None,
    }
}

fn unwrap_param_wrapper<'a>(expr: &'a Expression<'a>, tag_name: Option<&str>) -> &'a Expression<'a> {
    let e = unwrap_expr(expr);
    match e {
        Expression::NewExpression(n) if n.arguments.len() == 1 => n.arguments[0].as_expression().map_or(e, unwrap_expr),
        Expression::CallExpression(c) if c.arguments.len() == 1 => {
            if let Expression::StaticMemberExpression(m) = unwrap_expr(&c.callee)
                && m.property.name.as_str() == "param"
                && tag_name.is_some_and(|t| expr_path_name(&m.object).as_deref() == Some(t))
            {
                return c.arguments[0].as_expression().map_or(e, unwrap_expr);
            }
            e
        }
        _ => e,
    }
}

fn extract_joined_builder_var(expr: &Expression<'_>) -> Option<String> {
    let e = unwrap_expr(expr);
    if let Expression::Identifier(id) = e {
        return Some(id.name.to_string());
    }
    if let Expression::CallExpression(call) = e
        && let Expression::StaticMemberExpression(m) = unwrap_expr(&call.callee)
        && m.property.name.as_str() == "join"
    {
        if let Expression::Identifier(obj) = unwrap_expr(&m.object) {
            return Some(obj.name.to_string());
        }
        if let Some(arg) = call.arguments.first().and_then(|a| a.as_expression())
            && let Expression::Identifier(id) = unwrap_expr(arg)
        {
            return Some(id.name.to_string());
        }
    }
    None
}

fn branch_clears_or_returns(stmt: &Statement<'_>, var_name: &str) -> bool {
    match stmt {
        Statement::ReturnStatement(_) => true,
        Statement::ExpressionStatement(es) => {
            if let Expression::AssignmentExpression(a) = unwrap_expr(&es.expression)
                && let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
                && id.name.as_str() == var_name
                && is_nullish_lit(&a.right)
            {
                return true;
            }
            false
        }
        Statement::BlockStatement(b) => b.body.iter().any(|s| branch_clears_or_returns(s, var_name)),
        _ => false,
    }
}

fn flatten_concat<'a>(bin: &'a oxc_ast::ast::BinaryExpression<'a>, out: &mut Vec<&'a Expression<'a>>) {
    let left = unwrap_expr(&bin.left);
    if let Expression::BinaryExpression(lb) = left
        && lb.operator == BinaryOperator::Addition
    {
        flatten_concat(lb, out);
    } else {
        out.push(left);
    }
    let right = unwrap_expr(&bin.right);
    if let Expression::BinaryExpression(rb) = right
        && rb.operator == BinaryOperator::Addition
    {
        flatten_concat(rb, out);
    } else {
        out.push(right);
    }
}

fn conjoin_guard(a: GuardExpr, b: GuardExpr) -> GuardExpr {
    if a == GuardExpr::Bool(true) || a == b {
        return b;
    }
    if b == GuardExpr::Bool(true) {
        return a;
    }
    GuardExpr::Logical { op: LogicalOp::And, left: Box::new(a), right: Box::new(b) }
}

fn ts_type_allows_absent(ty: &TSType<'_>) -> bool {
    match ty {
        TSType::TSUndefinedKeyword(_) | TSType::TSNullKeyword(_) | TSType::TSAnyKeyword(_) | TSType::TSUnknownKeyword(_) => true,
        TSType::TSUnionType(u) => u.types.iter().any(ts_type_allows_absent),
        TSType::TSParenthesizedType(p) => ts_type_allows_absent(&p.type_annotation),
        TSType::TSNumberKeyword(_) => false,
        _ => true,
    }
}

fn eval_const_int(expr: &Expression<'_>) -> Option<i64> {
    match unwrap_expr(expr) {
        Expression::NumericLiteral(n) if n.value.fract() == 0.0 && n.value >= (i64::MIN as f64) && n.value <= (i64::MAX as f64) => {
            Some(n.value as i64)
        }
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::UnaryNegation => eval_const_int(&u.argument).map(|v| -v),
        _ => None,
    }
}

fn expr_path_name(expr: &Expression<'_>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => Some(id.name.to_string()),
        Expression::ThisExpression(_) => Some("this".to_string()),
        Expression::StaticMemberExpression(m) => {
            let base = expr_path_name(&m.object)?;
            Some(format!("{base}.{}", m.property.name))
        }
        _ => None,
    }
}

fn expr_matches_var(expr: &Expression<'_>, name: &str) -> bool {
    matches!(unwrap_expr(expr), Expression::Identifier(id) if id.name.as_str() == name)
}

fn is_nullish_lit(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::NullLiteral(_) => true,
        Expression::Identifier(id) => id.name.as_str() == "undefined",
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::Void => true,
        _ => false,
    }
}

fn is_empty_sql_expr(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => s.value.as_str().is_some_and(|raw| raw.trim().is_empty()),
        Expression::TemplateLiteral(t) => t.expressions.is_empty() && t.quasis.iter().all(|q| q.value.raw.trim().is_empty()),
        Expression::TaggedTemplateExpression(t) => {
            t.quasi.expressions.is_empty() && t.quasi.quasis.iter().all(|q| q.value.raw.trim().is_empty())
        }
        Expression::CallExpression(c) => {
            c.arguments.is_empty()
                && matches!(unwrap_expr(&c.callee), Expression::StaticMemberExpression(m) if m.property.name.as_str() == "empty")
        }
        _ => false,
    }
}

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(a) => expr = &a.expression,
            Expression::TSSatisfiesExpression(s) => expr = &s.expression,
            Expression::TSNonNullExpression(n) => expr = &n.expression,
            Expression::TSTypeAssertion(t) => expr = &t.expression,
            _ => return expr,
        }
    }
}

fn digest_text(text: &str) -> String {
    format!("xxh3:{:016x}", xxhash_rust::xxh3::xxh3_64(text.as_bytes()))
}

fn slice_span(text: &str, span: Span) -> String {
    let raw = text.get(span.start as usize..span.end as usize).unwrap_or("");
    compact_excerpt(raw, 120)
}

fn make_site(path: &str, text: &str, lines: &LineIndex<'_>, span: Span, label: &str) -> LimitSite {
    let loc = lines.span(span.start, span.end);
    let raw = text.get(span.start as usize..span.end as usize).unwrap_or("");
    LimitSite { path: path.to_string(), line: loc.line, column: loc.column, label: label.to_string(), excerpt: compact_excerpt(raw, 180) }
}

fn compact_excerpt(raw: &str, max_chars: usize) -> String {
    let collapsed = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if collapsed.chars().count() <= max_chars {
        return collapsed;
    }
    let mut out: String = collapsed.chars().take(max_chars.saturating_sub(1)).collect();
    out.push('…');
    out
}
