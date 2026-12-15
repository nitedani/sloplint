//! Front-end Oxc AST extractor for `dst-elapsed-time-drift`: extracts zoned date-time arithmetic
//! routines, distinguishes UTC-epoch vs projected wall-clock `Date` mutation wrappers, recovers
//! inverse disambiguation semantics and exact integer unit multipliers, and records soundness
//! blockers (`Unknown`) for unmodeled calendars, formatter fallbacks, fractional clipping,
//! month-end normalization, multi-transition loops, or unresolved temporal intent.

use crate::front::local::LineIndex;
use crate::model::{FileKind, Program};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentTarget, BinaryOperator, BindingPattern, ClassElement, Declaration, ExportDefaultDeclarationKind,
    Expression, FormalParameters, FunctionBody, LogicalOperator, MemberExpression, ObjectPropertyKind, PropertyKey, Statement,
    UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::{SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_CUTS_PER_OP: usize = 64;
pub const MAX_INTERVAL_CELLS: usize = 8_192;

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElapsedSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ElapsedUnit {
    Milliseconds,
    Seconds,
    Minutes,
    Hours,
}

impl ElapsedUnit {
    pub const ALL: [Self; 4] = [Self::Milliseconds, Self::Seconds, Self::Minutes, Self::Hours];

    pub const fn index(self) -> usize {
        match self {
            Self::Milliseconds => 0,
            Self::Seconds => 1,
            Self::Minutes => 2,
            Self::Hours => 3,
        }
    }

    pub const fn canonical_ms(self) -> i64 {
        match self {
            Self::Milliseconds => 1,
            Self::Seconds => 1_000,
            Self::Minutes => 60_000,
            Self::Hours => 3_600_000,
        }
    }

    pub const fn label(self) -> &'static str {
        match self {
            Self::Milliseconds => "milliseconds",
            Self::Seconds => "seconds",
            Self::Minutes => "minutes",
            Self::Hours => "hours",
        }
    }

    pub const fn short_label(self) -> &'static str {
        match self {
            Self::Milliseconds => "ms",
            Self::Seconds => "s",
            Self::Minutes => "min",
            Self::Hours => "h",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DisambiguationMode {
    Compatible,
    Earlier,
    Later,
    Reject,
}

impl DisambiguationMode {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Compatible => "compatible",
            Self::Earlier => "earlier",
            Self::Later => "later",
            Self::Reject => "reject",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ElapsedPlacement {
    /// Elapsed units execute inside the projected wall-clock wrapper alongside calendar parts:
    /// `inverse(W(t) + s + days * DAY)`.
    ProjectedWall,
    /// Elapsed units execute on UTC epoch first, returning immediately when no calendar part is
    /// present, otherwise projecting `t + s` onto wall clock for calendar parts.
    EpochThenConditionalWall,
    /// Elapsed units execute on UTC epoch first, then always run through the projected wall-clock
    /// wrapper even when no calendar part is present (corrupting instants inside repeated hours).
    EpochThenUnconditionalWall,
    /// Elapsed units execute directly on UTC epoch with no wall-clock wrapper.
    EpochOnly,
}

impl ElapsedPlacement {
    pub const fn label(self) -> &'static str {
        match self {
            Self::ProjectedWall => "projected-wall",
            Self::EpochThenConditionalWall => "epoch-then-conditional-wall",
            Self::EpochThenUnconditionalWall => "epoch-then-unconditional-wall",
            Self::EpochOnly => "epoch-only",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnitMultiplierIr {
    pub unit: ElapsedUnit,
    /// Extracted integer millisecond multiplier per unit (`None` if absent or non-constant).
    pub multiplier_ms: Option<i64>,
    /// True when this unit is applied inside a projected wall-clock wrapper rather than on UTC epoch.
    pub on_wall: bool,
    /// True when the source clips or rounds the elapsed amount before scaling.
    pub has_fractional_clipping: bool,
    pub site: Option<ElapsedSite>,
}

impl UnitMultiplierIr {
    fn absent(unit: ElapsedUnit) -> Self {
        Self { unit, multiplier_ms: None, on_wall: false, has_fractional_clipping: false, site: None }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElapsedArithmeticIr {
    pub path: String,
    pub source_digest: String,
    pub fn_name: String,
    pub site: ElapsedSite,
    pub elapsed_wrapper_site: Option<ElapsedSite>,
    pub wall_wrapper_site: Option<ElapsedSite>,
    pub projection_site: Option<ElapsedSite>,
    pub inverse_site: Option<ElapsedSite>,
    pub early_return_site: Option<ElapsedSite>,
    pub placement: ElapsedPlacement,
    pub disambiguation: DisambiguationMode,
    /// Sign of the arithmetic operation (`+1` for addition, `-1` for pure subtraction).
    pub direction: i64,
    pub units: [UnitMultiplierIr; 4],
    pub handles_days: bool,
    pub day_site: Option<ElapsedSite>,
    pub has_weeks: bool,
    pub has_months: bool,
    pub has_years: bool,
    pub unknown_reasons: Vec<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ElapsedProgramIr {
    pub operations: Vec<ElapsedArithmeticIr>,
}

/// Extracts all zoned date-time elapsed arithmetic operations from `program` deterministically.
pub fn extract_program(program: &Program) -> ElapsedProgramIr {
    let mut operations = Vec::new();
    for file in &program.files {
        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        if !looks_like_zoned_date_arithmetic_candidate(text) {
            continue;
        }
        operations.extend(extract_file(file.path.as_str(), text));
    }
    operations.sort_by(|a, b| {
        a.path
            .cmp(&b.path)
            .then_with(|| a.site.line.cmp(&b.site.line))
            .then_with(|| a.site.column.cmp(&b.site.column))
            .then_with(|| a.fn_name.cmp(&b.fn_name))
    });
    ElapsedProgramIr { operations }
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn looks_like_zoned_date_arithmetic_candidate(text: &str) -> bool {
    let has_date_setter = text.contains("setTime")
        || text.contains("setUTCMilliseconds")
        || text.contains("setUTCSeconds")
        || text.contains("setUTCMinutes")
        || text.contains("setUTCHours")
        || text.contains("setUTCDate");
    let has_date_context = text.contains("new Date")
        || text.contains("DateTimeFormat")
        || text.contains("formatToParts")
        || text.contains("setUTCDate")
        || text.contains("setUTCFullYear")
        || text.contains("disambiguation");
    has_date_setter && has_date_context
}

fn digest_text(text: &str) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    format!("fnv1a:{hash:016x}")
}

fn make_site(path: &str, text: &str, lines: &LineIndex<'_>, span: Span, label: impl Into<String>) -> ElapsedSite {
    let sp = lines.span(span.start, span.end);
    let raw = text.get(span.start as usize..span.end as usize).unwrap_or("");
    ElapsedSite { path: path.to_string(), line: sp.line, column: sp.column, label: label.into(), excerpt: trim_excerpt(raw, 200) }
}

fn trim_excerpt(raw: &str, max_chars: usize) -> String {
    let collapsed = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if collapsed.chars().count() <= max_chars {
        return collapsed;
    }
    let mut out: String = collapsed.chars().take(max_chars.saturating_sub(1)).collect();
    out.push('…');
    out
}

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(t) => expr = &t.expression,
            Expression::TSTypeAssertion(t) => expr = &t.expression,
            Expression::TSNonNullExpression(t) => expr = &t.expression,
            Expression::TSSatisfiesExpression(t) => expr = &t.expression,
            Expression::TSInstantiationExpression(t) => expr = &t.expression,
            _ => return expr,
        }
    }
}

fn binding_ident(pat: &BindingPattern<'_>) -> Option<String> {
    match pat {
        BindingPattern::BindingIdentifier(id) => Some(id.name.as_str().to_string()),
        BindingPattern::AssignmentPattern(a) => binding_ident(&a.left),
        _ => None,
    }
}

fn expr_ident<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => Some(id.name.as_str()),
        _ => None,
    }
}

fn member_prop_name<'a>(member: &'a MemberExpression<'a>) -> Option<&'a str> {
    match member {
        MemberExpression::StaticMemberExpression(s) => Some(s.property.name.as_str()),
        MemberExpression::ComputedMemberExpression(c) => match unwrap_expr(&c.expression) {
            Expression::StringLiteral(lit) => lit.value.as_str(),
            _ => None,
        },
        MemberExpression::PrivateFieldExpression(p) => Some(p.field.name.as_str()),
    }
}

fn member_object<'a>(member: &'a MemberExpression<'a>) -> &'a Expression<'a> {
    match member {
        MemberExpression::StaticMemberExpression(s) => &s.object,
        MemberExpression::ComputedMemberExpression(c) => &c.object,
        MemberExpression::PrivateFieldExpression(p) => &p.object,
    }
}

fn property_key_name<'a>(key: &'a PropertyKey<'a>) -> Option<&'a str> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str()),
        PropertyKey::StringLiteral(lit) => lit.value.as_str(),
        _ => None,
    }
}

fn callee_name<'a>(expr: &'a Expression<'a>) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => Some(id.name.as_str().to_string()),
        Expression::StaticMemberExpression(s) => {
            if matches!(unwrap_expr(&s.object), Expression::ThisExpression(_)) {
                Some(s.property.name.as_str().to_string())
            } else {
                Some(format!("{}.{}", callee_name(&s.object)?, s.property.name.as_str()))
            }
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Collected Callable Definitions
// ---------------------------------------------------------------------------

enum CallableBody<'a> {
    Block(&'a [Statement<'a>]),
    Expr(&'a Expression<'a>),
}

struct CallableDef<'a> {
    name: String,
    span: Span,
    params: Vec<String>,
    body: CallableBody<'a>,
}

impl<'a> CallableDef<'a> {
    fn from_function_body(name: String, span: Span, params: &FormalParameters<'a>, body: Option<&'a FunctionBody<'a>>) -> Option<Self> {
        let body = body?;
        let names = params.items.iter().filter_map(|p| binding_ident(&p.pattern)).collect();
        Some(Self { name, span, params: names, body: CallableBody::Block(&body.statements) })
    }

    fn from_arrow(name: String, span: Span, arrow: &'a oxc_ast::ast::ArrowFunctionExpression<'a>) -> Self {
        let names = arrow.params.items.iter().filter_map(|p| binding_ident(&p.pattern)).collect();
        let body = match &arrow.body {
            ArrowFunctionBody::FunctionBody(fb) => CallableBody::Block(&fb.statements),
            other => match other.as_expression() {
                Some(expr) => CallableBody::Expr(expr),
                None => CallableBody::Block(&[]),
            },
        };
        Self { name, span, params: names, body }
    }
}

fn extract_callable_from_expr<'a>(name: String, span: Span, expr: &'a Expression<'a>) -> Option<CallableDef<'a>> {
    match unwrap_expr(expr) {
        Expression::ArrowFunctionExpression(arrow) => Some(CallableDef::from_arrow(name, span, arrow)),
        Expression::FunctionExpression(f) => CallableDef::from_function_body(name, span, &f.params, f.body.as_deref()),
        Expression::CallExpression(call) => {
            // Unwrap curried/dual wrappers like `dual(2, (self, parts) => ...)` without naming them.
            for arg in call.arguments.iter().rev() {
                if let Some(arg_expr) = arg.as_expression() {
                    match unwrap_expr(arg_expr) {
                        Expression::ArrowFunctionExpression(arrow) => {
                            return Some(CallableDef::from_arrow(name, span, arrow));
                        }
                        Expression::FunctionExpression(f) => {
                            return CallableDef::from_function_body(name, span, &f.params, f.body.as_deref());
                        }
                        _ => {}
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn eval_const_int(expr: &Expression<'_>, consts: &BTreeMap<String, i64>) -> Option<i64> {
    match unwrap_expr(expr) {
        Expression::NumericLiteral(n) => {
            if n.value.is_finite() && n.value.fract() == 0.0 {
                Some(n.value as i64)
            } else {
                None
            }
        }
        Expression::Identifier(id) => consts.get(id.name.as_str()).copied(),
        Expression::UnaryExpression(u) => {
            let v = eval_const_int(&u.argument, consts)?;
            match u.operator {
                UnaryOperator::UnaryPlus => Some(v),
                UnaryOperator::UnaryNegation => v.checked_neg(),
                _ => None,
            }
        }
        Expression::BinaryExpression(b) => {
            let l = eval_const_int(&b.left, consts)?;
            let r = eval_const_int(&b.right, consts)?;
            match b.operator {
                BinaryOperator::Addition => l.checked_add(r),
                BinaryOperator::Subtraction => l.checked_sub(r),
                BinaryOperator::Multiplication => l.checked_mul(r),
                BinaryOperator::Division if r != 0 && l % r == 0 => l.checked_div(r),
                _ => None,
            }
        }
        _ => None,
    }
}

fn collect_module_items<'a>(
    stmts: &'a [Statement<'a>],
    callables: &mut Vec<CallableDef<'a>>,
    consts: &mut BTreeMap<String, i64>,
    imported: &mut BTreeSet<String>,
    aliases: &mut BTreeMap<String, String>,
) {
    for stmt in stmts {
        match stmt {
            Statement::ImportDeclaration(imp) => {
                if let Some(specs) = &imp.specifiers {
                    for spec in specs {
                        match spec {
                            oxc_ast::ast::ImportDeclarationSpecifier::ImportSpecifier(s) => {
                                imported.insert(s.local.name.as_str().to_string());
                            }
                            oxc_ast::ast::ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                                imported.insert(s.local.name.as_str().to_string());
                            }
                            oxc_ast::ast::ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => {
                                imported.insert(s.local.name.as_str().to_string());
                            }
                        }
                    }
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && let Some(def) = CallableDef::from_function_body(id.name.as_str().to_string(), f.span, &f.params, f.body.as_deref())
                {
                    callables.push(def);
                }
            }
            Statement::VariableDeclaration(vd) => {
                collect_var_decl(vd, callables, consts, aliases);
            }
            Statement::ClassDeclaration(cls) => {
                collect_class_methods(cls, callables);
            }
            Statement::ExportDeclaration(exp) => {
                collect_declaration(&exp.declaration, callables, consts, aliases);
            }
            Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
                ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                    let name = f.id.as_ref().map_or_else(|| "default".to_string(), |id| id.name.as_str().to_string());
                    if let Some(def) = CallableDef::from_function_body(name, f.span, &f.params, f.body.as_deref()) {
                        callables.push(def);
                    }
                }
                ExportDefaultDeclarationKind::ClassDeclaration(cls) => {
                    collect_class_methods(cls, callables);
                }
                other => {
                    if let Some(expr) = other.as_expression()
                        && let Some(def) = extract_callable_from_expr("default".to_string(), exp.span, expr)
                    {
                        callables.push(def);
                    }
                }
            },
            _ => {}
        }
    }
}

fn collect_declaration<'a>(
    decl: &'a Declaration<'a>,
    callables: &mut Vec<CallableDef<'a>>,
    consts: &mut BTreeMap<String, i64>,
    aliases: &mut BTreeMap<String, String>,
) {
    match decl {
        Declaration::FunctionDeclaration(f) => {
            if let Some(id) = &f.id
                && let Some(def) = CallableDef::from_function_body(id.name.as_str().to_string(), f.span, &f.params, f.body.as_deref())
            {
                callables.push(def);
            }
        }
        Declaration::VariableDeclaration(vd) => collect_var_decl(vd, callables, consts, aliases),
        Declaration::ClassDeclaration(cls) => collect_class_methods(cls, callables),
        _ => {}
    }
}

fn collect_var_decl<'a>(
    vd: &'a VariableDeclaration<'a>,
    callables: &mut Vec<CallableDef<'a>>,
    consts: &mut BTreeMap<String, i64>,
    aliases: &mut BTreeMap<String, String>,
) {
    for d in &vd.declarations {
        let Some(name) = binding_ident(&d.id) else { continue };
        let Some(init) = d.init.as_ref() else { continue };
        if let Some(v) = eval_const_int(init, consts) {
            consts.insert(name.clone(), v);
        }
        if let Some(target) = expr_ident(init) {
            aliases.insert(name.clone(), target.to_string());
        }
        if let Some(def) = extract_callable_from_expr(name, d.span, init) {
            callables.push(def);
        }
    }
}

fn collect_class_methods<'a>(cls: &'a oxc_ast::ast::Class<'a>, callables: &mut Vec<CallableDef<'a>>) {
    let class_name = cls.id.as_ref().map(|id| id.name.as_str()).unwrap_or("Class");
    for elem in &cls.body.body {
        if let ClassElement::MethodDefinition(m) = elem
            && let Some(mname) = property_key_name(&m.key)
            && let Some(def) =
                CallableDef::from_function_body(format!("{class_name}.{mname}"), m.span, &m.value.params, m.value.body.as_deref())
        {
            callables.push(def);
        }
    }
}

// ---------------------------------------------------------------------------
// Structural Classification of Zoned Date-Time Helpers & Wrappers
// ---------------------------------------------------------------------------

#[derive(Debug, Default)]
struct BodyScan {
    calls: Vec<String>,
    methods: BTreeSet<String>,
    string_lits: BTreeSet<String>,
    has_new_date: bool,
    has_date_time_format: bool,
    has_format_to_parts: bool,
    has_custom_calendar: Option<String>,
    has_formatter_fallback: Option<String>,
    has_multi_transition_loop: bool,
    has_offset_pair_cmp: bool,
    has_offset_subtraction: bool,
    has_forward_branch_cmp: bool,
    has_date_get_time: bool,
    has_utc_field_setter: bool,
    has_month_end_norm: bool,
}

fn scan_callable(def: &CallableDef<'_>) -> BodyScan {
    let mut scan = BodyScan::default();
    match def.body {
        CallableBody::Block(stmts) => {
            for stmt in stmts {
                scan_stmt(stmt, &mut scan, false);
            }
        }
        CallableBody::Expr(expr) => scan_expr(expr, &mut scan, false),
    }
    scan
}

fn scan_stmt(stmt: &Statement<'_>, scan: &mut BodyScan, in_loop: bool) {
    match stmt {
        Statement::BlockStatement(b) => {
            for s in &b.body {
                scan_stmt(s, scan, in_loop);
            }
        }
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(init) = &d.init {
                    scan_expr(init, scan, in_loop);
                }
            }
        }
        Statement::ExpressionStatement(e) => scan_expr(&e.expression, scan, in_loop),
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                scan_expr(arg, scan, in_loop);
            }
        }
        Statement::IfStatement(i) => {
            scan_expr(&i.test, scan, in_loop);
            scan_stmt(&i.consequent, scan, in_loop);
            if let Some(alt) = &i.alternate {
                scan_stmt(alt, scan, in_loop);
            }
        }
        Statement::SwitchStatement(sw) => {
            scan_expr(&sw.discriminant, scan, in_loop);
            for case in &sw.cases {
                if let Some(t) = &case.test {
                    scan_expr(t, scan, in_loop);
                }
                for s in &case.consequent {
                    scan_stmt(s, scan, in_loop);
                }
            }
        }
        Statement::ForStatement(f) => {
            if let Some(init) = &f.init {
                match init {
                    oxc_ast::ast::ForStatementInit::VariableDeclaration(vd) => {
                        for d in &vd.declarations {
                            if let Some(e) = &d.init {
                                scan_expr(e, scan, true);
                            }
                        }
                    }
                    other => {
                        if let Some(e) = other.as_expression() {
                            scan_expr(e, scan, true);
                        }
                    }
                }
            }
            if let Some(t) = &f.test {
                scan_expr(t, scan, true);
            }
            if let Some(u) = &f.update {
                scan_expr(u, scan, true);
            }
            scan_stmt(&f.body, scan, true);
        }
        Statement::WhileStatement(w) => {
            scan_expr(&w.test, scan, true);
            scan_stmt(&w.body, scan, true);
        }
        Statement::DoWhileStatement(w) => {
            scan_stmt(&w.body, scan, true);
            scan_expr(&w.test, scan, true);
        }
        Statement::ForOfStatement(f) => {
            scan_expr(&f.right, scan, true);
            scan_stmt(&f.body, scan, true);
        }
        Statement::ForInStatement(f) => {
            scan_expr(&f.right, scan, true);
            scan_stmt(&f.body, scan, true);
        }
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                scan_stmt(s, scan, in_loop);
            }
            if let Some(h) = &t.handler {
                for s in &h.body.body {
                    scan_stmt(s, scan, in_loop);
                }
            }
            if let Some(f) = &t.finalizer {
                for s in &f.body {
                    scan_stmt(s, scan, in_loop);
                }
            }
        }
        Statement::ThrowStatement(t) => scan_expr(&t.argument, scan, in_loop),
        _ => {}
    }
}

fn scan_expr(expr: &Expression<'_>, scan: &mut BodyScan, in_loop: bool) {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::StringLiteral(s) => {
            if let Some(raw) = s.value.as_str() {
                scan.string_lits.insert(raw.to_string());
            }
        }
        Expression::NewExpression(n) => {
            if let Some(name) = callee_name(&n.callee) {
                if name == "Date" {
                    scan.has_new_date = true;
                    // `new Date(formatter.format(...))` or `new Date(d.toLocaleString(...))` is a formatter fallback.
                    if let Some(first) = n.arguments.first().and_then(Argument::as_expression)
                        && expr_contains_string_format_call(first)
                    {
                        scan.has_formatter_fallback = Some("formatter fallback: constructing Date from formatted string".to_string());
                    }
                }
                if name == "Intl.DateTimeFormat" || name == "DateTimeFormat" {
                    scan.has_date_time_format = true;
                    check_dtf_calendar_option(&n.arguments, scan);
                }
                if name == "Temporal.Calendar" || name.ends_with(".Calendar") {
                    scan.has_custom_calendar = Some("unresolved custom calendar: Temporal.Calendar instantiation".to_string());
                }
            }
            scan_expr(&n.callee, scan, in_loop);
            for arg in &n.arguments {
                if let Some(e) = arg.as_expression() {
                    scan_expr(e, scan, in_loop);
                }
            }
        }
        Expression::CallExpression(call) => {
            if let Some(name) = callee_name(&call.callee) {
                if name == "Date.parse" {
                    scan.has_formatter_fallback = Some("formatter fallback: Date.parse string round-trip".to_string());
                }
                if name == "Intl.DateTimeFormat" {
                    scan.has_date_time_format = true;
                    check_dtf_calendar_option(&call.arguments, scan);
                }
                scan.calls.push(name);
            }
            if let Some(m) = call.callee.as_member_expression()
                && let Some(prop) = member_prop_name(m)
            {
                scan.methods.insert(prop.to_string());
                match prop {
                    "formatToParts" => scan.has_format_to_parts = true,
                    "getTime" => scan.has_date_get_time = true,
                    "setUTCFullYear" | "setUTCHours" | "setUTCMinutes" | "setUTCSeconds" | "setUTCMilliseconds" => {
                        scan.has_utc_field_setter = true;
                    }
                    "setUTCDate" => {
                        scan.has_utc_field_setter = true;
                        // `setUTCDate(0)` is classic month-end clamping.
                        if let Some(arg) = call.arguments.first().and_then(Argument::as_expression)
                            && matches!(unwrap_expr(arg), Expression::NumericLiteral(n) if n.value == 0.0)
                        {
                            scan.has_month_end_norm = true;
                        }
                    }
                    "toLocaleString" => {
                        scan.has_formatter_fallback = Some("formatter fallback: Date.toLocaleString round-trip".to_string());
                    }
                    "withCalendar" | "dateAdd" | "dateUntil" => {
                        scan.has_custom_calendar = Some(format!("unresolved custom calendar method `{prop}`"));
                    }
                    _ => {}
                }
                // Check for a loop calling offset/transition search repeatedly.
                if in_loop && (prop.to_ascii_lowercase().contains("transition") || prop.to_ascii_lowercase().contains("offset")) {
                    scan.has_multi_transition_loop = true;
                }
            } else if in_loop
                && let Some(name) = expr_ident(&call.callee)
                && (name.to_ascii_lowercase().contains("transition") || name.to_ascii_lowercase().contains("offset"))
            {
                scan.has_multi_transition_loop = true;
            }
            scan_expr(&call.callee, scan, in_loop);
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    scan_expr(e, scan, in_loop);
                }
            }
        }
        Expression::BinaryExpression(b) => {
            match b.operator {
                BinaryOperator::StrictEquality | BinaryOperator::StrictInequality => {
                    if expr_ident(&b.left).is_some() && expr_ident(&b.right).is_some() {
                        scan.has_offset_pair_cmp = true;
                    }
                    if is_get_utc_date_call(&b.left) || is_get_utc_date_call(&b.right) {
                        scan.has_month_end_norm = true;
                    }
                }
                BinaryOperator::LessThan | BinaryOperator::GreaterThan => {
                    if expr_ident(&b.left).is_some() && expr_ident(&b.right).is_some() {
                        scan.has_forward_branch_cmp = true;
                    }
                }
                BinaryOperator::Subtraction if expr_ident(&b.left).is_some() && expr_ident(&b.right).is_some() => {
                    scan.has_offset_subtraction = true;
                }
                _ => {}
            }
            scan_expr(&b.left, scan, in_loop);
            scan_expr(&b.right, scan, in_loop);
        }
        Expression::LogicalExpression(l) => {
            scan_expr(&l.left, scan, in_loop);
            scan_expr(&l.right, scan, in_loop);
        }
        Expression::ConditionalExpression(c) => {
            scan_expr(&c.test, scan, in_loop);
            scan_expr(&c.consequent, scan, in_loop);
            scan_expr(&c.alternate, scan, in_loop);
        }
        Expression::UnaryExpression(u) => scan_expr(&u.argument, scan, in_loop),
        Expression::AssignmentExpression(a) => scan_expr(&a.right, scan, in_loop),
        Expression::SequenceExpression(s) => {
            for e in &s.expressions {
                scan_expr(e, scan, in_loop);
            }
        }
        Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
            ArrowFunctionBody::FunctionBody(fb) => {
                for s in &fb.statements {
                    scan_stmt(s, scan, in_loop);
                }
            }
            other => {
                if let Some(e) = other.as_expression() {
                    scan_expr(e, scan, in_loop);
                }
            }
        },
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                for s in &body.statements {
                    scan_stmt(s, scan, in_loop);
                }
            }
        }
        Expression::StaticMemberExpression(s) => {
            if s.property.name.as_str() == "calendar" {
                scan.has_custom_calendar = Some("unresolved custom calendar property access".to_string());
            }
            scan_expr(&s.object, scan, in_loop);
        }
        Expression::ComputedMemberExpression(c) => {
            scan_expr(&c.object, scan, in_loop);
            scan_expr(&c.expression, scan, in_loop);
        }
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::CallExpression(call) => {
                scan_expr(&call.callee, scan, in_loop);
                for arg in &call.arguments {
                    if let Some(e) = arg.as_expression() {
                        scan_expr(e, scan, in_loop);
                    }
                }
            }
            oxc_ast::ast::ChainElement::StaticMemberExpression(s) => scan_expr(&s.object, scan, in_loop),
            oxc_ast::ast::ChainElement::ComputedMemberExpression(cm) => {
                scan_expr(&cm.object, scan, in_loop);
                scan_expr(&cm.expression, scan, in_loop);
            }
            _ => {}
        },
        Expression::ObjectExpression(o) => {
            for prop in &o.properties {
                match prop {
                    ObjectPropertyKind::ObjectProperty(p) => scan_expr(&p.value, scan, in_loop),
                    ObjectPropertyKind::SpreadProperty(s) => scan_expr(&s.argument, scan, in_loop),
                    ObjectPropertyKind::MethodProperty(m) => {
                        if let Some(body) = &m.value.body {
                            for s in &body.statements {
                                scan_stmt(s, scan, in_loop);
                            }
                        }
                    }
                }
            }
        }
        Expression::ArrayExpression(a) => {
            for elem in &a.elements {
                if let Some(e) = elem.as_expression() {
                    scan_expr(e, scan, in_loop);
                }
            }
        }
        Expression::TemplateLiteral(t) => {
            for e in &t.expressions {
                scan_expr(e, scan, in_loop);
            }
        }
        _ => {}
    }
}

fn is_get_utc_date_call(expr: &Expression<'_>) -> bool {
    if let Expression::CallExpression(call) = unwrap_expr(expr)
        && let Some(m) = call.callee.as_member_expression()
    {
        return matches!(member_prop_name(m), Some("getUTCDate" | "getDate"));
    }
    false
}

fn expr_contains_string_format_call(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            if let Some(m) = call.callee.as_member_expression()
                && matches!(member_prop_name(m), Some("toLocaleString" | "format"))
            {
                return true;
            }
            call.arguments.iter().filter_map(Argument::as_expression).any(expr_contains_string_format_call)
        }
        Expression::BinaryExpression(b) => expr_contains_string_format_call(&b.left) || expr_contains_string_format_call(&b.right),
        _ => false,
    }
}

fn check_dtf_calendar_option(args: &[Argument<'_>], scan: &mut BodyScan) {
    let Some(opts_expr) = args.get(1).and_then(Argument::as_expression) else { return };
    let Expression::ObjectExpression(obj) = unwrap_expr(opts_expr) else { return };
    for prop in &obj.properties {
        let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
        if property_key_name(&p.key) == Some("calendar") {
            match unwrap_expr(&p.value) {
                Expression::StringLiteral(lit) if matches!(lit.value.as_str(), Some("iso8601" | "gregory")) => {}
                Expression::StringLiteral(lit) => {
                    let cal = lit.value.as_str().unwrap_or("<non-utf8>");
                    scan.has_custom_calendar = Some(format!("unresolved custom calendar `{cal}` in Intl.DateTimeFormat"));
                }
                _ => {
                    scan.has_custom_calendar = Some("unresolved dynamic `calendar` option in Intl.DateTimeFormat".to_string());
                }
            }
        }
    }
}

#[derive(Debug, Clone)]
struct ProjectionInfo {
    site: ElapsedSite,
    blockers: Vec<String>,
}

#[derive(Debug, Clone)]
struct InverseInfo {
    site: ElapsedSite,
    default_mode: DisambiguationMode,
    blockers: Vec<String>,
}

#[derive(Debug, Clone)]
struct WallWrapperInfo {
    site: ElapsedSite,
    projection_site: Option<ElapsedSite>,
    inverse_site: Option<ElapsedSite>,
    default_mode: DisambiguationMode,
    blockers: Vec<String>,
}

#[derive(Debug, Clone)]
struct EpochWrapperInfo {
    site: ElapsedSite,
}

struct FileContext {
    set_time_helpers: BTreeMap<String, i64>,
    projections: BTreeMap<String, ProjectionInfo>,
    inverses: BTreeMap<String, InverseInfo>,
    epoch_maps: BTreeMap<String, ElapsedSite>,
    epoch_wrappers: BTreeMap<String, EpochWrapperInfo>,
    wall_wrappers: BTreeMap<String, WallWrapperInfo>,
    consts: BTreeMap<String, i64>,
    imported: BTreeSet<String>,
    aliases: BTreeMap<String, String>,
    has_zoned_machinery: bool,
}

impl FileContext {
    fn resolve_alias<'a>(&'a self, mut name: &'a str) -> &'a str {
        for _ in 0..4 {
            match self.aliases.get(name) {
                Some(next) => name = next.as_str(),
                None => break,
            }
        }
        name
    }
}

fn classify_set_time_helper(def: &CallableDef<'_>) -> Option<i64> {
    if def.params.len() != 2 {
        return None;
    }
    let d_param = &def.params[0];
    let a_param = &def.params[1];
    let stmt_expr = match def.body {
        CallableBody::Expr(e) => e,
        CallableBody::Block(stmts) if stmts.len() == 1 => match &stmts[0] {
            Statement::ExpressionStatement(es) => &es.expression,
            Statement::ReturnStatement(r) => r.argument.as_ref()?,
            _ => return None,
        },
        _ => return None,
    };
    let Expression::CallExpression(call) = unwrap_expr(stmt_expr) else { return None };
    let member = call.callee.as_member_expression()?;
    if member_prop_name(member) != Some("setTime") || expr_ident(member_object(member)) != Some(d_param.as_str()) {
        return None;
    }
    let arg = call.arguments.first()?.as_expression()?;
    let Expression::BinaryExpression(bin) = unwrap_expr(arg) else { return None };
    let sign = match bin.operator {
        BinaryOperator::Addition => 1,
        BinaryOperator::Subtraction => -1,
        _ => return None,
    };
    if is_date_get_time(&bin.left, d_param) && expr_ident(&bin.right) == Some(a_param.as_str()) {
        return Some(sign);
    }
    if sign == 1 && is_date_get_time(&bin.right, d_param) && expr_ident(&bin.left) == Some(a_param.as_str()) {
        return Some(1);
    }
    None
}

fn is_date_get_time(expr: &Expression<'_>, date_var: &str) -> bool {
    if let Expression::CallExpression(call) = unwrap_expr(expr)
        && let Some(member) = call.callee.as_member_expression()
    {
        return member_prop_name(member) == Some("getTime") && expr_ident(member_object(member)) == Some(date_var);
    }
    false
}

fn is_date_getter(expr: &Expression<'_>, date_var: &str, method: &str) -> bool {
    if let Expression::CallExpression(call) = unwrap_expr(expr)
        && let Some(member) = call.callee.as_member_expression()
    {
        return member_prop_name(member) == Some(method) && expr_ident(member_object(member)) == Some(date_var);
    }
    false
}

fn extract_default_disambiguation(def: &CallableDef<'_>, scan: &BodyScan) -> Option<DisambiguationMode> {
    // Check explicit default strings in nullish coalescing (`options?.disambiguation ?? "compatible"`)
    // or fallback return order.
    let mut found = None;
    match def.body {
        CallableBody::Block(stmts) => {
            for s in stmts {
                if let Some(m) = find_disambiguation_default_in_stmt(s) {
                    found = Some(m);
                    break;
                }
            }
        }
        CallableBody::Expr(e) => found = find_disambiguation_default_in_expr(e),
    }
    if found.is_some() {
        return found;
    }
    if scan.string_lits.contains("compatible") {
        return Some(DisambiguationMode::Compatible);
    }
    if scan.string_lits.contains("earlier") && !scan.string_lits.contains("later") {
        return Some(DisambiguationMode::Earlier);
    }
    if scan.string_lits.contains("later") && !scan.string_lits.contains("earlier") {
        return Some(DisambiguationMode::Later);
    }
    if scan.string_lits.contains("reject") && !scan.string_lits.contains("earlier") && !scan.string_lits.contains("later") {
        return Some(DisambiguationMode::Reject);
    }
    None
}

fn parse_disambiguation_lit(s: &str) -> Option<DisambiguationMode> {
    match s {
        "compatible" => Some(DisambiguationMode::Compatible),
        "earlier" => Some(DisambiguationMode::Earlier),
        "later" => Some(DisambiguationMode::Later),
        "reject" => Some(DisambiguationMode::Reject),
        _ => None,
    }
}

fn find_disambiguation_default_in_stmt(stmt: &Statement<'_>) -> Option<DisambiguationMode> {
    match stmt {
        Statement::ReturnStatement(r) => r.argument.as_ref().and_then(find_disambiguation_default_in_expr),
        Statement::ExpressionStatement(e) => find_disambiguation_default_in_expr(&e.expression),
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(init) = &d.init
                    && let Some(m) = find_disambiguation_default_in_expr(init)
                {
                    return Some(m);
                }
            }
            None
        }
        Statement::BlockStatement(b) => b.body.iter().find_map(find_disambiguation_default_in_stmt),
        Statement::IfStatement(i) => find_disambiguation_default_in_stmt(&i.consequent)
            .or_else(|| i.alternate.as_ref().and_then(find_disambiguation_default_in_stmt)),
        _ => None,
    }
}

fn find_disambiguation_default_in_expr(expr: &Expression<'_>) -> Option<DisambiguationMode> {
    match unwrap_expr(expr) {
        Expression::LogicalExpression(l) if matches!(l.operator, LogicalOperator::Coalesce | LogicalOperator::Or) => {
            if let Expression::StringLiteral(s) = unwrap_expr(&l.right) {
                return s.value.as_str().and_then(parse_disambiguation_lit);
            }
            find_disambiguation_default_in_expr(&l.left).or_else(|| find_disambiguation_default_in_expr(&l.right))
        }
        Expression::CallExpression(call) => {
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    if let Expression::StringLiteral(s) = unwrap_expr(e)
                        && let Some(m) = s.value.as_str().and_then(parse_disambiguation_lit)
                    {
                        return Some(m);
                    }
                    if let Some(m) = find_disambiguation_default_in_expr(e) {
                        return Some(m);
                    }
                }
            }
            None
        }
        Expression::ConditionalExpression(c) => {
            find_disambiguation_default_in_expr(&c.consequent).or_else(|| find_disambiguation_default_in_expr(&c.alternate))
        }
        _ => None,
    }
}

fn build_file_context<'a>(
    path: &str,
    text: &str,
    lines: &LineIndex<'_>,
    callables: &[CallableDef<'a>],
    consts: BTreeMap<String, i64>,
    imported: BTreeSet<String>,
    aliases: BTreeMap<String, String>,
) -> FileContext {
    let scans: Vec<BodyScan> = callables.iter().map(scan_callable).collect();
    let mut set_time_helpers = BTreeMap::new();
    let mut projections = BTreeMap::new();
    let mut inverses = BTreeMap::new();
    let mut epoch_maps = BTreeMap::new();
    let mut epoch_wrappers = BTreeMap::new();
    let mut wall_wrappers = BTreeMap::new();

    // Pass 1: setTime helpers, wall projections, and inverse disambiguators.
    let mut format_parts_helpers: BTreeSet<String> = BTreeSet::new();
    for (def, scan) in callables.iter().zip(&scans) {
        if scan.has_format_to_parts {
            format_parts_helpers.insert(def.name.clone());
        }
        if let Some(sign) = classify_set_time_helper(def) {
            set_time_helpers.insert(def.name.clone(), sign);
        }

        // Wall-clock projection: formats instant parts and populates UTC Date fields (or uses formatter fallback).
        let is_projection = (scan.has_format_to_parts && (scan.has_utc_field_setter || scan.has_new_date))
            || (scan.has_formatter_fallback.is_some() && scan.has_new_date);
        if is_projection {
            let mut blockers = Vec::new();
            if let Some(ref msg) = scan.has_custom_calendar {
                blockers.push(msg.clone());
            }
            if let Some(ref msg) = scan.has_formatter_fallback {
                blockers.push(msg.clone());
            }
            projections.insert(
                def.name.clone(),
                ProjectionInfo { site: make_site(path, text, lines, def.span, format!("wall-clock projection `{}`", def.name)), blockers },
            );
        }

        // Inverse disambiguation: compares before/after offsets or disambiguates wall-clock time to epoch.
        let mentions_disambiguation = scan.string_lits.contains("compatible")
            || scan.string_lits.contains("earlier")
            || scan.string_lits.contains("later")
            || scan.string_lits.contains("reject");
        let is_inverse =
            (scan.has_offset_pair_cmp && scan.has_offset_subtraction && (mentions_disambiguation || scan.has_forward_branch_cmp))
                || (mentions_disambiguation && scan.has_offset_subtraction);
        if is_inverse {
            let mut blockers = Vec::new();
            if let Some(ref msg) = scan.has_custom_calendar {
                blockers.push(msg.clone());
            }
            if let Some(ref msg) = scan.has_formatter_fallback {
                blockers.push(msg.clone());
            }
            if scan.has_multi_transition_loop {
                blockers.push("multiple nearby transitions: loop-based transition search outside isolated-transition model".to_string());
            }
            let default_mode = extract_default_disambiguation(def, scan).unwrap_or(DisambiguationMode::Compatible);
            if default_mode == DisambiguationMode::Reject {
                blockers.push("disambiguation mode `reject` throws on DST gaps/folds rather than mapping to an instant".to_string());
            }
            inverses.insert(
                def.name.clone(),
                InverseInfo {
                    site: make_site(path, text, lines, def.span, format!("wall-clock inverse `{}`", def.name)),
                    default_mode,
                    blockers,
                },
            );
        }
    }

    // Propagate 1-hop projection helpers (e.g. `toDateUtc` calling a `formatToParts` helper, or
    // `newAdjustedDate` calling `toDateUtc`).
    for _ in 0..2 {
        let mut added = Vec::new();
        for (def, scan) in callables.iter().zip(&scans) {
            if projections.contains_key(&def.name) || inverses.contains_key(&def.name) {
                continue;
            }
            if def.params.len() >= 2 && calls_callback_param(def, &def.params[1]) {
                continue;
            }
            let calls_parts_helper = scan.calls.iter().any(|c| format_parts_helpers.contains(c));
            let called_proj = scan.calls.iter().find_map(|c| projections.get(c));
            if called_proj.is_some() || (calls_parts_helper && (scan.has_utc_field_setter || scan.has_new_date)) {
                let mut blockers = called_proj.map_or_else(Vec::new, |p| p.blockers.clone());
                if let Some(ref msg) = scan.has_custom_calendar {
                    blockers.push(msg.clone());
                }
                if let Some(ref msg) = scan.has_formatter_fallback {
                    blockers.push(msg.clone());
                }
                added.push((
                    def.name.clone(),
                    ProjectionInfo {
                        site: make_site(path, text, lines, def.span, format!("wall-clock projection `{}`", def.name)),
                        blockers,
                    },
                ));
            }
        }
        if added.is_empty() {
            break;
        }
        for (k, v) in added {
            projections.insert(k, v);
        }
    }

    // Pass 2: epoch-map helpers (takes `(self, fn)` and calls `fn(epoch)` without wall projection/inverse).
    for (def, scan) in callables.iter().zip(&scans) {
        if def.params.len() >= 2
            && !projections.contains_key(&def.name)
            && !inverses.contains_key(&def.name)
            && !scan.has_format_to_parts
            && !scan.has_utc_field_setter
            && !scan.calls.iter().any(|c| projections.contains_key(c) || inverses.contains_key(c))
            && calls_callback_param(def, &def.params[1])
        {
            // Distinguish epoch-map helpers (`f(epoch)` -> rebuilds zoned/utc) from date-mutator wrappers
            // (`new Date(t); f(date); date.getTime()`).
            if !scan.has_new_date && !scan.has_date_get_time {
                epoch_maps.insert(def.name.clone(), make_site(path, text, lines, def.span, format!("epoch map `{}`", def.name)));
            }
        }
    }

    // Pass 3: classify date-mutation wrappers (`WallMutateWrapper` vs `EpochMutateWrapper`).
    for (def, scan) in callables.iter().zip(&scans) {
        if def.params.len() < 2 || projections.contains_key(&def.name) || inverses.contains_key(&def.name) {
            continue;
        }
        let fn_param = &def.params[1];
        if !calls_callback_param(def, fn_param) {
            continue;
        }
        let called_proj = scan.calls.iter().find_map(|c| projections.get(c));
        let called_inv = scan.calls.iter().find_map(|c| inverses.get(c));

        if called_proj.is_some() || called_inv.is_some() {
            let mut blockers = Vec::new();
            if let Some(p) = called_proj {
                blockers.extend(p.blockers.clone());
            }
            if let Some(inv) = called_inv {
                blockers.extend(inv.blockers.clone());
            }
            if let Some(ref msg) = scan.has_custom_calendar {
                blockers.push(msg.clone());
            }
            if let Some(ref msg) = scan.has_formatter_fallback {
                blockers.push(msg.clone());
            }
            let default_mode = extract_default_disambiguation(def, scan)
                .or_else(|| called_inv.map(|i| i.default_mode))
                .unwrap_or(DisambiguationMode::Compatible);
            if default_mode == DisambiguationMode::Reject {
                blockers.push("disambiguation mode `reject` is outside compatible/earlier/later model".to_string());
            }
            wall_wrappers.insert(
                def.name.clone(),
                WallWrapperInfo {
                    site: make_site(path, text, lines, def.span, format!("projected wall-clock wrapper `{}`", def.name)),
                    projection_site: called_proj.map(|p| p.site.clone()),
                    inverse_site: called_inv.map(|i| i.site.clone()),
                    default_mode,
                    blockers,
                },
            );
            continue;
        }

        // Epoch wrapper: calls an `epoch_map` helper with `new Date(...)` + `f(d)` + `d.getTime()`,
        // OR directly creates `new Date(...)`, invokes `f(d)`, and reads `d.getTime()` without projection/inverse.
        let calls_epoch_map = scan.calls.iter().any(|c| epoch_maps.contains_key(c));
        if (calls_epoch_map || (scan.has_new_date && scan.has_date_get_time))
            && !scan.has_format_to_parts
            && !scan.has_utc_field_setter
            && scan.has_formatter_fallback.is_none()
        {
            epoch_wrappers.insert(
                def.name.clone(),
                EpochWrapperInfo { site: make_site(path, text, lines, def.span, format!("UTC epoch wrapper `{}`", def.name)) },
            );
        }
    }

    let has_zoned_machinery = !projections.is_empty() || !inverses.is_empty() || !wall_wrappers.is_empty();

    FileContext {
        set_time_helpers,
        projections,
        inverses,
        epoch_maps,
        epoch_wrappers,
        wall_wrappers,
        consts,
        imported,
        aliases,
        has_zoned_machinery,
    }
}

fn calls_callback_param(def: &CallableDef<'_>, param: &str) -> bool {
    match def.body {
        CallableBody::Block(stmts) => stmts.iter().any(|s| stmt_calls_ident(s, param)),
        CallableBody::Expr(e) => expr_calls_ident(e, param),
    }
}

fn stmt_calls_ident(stmt: &Statement<'_>, ident: &str) -> bool {
    match stmt {
        Statement::BlockStatement(b) => b.body.iter().any(|s| stmt_calls_ident(s, ident)),
        Statement::ExpressionStatement(e) => expr_calls_ident(&e.expression, ident),
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|e| expr_calls_ident(e, ident)),
        Statement::VariableDeclaration(vd) => vd.declarations.iter().any(|d| d.init.as_ref().is_some_and(|e| expr_calls_ident(e, ident))),
        Statement::IfStatement(i) => {
            expr_calls_ident(&i.test, ident)
                || stmt_calls_ident(&i.consequent, ident)
                || i.alternate.as_ref().is_some_and(|a| stmt_calls_ident(a, ident))
        }
        _ => false,
    }
}

fn expr_calls_ident(expr: &Expression<'_>, ident: &str) -> bool {
    match unwrap_expr(expr) {
        Expression::CallExpression(call) => {
            if expr_ident(&call.callee) == Some(ident) {
                return true;
            }
            expr_calls_ident(&call.callee, ident)
                || call.arguments.iter().filter_map(Argument::as_expression).any(|e| expr_calls_ident(e, ident))
        }
        Expression::ArrowFunctionExpression(arrow) => match &arrow.body {
            ArrowFunctionBody::FunctionBody(fb) => fb.statements.iter().any(|s| stmt_calls_ident(s, ident)),
            other => other.as_expression().is_some_and(|e| expr_calls_ident(e, ident)),
        },
        Expression::FunctionExpression(f) => f.body.as_deref().is_some_and(|b| b.statements.iter().any(|s| stmt_calls_ident(s, ident))),
        Expression::ConditionalExpression(c) => {
            expr_calls_ident(&c.test, ident) || expr_calls_ident(&c.consequent, ident) || expr_calls_ident(&c.alternate, ident)
        }
        Expression::LogicalExpression(l) => expr_calls_ident(&l.left, ident) || expr_calls_ident(&l.right, ident),
        Expression::BinaryExpression(b) => expr_calls_ident(&b.left, ident) || expr_calls_ident(&b.right, ident),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Extracting Arithmetic Operations & Unit Multipliers
// ---------------------------------------------------------------------------

type DeltaEntry = (ElapsedUnit, Option<i64>, i64, bool, ElapsedSite);
type LocalDeltas = BTreeMap<String, Vec<DeltaEntry>>;

struct ExtractEnv<'a> {
    path: &'a str,
    text: &'a str,
    lines: &'a LineIndex<'a>,
    ctx: &'a FileContext,
}

impl<'a> ExtractEnv<'a> {
    fn site(&self, span: Span, label: impl Into<String>) -> ElapsedSite {
        make_site(self.path, self.text, self.lines, span, label)
    }
}

#[derive(Debug, Default)]
struct MutatorEffects {
    units: Vec<DeltaEntry>,
    handles_days: bool,
    day_sign: i64,
    day_site: Option<ElapsedSite>,
    has_weeks: bool,
    has_months: bool,
    has_years: bool,
    blockers: Vec<String>,
}

fn classify_unit_name(prop: &str) -> Option<ElapsedUnit> {
    match prop.to_ascii_lowercase().as_str() {
        "milliseconds" | "millisecond" | "millis" | "ms" => Some(ElapsedUnit::Milliseconds),
        "seconds" | "second" | "secs" => Some(ElapsedUnit::Seconds),
        "minutes" | "minute" | "mins" => Some(ElapsedUnit::Minutes),
        "hours" | "hour" | "hrs" => Some(ElapsedUnit::Hours),
        _ => None,
    }
}

fn classify_calendar_name(prop: &str) -> Option<&'static str> {
    match prop.to_ascii_lowercase().as_str() {
        "days" | "day" => Some("days"),
        "weeks" | "week" => Some("weeks"),
        "months" | "month" => Some("months"),
        "years" | "year" => Some("years"),
        _ => None,
    }
}

/// Extracts `(unit_opt, multiplier_opt, has_fractional_clipping)` from a linear term like
/// `parts.hours * 60 * 60 * 1000`, `parts.milliseconds`, or `Math.floor(parts.seconds) * 1000`.
fn extract_unit_term(
    expr: &Expression<'_>,
    parts_param: Option<&str>,
    consts: &BTreeMap<String, i64>,
) -> Option<(ElapsedUnit, Option<i64>, bool)> {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::StaticMemberExpression(s) => {
            if let Some(p) = parts_param
                && expr_ident(&s.object) != Some(p)
            {
                return None;
            }
            let unit = classify_unit_name(s.property.name.as_str())?;
            Some((unit, Some(1), false))
        }
        Expression::Identifier(id) => {
            let unit = classify_unit_name(id.name.as_str())?;
            Some((unit, Some(1), false))
        }
        Expression::LogicalExpression(l) if matches!(l.operator, LogicalOperator::Coalesce | LogicalOperator::Or) => {
            // `(parts.hours ?? 0)` or `(parts.hours || 0)`
            if eval_const_int(&l.right, consts) == Some(0) {
                return extract_unit_term(&l.left, parts_param, consts);
            }
            None
        }
        Expression::UnaryExpression(u) => {
            let (unit, mult, frac) = extract_unit_term(&u.argument, parts_param, consts)?;
            match u.operator {
                UnaryOperator::UnaryPlus => Some((unit, mult, frac)),
                UnaryOperator::UnaryNegation => Some((unit, mult.and_then(i64::checked_neg), frac)),
                _ => None,
            }
        }
        Expression::CallExpression(call) => {
            if let Some(name) = callee_name(&call.callee)
                && matches!(name.as_str(), "Math.floor" | "Math.trunc" | "Math.round" | "Math.ceil")
                && let Some(arg) = call.arguments.first().and_then(Argument::as_expression)
                && let Some((unit, mult, _)) = extract_unit_term(arg, parts_param, consts)
            {
                return Some((unit, mult, true));
            }
            None
        }
        Expression::BinaryExpression(b) => match b.operator {
            BinaryOperator::Multiplication => {
                if let Some((u, m, f)) = extract_unit_term(&b.left, parts_param, consts) {
                    let rhs = eval_const_int(&b.right, consts);
                    return Some((u, m.zip(rhs).and_then(|(a, c)| a.checked_mul(c)), f));
                }
                if let Some((u, m, f)) = extract_unit_term(&b.right, parts_param, consts) {
                    let lhs = eval_const_int(&b.left, consts);
                    return Some((u, m.zip(lhs).and_then(|(a, c)| a.checked_mul(c)), f));
                }
                None
            }
            BinaryOperator::BitwiseOR => {
                if eval_const_int(&b.right, consts) == Some(0)
                    && let Some((u, m, _)) = extract_unit_term(&b.left, parts_param, consts)
                {
                    return Some((u, m, true));
                }
                None
            }
            BinaryOperator::Division => {
                if let Some((u, _, _)) = extract_unit_term(&b.left, parts_param, consts) {
                    return Some((u, None, true));
                }
                None
            }
            _ => None,
        },
        _ => None,
    }
}

fn collect_mutator_callback_effects(
    cb_param: &str,
    parts_param: Option<&str>,
    stmts: &[Statement<'_>],
    env: &ExtractEnv<'_>,
    in_month_or_year_guard: bool,
    out: &mut MutatorEffects,
) {
    let mut local_deltas = LocalDeltas::new();
    collect_mutator_stmts_with_locals(cb_param, parts_param, stmts, env, in_month_or_year_guard, &mut local_deltas, out);
}

fn collect_mutator_stmts_with_locals(
    cb_param: &str,
    parts_param: Option<&str>,
    stmts: &[Statement<'_>],
    env: &ExtractEnv<'_>,
    in_month_or_year_guard: bool,
    local_deltas: &mut LocalDeltas,
    out: &mut MutatorEffects,
) {
    for stmt in stmts {
        collect_mutator_stmt(stmt, cb_param, parts_param, env, in_month_or_year_guard, local_deltas, out);
    }
}

fn collect_mutator_stmt(
    stmt: &Statement<'_>,
    cb_param: &str,
    parts_param: Option<&str>,
    env: &ExtractEnv<'_>,
    in_month_or_year_guard: bool,
    local_deltas: &mut LocalDeltas,
    out: &mut MutatorEffects,
) {
    match stmt {
        Statement::BlockStatement(b) => {
            collect_mutator_stmts_with_locals(cb_param, parts_param, &b.body, env, in_month_or_year_guard, local_deltas, out);
        }
        Statement::IfStatement(i) => {
            let guard_is_month_or_year = expr_checks_month_or_year(&i.test, parts_param);
            if !in_month_or_year_guard && !guard_is_month_or_year && expr_is_month_end_check(&i.test, cb_param) {
                out.blockers.push("month-end normalization check runs in the elapsed/day arithmetic path".to_string());
            }
            let next_guard = in_month_or_year_guard || guard_is_month_or_year;
            collect_mutator_stmt(&i.consequent, cb_param, parts_param, env, next_guard, local_deltas, out);
            if let Some(alt) = &i.alternate {
                collect_mutator_stmt(alt, cb_param, parts_param, env, in_month_or_year_guard, local_deltas, out);
            }
        }
        Statement::ExpressionStatement(es) => {
            if let Expression::AssignmentExpression(assign) = unwrap_expr(&es.expression)
                && let AssignmentTarget::AssignmentTargetIdentifier(id) = &assign.left
                && matches!(
                    assign.operator,
                    oxc_ast::ast::AssignmentOperator::Assign
                        | oxc_ast::ast::AssignmentOperator::Addition
                        | oxc_ast::ast::AssignmentOperator::Subtraction
                )
            {
                let sign = if assign.operator == oxc_ast::ast::AssignmentOperator::Subtraction { -1 } else { 1 };
                let mut tmp = MutatorEffects::default();
                record_delta_terms(&assign.right, sign, parts_param, env, assign.span, &mut tmp);
                if !tmp.units.is_empty() {
                    let entry = local_deltas.entry(id.name.as_str().to_string()).or_default();
                    if assign.operator == oxc_ast::ast::AssignmentOperator::Assign {
                        entry.clear();
                    }
                    entry.extend(tmp.units);
                }
            }
            inspect_mutator_expr(&es.expression, cb_param, parts_param, env, in_month_or_year_guard, local_deltas, out);
        }
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                inspect_mutator_expr(arg, cb_param, parts_param, env, in_month_or_year_guard, local_deltas, out);
            }
        }
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(init) = &d.init {
                    if let Some(name) = binding_ident(&d.id) {
                        let mut tmp = MutatorEffects::default();
                        record_delta_terms(init, 1, parts_param, env, d.span, &mut tmp);
                        if !tmp.units.is_empty() {
                            local_deltas.insert(name, tmp.units);
                        }
                    }
                    inspect_mutator_expr(init, cb_param, parts_param, env, in_month_or_year_guard, local_deltas, out);
                }
            }
        }
        _ => {}
    }
}

fn expr_checks_month_or_year(expr: &Expression<'_>, parts_param: Option<&str>) -> bool {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(s) => {
            if let Some(p) = parts_param
                && expr_ident(&s.object) != Some(p)
            {
                return false;
            }
            matches!(classify_calendar_name(s.property.name.as_str()), Some("months" | "years"))
        }
        Expression::BinaryExpression(b) => {
            expr_checks_month_or_year(&b.left, parts_param) || expr_checks_month_or_year(&b.right, parts_param)
        }
        Expression::LogicalExpression(l) => {
            expr_checks_month_or_year(&l.left, parts_param) || expr_checks_month_or_year(&l.right, parts_param)
        }
        _ => false,
    }
}

fn expr_is_month_end_check(expr: &Expression<'_>, date_var: &str) -> bool {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b)
            if matches!(
                b.operator,
                BinaryOperator::StrictInequality | BinaryOperator::Inequality | BinaryOperator::LessThan | BinaryOperator::GreaterThan
            ) =>
        {
            is_date_getter(&b.left, date_var, "getUTCDate") || is_date_getter(&b.right, date_var, "getUTCDate")
        }
        _ => false,
    }
}

fn inspect_mutator_expr(
    expr: &Expression<'_>,
    date_var: &str,
    parts_param: Option<&str>,
    env: &ExtractEnv<'_>,
    in_month_or_year_guard: bool,
    local_deltas: &LocalDeltas,
    out: &mut MutatorEffects,
) {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return };

    // 1. Local `setTime` helper call: `addMillis(date, deltaExpr)`
    if let Some(callee) = expr_ident(&call.callee) {
        let resolved = env.ctx.resolve_alias(callee);
        if let Some(&helper_sign) = env.ctx.set_time_helpers.get(resolved)
            && call.arguments.len() == 2
            && call.arguments[0].as_expression().and_then(expr_ident) == Some(date_var)
            && let Some(delta_expr) = call.arguments[1].as_expression()
        {
            record_delta_or_local(delta_expr, helper_sign, parts_param, env, call.span, local_deltas, out);
            return;
        }
    }

    let Some(member) = call.callee.as_member_expression() else { return };
    let Some(prop) = member_prop_name(member) else { return };
    if matches!(prop, "withCalendar" | "dateAdd" | "dateUntil") {
        out.blockers.push(format!("unresolved custom calendar method `{prop}`"));
        return;
    }
    if expr_ident(member_object(member)) != Some(date_var) {
        return;
    }

    match prop {
        "setTime" => {
            if let Some(arg) = call.arguments.first().and_then(Argument::as_expression)
                && let Expression::BinaryExpression(bin) = unwrap_expr(arg)
            {
                let sign = match bin.operator {
                    BinaryOperator::Addition => 1,
                    BinaryOperator::Subtraction => -1,
                    _ => return,
                };
                if is_date_get_time(&bin.left, date_var) {
                    record_delta_or_local(&bin.right, sign, parts_param, env, call.span, local_deltas, out);
                } else if sign == 1 && is_date_get_time(&bin.right, date_var) {
                    record_delta_or_local(&bin.left, 1, parts_param, env, call.span, local_deltas, out);
                }
            }
        }
        "setUTCMilliseconds" | "setUTCSeconds" | "setUTCMinutes" | "setUTCHours" => {
            let (getter, unit) = match prop {
                "setUTCMilliseconds" => ("getUTCMilliseconds", ElapsedUnit::Milliseconds),
                "setUTCSeconds" => ("getUTCSeconds", ElapsedUnit::Seconds),
                "setUTCMinutes" => ("getUTCMinutes", ElapsedUnit::Minutes),
                _ => ("getUTCHours", ElapsedUnit::Hours),
            };
            if call.arguments.len() == 1
                && let Some(arg) = call.arguments.first().and_then(Argument::as_expression)
                && let Expression::BinaryExpression(bin) = unwrap_expr(arg)
            {
                let sign = match bin.operator {
                    BinaryOperator::Addition => 1,
                    BinaryOperator::Subtraction => -1,
                    _ => return,
                };
                let delta = if is_date_getter(&bin.left, date_var, getter) {
                    &bin.right
                } else if sign == 1 && is_date_getter(&bin.right, date_var, getter) {
                    &bin.left
                } else {
                    return;
                };
                let site = env.site(call.span, format!("elapsed `{}` mutation", unit.label()));
                if let Some((extracted_unit, mult, frac)) = extract_unit_term(delta, parts_param, &env.ctx.consts) {
                    let scaled = mult.and_then(|m| m.checked_mul(unit.canonical_ms()));
                    out.units.push((extracted_unit, scaled, sign, frac, site));
                } else {
                    out.units.push((unit, Some(unit.canonical_ms()), sign, false, site));
                }
            }
        }
        "setUTCDate" => {
            if let Some(arg) = call.arguments.first().and_then(Argument::as_expression) {
                if !in_month_or_year_guard && matches!(unwrap_expr(arg), Expression::NumericLiteral(n) if n.value == 0.0) {
                    out.blockers.push("month-end normalization (`setUTCDate(0)`) inside elapsed/day path".to_string());
                    return;
                }
                if let Expression::BinaryExpression(bin) = unwrap_expr(arg)
                    && matches!(bin.operator, BinaryOperator::Addition | BinaryOperator::Subtraction)
                {
                    let sign = if bin.operator == BinaryOperator::Addition { 1 } else { -1 };
                    let delta = if is_date_getter(&bin.left, date_var, "getUTCDate") {
                        &bin.right
                    } else if sign == 1 && is_date_getter(&bin.right, date_var, "getUTCDate") {
                        &bin.left
                    } else {
                        return;
                    };
                    if expr_mentions_calendar_prop(delta, parts_param, "weeks") {
                        out.has_weeks = true;
                    } else {
                        out.handles_days = true;
                        out.day_sign = sign;
                        out.day_site = Some(env.site(call.span, "calendar day shift"));
                    }
                }
            }
        }
        "setUTCMonth" => out.has_months = true,
        "setUTCFullYear" => out.has_years = true,
        _ => {}
    }
}

fn record_delta_or_local(
    expr: &Expression<'_>,
    sign: i64,
    parts_param: Option<&str>,
    env: &ExtractEnv<'_>,
    span: Span,
    local_deltas: &LocalDeltas,
    out: &mut MutatorEffects,
) {
    if let Some(name) = expr_ident(expr)
        && let Some(entries) = local_deltas.get(name)
    {
        for (u, m, s, f, site) in entries {
            out.units.push((*u, *m, *s * sign, *f, site.clone()));
        }
        return;
    }
    record_delta_terms(expr, sign, parts_param, env, span, out);
}

fn record_delta_terms(
    expr: &Expression<'_>,
    sign: i64,
    parts_param: Option<&str>,
    env: &ExtractEnv<'_>,
    span: Span,
    out: &mut MutatorEffects,
) {
    match unwrap_expr(expr) {
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::Addition | BinaryOperator::Subtraction) => {
            record_delta_terms(&b.left, sign, parts_param, env, span, out);
            let rhs_sign = if b.operator == BinaryOperator::Addition { sign } else { -sign };
            record_delta_terms(&b.right, rhs_sign, parts_param, env, span, out);
        }
        other => {
            if let Some((unit, mult, frac)) = extract_unit_term(other, parts_param, &env.ctx.consts) {
                let site = env.site(span, format!("elapsed `{}` mutation", unit.label()));
                out.units.push((unit, mult, sign, frac, site));
            }
        }
    }
}

fn expr_mentions_calendar_prop(expr: &Expression<'_>, parts_param: Option<&str>, target: &str) -> bool {
    match unwrap_expr(expr) {
        Expression::StaticMemberExpression(s) => {
            if let Some(p) = parts_param
                && expr_ident(&s.object) != Some(p)
            {
                return false;
            }
            classify_calendar_name(s.property.name.as_str()) == Some(target)
        }
        Expression::Identifier(id) => classify_calendar_name(id.name.as_str()) == Some(target),
        Expression::BinaryExpression(b) => {
            expr_mentions_calendar_prop(&b.left, parts_param, target) || expr_mentions_calendar_prop(&b.right, parts_param, target)
        }
        Expression::LogicalExpression(l) => {
            expr_mentions_calendar_prop(&l.left, parts_param, target) || expr_mentions_calendar_prop(&l.right, parts_param, target)
        }
        Expression::UnaryExpression(u) => expr_mentions_calendar_prop(&u.argument, parts_param, target),
        _ => false,
    }
}

/// Checks whether a guard expression requires `days` (and any other calendar parts) to be absent
/// before taking an early return, or present before invoking the wall-clock wrapper.
fn condition_skips_wall_when_no_calendar(
    expr: &Expression<'_>,
    parts_param: Option<&str>,
    calendar_flags: &BTreeSet<String>,
    negate: bool,
) -> bool {
    if !negate {
        match unwrap_expr(expr) {
            Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
                condition_skips_wall_when_no_calendar(&u.argument, parts_param, calendar_flags, true)
            }
            Expression::LogicalExpression(l) if l.operator == LogicalOperator::And => {
                expr_checks_days_absent(&l.left, parts_param, calendar_flags)
                    || expr_checks_days_absent(&l.right, parts_param, calendar_flags)
            }
            other => expr_checks_days_absent(other, parts_param, calendar_flags),
        }
    } else {
        if let Some(name) = expr_ident(expr)
            && calendar_flags.contains(name)
        {
            return true;
        }
        expr_mentions_calendar_prop(expr, parts_param, "days")
    }
}

fn expr_checks_days_absent(expr: &Expression<'_>, parts_param: Option<&str>, calendar_flags: &BTreeSet<String>) -> bool {
    match unwrap_expr(expr) {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            if let Some(name) = expr_ident(&u.argument)
                && calendar_flags.contains(name)
            {
                return true;
            }
            expr_mentions_calendar_prop(&u.argument, parts_param, "days")
        }
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
            (expr_mentions_calendar_prop(&b.left, parts_param, "days") && is_zero_or_nullish(&b.right))
                || (expr_mentions_calendar_prop(&b.right, parts_param, "days") && is_zero_or_nullish(&b.left))
        }
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::And => {
            expr_checks_days_absent(&l.left, parts_param, calendar_flags) || expr_checks_days_absent(&l.right, parts_param, calendar_flags)
        }
        _ => false,
    }
}

fn is_zero_or_nullish(expr: &Expression<'_>) -> bool {
    match unwrap_expr(expr) {
        Expression::NumericLiteral(n) => n.value == 0.0,
        Expression::NullLiteral(_) => true,
        Expression::Identifier(id) => id.name.as_str() == "undefined",
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Function-Level Extraction of Elapsed Arithmetic Operations
// ---------------------------------------------------------------------------

enum CallbackBody<'a> {
    Stmts(&'a [Statement<'a>]),
    Expr(&'a Expression<'a>),
}

struct WrapperCall<'a> {
    callee: String,
    self_arg: Option<&'a Expression<'a>>,
    callback_param: String,
    callback_body: CallbackBody<'a>,
    explicit_disambiguation: Option<DisambiguationMode>,
}

fn parse_wrapper_call<'a>(call: &'a oxc_ast::ast::CallExpression<'a>, ctx: &FileContext) -> Option<WrapperCall<'a>> {
    let raw_callee = callee_name(&call.callee)?;
    let resolved = ctx.resolve_alias(&raw_callee).to_string();
    // Look for `(self, (date) => { ... }, opts?)` or `self.mutate((date) => { ... })`.
    let (self_arg, cb_idx) = if call.arguments.len() >= 2
        && matches!(
            call.arguments[1].as_expression().map(unwrap_expr),
            Some(Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
        ) {
        (call.arguments[0].as_expression(), 1usize)
    } else if !call.arguments.is_empty()
        && matches!(
            call.arguments[0].as_expression().map(unwrap_expr),
            Some(Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_))
        )
    {
        (None, 0usize)
    } else {
        return None;
    };

    let cb_expr = unwrap_expr(call.arguments[cb_idx].as_expression()?);
    let (callback_param, callback_body) = match cb_expr {
        Expression::ArrowFunctionExpression(arrow) => {
            let p = arrow.params.items.first().and_then(|item| binding_ident(&item.pattern))?;
            let body = match &arrow.body {
                ArrowFunctionBody::FunctionBody(fb) => CallbackBody::Stmts(fb.statements.as_slice()),
                other => CallbackBody::Expr(other.as_expression()?),
            };
            (p, body)
        }
        Expression::FunctionExpression(f) => {
            let p = f.params.items.first().and_then(|item| binding_ident(&item.pattern))?;
            let body = f.body.as_deref()?;
            (p, CallbackBody::Stmts(body.statements.as_slice()))
        }
        _ => return None,
    };

    let explicit_disambiguation = call.arguments.get(cb_idx + 1).and_then(Argument::as_expression).and_then(extract_call_disambiguation);

    Some(WrapperCall { callee: resolved, self_arg, callback_param, callback_body, explicit_disambiguation })
}

fn extract_call_disambiguation(expr: &Expression<'_>) -> Option<DisambiguationMode> {
    match unwrap_expr(expr) {
        Expression::StringLiteral(s) => s.value.as_str().and_then(parse_disambiguation_lit),
        Expression::ObjectExpression(o) => {
            for prop in &o.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop
                    && property_key_name(&p.key) == Some("disambiguation")
                    && let Expression::StringLiteral(s) = unwrap_expr(&p.value)
                {
                    return s.value.as_str().and_then(parse_disambiguation_lit);
                }
            }
            None
        }
        _ => None,
    }
}

#[derive(Default)]
struct OpBuilder {
    epoch_effects: MutatorEffects,
    wall_effects: MutatorEffects,
    unresolved_effects: MutatorEffects,
    epoch_wrapper_site: Option<ElapsedSite>,
    wall_wrapper_site: Option<ElapsedSite>,
    projection_site: Option<ElapsedSite>,
    inverse_site: Option<ElapsedSite>,
    early_return_site: Option<ElapsedSite>,
    has_epoch_step: bool,
    has_wall_step: bool,
    wall_is_conditional: bool,
    shifted_var: Option<String>,
    calendar_flags: BTreeSet<String>,
    disambiguation: Option<DisambiguationMode>,
    blockers: Vec<String>,
}

fn analyze_callable(def: &CallableDef<'_>, env: &ExtractEnv<'_>, digest: &str) -> Option<ElapsedArithmeticIr> {
    let ctx = env.ctx;
    // Skip helpers/wrappers themselves.
    if ctx.projections.contains_key(&def.name)
        || ctx.inverses.contains_key(&def.name)
        || ctx.epoch_maps.contains_key(&def.name)
        || ctx.epoch_wrappers.contains_key(&def.name)
        || ctx.wall_wrappers.contains_key(&def.name)
        || ctx.set_time_helpers.contains_key(&def.name)
    {
        return None;
    }

    let parts_param = def.params.get(1).map(String::as_str).or_else(|| def.params.first().map(String::as_str));
    let mut builder = OpBuilder::default();

    // Check function-level blockers (custom calendar / formatter fallback directly inside the op).
    let fn_scan = scan_callable(def);
    if let Some(ref msg) = fn_scan.has_custom_calendar {
        builder.blockers.push(msg.clone());
    }
    if let Some(ref msg) = fn_scan.has_formatter_fallback {
        builder.blockers.push(msg.clone());
    }

    match def.body {
        CallableBody::Expr(expr) => {
            inspect_op_expr(expr, None, parts_param, env, false, &mut builder);
        }
        CallableBody::Block(stmts) => {
            inspect_op_stmts(stmts, parts_param, env, false, &mut builder);
        }
    }

    // Check for inline projection + date mutation + inverse (without named wrapper helpers).
    if !builder.has_wall_step && !builder.has_epoch_step && builder.unresolved_effects.units.is_empty() {
        try_extract_inline_projected_op(def, parts_param, env, &mut builder);
    }

    let total_elapsed = builder.epoch_effects.units.len() + builder.wall_effects.units.len() + builder.unresolved_effects.units.len();
    if total_elapsed == 0 {
        return None;
    }

    // Require zoned / wall-clock machinery (either in this function or in its module) so ordinary
    // non-zoned Date helpers do not emit spurious cases.
    if !builder.has_wall_step && !ctx.has_zoned_machinery && builder.unresolved_effects.units.is_empty() && builder.blockers.is_empty() {
        return None;
    }

    // If an unresolved wrapper mutated elapsed units in a file without zoned context or calendar ops, skip.
    if !builder.has_wall_step && !builder.has_epoch_step && !ctx.has_zoned_machinery && !builder.unresolved_effects.handles_days {
        return None;
    }

    let mut units = [
        UnitMultiplierIr::absent(ElapsedUnit::Milliseconds),
        UnitMultiplierIr::absent(ElapsedUnit::Seconds),
        UnitMultiplierIr::absent(ElapsedUnit::Minutes),
        UnitMultiplierIr::absent(ElapsedUnit::Hours),
    ];

    // Determine consistent arithmetic direction (`+1` for add, `-1` for pure subtract).
    let mut positive_signs = 0usize;
    let mut negative_signs = 0usize;
    for (_, _, sign, _, _) in builder.epoch_effects.units.iter().chain(&builder.wall_effects.units).chain(&builder.unresolved_effects.units)
    {
        if *sign < 0 {
            negative_signs += 1;
        } else {
            positive_signs += 1;
        }
    }
    let direction = if negative_signs > 0 && positive_signs == 0 { -1 } else { 1 };

    let mut merge_unit = |unit: ElapsedUnit, mult: Option<i64>, sign: i64, frac: bool, on_wall: bool, site: ElapsedSite| {
        let slot = &mut units[unit.index()];
        // Adjust extracted multiplier by the call's sign relative to the function's overall direction.
        let effective = mult.and_then(|m| m.checked_mul(sign * direction));
        slot.multiplier_ms = match (slot.multiplier_ms, effective) {
            (None, v) => v,
            (Some(prev), Some(v)) => prev.checked_add(v),
            (Some(_), None) => None,
        };
        slot.on_wall |= on_wall;
        slot.has_fractional_clipping |= frac;
        if slot.site.is_none() {
            slot.site = Some(site);
        }
    };

    for (u, m, s, f, site) in builder.epoch_effects.units {
        merge_unit(u, m, s, f, false, site);
    }
    for (u, m, s, f, site) in builder.wall_effects.units {
        merge_unit(u, m, s, f, true, site);
    }
    for (u, m, s, f, site) in builder.unresolved_effects.units {
        merge_unit(u, m, s, f, false, site);
    }

    let mut unknown_reasons = builder.blockers;
    unknown_reasons.extend(builder.epoch_effects.blockers);
    unknown_reasons.extend(builder.wall_effects.blockers);
    unknown_reasons.extend(builder.unresolved_effects.blockers);

    for slot in &units {
        if slot.has_fractional_clipping {
            unknown_reasons.push(format!("fractional clipping on `{}` prevents exact integer millisecond proof", slot.unit.label()));
        }
        if slot.site.is_some() && slot.multiplier_ms.is_none() {
            unknown_reasons.push(format!("unknown temporal intent: non-constant multiplier for `{}`", slot.unit.label()));
        }
    }

    let any_on_wall = units.iter().any(|u| u.on_wall);
    let placement = if any_on_wall {
        ElapsedPlacement::ProjectedWall
    } else if builder.has_epoch_step && builder.has_wall_step {
        if builder.wall_is_conditional { ElapsedPlacement::EpochThenConditionalWall } else { ElapsedPlacement::EpochThenUnconditionalWall }
    } else {
        ElapsedPlacement::EpochOnly
    };

    let handles_days = builder.wall_effects.handles_days || builder.epoch_effects.handles_days || builder.unresolved_effects.handles_days;
    let day_site = builder.wall_effects.day_site.or(builder.epoch_effects.day_site).or(builder.unresolved_effects.day_site);
    let has_weeks = builder.wall_effects.has_weeks || builder.epoch_effects.has_weeks || builder.unresolved_effects.has_weeks;
    let has_months = builder.wall_effects.has_months || builder.epoch_effects.has_months || builder.unresolved_effects.has_months;
    let has_years = builder.wall_effects.has_years || builder.epoch_effects.has_years || builder.unresolved_effects.has_years;

    // Deduplicate unknown reasons preserving order.
    let mut deduped_unknown = Vec::new();
    for reason in unknown_reasons {
        if !deduped_unknown.contains(&reason) {
            deduped_unknown.push(reason);
        }
    }

    Some(ElapsedArithmeticIr {
        path: env.path.to_string(),
        source_digest: digest.to_string(),
        fn_name: def.name.clone(),
        site: env.site(def.span, format!("zoned date-time arithmetic `{}`", def.name)),
        elapsed_wrapper_site: builder.epoch_wrapper_site,
        wall_wrapper_site: builder.wall_wrapper_site,
        projection_site: builder.projection_site,
        inverse_site: builder.inverse_site,
        early_return_site: builder.early_return_site,
        placement,
        disambiguation: builder.disambiguation.unwrap_or(DisambiguationMode::Compatible),
        direction,
        units,
        handles_days,
        day_site,
        has_weeks,
        has_months,
        has_years,
        unknown_reasons: deduped_unknown,
    })
}

fn inspect_op_stmts(
    stmts: &[Statement<'_>],
    parts_param: Option<&str>,
    env: &ExtractEnv<'_>,
    under_calendar_guard: bool,
    builder: &mut OpBuilder,
) {
    let mut saw_early_return_skip = under_calendar_guard;
    for stmt in stmts {
        match stmt {
            Statement::BlockStatement(b) => {
                inspect_op_stmts(&b.body, parts_param, env, saw_early_return_skip, builder);
            }
            Statement::VariableDeclaration(vd) => {
                for d in &vd.declarations {
                    let bound = binding_ident(&d.id);
                    if let Some(init) = &d.init {
                        if let Some(ref name) = bound
                            && expr_mentions_calendar_prop(init, parts_param, "days")
                        {
                            builder.calendar_flags.insert(name.clone());
                        }
                        inspect_op_expr(init, bound.as_deref(), parts_param, env, saw_early_return_skip, builder);
                    }
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    inspect_op_expr(arg, None, parts_param, env, saw_early_return_skip, builder);
                }
            }
            Statement::ExpressionStatement(e) => {
                inspect_op_expr(&e.expression, None, parts_param, env, saw_early_return_skip, builder);
            }
            Statement::IfStatement(i) => {
                // Pattern 1: `if (!parts.days && !parts.weeks && ...) { return shifted }`
                if stmt_returns_ident(&i.consequent, builder.shifted_var.as_deref())
                    && condition_skips_wall_when_no_calendar(&i.test, parts_param, &builder.calendar_flags, false)
                {
                    saw_early_return_skip = true;
                    builder.early_return_site = Some(env.site(i.span, "early return when no calendar parts"));
                    if let Some(alt) = &i.alternate {
                        inspect_op_stmt(alt, parts_param, env, true, builder);
                    }
                    continue;
                }
                // Pattern 2: `if (parts.days || parts.weeks || ...) { return mutate(shifted, ...) }`
                let positive_guard = condition_skips_wall_when_no_calendar(&i.test, parts_param, &builder.calendar_flags, true);
                if positive_guard && builder.early_return_site.is_none() {
                    builder.early_return_site = Some(env.site(i.span, "calendar-part guard before wall projection"));
                }
                inspect_op_stmt(&i.consequent, parts_param, env, saw_early_return_skip || positive_guard, builder);
                if let Some(alt) = &i.alternate {
                    inspect_op_stmt(alt, parts_param, env, saw_early_return_skip, builder);
                }
            }
            _ => {}
        }
    }
}

fn inspect_op_stmt(
    stmt: &Statement<'_>,
    parts_param: Option<&str>,
    env: &ExtractEnv<'_>,
    under_calendar_guard: bool,
    builder: &mut OpBuilder,
) {
    match stmt {
        Statement::BlockStatement(b) => {
            inspect_op_stmts(&b.body, parts_param, env, under_calendar_guard, builder);
        }
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                inspect_op_expr(arg, None, parts_param, env, under_calendar_guard, builder);
            }
        }
        Statement::ExpressionStatement(e) => {
            inspect_op_expr(&e.expression, None, parts_param, env, under_calendar_guard, builder);
        }
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                let bound = binding_ident(&d.id);
                if let Some(init) = &d.init {
                    inspect_op_expr(init, bound.as_deref(), parts_param, env, under_calendar_guard, builder);
                }
            }
        }
        Statement::IfStatement(_) => {
            inspect_op_stmts(std::slice::from_ref(stmt), parts_param, env, under_calendar_guard, builder);
        }
        _ => {}
    }
}

fn stmt_returns_ident(stmt: &Statement<'_>, target: Option<&str>) -> bool {
    let Some(target) = target else { return false };
    match stmt {
        Statement::ReturnStatement(r) => r.argument.as_ref().and_then(expr_ident) == Some(target),
        Statement::BlockStatement(b) => b.body.len() == 1 && stmt_returns_ident(&b.body[0], Some(target)),
        _ => false,
    }
}

fn inspect_op_expr(
    expr: &Expression<'_>,
    bound_var: Option<&str>,
    parts_param: Option<&str>,
    env: &ExtractEnv<'_>,
    under_calendar_guard: bool,
    builder: &mut OpBuilder,
) {
    let ctx = env.ctx;
    match unwrap_expr(expr) {
        Expression::ConditionalExpression(c) => {
            let guard = condition_skips_wall_when_no_calendar(&c.test, parts_param, &builder.calendar_flags, true);
            inspect_op_expr(&c.consequent, bound_var, parts_param, env, under_calendar_guard || guard, builder);
            let neg_guard = condition_skips_wall_when_no_calendar(&c.test, parts_param, &builder.calendar_flags, false);
            inspect_op_expr(&c.alternate, bound_var, parts_param, env, under_calendar_guard || neg_guard, builder);
        }
        Expression::AssignmentExpression(a) => {
            let target_name = match &a.left {
                AssignmentTarget::AssignmentTargetIdentifier(id) => Some(id.name.as_str()),
                _ => None,
            };
            inspect_op_expr(&a.right, target_name, parts_param, env, under_calendar_guard, builder);
        }
        Expression::CallExpression(call) => {
            if let Some(wc) = parse_wrapper_call(call, ctx) {
                if let Some(wall) = ctx.wall_wrappers.get(&wc.callee) {
                    builder.has_wall_step = true;
                    builder.wall_is_conditional |= under_calendar_guard;
                    builder.wall_wrapper_site = Some(wall.site.clone());
                    if builder.projection_site.is_none() {
                        builder.projection_site = wall.projection_site.clone();
                    }
                    if builder.inverse_site.is_none() {
                        builder.inverse_site = wall.inverse_site.clone();
                    }
                    builder.disambiguation = wc.explicit_disambiguation.or(Some(wall.default_mode));
                    builder.blockers.extend(wall.blockers.clone());
                    if wc.explicit_disambiguation == Some(DisambiguationMode::Reject) {
                        builder.blockers.push("disambiguation mode `reject` is outside compatible/earlier/later model".to_string());
                    }
                    collect_callback_body_effects(&wc.callback_param, parts_param, &wc.callback_body, env, &mut builder.wall_effects);
                    // Nested call inside `self_arg`, e.g. `mutate(mutateUtc(self, ...), ...)`.
                    if let Some(self_arg) = wc.self_arg {
                        inspect_op_expr(self_arg, None, parts_param, env, false, builder);
                    }
                    return;
                }
                if let Some(epoch) = ctx.epoch_wrappers.get(&wc.callee) {
                    builder.has_epoch_step = true;
                    builder.epoch_wrapper_site = Some(epoch.site.clone());
                    if let Some(name) = bound_var {
                        builder.shifted_var = Some(name.to_string());
                    }
                    collect_callback_body_effects(&wc.callback_param, parts_param, &wc.callback_body, env, &mut builder.epoch_effects);
                    return;
                }
                if ctx.epoch_maps.contains_key(&wc.callee) {
                    // Direct `mapEpochMillis(self, (ms) => ms + parts.hours * 3600000)`.
                    let mut effects = MutatorEffects::default();
                    collect_epoch_map_delta(&wc.callback_param, parts_param, &wc.callback_body, env, &mut effects);
                    if !effects.units.is_empty() {
                        builder.has_epoch_step = true;
                        builder.epoch_wrapper_site = ctx.epoch_maps.get(&wc.callee).cloned();
                        if let Some(name) = bound_var {
                            builder.shifted_var = Some(name.to_string());
                        }
                        builder.epoch_effects.units.extend(effects.units);
                        builder.epoch_effects.blockers.extend(effects.blockers);
                        return;
                    }
                }
                // Unresolved/imported wrapper mutating Date with elapsed units -> Unknown temporal intent.
                if ctx.imported.contains(&wc.callee) || ctx.has_zoned_machinery {
                    let mut probe = MutatorEffects::default();
                    collect_callback_body_effects(&wc.callback_param, parts_param, &wc.callback_body, env, &mut probe);
                    if !probe.units.is_empty() {
                        builder.blockers.push(format!(
                            "unknown temporal intent: unresolved date wrapper `{}` hides whether Date is UTC epoch or projected wall clock",
                            wc.callee
                        ));
                        builder.unresolved_effects.units.extend(probe.units);
                        builder.unresolved_effects.handles_days |= probe.handles_days;
                        builder.unresolved_effects.has_weeks |= probe.has_weeks;
                        builder.unresolved_effects.has_months |= probe.has_months;
                        builder.unresolved_effects.has_years |= probe.has_years;
                        builder.unresolved_effects.blockers.extend(probe.blockers);
                        return;
                    }
                }
            }
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    inspect_op_expr(e, None, parts_param, env, under_calendar_guard, builder);
                }
            }
        }
        _ => {}
    }
}

fn collect_callback_body_effects(
    cb_param: &str,
    parts_param: Option<&str>,
    body: &CallbackBody<'_>,
    env: &ExtractEnv<'_>,
    out: &mut MutatorEffects,
) {
    match body {
        CallbackBody::Stmts(stmts) => {
            collect_mutator_callback_effects(cb_param, parts_param, stmts, env, false, out);
        }
        CallbackBody::Expr(expr) => {
            let local_deltas = LocalDeltas::new();
            inspect_mutator_expr(expr, cb_param, parts_param, env, false, &local_deltas, out);
        }
    }
}

fn collect_epoch_map_delta(
    ms_param: &str,
    parts_param: Option<&str>,
    body: &CallbackBody<'_>,
    env: &ExtractEnv<'_>,
    out: &mut MutatorEffects,
) {
    let mut inspect = |expr: &Expression<'_>| {
        if let Expression::BinaryExpression(b) = unwrap_expr(expr)
            && matches!(b.operator, BinaryOperator::Addition | BinaryOperator::Subtraction)
        {
            let sign = if b.operator == BinaryOperator::Addition { 1 } else { -1 };
            if expr_ident(&b.left) == Some(ms_param) {
                record_delta_terms(&b.right, sign, parts_param, env, b.span, out);
            } else if sign == 1 && expr_ident(&b.right) == Some(ms_param) {
                record_delta_terms(&b.left, 1, parts_param, env, b.span, out);
            }
        }
    };
    match body {
        CallbackBody::Expr(e) => inspect(e),
        CallbackBody::Stmts(stmts) => {
            for stmt in *stmts {
                let expr = match stmt {
                    Statement::ReturnStatement(r) => r.argument.as_ref(),
                    Statement::ExpressionStatement(e) => Some(&e.expression),
                    _ => None,
                };
                if let Some(expr) = expr {
                    inspect(expr);
                }
            }
        }
    }
}

/// Handles functions that inline wall-clock projection + Date mutation + inverse disambiguation
/// directly inside one body instead of calling a separate `mutate` wrapper helper.
fn try_extract_inline_projected_op(def: &CallableDef<'_>, parts_param: Option<&str>, env: &ExtractEnv<'_>, builder: &mut OpBuilder) {
    let ctx = env.ctx;
    let CallableBody::Block(stmts) = def.body else { return };
    let mut projected_date_var: Option<String> = None;
    let mut has_inverse_call = false;

    for stmt in stmts {
        if let Statement::VariableDeclaration(vd) = stmt {
            for d in &vd.declarations {
                let Some(name) = binding_ident(&d.id) else { continue };
                let Some(init) = &d.init else { continue };
                match unwrap_expr(init) {
                    Expression::CallExpression(call) => {
                        if let Some(c) = callee_name(&call.callee)
                            && let Some(p) = ctx.projections.get(ctx.resolve_alias(&c))
                        {
                            projected_date_var = Some(name);
                            builder.projection_site = Some(p.site.clone());
                            builder.blockers.extend(p.blockers.clone());
                        }
                    }
                    Expression::NewExpression(n) if callee_name(&n.callee).as_deref() == Some("Date") => {
                        if let Some(ref prev) = projected_date_var
                            && let Some(arg) = n.arguments.first().and_then(Argument::as_expression)
                            && is_date_get_time(arg, prev)
                        {
                            projected_date_var = Some(name);
                        }
                    }
                    _ => {}
                }
            }
        }
        if let Statement::ReturnStatement(r) = stmt
            && let Some(arg) = &r.argument
            && let Expression::CallExpression(call) = unwrap_expr(arg)
            && let Some(c) = callee_name(&call.callee)
            && let Some(inv) = ctx.inverses.get(ctx.resolve_alias(&c))
        {
            has_inverse_call = true;
            builder.inverse_site = Some(inv.site.clone());
            builder.disambiguation = Some(inv.default_mode);
            builder.blockers.extend(inv.blockers.clone());
        }
    }

    if let Some(date_var) = projected_date_var
        && has_inverse_call
    {
        collect_mutator_callback_effects(&date_var, parts_param, stmts, env, false, &mut builder.wall_effects);
        if !builder.wall_effects.units.is_empty() {
            builder.has_wall_step = true;
        }
    }
}

fn extract_file(path: &str, text: &str) -> Vec<ElapsedArithmeticIr> {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return Vec::new();
    }
    let lines = LineIndex::new(text);
    let digest = digest_text(text);

    let mut callables = Vec::new();
    let mut consts = BTreeMap::new();
    let mut imported = BTreeSet::new();
    let mut aliases = BTreeMap::new();
    collect_module_items(&parsed.program.body, &mut callables, &mut consts, &mut imported, &mut aliases);

    let ctx = build_file_context(path, text, &lines, &callables, consts, imported, aliases);
    let env = ExtractEnv { path, text, lines: &lines, ctx: &ctx };

    let mut out = Vec::new();
    for def in &callables {
        if let Some(op) = analyze_callable(def, &env, &digest) {
            out.push(op);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unit_multiplier_eval_handles_products_and_constants() {
        let mut consts = BTreeMap::new();
        consts.insert("MS_PER_HOUR".to_string(), 3_600_000);
        let allocator = Allocator::default();
        let src = "const x = parts.hours * 60 * 60 * 1000; const y = parts.hours * 3600000; const z = parts.hours * MS_PER_HOUR;";
        let parsed = Parser::new(&allocator, src, SourceType::ts()).parse();
        assert!(parsed.diagnostics.is_empty());
        for stmt in &parsed.program.body {
            let Statement::VariableDeclaration(vd) = stmt else { continue };
            let init = vd.declarations[0].init.as_ref().unwrap();
            let (unit, mult, frac) = extract_unit_term(init, Some("parts"), &consts).unwrap();
            assert_eq!(unit, ElapsedUnit::Hours);
            assert_eq!(mult, Some(3_600_000));
            assert!(!frac);
        }
    }
}
