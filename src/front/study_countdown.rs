//! Front-end Oxc AST extractor for `--study countdown` (Clamped Timer Countdown & Progress Prover).
//!
//! Extracts multi-chunk `setTimeout` scheduling helpers clamped at a positive constant cap `H`
//! (e.g. `2_147_483_647`, `0x7fffffff`, `2 ** 31 - 1`, or local/imported constants), separates
//! entry edges (new deadline) from continuation edges (callback re-arming), tracks `elapsed = 0`
//! resets across wrapper chains, detects unmodeled hazards (hidden external writes, wall-clock
//! recurrences, overlapping uncancelled timer owners, non-integer/overflowing arithmetic), and
//! emits a parser-free `CountdownProgramIr` for `src/study/countdown.rs`.

use crate::front::local::LineIndex;
use crate::model::{FileKind, Program};
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, Class, ClassElement,
    Declaration, ExportDefaultDeclarationKind, Expression, ImportDeclarationSpecifier, MethodDefinitionKind, ObjectPropertyKind,
    PropertyKey, Statement, UnaryOperator, VariableDeclaration, VariableDeclarationKind,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_FUNCTIONS: usize = 16;
pub const MAX_INTERVAL_CELLS: usize = 32;
pub const MAX_STATES: usize = 256;
pub const MAX_SAFE_INTEGER: u64 = 9_007_199_254_740_991;

const NON_PROD_SEGMENTS: &[&str] =
    &["fixtures", "__fixtures__", "snapshots", "__snapshots__", "codegen", "generated", "__generated__", "mocks", "__mocks__", "__tests__"];

// ---------------------------------------------------------------------------
// Public Parser-Free IR
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CountdownSite {
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub label: String,
    pub excerpt: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CapValue {
    /// Resolved positive safe integer cap H (in ms).
    Known(u64),
    /// Resolved to an invalid constant (non-integer, <= 0, NaN, Infinity, > MAX_SAFE_INTEGER).
    Invalid { expr: String, reason: String },
    /// Could not resolve to a compile-time constant.
    Unresolved { expr: String },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClampKind {
    /// `min(remaining, H)` via `Math.min`, ternary, or guarded `if` clamp.
    Min { inclusive_tie: bool },
    /// Inverted clamp `max(remaining, H)` that schedules at least `H` even when `remaining < H`.
    Max,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CreditExpr {
    /// Credits the scheduled chunk (`elapsed += wait`, or recursive `remaining - wait`).
    Chunk,
    /// Credits the cap constant (`elapsed += H`, or recursive `remaining - H`).
    Cap,
    /// Credits a constant integer offset (`elapsed += k`).
    Constant(i64),
    /// Leaves elapsed/remaining unchanged before continuing.
    None,
    /// Unmodeled, non-integer, or wall-clock elapsed update.
    Unmodeled(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ContinueCond {
    /// Continue while `elapsed_after < D` (equivalently `D - elapsed_after > 0`).
    ElapsedLtDelay,
    /// Continue while `elapsed_after <= D` (off-by-one: continues at `elapsed_after == D`).
    ElapsedLeDelay,
    /// Continue while `remaining_before > H` (equivalently `remaining_before > chunk`).
    RemainingGtCap,
    /// Continue while `remaining_before >= H` (tie at `remaining == H` schedules an extra chunk).
    RemainingGeCap,
    /// Unconditional continuation inside the timer callback.
    Always,
    /// Unmodeled continuation predicate.
    Unmodeled,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SchedulerBodyIr {
    pub resets_elapsed: bool,
    pub reset_site: Option<CountdownSite>,
    pub clears_timer: bool,
    pub cap: CapValue,
    pub cap_site: Option<CountdownSite>,
    pub clamp_kind: ClampKind,
    pub clamp_site: CountdownSite,
    pub timer_site: CountdownSite,
    pub credit: CreditExpr,
    pub continue_cond: ContinueCond,
    pub continue_target: Option<usize>,
    pub continue_site: Option<CountdownSite>,
    pub has_terminal_action: bool,
    pub terminal_site: Option<CountdownSite>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CountdownFnBody {
    /// Synchronous wrapper that optionally resets `elapsed = 0` / clears timer and delegates to `next_fn`.
    Wrapper { resets_elapsed: bool, reset_site: Option<CountdownSite>, clears_timer: bool, next_fn: usize },
    /// Scheduling helper that computes remaining/chunk, arms `setTimeout`, credits elapsed, and branches.
    Scheduler(Box<SchedulerBodyIr>),
    /// Function in the component whose body could not be modeled cleanly.
    Opaque { reason: String },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CountdownFnIr {
    pub name: String,
    pub site: CountdownSite,
    pub body: CountdownFnBody,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CountdownComponentIr {
    pub path: String,
    pub container_name: String,
    pub entry_fn: usize,
    pub scheduler_fn: usize,
    pub delay_var: Option<String>,
    pub elapsed_var: Option<String>,
    pub timer_var: Option<String>,
    pub functions: Vec<CountdownFnIr>,
    pub has_seconds_delay_source: bool,
    pub entry_call_sites: Vec<CountdownSite>,
    pub source_digests: Vec<(String, String)>,
    pub unknown_reasons: Vec<String>,
    pub function_count_exceeded: Option<usize>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CountdownProgramIr {
    pub components: Vec<CountdownComponentIr>,
}

// ---------------------------------------------------------------------------
// Entry Point
// ---------------------------------------------------------------------------

/// Extracts all clamped timer countdown components across `program` deterministically.
pub fn extract_program(program: &Program) -> CountdownProgramIr {
    let mut file_texts: BTreeMap<String, (String, String)> = BTreeMap::new();
    for file in &program.files {
        if file.kind != FileKind::Source || !file.parsed || is_non_prod_path(file.path.as_str()) {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        file_texts.insert(file.path.as_str().to_string(), (text.to_string(), digest_text(text)));
    }

    let mut const_cache: BTreeMap<String, ModuleConstTable> = BTreeMap::new();
    let mut components: Vec<CountdownComponentIr> = Vec::new();

    for (path, (text, digest)) in &file_texts {
        if !text.contains("setTimeout") {
            continue;
        }
        components.extend(extract_file(path, text, digest, &file_texts, &mut const_cache));
    }

    components.sort_by(|a, b| {
        a.path
            .cmp(&b.path)
            .then_with(|| a.container_name.cmp(&b.container_name))
            .then_with(|| a.functions.get(a.scheduler_fn).map(|f| f.site.line).cmp(&b.functions.get(b.scheduler_fn).map(|f| f.site.line)))
            .then_with(|| a.functions.get(a.entry_fn).map(|f| &f.name).cmp(&b.functions.get(b.entry_fn).map(|f| &f.name)))
    });

    CountdownProgramIr { components }
}

fn is_non_prod_path(path: &str) -> bool {
    path.split('/').any(|seg| NON_PROD_SEGMENTS.contains(&seg))
}

fn digest_text(text: &str) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    format!("fnv1a:{hash:016x}")
}

fn make_site(path: &str, text: &str, lines: &LineIndex<'_>, span: Span, label: impl Into<String>) -> CountdownSite {
    let sp = lines.span(span.start, span.end);
    let raw = text.get(span.start as usize..span.end as usize).unwrap_or("");
    CountdownSite { path: path.to_string(), line: sp.line, column: sp.column, label: label.into(), excerpt: trim_excerpt(raw, 220) }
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

fn span_text(text: &str, span: Span) -> &str {
    text.get(span.start as usize..span.end as usize).unwrap_or("")
}

// ---------------------------------------------------------------------------
// Exact JS Constant Evaluation & Cross-File Constant Resolution
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum ConstEval {
    Int(i128),
    Invalid { expr: String, reason: String },
    Unresolved,
}

#[derive(Debug, Clone)]
struct ResolvedConst {
    val: ConstEval,
    site: CountdownSite,
    source_path: String,
    source_digest: String,
}

#[derive(Debug, Clone, Default)]
struct ModuleConstTable {
    locals: BTreeMap<String, ResolvedConst>,
    objects: BTreeMap<String, BTreeMap<String, ResolvedConst>>,
    exports: BTreeMap<String, ResolvedConst>,
    export_objects: BTreeMap<String, BTreeMap<String, ResolvedConst>>,
    default_export: Option<ResolvedConst>,
    default_object: BTreeMap<String, ResolvedConst>,
}

fn load_module_consts(
    path: &str,
    file_texts: &BTreeMap<String, (String, String)>,
    cache: &mut BTreeMap<String, ModuleConstTable>,
    visiting: &mut BTreeSet<String>,
) -> ModuleConstTable {
    if let Some(cached) = cache.get(path) {
        return cached.clone();
    }
    if !visiting.insert(path.to_string()) {
        return ModuleConstTable::default();
    }
    let Some((text, digest)) = file_texts.get(path) else {
        visiting.remove(path);
        return ModuleConstTable::default();
    };

    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    let lines = LineIndex::new(text);

    let mut table = ModuleConstTable::default();

    for stmt in &parsed.program.body {
        let Statement::ImportDeclaration(imp) = stmt else { continue };
        let Some(spec_str) = imp.source.value.as_str() else { continue };
        let Some(target) = resolve_relative_module(path, spec_str, file_texts) else {
            continue;
        };
        let target_table = load_module_consts(&target, file_texts, cache, visiting);
        let Some(specs) = &imp.specifiers else { continue };
        for spec in specs {
            match spec {
                ImportDeclarationSpecifier::ImportSpecifier(s) => {
                    let imported = s.imported.name().as_str();
                    let local = s.local.name.as_str().to_string();
                    if let Some(rc) = target_table.exports.get(imported) {
                        table.locals.insert(local.clone(), rc.clone());
                    }
                    if let Some(obj) = target_table.export_objects.get(imported) {
                        table.objects.insert(local, obj.clone());
                    }
                }
                ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => {
                    let local = s.local.name.as_str().to_string();
                    if let Some(rc) = &target_table.default_export {
                        table.locals.insert(local.clone(), rc.clone());
                    }
                    if !target_table.default_object.is_empty() {
                        table.objects.insert(local, target_table.default_object.clone());
                    }
                }
                ImportDeclarationSpecifier::ImportNamespaceSpecifier(s) => {
                    let local = s.local.name.as_str().to_string();
                    if !target_table.exports.is_empty() {
                        table.objects.insert(local, target_table.exports.clone());
                    }
                }
            }
        }
    }

    for stmt in &parsed.program.body {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                collect_var_consts(vd, false, path, text, digest, &lines, &mut table);
            }
            Statement::ExportDeclaration(ed) => {
                if let Declaration::VariableDeclaration(vd) = &ed.declaration {
                    collect_var_consts(vd, true, path, text, digest, &lines, &mut table);
                }
            }
            Statement::ExportFromDeclaration(ef) => {
                if let Some(spec_str) = ef.source.value.as_str()
                    && let Some(target) = resolve_relative_module(path, spec_str, file_texts)
                {
                    let target_table = load_module_consts(&target, file_texts, cache, visiting);
                    for spec in &ef.specifiers {
                        let orig = spec.local.name().as_str();
                        let exp = spec.exported.name().as_str().to_string();
                        if let Some(rc) = target_table.exports.get(orig) {
                            table.exports.insert(exp.clone(), rc.clone());
                        }
                        if let Some(obj) = target_table.export_objects.get(orig) {
                            table.export_objects.insert(exp, obj.clone());
                        }
                    }
                }
            }
            Statement::ExportNamedDeclaration(en) => {
                for spec in &en.specifiers {
                    let local = spec.local.name().as_str();
                    let exp = spec.exported.name().as_str().to_string();
                    if let Some(rc) = table.locals.get(local).cloned() {
                        table.exports.insert(exp.clone(), rc);
                    }
                    if let Some(obj) = table.objects.get(local).cloned() {
                        table.export_objects.insert(exp, obj);
                    }
                }
            }
            Statement::ExportDefaultDeclaration(ed) => {
                if let Some(expr) = ed.declaration.as_expression() {
                    let expr_u = unwrap_expr(expr);
                    if let Expression::ObjectExpression(obj) = expr_u {
                        table.default_object = eval_object_consts(obj, path, text, digest, &lines, &table);
                    } else {
                        let val = eval_const_expr(expr_u, text, &table.locals, &table.objects, 0);
                        if !matches!(val, ConstEval::Unresolved) {
                            let site = make_site(path, text, &lines, expr_u.span(), "default exported timer cap");
                            table.default_export =
                                Some(ResolvedConst { val, site, source_path: path.to_string(), source_digest: digest.to_string() });
                        }
                    }
                } else if let ExportDefaultDeclarationKind::Identifier(id) = &ed.declaration {
                    if let Some(rc) = table.locals.get(id.name.as_str()).cloned() {
                        table.default_export = Some(rc);
                    }
                    if let Some(obj) = table.objects.get(id.name.as_str()).cloned() {
                        table.default_object = obj;
                    }
                }
            }
            Statement::ExportAllDeclaration(ea) => {
                if let Some(spec_str) = ea.source.value.as_str()
                    && let Some(target) = resolve_relative_module(path, spec_str, file_texts)
                {
                    let target_table = load_module_consts(&target, file_texts, cache, visiting);
                    for (k, v) in target_table.exports {
                        table.exports.entry(k).or_insert(v);
                    }
                    for (k, v) in target_table.export_objects {
                        table.export_objects.entry(k).or_insert(v);
                    }
                }
            }
            _ => {}
        }
    }

    visiting.remove(path);
    cache.insert(path.to_string(), table.clone());
    table
}

fn collect_var_consts(
    vd: &VariableDeclaration<'_>,
    exported: bool,
    path: &str,
    text: &str,
    digest: &str,
    lines: &LineIndex<'_>,
    table: &mut ModuleConstTable,
) {
    if vd.kind != VariableDeclarationKind::Const {
        return;
    }
    for decl in &vd.declarations {
        let BindingPattern::BindingIdentifier(id) = &decl.id else { continue };
        let Some(init) = &decl.init else { continue };
        let name = id.name.as_str().to_string();
        let init_u = unwrap_expr(init);
        if let Expression::ObjectExpression(obj) = init_u {
            let props = eval_object_consts(obj, path, text, digest, lines, table);
            if !props.is_empty() {
                if exported {
                    table.export_objects.insert(name.clone(), props.clone());
                }
                table.objects.insert(name, props);
            }
            continue;
        }
        let val = eval_const_expr(init_u, text, &table.locals, &table.objects, 0);
        if !matches!(val, ConstEval::Unresolved) {
            let site = make_site(path, text, lines, decl.span, format!("constant `{name}`"));
            let rc = ResolvedConst { val, site, source_path: path.to_string(), source_digest: digest.to_string() };
            if exported {
                table.exports.insert(name.clone(), rc.clone());
            }
            table.locals.insert(name, rc);
        }
    }
}

fn eval_object_consts(
    obj: &oxc_ast::ast::ObjectExpression<'_>,
    path: &str,
    text: &str,
    digest: &str,
    lines: &LineIndex<'_>,
    table: &ModuleConstTable,
) -> BTreeMap<String, ResolvedConst> {
    let mut out = BTreeMap::new();
    for prop in &obj.properties {
        let ObjectPropertyKind::ObjectProperty(p) = prop else { continue };
        let Some(key_name) = prop_key_name(&p.key) else { continue };
        let val = eval_const_expr(unwrap_expr(&p.value), text, &table.locals, &table.objects, 0);
        if !matches!(val, ConstEval::Unresolved) {
            let site = make_site(path, text, lines, p.span, format!("constant property `{key_name}`"));
            out.insert(key_name, ResolvedConst { val, site, source_path: path.to_string(), source_digest: digest.to_string() });
        }
    }
    out
}

fn prop_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(str::to_string),
        _ => None,
    }
}

fn arrow_body_stmts<'a>(body: &'a ArrowFunctionBody<'a>) -> Option<&'a [Statement<'a>]> {
    match body {
        ArrowFunctionBody::FunctionBody(b) => Some(&b.statements),
        _ => None,
    }
}

fn resolve_relative_module(from_path: &str, spec: &str, file_texts: &BTreeMap<String, (String, String)>) -> Option<String> {
    if !spec.starts_with('.') {
        return None;
    }
    let dir = from_path.rsplit_once('/').map_or("", |(d, _)| d);
    let mut parts: Vec<&str> = if dir.is_empty() { Vec::new() } else { dir.split('/').collect() };
    for seg in spec.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            s => parts.push(s),
        }
    }
    let base = parts.join("/");
    let mut candidates = vec![base.clone()];
    for ext in [".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs"] {
        candidates.push(format!("{base}{ext}"));
    }
    for idx in ["/index.ts", "/index.tsx", "/index.mts", "/index.js", "/index.jsx", "/index.mjs"] {
        candidates.push(format!("{base}{idx}"));
    }
    for (from_ext, to_exts) in [(".js", &[".ts", ".tsx"][..]), (".mjs", &[".mts"][..]), (".cjs", &[".cts"][..])] {
        if let Some(stem) = base.strip_suffix(from_ext) {
            for te in to_exts {
                candidates.push(format!("{stem}{te}"));
            }
        }
    }
    candidates.into_iter().find(|cand| file_texts.contains_key(cand))
}

fn eval_const_expr(
    expr: &Expression<'_>,
    text: &str,
    locals: &BTreeMap<String, ResolvedConst>,
    objects: &BTreeMap<String, BTreeMap<String, ResolvedConst>>,
    depth: usize,
) -> ConstEval {
    if depth > 16 {
        return ConstEval::Unresolved;
    }
    let expr = unwrap_expr(expr);
    match expr {
        Expression::NumericLiteral(n) => {
            if !n.value.is_finite() {
                return ConstEval::Invalid { expr: span_text(text, n.span).to_string(), reason: "non-finite numeric literal".to_string() };
            }
            if n.value.fract() != 0.0 {
                return ConstEval::Invalid {
                    expr: span_text(text, n.span).to_string(),
                    reason: format!("non-integer numeric literal `{}`", span_text(text, n.span)),
                };
            }
            if n.value.abs() > MAX_SAFE_INTEGER as f64 {
                return ConstEval::Invalid {
                    expr: span_text(text, n.span).to_string(),
                    reason: "numeric literal exceeds IEEE-754 MAX_SAFE_INTEGER".to_string(),
                };
            }
            ConstEval::Int(n.value as i128)
        }
        Expression::BigIntLiteral(b) => ConstEval::Invalid {
            expr: span_text(text, b.span).to_string(),
            reason: "BigInt literal is outside exact IEEE-754 integer timer arithmetic".to_string(),
        },
        Expression::Identifier(id) => match id.name.as_str() {
            "Infinity" | "NaN" => {
                ConstEval::Invalid { expr: id.name.as_str().to_string(), reason: format!("non-finite constant `{}`", id.name) }
            }
            name => locals.get(name).map_or(ConstEval::Unresolved, |rc| rc.val.clone()),
        },
        Expression::StaticMemberExpression(mem) => {
            if let Expression::Identifier(obj) = unwrap_expr(&mem.object) {
                let obj_name = obj.name.as_str();
                let prop = mem.property.name.as_str();
                if obj_name == "Number" {
                    return match prop {
                        "MAX_SAFE_INTEGER" => ConstEval::Int(i128::from(MAX_SAFE_INTEGER)),
                        "POSITIVE_INFINITY" | "NEGATIVE_INFINITY" | "NaN" | "MAX_VALUE" => ConstEval::Invalid {
                            expr: format!("Number.{prop}"),
                            reason: format!("non-safe-integer numeric constant `Number.{prop}`"),
                        },
                        _ => ConstEval::Unresolved,
                    };
                }
                if let Some(map) = objects.get(obj_name)
                    && let Some(rc) = map.get(prop)
                {
                    return rc.val.clone();
                }
            }
            ConstEval::Unresolved
        }
        Expression::UnaryExpression(un) => {
            let inner = eval_const_expr(&un.argument, text, locals, objects, depth + 1);
            let ConstEval::Int(v) = inner else { return inner };
            match un.operator {
                UnaryOperator::UnaryPlus => ConstEval::Int(v),
                UnaryOperator::UnaryNegation => ConstEval::Int(-v),
                UnaryOperator::BitwiseNot => ConstEval::Int(i128::from(!(v as i32))),
                _ => ConstEval::Unresolved,
            }
        }
        Expression::BinaryExpression(bin) => {
            let lhs = eval_const_expr(&bin.left, text, locals, objects, depth + 1);
            let rhs = eval_const_expr(&bin.right, text, locals, objects, depth + 1);
            match (lhs, rhs) {
                (ConstEval::Int(a), ConstEval::Int(b)) => eval_binary_int(bin.operator, a, b, span_text(text, bin.span)),
                (inv @ ConstEval::Invalid { .. }, _) | (_, inv @ ConstEval::Invalid { .. }) => inv,
                _ => ConstEval::Unresolved,
            }
        }
        Expression::CallExpression(call) => {
            if is_math_method(call, "pow") && call.arguments.len() == 2 {
                let (Some(a_expr), Some(b_expr)) = (call.arguments[0].as_expression(), call.arguments[1].as_expression()) else {
                    return ConstEval::Unresolved;
                };
                return match (
                    eval_const_expr(a_expr, text, locals, objects, depth + 1),
                    eval_const_expr(b_expr, text, locals, objects, depth + 1),
                ) {
                    (ConstEval::Int(a), ConstEval::Int(b)) => {
                        eval_binary_int(BinaryOperator::Exponential, a, b, span_text(text, call.span))
                    }
                    (inv @ ConstEval::Invalid { .. }, _) | (_, inv @ ConstEval::Invalid { .. }) => inv,
                    _ => ConstEval::Unresolved,
                };
            }
            ConstEval::Unresolved
        }
        _ => ConstEval::Unresolved,
    }
}

fn eval_binary_int(op: BinaryOperator, a: i128, b: i128, raw: &str) -> ConstEval {
    let max_safe = i128::from(MAX_SAFE_INTEGER);
    let check_safe = |res: Option<i128>| -> ConstEval {
        match res {
            Some(v) if v.abs() <= max_safe => ConstEval::Int(v),
            _ => ConstEval::Invalid {
                expr: raw.to_string(),
                reason: format!("arithmetic expression `{raw}` overflows IEEE-754 safe integers"),
            },
        }
    };
    match op {
        BinaryOperator::Addition => check_safe(a.checked_add(b)),
        BinaryOperator::Subtraction => check_safe(a.checked_sub(b)),
        BinaryOperator::Multiplication => check_safe(a.checked_mul(b)),
        BinaryOperator::Division => {
            if b == 0 || a % b != 0 {
                ConstEval::Invalid { expr: raw.to_string(), reason: format!("non-integer division `{raw}`") }
            } else {
                check_safe(a.checked_div(b))
            }
        }
        BinaryOperator::Exponential => {
            if b < 0 {
                return ConstEval::Invalid { expr: raw.to_string(), reason: format!("negative exponent `{raw}`") };
            }
            if b > 53 && a.abs() > 1 {
                return ConstEval::Invalid {
                    expr: raw.to_string(),
                    reason: format!("exponentiation `{raw}` exceeds IEEE-754 safe integers"),
                };
            }
            check_safe(a.checked_pow(b as u32))
        }
        BinaryOperator::ShiftLeft => ConstEval::Int(i128::from((a as i32).wrapping_shl((b as u32) & 0x1f))),
        BinaryOperator::ShiftRight => ConstEval::Int(i128::from((a as i32).wrapping_shr((b as u32) & 0x1f))),
        BinaryOperator::ShiftRightZeroFill => ConstEval::Int(i128::from((a as u32).wrapping_shr((b as u32) & 0x1f))),
        BinaryOperator::BitwiseOR => ConstEval::Int(i128::from((a as i32) | (b as i32))),
        BinaryOperator::BitwiseAnd => ConstEval::Int(i128::from((a as i32) & (b as i32))),
        BinaryOperator::BitwiseXOR => ConstEval::Int(i128::from((a as i32) ^ (b as i32))),
        _ => ConstEval::Unresolved,
    }
}

fn unwrap_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(e) => expr = &e.expression,
            Expression::TSSatisfiesExpression(e) => expr = &e.expression,
            Expression::TSNonNullExpression(e) => expr = &e.expression,
            Expression::TSTypeAssertion(e) => expr = &e.expression,
            _ => return expr,
        }
    }
}

fn is_math_method(call: &CallExpression<'_>, method: &str) -> bool {
    let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) else { return false };
    matches!(unwrap_expr(&mem.object), Expression::Identifier(id) if id.name == "Math") && mem.property.name == method
}

fn is_set_timeout_call(call: &CallExpression<'_>, shadowed: &BTreeSet<String>) -> bool {
    match unwrap_expr(&call.callee) {
        Expression::Identifier(id) => id.name == "setTimeout" && !shadowed.contains("setTimeout"),
        Expression::StaticMemberExpression(mem) => {
            mem.property.name == "setTimeout"
                && matches!(unwrap_expr(&mem.object), Expression::Identifier(obj) if matches!(obj.name.as_str(), "globalThis" | "window" | "self"))
        }
        _ => false,
    }
}

fn is_set_interval_call(call: &CallExpression<'_>) -> bool {
    match unwrap_expr(&call.callee) {
        Expression::Identifier(id) => id.name == "setInterval",
        Expression::StaticMemberExpression(mem) => {
            mem.property.name == "setInterval"
                && matches!(unwrap_expr(&mem.object), Expression::Identifier(obj) if matches!(obj.name.as_str(), "globalThis" | "window" | "self"))
        }
        _ => false,
    }
}

fn is_clear_timeout_call(call: &CallExpression<'_>) -> bool {
    match unwrap_expr(&call.callee) {
        Expression::Identifier(id) => id.name == "clearTimeout",
        Expression::StaticMemberExpression(mem) => {
            mem.property.name == "clearTimeout"
                && matches!(unwrap_expr(&mem.object), Expression::Identifier(obj) if matches!(obj.name.as_str(), "globalThis" | "window" | "self"))
        }
        _ => false,
    }
}

fn is_wall_clock_expr(expr: &Expression<'_>) -> bool {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::CallExpression(call) => {
            if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee) {
                let prop = mem.property.name.as_str();
                if prop == "now"
                    && matches!(unwrap_expr(&mem.object), Expression::Identifier(id) if matches!(id.name.as_str(), "Date" | "performance"))
                {
                    return true;
                }
                if (prop == "hrtime" || prop == "bigint")
                    && matches!(unwrap_expr(&mem.object), Expression::Identifier(id) if id.name == "process")
                {
                    return true;
                }
                if prop == "getTime"
                    && matches!(unwrap_expr(&mem.object), Expression::NewExpression(ne) if matches!(unwrap_expr(&ne.callee), Expression::Identifier(id) if id.name == "Date") && ne.arguments.is_empty())
                {
                    return true;
                }
            }
            false
        }
        Expression::NewExpression(ne) => {
            matches!(unwrap_expr(&ne.callee), Expression::Identifier(id) if id.name == "Date") && ne.arguments.is_empty()
        }
        _ => false,
    }
}

fn expr_contains_wall_clock(expr: &Expression<'_>) -> bool {
    let expr = unwrap_expr(expr);
    if is_wall_clock_expr(expr) {
        return true;
    }
    match expr {
        Expression::BinaryExpression(b) => expr_contains_wall_clock(&b.left) || expr_contains_wall_clock(&b.right),
        Expression::LogicalExpression(l) => expr_contains_wall_clock(&l.left) || expr_contains_wall_clock(&l.right),
        Expression::UnaryExpression(u) => expr_contains_wall_clock(&u.argument),
        Expression::ConditionalExpression(c) => {
            expr_contains_wall_clock(&c.test) || expr_contains_wall_clock(&c.consequent) || expr_contains_wall_clock(&c.alternate)
        }
        Expression::CallExpression(call) => {
            expr_contains_wall_clock(&call.callee) || call.arguments.iter().any(|a| a.as_expression().is_some_and(expr_contains_wall_clock))
        }
        Expression::AssignmentExpression(a) => expr_contains_wall_clock(&a.right),
        Expression::StaticMemberExpression(m) => expr_contains_wall_clock(&m.object),
        Expression::SequenceExpression(s) => s.expressions.iter().any(expr_contains_wall_clock),
        _ => false,
    }
}

fn stmts_contain_wall_clock(stmts: &[Statement<'_>]) -> bool {
    stmts.iter().any(stmt_contains_wall_clock)
}

fn stmt_contains_wall_clock(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::VariableDeclaration(vd) => vd.declarations.iter().any(|d| d.init.as_ref().is_some_and(expr_contains_wall_clock)),
        Statement::ExpressionStatement(e) => expr_contains_wall_clock(&e.expression),
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(expr_contains_wall_clock),
        Statement::IfStatement(i) => {
            expr_contains_wall_clock(&i.test)
                || stmt_contains_wall_clock(&i.consequent)
                || i.alternate.as_ref().is_some_and(|a| stmt_contains_wall_clock(a))
        }
        Statement::BlockStatement(b) => stmts_contain_wall_clock(&b.body),
        Statement::TryStatement(t) => {
            stmts_contain_wall_clock(&t.block.body)
                || t.handler.as_ref().is_some_and(|h| stmts_contain_wall_clock(&h.body.body))
                || t.finalizer.as_ref().is_some_and(|f| stmts_contain_wall_clock(&f.body))
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Per-File Extraction
// ---------------------------------------------------------------------------

struct FileCtx<'a> {
    path: &'a str,
    text: &'a str,
    digest: &'a str,
    lines: LineIndex<'a>,
    module_consts: ModuleConstTable,
    claimed_timers: BTreeSet<(u32, u32)>,
    components: Vec<CountdownComponentIr>,
}

fn extract_file(
    path: &str,
    text: &str,
    digest: &str,
    file_texts: &BTreeMap<String, (String, String)>,
    const_cache: &mut BTreeMap<String, ModuleConstTable>,
) -> Vec<CountdownComponentIr> {
    let mut visiting = BTreeSet::new();
    let module_consts = load_module_consts(path, file_texts, const_cache, &mut visiting);

    let allocator = Allocator::default();
    let source_type = SourceType::from_path(path).unwrap_or_default();
    let parsed = Parser::new(&allocator, text, source_type).parse();
    if !parsed.diagnostics.is_empty() {
        return Vec::new();
    }

    let mut ctx =
        FileCtx { path, text, digest, lines: LineIndex::new(text), module_consts, claimed_timers: BTreeSet::new(), components: Vec::new() };

    let base_consts = ctx.module_consts.locals.clone();
    let base_objs = ctx.module_consts.objects.clone();
    let mut base_muts = BTreeSet::new();
    let mut base_seconds = stmts_have_seconds_scale(&parsed.program.body);
    let mut dummy_fns = Vec::new();
    for stmt in &parsed.program.body {
        collect_container_decls(stmt, &mut base_muts, &mut dummy_fns, &mut base_seconds);
    }
    visit_stmts_for_containers(&parsed.program.body, &base_consts, &base_objs, &base_muts, base_seconds, &BTreeSet::new(), &mut ctx);
    analyze_stmt_container(
        "<module>",
        &parsed.program.body,
        &[],
        &base_consts,
        &base_objs,
        &BTreeSet::new(),
        false,
        &BTreeSet::new(),
        &mut ctx,
    );

    ctx.components
}

fn visit_stmts_for_containers<'a>(
    stmts: &'a [Statement<'a>],
    outer_consts: &BTreeMap<String, ResolvedConst>,
    outer_objs: &BTreeMap<String, BTreeMap<String, ResolvedConst>>,
    outer_muts: &BTreeSet<String>,
    outer_has_seconds: bool,
    outer_shadowed: &BTreeSet<String>,
    ctx: &mut FileCtx<'_>,
) {
    let mut local_consts = outer_consts.clone();
    let mut local_objs = outer_objs.clone();
    let mut local_muts = outer_muts.clone();
    let mut local_seconds = outer_has_seconds || stmts_have_seconds_scale(stmts);
    let mut shadowed = outer_shadowed.clone();
    let mut dummy_fns = Vec::new();

    for stmt in stmts {
        extend_scope_consts_from_stmt(stmt, ctx, &mut local_consts, &mut local_objs, &mut shadowed);
        collect_container_decls(stmt, &mut local_muts, &mut dummy_fns, &mut local_seconds);
    }

    for stmt in stmts {
        visit_stmt_for_containers(stmt, &local_consts, &local_objs, &local_muts, local_seconds, &shadowed, ctx);
    }
}

fn extend_scope_consts_from_stmt(
    stmt: &Statement<'_>,
    ctx: &FileCtx<'_>,
    local_consts: &mut BTreeMap<String, ResolvedConst>,
    local_objs: &mut BTreeMap<String, BTreeMap<String, ResolvedConst>>,
    shadowed: &mut BTreeSet<String>,
) {
    let vd = match stmt {
        Statement::VariableDeclaration(vd) => vd,
        Statement::ExportDeclaration(ed) => match &ed.declaration {
            Declaration::VariableDeclaration(vd) => vd,
            _ => return,
        },
        _ => return,
    };
    for decl in &vd.declarations {
        if let BindingPattern::BindingIdentifier(id) = &decl.id {
            if id.name == "setTimeout" {
                shadowed.insert("setTimeout".to_string());
            }
            if vd.kind == VariableDeclarationKind::Const
                && let Some(init) = &decl.init
            {
                let name = id.name.as_str().to_string();
                let val = eval_const_expr(unwrap_expr(init), ctx.text, local_consts, local_objs, 0);
                if !matches!(val, ConstEval::Unresolved) {
                    let site = make_site(ctx.path, ctx.text, &ctx.lines, decl.span, format!("constant `{name}`"));
                    local_consts.insert(
                        name,
                        ResolvedConst { val, site, source_path: ctx.path.to_string(), source_digest: ctx.digest.to_string() },
                    );
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn visit_stmt_for_containers<'a>(
    stmt: &'a Statement<'a>,
    consts: &BTreeMap<String, ResolvedConst>,
    objs: &BTreeMap<String, BTreeMap<String, ResolvedConst>>,
    outer_muts: &BTreeSet<String>,
    outer_seconds: bool,
    shadowed: &BTreeSet<String>,
    ctx: &mut FileCtx<'_>,
) {
    match stmt {
        Statement::FunctionDeclaration(f) => {
            if let Some(body) = &f.body {
                let name = f.id.as_ref().map_or("<anonymous>", |id| id.name.as_str());
                let params = collect_param_names(&f.params);
                let mut child_shadow = shadowed.clone();
                if params.iter().any(|p| p == "setTimeout") {
                    child_shadow.insert("setTimeout".to_string());
                }
                let mut child_muts = outer_muts.clone();
                child_muts.extend(params.iter().cloned());
                visit_stmts_for_containers(&body.statements, consts, objs, &child_muts, outer_seconds, &child_shadow, ctx);
                analyze_stmt_container(name, &body.statements, &params, consts, objs, outer_muts, outer_seconds, &child_shadow, ctx);
            }
        }
        Statement::ClassDeclaration(c) => visit_class_container(c, consts, objs, outer_muts, outer_seconds, shadowed, ctx),
        Statement::ExportDeclaration(en) => match &en.declaration {
            Declaration::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    let name = f.id.as_ref().map_or("<anonymous>", |id| id.name.as_str());
                    let params = collect_param_names(&f.params);
                    let mut child_shadow = shadowed.clone();
                    if params.iter().any(|p| p == "setTimeout") {
                        child_shadow.insert("setTimeout".to_string());
                    }
                    let mut child_muts = outer_muts.clone();
                    child_muts.extend(params.iter().cloned());
                    visit_stmts_for_containers(&body.statements, consts, objs, &child_muts, outer_seconds, &child_shadow, ctx);
                    analyze_stmt_container(name, &body.statements, &params, consts, objs, outer_muts, outer_seconds, &child_shadow, ctx);
                }
            }
            Declaration::ClassDeclaration(c) => visit_class_container(c, consts, objs, outer_muts, outer_seconds, shadowed, ctx),
            Declaration::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let Some(init) = &decl.init {
                        visit_expr_for_containers(
                            init,
                            binding_ident_name(&decl.id),
                            consts,
                            objs,
                            outer_muts,
                            outer_seconds,
                            shadowed,
                            ctx,
                        );
                    }
                }
            }
            _ => {}
        },
        Statement::ExportDefaultDeclaration(ed) => match &ed.declaration {
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    let name = f.id.as_ref().map_or("default", |id| id.name.as_str());
                    let params = collect_param_names(&f.params);
                    let mut child_muts = outer_muts.clone();
                    child_muts.extend(params.iter().cloned());
                    visit_stmts_for_containers(&body.statements, consts, objs, &child_muts, outer_seconds, shadowed, ctx);
                    analyze_stmt_container(name, &body.statements, &params, consts, objs, outer_muts, outer_seconds, shadowed, ctx);
                }
            }
            ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                visit_class_container(c, consts, objs, outer_muts, outer_seconds, shadowed, ctx)
            }
            other => {
                if let Some(expr) = other.as_expression() {
                    visit_expr_for_containers(expr, Some("default"), consts, objs, outer_muts, outer_seconds, shadowed, ctx);
                }
            }
        },
        Statement::VariableDeclaration(vd) => {
            for decl in &vd.declarations {
                if let Some(init) = &decl.init {
                    visit_expr_for_containers(init, binding_ident_name(&decl.id), consts, objs, outer_muts, outer_seconds, shadowed, ctx);
                }
            }
        }
        Statement::ExpressionStatement(e) => {
            visit_expr_for_containers(&e.expression, None, consts, objs, outer_muts, outer_seconds, shadowed, ctx);
        }
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                visit_expr_for_containers(arg, None, consts, objs, outer_muts, outer_seconds, shadowed, ctx);
            }
        }
        Statement::BlockStatement(b) => visit_stmts_for_containers(&b.body, consts, objs, outer_muts, outer_seconds, shadowed, ctx),
        Statement::IfStatement(i) => {
            visit_expr_for_containers(&i.test, None, consts, objs, outer_muts, outer_seconds, shadowed, ctx);
            visit_stmt_for_containers(&i.consequent, consts, objs, outer_muts, outer_seconds, shadowed, ctx);
            if let Some(alt) = &i.alternate {
                visit_stmt_for_containers(alt, consts, objs, outer_muts, outer_seconds, shadowed, ctx);
            }
        }
        Statement::TryStatement(t) => {
            visit_stmts_for_containers(&t.block.body, consts, objs, outer_muts, outer_seconds, shadowed, ctx);
            if let Some(h) = &t.handler {
                visit_stmts_for_containers(&h.body.body, consts, objs, outer_muts, outer_seconds, shadowed, ctx);
            }
            if let Some(f) = &t.finalizer {
                visit_stmts_for_containers(&f.body, consts, objs, outer_muts, outer_seconds, shadowed, ctx);
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn visit_expr_for_containers<'a>(
    expr: &'a Expression<'a>,
    hint_name: Option<&'a str>,
    consts: &BTreeMap<String, ResolvedConst>,
    objs: &BTreeMap<String, BTreeMap<String, ResolvedConst>>,
    outer_muts: &BTreeSet<String>,
    outer_seconds: bool,
    shadowed: &BTreeSet<String>,
    ctx: &mut FileCtx<'_>,
) {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::ArrowFunctionExpression(arrow) => {
            let name = hint_name.unwrap_or("<arrow>");
            let params = collect_param_names(&arrow.params);
            let mut child_shadow = shadowed.clone();
            if params.iter().any(|p| p == "setTimeout") {
                child_shadow.insert("setTimeout".to_string());
            }
            let mut child_muts = outer_muts.clone();
            child_muts.extend(params.iter().cloned());
            if let ArrowFunctionBody::FunctionBody(body) = &arrow.body {
                visit_stmts_for_containers(&body.statements, consts, objs, &child_muts, outer_seconds, &child_shadow, ctx);
                analyze_stmt_container(name, &body.statements, &params, consts, objs, outer_muts, outer_seconds, &child_shadow, ctx);
            } else if let Some(expr) = arrow.body.as_expression() {
                visit_expr_for_containers(expr, None, consts, objs, &child_muts, outer_seconds, &child_shadow, ctx);
            }
        }
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                let name = f.id.as_ref().map(|id| id.name.as_str()).or(hint_name).unwrap_or("<fn>");
                let params = collect_param_names(&f.params);
                let mut child_shadow = shadowed.clone();
                if params.iter().any(|p| p == "setTimeout") {
                    child_shadow.insert("setTimeout".to_string());
                }
                let mut child_muts = outer_muts.clone();
                child_muts.extend(params.iter().cloned());
                visit_stmts_for_containers(&body.statements, consts, objs, &child_muts, outer_seconds, &child_shadow, ctx);
                analyze_stmt_container(name, &body.statements, &params, consts, objs, outer_muts, outer_seconds, &child_shadow, ctx);
            }
        }
        Expression::ClassExpression(c) => visit_class_container(c, consts, objs, outer_muts, outer_seconds, shadowed, ctx),
        Expression::CallExpression(call) => {
            visit_expr_for_containers(&call.callee, None, consts, objs, outer_muts, outer_seconds, shadowed, ctx);
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    visit_expr_for_containers(e, None, consts, objs, outer_muts, outer_seconds, shadowed, ctx);
                }
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop {
                    let pname = match &p.key {
                        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str()),
                        _ => None,
                    };
                    visit_expr_for_containers(&p.value, pname, consts, objs, outer_muts, outer_seconds, shadowed, ctx);
                }
            }
        }
        Expression::AssignmentExpression(a) => {
            visit_expr_for_containers(&a.right, None, consts, objs, outer_muts, outer_seconds, shadowed, ctx);
        }
        _ => {}
    }
}

fn binding_ident_name<'a>(pat: &'a BindingPattern<'a>) -> Option<&'a str> {
    match pat {
        BindingPattern::BindingIdentifier(id) => Some(id.name.as_str()),
        BindingPattern::AssignmentPattern(ap) => binding_ident_name(&ap.left),
        _ => None,
    }
}

fn collect_param_names(params: &oxc_ast::ast::FormalParameters<'_>) -> Vec<String> {
    params.items.iter().filter_map(|item| binding_ident_name(&item.pattern).map(str::to_string)).collect()
}

// ---------------------------------------------------------------------------
// Container Analysis (Lexical Scopes & Classes)
// ---------------------------------------------------------------------------

struct RawFn<'a> {
    name: String,
    params: Vec<String>,
    stmts: &'a [Statement<'a>],
    span: Span,
    is_exported: bool,
}

#[derive(Debug, Clone)]
enum CountdownMode {
    Accumulator { delay_var: String, elapsed_var: String },
    ParamRemaining { rem_param: String, param_index: usize },
    WallClock { reason: String },
}

struct ParsedScheduler {
    fn_idx: usize,
    mode: CountdownMode,
    timer_var: Option<String>,
    timer_span: Span,
    resets_elapsed: bool,
    reset_site: Option<CountdownSite>,
    clears_timer: bool,
    cap: CapValue,
    cap_site: Option<CountdownSite>,
    cap_digest: Option<(String, String)>,
    clamp_kind: ClampKind,
    clamp_site: CountdownSite,
    timer_site: CountdownSite,
    credit: CreditExpr,
    continue_cond: ContinueCond,
    continue_target_name: Option<String>,
    continue_resets_via_arg: bool,
    continue_site: Option<CountdownSite>,
    has_terminal_action: bool,
    terminal_site: Option<CountdownSite>,
    unknown_reasons: Vec<String>,
}

#[allow(clippy::too_many_arguments)]
fn visit_class_container<'a>(
    class: &'a Class<'a>,
    consts: &BTreeMap<String, ResolvedConst>,
    objs: &BTreeMap<String, BTreeMap<String, ResolvedConst>>,
    outer_muts: &BTreeSet<String>,
    outer_seconds: bool,
    shadowed: &BTreeSet<String>,
    ctx: &mut FileCtx<'_>,
) {
    let class_name = class.id.as_ref().map_or("<class>", |id| id.name.as_str());
    let mut fns: Vec<RawFn<'a>> = Vec::new();
    let mut mutable_vars: BTreeSet<String> = outer_muts.clone();
    let mut has_seconds_delay_source = outer_seconds;

    for elem in &class.body.body {
        match elem {
            ClassElement::PropertyDefinition(prop) => {
                if let Some(name) = prop_key_name(&prop.key) {
                    mutable_vars.insert(name);
                }
            }
            ClassElement::MethodDefinition(m) => {
                let Some(body) = &m.value.body else { continue };
                let Some(name) = prop_key_name(&m.key) else { continue };
                let params = collect_param_names(&m.value.params);
                if stmts_have_seconds_scale(&body.statements) {
                    has_seconds_delay_source = true;
                }
                if m.kind == MethodDefinitionKind::Constructor {
                    collect_this_assigned_fields(&body.statements, &mut mutable_vars);
                }
                visit_stmts_for_containers(&body.statements, consts, objs, &mutable_vars, has_seconds_delay_source, shadowed, ctx);
                if m.kind == MethodDefinitionKind::Method {
                    fns.push(RawFn { name, params, stmts: &body.statements, span: m.span, is_exported: true });
                }
            }
            _ => {}
        }
    }

    if fns.is_empty() {
        return;
    }
    extract_components_from_container(class_name, &[], &fns, &mutable_vars, true, has_seconds_delay_source, consts, objs, shadowed, ctx);
}

fn collect_this_assigned_fields(stmts: &[Statement<'_>], out: &mut BTreeSet<String>) {
    for stmt in stmts {
        if let Statement::ExpressionStatement(e) = stmt
            && let Expression::AssignmentExpression(a) = unwrap_expr(&e.expression)
            && let Some(name) = target_var_name(&a.left, true)
        {
            out.insert(name);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_stmt_container<'a>(
    container_name: &str,
    stmts: &'a [Statement<'a>],
    container_params: &[String],
    outer_consts: &BTreeMap<String, ResolvedConst>,
    outer_objs: &BTreeMap<String, BTreeMap<String, ResolvedConst>>,
    outer_muts: &BTreeSet<String>,
    outer_seconds: bool,
    shadowed: &BTreeSet<String>,
    ctx: &mut FileCtx<'_>,
) {
    let mut local_consts = outer_consts.clone();
    let mut local_objs = outer_objs.clone();
    let mut local_shadow = shadowed.clone();
    let mut mutable_vars: BTreeSet<String> = outer_muts.clone();
    mutable_vars.extend(container_params.iter().cloned());
    let mut fns: Vec<RawFn<'a>> = Vec::new();
    let mut has_seconds_delay_source = outer_seconds || stmts_have_seconds_scale(stmts);

    for stmt in stmts {
        extend_scope_consts_from_stmt(stmt, ctx, &mut local_consts, &mut local_objs, &mut local_shadow);
        collect_container_decls(stmt, &mut mutable_vars, &mut fns, &mut has_seconds_delay_source);
    }

    if fns.is_empty() {
        return;
    }

    extract_components_from_container(
        container_name,
        stmts,
        &fns,
        &mutable_vars,
        false,
        has_seconds_delay_source,
        &local_consts,
        &local_objs,
        &local_shadow,
        ctx,
    );
}

fn collect_container_decls<'a>(
    stmt: &'a Statement<'a>,
    mutable_vars: &mut BTreeSet<String>,
    fns: &mut Vec<RawFn<'a>>,
    has_seconds_delay_source: &mut bool,
) {
    match stmt {
        Statement::FunctionDeclaration(f) => {
            if let (Some(id), Some(body)) = (&f.id, &f.body) {
                fns.push(RawFn {
                    name: id.name.as_str().to_string(),
                    params: collect_param_names(&f.params),
                    stmts: &body.statements,
                    span: f.span,
                    is_exported: false,
                });
            }
        }
        Statement::ExportDeclaration(en) => match &en.declaration {
            Declaration::FunctionDeclaration(f) => {
                if let (Some(id), Some(body)) = (&f.id, &f.body) {
                    fns.push(RawFn {
                        name: id.name.as_str().to_string(),
                        params: collect_param_names(&f.params),
                        stmts: &body.statements,
                        span: f.span,
                        is_exported: true,
                    });
                }
            }
            Declaration::VariableDeclaration(vd) => {
                collect_var_decls_and_fns(vd, true, mutable_vars, fns, has_seconds_delay_source);
            }
            _ => {}
        },
        Statement::ExportDefaultDeclaration(ed) => {
            if let ExportDefaultDeclarationKind::FunctionDeclaration(f) = &ed.declaration
                && let Some(body) = &f.body
            {
                let name = f.id.as_ref().map_or("default", |id| id.name.as_str()).to_string();
                fns.push(RawFn { name, params: collect_param_names(&f.params), stmts: &body.statements, span: f.span, is_exported: true });
            }
        }
        Statement::VariableDeclaration(vd) => {
            collect_var_decls_and_fns(vd, false, mutable_vars, fns, has_seconds_delay_source);
        }
        Statement::IfStatement(i)
            if stmt_has_seconds_scale(&i.consequent) || i.alternate.as_ref().is_some_and(|a| stmt_has_seconds_scale(a)) =>
        {
            *has_seconds_delay_source = true;
        }
        _ => {}
    }
}

fn collect_var_decls_and_fns<'a>(
    vd: &'a VariableDeclaration<'a>,
    exported: bool,
    mutable_vars: &mut BTreeSet<String>,
    fns: &mut Vec<RawFn<'a>>,
    has_seconds_delay_source: &mut bool,
) {
    for decl in &vd.declarations {
        let Some(name) = binding_ident_name(&decl.id) else { continue };
        if let Some(init) = &decl.init {
            if expr_has_seconds_scale(init) {
                *has_seconds_delay_source = true;
            }
            match unwrap_expr(init) {
                Expression::ArrowFunctionExpression(arrow) => {
                    if let ArrowFunctionBody::FunctionBody(body) = &arrow.body {
                        fns.push(RawFn {
                            name: name.to_string(),
                            params: collect_param_names(&arrow.params),
                            stmts: &body.statements,
                            span: decl.span,
                            is_exported: exported,
                        });
                        continue;
                    }
                }
                Expression::FunctionExpression(f) => {
                    if let Some(body) = &f.body {
                        fns.push(RawFn {
                            name: name.to_string(),
                            params: collect_param_names(&f.params),
                            stmts: &body.statements,
                            span: decl.span,
                            is_exported: exported,
                        });
                        continue;
                    }
                }
                _ => {}
            }
        }
        mutable_vars.insert(name.to_string());
    }
}

fn stmts_have_seconds_scale(stmts: &[Statement<'_>]) -> bool {
    stmts.iter().any(stmt_has_seconds_scale)
}

fn stmt_has_seconds_scale(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::VariableDeclaration(vd) => vd.declarations.iter().any(|d| d.init.as_ref().is_some_and(expr_has_seconds_scale)),
        Statement::ExpressionStatement(e) => expr_has_seconds_scale(&e.expression),
        Statement::IfStatement(i) => {
            stmt_has_seconds_scale(&i.consequent) || i.alternate.as_ref().is_some_and(|a| stmt_has_seconds_scale(a))
        }
        Statement::BlockStatement(b) => stmts_have_seconds_scale(&b.body),
        _ => false,
    }
}

fn expr_has_seconds_scale(expr: &Expression<'_>) -> bool {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::AssignmentExpression(a) => expr_has_seconds_scale(&a.right),
        Expression::BinaryExpression(b) => {
            if b.operator == BinaryOperator::Multiplication {
                let l_1000 = matches!(unwrap_expr(&b.left), Expression::NumericLiteral(n) if n.value == 1000.0);
                let r_1000 = matches!(unwrap_expr(&b.right), Expression::NumericLiteral(n) if n.value == 1000.0);
                if l_1000 || r_1000 {
                    return true;
                }
            }
            expr_has_seconds_scale(&b.left) || expr_has_seconds_scale(&b.right)
        }
        Expression::ConditionalExpression(c) => expr_has_seconds_scale(&c.consequent) || expr_has_seconds_scale(&c.alternate),
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn extract_components_from_container<'a>(
    container_name: &str,
    container_stmts: &'a [Statement<'a>],
    fns: &[RawFn<'a>],
    mutable_vars: &BTreeSet<String>,
    is_class: bool,
    has_seconds_delay_source: bool,
    consts: &BTreeMap<String, ResolvedConst>,
    objs: &BTreeMap<String, BTreeMap<String, ResolvedConst>>,
    shadowed: &BTreeSet<String>,
    ctx: &mut FileCtx<'_>,
) {
    let fn_by_name: BTreeMap<&str, usize> = fns.iter().enumerate().map(|(i, f)| (f.name.as_str(), i)).collect();

    let mut schedulers: Vec<ParsedScheduler> = Vec::new();
    for (idx, raw) in fns.iter().enumerate() {
        if let Some(sched) = parse_scheduler_fn(idx, raw, fns, mutable_vars, is_class, consts, objs, shadowed, ctx) {
            schedulers.push(sched);
        }
    }
    if schedulers.is_empty() {
        return;
    }

    let mut assigned_scheds: BTreeSet<usize> = BTreeSet::new();
    for s_idx in 0..schedulers.len() {
        if !assigned_scheds.insert(s_idx) {
            continue;
        }
        let primary = &schedulers[s_idx];
        let mut comp_raw_fns: BTreeSet<usize> = BTreeSet::new();
        comp_raw_fns.insert(primary.fn_idx);
        if let Some(ref target_name) = primary.continue_target_name
            && let Some(&t_idx) = fn_by_name.get(target_name.as_str())
        {
            comp_raw_fns.insert(t_idx);
        }

        let primary_elapsed = match &primary.mode {
            CountdownMode::Accumulator { elapsed_var, .. } => Some(elapsed_var.clone()),
            _ => None,
        };
        let primary_delay = match &primary.mode {
            CountdownMode::Accumulator { delay_var, .. } => Some(delay_var.clone()),
            _ => None,
        };
        let primary_timer = primary.timer_var.clone();

        let mut extra_sched_indices: Vec<usize> = vec![s_idx];
        for (other_s, other) in schedulers.iter().enumerate() {
            if other_s == s_idx || assigned_scheds.contains(&other_s) {
                continue;
            }
            let same_elapsed = primary_elapsed.is_some()
                && matches!(&other.mode, CountdownMode::Accumulator { elapsed_var, .. } if Some(elapsed_var) == primary_elapsed.as_ref());
            let same_timer = primary_timer.is_some() && other.timer_var == primary_timer;
            let called_by_primary = primary.continue_target_name.as_deref() == Some(fns[other.fn_idx].name.as_str());
            if same_elapsed || same_timer || called_by_primary {
                assigned_scheds.insert(other_s);
                extra_sched_indices.push(other_s);
                comp_raw_fns.insert(other.fn_idx);
            }
        }

        let mut changed = true;
        while changed {
            changed = false;
            let current: BTreeSet<&str> = comp_raw_fns.iter().map(|&i| fns[i].name.as_str()).collect();
            for (i, raw) in fns.iter().enumerate() {
                if comp_raw_fns.contains(&i) {
                    continue;
                }
                if wrapper_calls_any_target(raw.stmts, &current, is_class) {
                    comp_raw_fns.insert(i);
                    changed = true;
                }
            }
            let snapshot: Vec<usize> = comp_raw_fns.iter().copied().collect();
            for i in snapshot {
                for called in direct_called_sibling_names(fns[i].stmts, is_class) {
                    if let Some(&t_idx) = fn_by_name.get(called.as_str())
                        && comp_raw_fns.insert(t_idx)
                    {
                        changed = true;
                    }
                }
            }
        }

        for &si in &extra_sched_indices {
            let sp = schedulers[si].timer_span;
            ctx.claimed_timers.insert((sp.start, sp.end));
        }

        let ordered_raw: Vec<usize> = comp_raw_fns.iter().copied().collect();
        let function_count_exceeded = (ordered_raw.len() > MAX_FUNCTIONS).then_some(ordered_raw.len());
        let kept_raw: Vec<usize> = ordered_raw.into_iter().take(MAX_FUNCTIONS).collect();
        let raw_to_local: BTreeMap<usize, usize> = kept_raw.iter().enumerate().map(|(local, &raw_i)| (raw_i, local)).collect();

        let sched_by_raw: BTreeMap<usize, &ParsedScheduler> =
            extra_sched_indices.iter().map(|&si| (schedulers[si].fn_idx, &schedulers[si])).collect();

        let mut unknown_reasons: Vec<String> = Vec::new();
        let mut digests: BTreeMap<String, String> = BTreeMap::new();
        digests.insert(ctx.path.to_string(), ctx.digest.to_string());

        if extra_sched_indices.len() > 1 {
            let distinct_handles: BTreeSet<Option<&str>> =
                extra_sched_indices.iter().map(|&si| schedulers[si].timer_var.as_deref()).collect();
            if distinct_handles.len() > 1 || distinct_handles.contains(&None) {
                unknown_reasons.push("overlapping uncancelled timer owners sharing countdown state".to_string());
            }
        }

        let mut functions_ir: Vec<CountdownFnIr> = Vec::with_capacity(kept_raw.len());
        for &raw_i in &kept_raw {
            let raw = &fns[raw_i];
            let site = make_site(ctx.path, ctx.text, &ctx.lines, raw.span, format!("function `{}`", raw.name));
            if let Some(sched) = sched_by_raw.get(&raw_i) {
                for r in &sched.unknown_reasons {
                    push_unique(&mut unknown_reasons, r.clone());
                }
                if let Some((ref p, ref d)) = sched.cap_digest {
                    digests.insert(p.clone(), d.clone());
                }
                if let CountdownMode::WallClock { reason } = &sched.mode {
                    push_unique(&mut unknown_reasons, reason.clone());
                }
                let cont_target =
                    sched.continue_target_name.as_deref().and_then(|n| fn_by_name.get(n)).and_then(|ri| raw_to_local.get(ri)).copied();
                let resets_elapsed = sched.resets_elapsed || sched.continue_resets_via_arg;
                if sched.continue_target_name.is_some() && cont_target.is_none() {
                    push_unique(
                        &mut unknown_reasons,
                        format!(
                            "continuation target `{}` is outside the bounded component",
                            sched.continue_target_name.as_deref().unwrap_or("")
                        ),
                    );
                }
                functions_ir.push(CountdownFnIr {
                    name: raw.name.clone(),
                    site,
                    body: CountdownFnBody::Scheduler(Box::new(SchedulerBodyIr {
                        resets_elapsed,
                        reset_site: sched.reset_site.clone(),
                        clears_timer: sched.clears_timer,
                        cap: sched.cap.clone(),
                        cap_site: sched.cap_site.clone(),
                        clamp_kind: sched.clamp_kind,
                        clamp_site: sched.clamp_site.clone(),
                        timer_site: sched.timer_site.clone(),
                        credit: sched.credit.clone(),
                        continue_cond: sched.continue_cond,
                        continue_target: cont_target,
                        continue_site: sched.continue_site.clone(),
                        has_terminal_action: sched.has_terminal_action,
                        terminal_site: sched.terminal_site.clone(),
                    })),
                });
            } else {
                let body = parse_wrapper_fn(
                    raw,
                    primary_elapsed.as_deref(),
                    &fn_by_name,
                    &raw_to_local,
                    is_class,
                    matches!(primary.mode, CountdownMode::ParamRemaining { .. }),
                    ctx,
                    &mut unknown_reasons,
                );
                functions_ir.push(CountdownFnIr { name: raw.name.clone(), site, body });
            }
        }

        let scheduler_local = *raw_to_local.get(&primary.fn_idx).unwrap_or(&0);
        let (entry_local, entry_call_sites) =
            pick_entry_fn(container_stmts, fns, &kept_raw, &raw_to_local, &functions_ir, scheduler_local, is_class, ctx);

        check_external_hazards(
            container_stmts,
            fns,
            &comp_raw_fns,
            primary_elapsed.as_deref(),
            primary_delay.as_deref(),
            primary_timer.as_deref(),
            &functions_ir,
            &kept_raw,
            is_class,
            ctx,
            &mut unknown_reasons,
        );

        let source_digests: Vec<(String, String)> = digests.into_iter().collect();
        ctx.components.push(CountdownComponentIr {
            path: ctx.path.to_string(),
            container_name: container_name.to_string(),
            entry_fn: entry_local,
            scheduler_fn: scheduler_local,
            delay_var: primary_delay,
            elapsed_var: primary_elapsed,
            timer_var: primary_timer,
            functions: functions_ir,
            has_seconds_delay_source,
            entry_call_sites,
            source_digests,
            unknown_reasons,
            function_count_exceeded,
        });
    }
}

fn push_unique(list: &mut Vec<String>, item: String) {
    if !list.contains(&item) {
        list.push(item);
    }
}

// ---------------------------------------------------------------------------
// Scheduler & Wrapper Parsing
// ---------------------------------------------------------------------------

struct TimerCallHit<'a> {
    call: &'a CallExpression<'a>,
    timer_var: Option<String>,
    in_loop: bool,
    pushed_to_collection: bool,
}

#[allow(clippy::too_many_arguments)]
fn parse_scheduler_fn<'a>(
    fn_idx: usize,
    raw: &RawFn<'a>,
    all_fns: &[RawFn<'a>],
    mutable_vars: &BTreeSet<String>,
    is_class: bool,
    outer_consts: &BTreeMap<String, ResolvedConst>,
    outer_objs: &BTreeMap<String, BTreeMap<String, ResolvedConst>>,
    shadowed: &BTreeSet<String>,
    ctx: &FileCtx<'_>,
) -> Option<ParsedScheduler> {
    let mut local_shadow = shadowed.clone();
    if raw.params.iter().any(|p| p == "setTimeout") {
        local_shadow.insert("setTimeout".to_string());
    }
    let mut local_consts = outer_consts.clone();
    let mut local_exprs: BTreeMap<String, &'a Expression<'a>> = BTreeMap::new();
    let mut if_clamps: BTreeMap<String, ClampCandidate<'a>> = BTreeMap::new();
    let mut pre_writes: Vec<(String, &'a Expression<'a>, Span)> = Vec::new();
    let mut clears_timer = false;
    let mut timer_hits: Vec<TimerCallHit<'a>> = Vec::new();

    collect_scheduler_body_facts(
        raw.stmts,
        is_class,
        false,
        &local_shadow,
        outer_objs,
        ctx,
        &mut local_consts,
        &mut local_exprs,
        &mut if_clamps,
        &mut pre_writes,
        &mut clears_timer,
        &mut timer_hits,
    );

    if timer_hits.is_empty() {
        return None;
    }

    let first_span = timer_hits[0].call.span;
    if ctx.claimed_timers.contains(&(first_span.start, first_span.end)) {
        return None;
    }

    let hit = &timer_hits[0];
    let cb_arg = hit.call.arguments.first()?.as_expression()?;
    let delay_arg = hit.call.arguments.get(1)?.as_expression()?;

    let mut unknown_reasons: Vec<String> = Vec::new();
    if timer_hits.len() > 1 || hit.in_loop || hit.pushed_to_collection {
        push_unique(&mut unknown_reasons, "overlapping uncancelled timer owners in scheduler".to_string());
    }

    let clamp = extract_clamp(delay_arg, &local_exprs, &if_clamps, &local_consts, outer_objs, ctx)?;
    if let Some(reason) = &clamp.non_int_reason {
        push_unique(&mut unknown_reasons, reason.clone());
    }

    let mode = classify_remaining_expr(clamp.remaining_expr, &raw.params, mutable_vars, &local_exprs, is_class, &mut unknown_reasons)?;

    if stmts_contain_wall_clock(raw.stmts) && !matches!(mode, CountdownMode::WallClock { .. }) {
        push_unique(&mut unknown_reasons, "unmodeled wall-clock call inside timer scheduling helper".to_string());
    }

    let mut resets_elapsed = false;
    let mut reset_site = None;
    if let CountdownMode::Accumulator { ref elapsed_var, ref delay_var } = mode {
        for (var, rhs, sp) in &pre_writes {
            if var == elapsed_var {
                if is_zero_expr(rhs) {
                    resets_elapsed = true;
                    reset_site = Some(make_site(ctx.path, ctx.text, &ctx.lines, *sp, format!("resets `{elapsed_var} = 0`")));
                } else {
                    push_unique(&mut unknown_reasons, format!("unmodeled non-zero assignment to `{elapsed_var}` before setTimeout"));
                }
            } else if var == delay_var {
                push_unique(&mut unknown_reasons, format!("mutation of target delay `{delay_var}` inside scheduler"));
            }
        }
    }

    let chunk_var_name = match unwrap_expr(delay_arg) {
        Expression::Identifier(id) => Some(id.name.as_str().to_string()),
        _ => None,
    };
    let rem_var_name = match unwrap_expr(clamp.remaining_expr) {
        Expression::Identifier(id) => Some(id.name.as_str().to_string()),
        _ => None,
    };
    let cap_var_name = match unwrap_expr(clamp.cap_expr) {
        Expression::Identifier(id) => Some(id.name.as_str().to_string()),
        _ => None,
    };

    let cb_stmts = resolve_callback_stmts(cb_arg, all_fns);
    let cb_analysis = match cb_stmts {
        Some(stmts) => analyze_callback(
            stmts,
            &mode,
            chunk_var_name.as_deref(),
            rem_var_name.as_deref(),
            cap_var_name.as_deref(),
            &clamp.cap_val,
            is_class,
            &local_consts,
            outer_objs,
            ctx,
            &mut unknown_reasons,
        ),
        None => {
            push_unique(&mut unknown_reasons, "opaque or unresolved setTimeout callback".to_string());
            CallbackAnalysis::default()
        }
    };

    if matches!(mode, CountdownMode::ParamRemaining { .. }) && cb_analysis.continue_target_name.is_none() && unknown_reasons.is_empty() {
        return None;
    }

    let timer_site = make_site(ctx.path, ctx.text, &ctx.lines, hit.call.span, "clamped setTimeout call");

    Some(ParsedScheduler {
        fn_idx,
        mode,
        timer_var: hit.timer_var.clone(),
        timer_span: hit.call.span,
        resets_elapsed,
        reset_site,
        clears_timer,
        cap: clamp.cap_val,
        cap_site: clamp.cap_site,
        cap_digest: clamp.cap_digest,
        clamp_kind: clamp.kind,
        clamp_site: clamp.site,
        timer_site,
        credit: cb_analysis.credit,
        continue_cond: cb_analysis.continue_cond,
        continue_target_name: cb_analysis.continue_target_name,
        continue_resets_via_arg: cb_analysis.resets_via_arg,
        continue_site: cb_analysis.continue_site,
        has_terminal_action: cb_analysis.has_terminal_action,
        terminal_site: cb_analysis.terminal_site,
        unknown_reasons,
    })
}

#[allow(clippy::too_many_arguments)]
fn collect_scheduler_body_facts<'a>(
    stmts: &'a [Statement<'a>],
    is_class: bool,
    in_loop: bool,
    shadowed: &BTreeSet<String>,
    outer_objs: &BTreeMap<String, BTreeMap<String, ResolvedConst>>,
    ctx: &FileCtx<'_>,
    local_consts: &mut BTreeMap<String, ResolvedConst>,
    local_exprs: &mut BTreeMap<String, &'a Expression<'a>>,
    if_clamps: &mut BTreeMap<String, ClampCandidate<'a>>,
    pre_writes: &mut Vec<(String, &'a Expression<'a>, Span)>,
    clears_timer: &mut bool,
    timer_hits: &mut Vec<TimerCallHit<'a>>,
) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    let Some(name) = binding_ident_name(&decl.id) else { continue };
                    let Some(init) = &decl.init else { continue };
                    let init_u = unwrap_expr(init);
                    if let Expression::CallExpression(call) = init_u
                        && is_set_timeout_call(call, shadowed)
                    {
                        timer_hits.push(TimerCallHit { call, timer_var: Some(name.to_string()), in_loop, pushed_to_collection: false });
                        continue;
                    }
                    local_exprs.insert(name.to_string(), init_u);
                    if vd.kind == VariableDeclarationKind::Const {
                        let val = eval_const_expr(init_u, ctx.text, local_consts, outer_objs, 0);
                        if !matches!(val, ConstEval::Unresolved) {
                            let site = make_site(ctx.path, ctx.text, &ctx.lines, decl.span, format!("constant `{name}`"));
                            local_consts.insert(
                                name.to_string(),
                                ResolvedConst { val, site, source_path: ctx.path.to_string(), source_digest: ctx.digest.to_string() },
                            );
                        }
                    }
                }
            }
            Statement::ExpressionStatement(e) => {
                inspect_sched_expr_stmt(&e.expression, is_class, in_loop, shadowed, local_exprs, pre_writes, clears_timer, timer_hits);
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    inspect_sched_expr_stmt(arg, is_class, in_loop, shadowed, local_exprs, pre_writes, clears_timer, timer_hits);
                }
            }
            Statement::IfStatement(i) => {
                if let Some((var_name, cand)) = match_if_clamp(i, local_exprs, local_consts, outer_objs, ctx) {
                    if_clamps.insert(var_name, cand);
                } else {
                    if stmt_has_clear_timeout(&i.consequent) || i.alternate.as_ref().is_some_and(|a| stmt_has_clear_timeout(a)) {
                        *clears_timer = true;
                    }
                    if let Statement::BlockStatement(b) = &i.consequent {
                        collect_scheduler_body_facts(
                            &b.body,
                            is_class,
                            in_loop,
                            shadowed,
                            outer_objs,
                            ctx,
                            local_consts,
                            local_exprs,
                            if_clamps,
                            pre_writes,
                            clears_timer,
                            timer_hits,
                        );
                    }
                    if let Some(Statement::BlockStatement(b)) = &i.alternate {
                        collect_scheduler_body_facts(
                            &b.body,
                            is_class,
                            in_loop,
                            shadowed,
                            outer_objs,
                            ctx,
                            local_consts,
                            local_exprs,
                            if_clamps,
                            pre_writes,
                            clears_timer,
                            timer_hits,
                        );
                    }
                }
            }
            Statement::BlockStatement(b) => {
                collect_scheduler_body_facts(
                    &b.body,
                    is_class,
                    in_loop,
                    shadowed,
                    outer_objs,
                    ctx,
                    local_consts,
                    local_exprs,
                    if_clamps,
                    pre_writes,
                    clears_timer,
                    timer_hits,
                );
            }
            Statement::TryStatement(t) => {
                collect_scheduler_body_facts(
                    &t.block.body,
                    is_class,
                    in_loop,
                    shadowed,
                    outer_objs,
                    ctx,
                    local_consts,
                    local_exprs,
                    if_clamps,
                    pre_writes,
                    clears_timer,
                    timer_hits,
                );
            }
            Statement::ForStatement(f) => {
                if let Statement::BlockStatement(b) = &f.body {
                    collect_scheduler_body_facts(
                        &b.body,
                        is_class,
                        true,
                        shadowed,
                        outer_objs,
                        ctx,
                        local_consts,
                        local_exprs,
                        if_clamps,
                        pre_writes,
                        clears_timer,
                        timer_hits,
                    );
                }
            }
            Statement::WhileStatement(w) => {
                if let Statement::BlockStatement(b) = &w.body {
                    collect_scheduler_body_facts(
                        &b.body,
                        is_class,
                        true,
                        shadowed,
                        outer_objs,
                        ctx,
                        local_consts,
                        local_exprs,
                        if_clamps,
                        pre_writes,
                        clears_timer,
                        timer_hits,
                    );
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn inspect_sched_expr_stmt<'a>(
    expr: &'a Expression<'a>,
    is_class: bool,
    in_loop: bool,
    shadowed: &BTreeSet<String>,
    local_exprs: &mut BTreeMap<String, &'a Expression<'a>>,
    pre_writes: &mut Vec<(String, &'a Expression<'a>, Span)>,
    clears_timer: &mut bool,
    timer_hits: &mut Vec<TimerCallHit<'a>>,
) {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::CallExpression(call) => {
            if is_set_timeout_call(call, shadowed) {
                timer_hits.push(TimerCallHit { call, timer_var: None, in_loop, pushed_to_collection: false });
            } else if is_clear_timeout_call(call) {
                *clears_timer = true;
            } else if let Expression::StaticMemberExpression(mem) = unwrap_expr(&call.callee)
                && matches!(mem.property.name.as_str(), "push" | "add" | "set")
                && let Some(arg) = call.arguments.iter().find_map(|a| a.as_expression())
                && let Expression::CallExpression(inner) = unwrap_expr(arg)
                && is_set_timeout_call(inner, shadowed)
            {
                timer_hits.push(TimerCallHit { call: inner, timer_var: None, in_loop, pushed_to_collection: true });
            }
        }
        Expression::AssignmentExpression(a) => {
            let rhs = unwrap_expr(&a.right);
            let target = target_var_name(&a.left, is_class);
            if let Expression::CallExpression(call) = rhs
                && is_set_timeout_call(call, shadowed)
            {
                timer_hits.push(TimerCallHit { call, timer_var: target, in_loop, pushed_to_collection: false });
                return;
            }
            if let Some(name) = target {
                if a.operator == AssignmentOperator::Assign {
                    local_exprs.insert(name.clone(), rhs);
                }
                if timer_hits.is_empty() {
                    pre_writes.push((name, rhs, a.span));
                }
            }
        }
        _ => {}
    }
}

fn stmt_has_clear_timeout(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ExpressionStatement(e) => {
            matches!(unwrap_expr(&e.expression), Expression::CallExpression(c) if is_clear_timeout_call(c))
        }
        Statement::BlockStatement(b) => b.body.iter().any(stmt_has_clear_timeout),
        Statement::IfStatement(i) => {
            stmt_has_clear_timeout(&i.consequent) || i.alternate.as_ref().is_some_and(|a| stmt_has_clear_timeout(a))
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Clamp & Remaining Extraction
// ---------------------------------------------------------------------------

struct ClampCandidate<'a> {
    remaining_expr: &'a Expression<'a>,
    cap_expr: &'a Expression<'a>,
    cap_val: CapValue,
    cap_site: Option<CountdownSite>,
    cap_digest: Option<(String, String)>,
    kind: ClampKind,
    site: CountdownSite,
    non_int_reason: Option<String>,
}

fn resolve_cap_expr(
    cap_expr: &Expression<'_>,
    local_consts: &BTreeMap<String, ResolvedConst>,
    outer_objs: &BTreeMap<String, BTreeMap<String, ResolvedConst>>,
    ctx: &FileCtx<'_>,
) -> (CapValue, Option<CountdownSite>, Option<(String, String)>) {
    let cap_u = unwrap_expr(cap_expr);
    let raw = span_text(ctx.text, cap_u.span()).to_string();

    let mut site = None;
    let mut digest = None;
    if let Expression::Identifier(id) = cap_u
        && let Some(rc) = local_consts.get(id.name.as_str())
    {
        site = Some(rc.site.clone());
        digest = Some((rc.source_path.clone(), rc.source_digest.clone()));
    } else if let Expression::StaticMemberExpression(mem) = cap_u
        && let Expression::Identifier(obj) = unwrap_expr(&mem.object)
        && let Some(map) = outer_objs.get(obj.name.as_str())
        && let Some(rc) = map.get(mem.property.name.as_str())
    {
        site = Some(rc.site.clone());
        digest = Some((rc.source_path.clone(), rc.source_digest.clone()));
    }

    let val = match eval_const_expr(cap_u, ctx.text, local_consts, outer_objs, 0) {
        ConstEval::Int(v) if v >= 1 && v <= i128::from(MAX_SAFE_INTEGER) => CapValue::Known(v as u64),
        ConstEval::Int(v) => {
            CapValue::Invalid { expr: raw.clone(), reason: format!("timer cap `{raw}` resolved to non-positive or unsafe integer {v}") }
        }
        ConstEval::Invalid { expr, reason } => CapValue::Invalid { expr, reason },
        ConstEval::Unresolved => CapValue::Unresolved { expr: raw },
    };

    if site.is_none() {
        site = Some(make_site(ctx.path, ctx.text, &ctx.lines, cap_u.span(), "timer cap expression"));
    }
    (val, site, digest)
}

fn extract_clamp<'a>(
    delay_arg: &'a Expression<'a>,
    local_exprs: &BTreeMap<String, &'a Expression<'a>>,
    if_clamps: &BTreeMap<String, ClampCandidate<'a>>,
    local_consts: &BTreeMap<String, ResolvedConst>,
    outer_objs: &BTreeMap<String, BTreeMap<String, ResolvedConst>>,
    ctx: &FileCtx<'_>,
) -> Option<ClampCandidate<'a>> {
    let mut expr = unwrap_expr(delay_arg);
    let mut non_int_reason: Option<String> = None;

    if let Expression::BinaryExpression(bin) = expr
        && matches!(bin.operator, BinaryOperator::Multiplication | BinaryOperator::Division)
    {
        let left_u = unwrap_expr(&bin.left);
        let right_u = unwrap_expr(&bin.right);
        if extract_clamp(left_u, local_exprs, if_clamps, local_consts, outer_objs, ctx).is_some() {
            non_int_reason = Some(format!("non-integer/scaled arithmetic on clamped timer chunk `{}`", span_text(ctx.text, bin.span)));
            expr = left_u;
        } else if extract_clamp(right_u, local_exprs, if_clamps, local_consts, outer_objs, ctx).is_some() {
            non_int_reason = Some(format!("non-integer/scaled arithmetic on clamped timer chunk `{}`", span_text(ctx.text, bin.span)));
            expr = right_u;
        }
    }

    if let Expression::Identifier(id) = expr {
        if let Some(if_c) = if_clamps.get(id.name.as_str()) {
            return Some(ClampCandidate {
                remaining_expr: if_c.remaining_expr,
                cap_expr: if_c.cap_expr,
                cap_val: if_c.cap_val.clone(),
                cap_site: if_c.cap_site.clone(),
                cap_digest: if_c.cap_digest.clone(),
                kind: if_c.kind,
                site: if_c.site.clone(),
                non_int_reason: non_int_reason.or_else(|| if_c.non_int_reason.clone()),
            });
        }
        if let Some(&init) = local_exprs.get(id.name.as_str()) {
            expr = unwrap_expr(init);
        }
    }

    if let Expression::CallExpression(call) = expr
        && is_math_method(call, "min")
        && call.arguments.len() == 2
    {
        let a = unwrap_expr(call.arguments[0].as_expression()?);
        let b = unwrap_expr(call.arguments[1].as_expression()?);
        let (rem, cap) = pick_rem_and_cap(a, b, local_consts, outer_objs, ctx);
        let (cap_val, cap_site, cap_digest) = resolve_cap_expr(cap, local_consts, outer_objs, ctx);
        return Some(ClampCandidate {
            remaining_expr: rem,
            cap_expr: cap,
            cap_val,
            cap_site,
            cap_digest,
            kind: ClampKind::Min { inclusive_tie: false },
            site: make_site(ctx.path, ctx.text, &ctx.lines, call.span, "Math.min timer clamp"),
            non_int_reason,
        });
    }

    if let Expression::ConditionalExpression(cond) = expr
        && let Expression::BinaryExpression(test) = unwrap_expr(&cond.test)
    {
        let tl = unwrap_expr(&test.left);
        let tr = unwrap_expr(&test.right);
        let cons = unwrap_expr(&cond.consequent);
        let alt = unwrap_expr(&cond.alternate);
        let (rem, cap, kind) = classify_ternary_clamp(test.operator, tl, tr, cons, alt, local_consts, outer_objs, ctx)?;
        let (cap_val, cap_site, cap_digest) = resolve_cap_expr(cap, local_consts, outer_objs, ctx);
        return Some(ClampCandidate {
            remaining_expr: rem,
            cap_expr: cap,
            cap_val,
            cap_site,
            cap_digest,
            kind,
            site: make_site(ctx.path, ctx.text, &ctx.lines, cond.span, "conditional timer clamp"),
            non_int_reason,
        });
    }

    None
}

fn match_if_clamp<'a>(
    if_stmt: &'a oxc_ast::ast::IfStatement<'a>,
    local_exprs: &BTreeMap<String, &'a Expression<'a>>,
    local_consts: &BTreeMap<String, ResolvedConst>,
    outer_objs: &BTreeMap<String, BTreeMap<String, ResolvedConst>>,
    ctx: &FileCtx<'_>,
) -> Option<(String, ClampCandidate<'a>)> {
    let Expression::BinaryExpression(test) = unwrap_expr(&if_stmt.test) else { return None };
    let tl = unwrap_expr(&test.left);
    let tr = unwrap_expr(&test.right);

    let (cons_var, cons_rhs) = single_assign_in_stmt(&if_stmt.consequent)?;
    let alt_assign = if_stmt.alternate.as_ref().and_then(|a| single_assign_in_stmt(a));

    let (rem, cap, kind) = match alt_assign {
        Some((alt_var, alt_rhs)) if alt_var == cons_var => {
            classify_ternary_clamp(test.operator, tl, tr, cons_rhs, alt_rhs, local_consts, outer_objs, ctx)?
        }
        None => {
            let init_expr = local_exprs.get(&cons_var).copied()?;
            let tl_is_var = matches!(tl, Expression::Identifier(id) if id.name.as_str() == cons_var);
            let tr_is_var = matches!(tr, Expression::Identifier(id) if id.name.as_str() == cons_var);
            let (cap_e, inclusive) = match test.operator {
                BinaryOperator::GreaterThan if tl_is_var && exprs_same_shape(tr, cons_rhs, ctx.text) => (tr, false),
                BinaryOperator::GreaterEqualThan if tl_is_var && exprs_same_shape(tr, cons_rhs, ctx.text) => (tr, true),
                BinaryOperator::LessThan if tr_is_var && exprs_same_shape(tl, cons_rhs, ctx.text) => (tl, false),
                BinaryOperator::LessEqualThan if tr_is_var && exprs_same_shape(tl, cons_rhs, ctx.text) => (tl, true),
                _ => return None,
            };
            (init_expr, cap_e, ClampKind::Min { inclusive_tie: inclusive })
        }
        _ => return None,
    };

    let (cap_val, cap_site, cap_digest) = resolve_cap_expr(cap, local_consts, outer_objs, ctx);
    Some((
        cons_var,
        ClampCandidate {
            remaining_expr: rem,
            cap_expr: cap,
            cap_val,
            cap_site,
            cap_digest,
            kind,
            site: make_site(ctx.path, ctx.text, &ctx.lines, if_stmt.span, "guarded timer clamp"),
            non_int_reason: None,
        },
    ))
}

fn single_assign_in_stmt<'a>(stmt: &'a Statement<'a>) -> Option<(String, &'a Expression<'a>)> {
    match stmt {
        Statement::ExpressionStatement(e) => {
            let Expression::AssignmentExpression(a) = unwrap_expr(&e.expression) else { return None };
            if a.operator != AssignmentOperator::Assign {
                return None;
            }
            let name = target_var_name(&a.left, false)?;
            Some((name, unwrap_expr(&a.right)))
        }
        Statement::BlockStatement(b) if b.body.len() == 1 => single_assign_in_stmt(&b.body[0]),
        _ => None,
    }
}

fn pick_rem_and_cap<'a>(
    a: &'a Expression<'a>,
    b: &'a Expression<'a>,
    local_consts: &BTreeMap<String, ResolvedConst>,
    outer_objs: &BTreeMap<String, BTreeMap<String, ResolvedConst>>,
    ctx: &FileCtx<'_>,
) -> (&'a Expression<'a>, &'a Expression<'a>) {
    let a_const = !matches!(eval_const_expr(a, ctx.text, local_consts, outer_objs, 0), ConstEval::Unresolved);
    let b_const = !matches!(eval_const_expr(b, ctx.text, local_consts, outer_objs, 0), ConstEval::Unresolved);
    if a_const && !b_const { (b, a) } else { (a, b) }
}

#[allow(clippy::too_many_arguments)]
fn classify_ternary_clamp<'a>(
    op: BinaryOperator,
    tl: &'a Expression<'a>,
    tr: &'a Expression<'a>,
    cons: &'a Expression<'a>,
    alt: &'a Expression<'a>,
    local_consts: &BTreeMap<String, ResolvedConst>,
    outer_objs: &BTreeMap<String, BTreeMap<String, ResolvedConst>>,
    ctx: &FileCtx<'_>,
) -> Option<(&'a Expression<'a>, &'a Expression<'a>, ClampKind)> {
    let same = |x: &Expression<'_>, y: &Expression<'_>| exprs_same_shape(x, y, ctx.text);
    let (cons_is_tl, cons_is_tr) = (same(cons, tl) && same(alt, tr), same(cons, tr) && same(alt, tl));
    if !cons_is_tl && !cons_is_tr {
        return None;
    }
    let kind = match op {
        BinaryOperator::LessThan => {
            if cons_is_tl {
                ClampKind::Min { inclusive_tie: false }
            } else {
                ClampKind::Max
            }
        }
        BinaryOperator::LessEqualThan => {
            if cons_is_tl {
                ClampKind::Min { inclusive_tie: true }
            } else {
                ClampKind::Max
            }
        }
        BinaryOperator::GreaterThan => {
            if cons_is_tr {
                ClampKind::Min { inclusive_tie: false }
            } else {
                ClampKind::Max
            }
        }
        BinaryOperator::GreaterEqualThan => {
            if cons_is_tr {
                ClampKind::Min { inclusive_tie: true }
            } else {
                ClampKind::Max
            }
        }
        _ => return None,
    };
    let (rem, cap) = pick_rem_and_cap(tl, tr, local_consts, outer_objs, ctx);
    Some((rem, cap, kind))
}

fn exprs_same_shape(a: &Expression<'_>, b: &Expression<'_>, text: &str) -> bool {
    let a = unwrap_expr(a);
    let b = unwrap_expr(b);
    let sa: String = span_text(text, a.span()).chars().filter(|c| !c.is_whitespace()).collect();
    let sb: String = span_text(text, b.span()).chars().filter(|c| !c.is_whitespace()).collect();
    !sa.is_empty() && sa == sb
}

fn classify_remaining_expr<'a>(
    rem_expr: &'a Expression<'a>,
    fn_params: &[String],
    mutable_vars: &BTreeSet<String>,
    local_exprs: &BTreeMap<String, &'a Expression<'a>>,
    is_class: bool,
    unknown_reasons: &mut Vec<String>,
) -> Option<CountdownMode> {
    let mut cur = unwrap_expr(rem_expr);

    if let Expression::CallExpression(call) = cur
        && is_math_method(call, "max")
        && call.arguments.len() == 2
        && let (Some(a), Some(b)) = (call.arguments[0].as_expression(), call.arguments[1].as_expression())
    {
        if is_zero_expr(a) {
            cur = unwrap_expr(b);
        } else if is_zero_expr(b) {
            cur = unwrap_expr(a);
        }
    }

    if let Expression::Identifier(id) = cur {
        if let Some(&init) = local_exprs.get(id.name.as_str()) {
            cur = unwrap_expr(init);
            if let Expression::CallExpression(call) = cur
                && is_math_method(call, "max")
                && call.arguments.len() == 2
                && let (Some(a), Some(b)) = (call.arguments[0].as_expression(), call.arguments[1].as_expression())
            {
                if is_zero_expr(a) {
                    cur = unwrap_expr(b);
                } else if is_zero_expr(b) {
                    cur = unwrap_expr(a);
                }
            }
        } else if let Some(param_index) = fn_params.iter().position(|p| p == id.name.as_str()) {
            return Some(CountdownMode::ParamRemaining { rem_param: id.name.as_str().to_string(), param_index });
        }
    }

    if let Expression::BinaryExpression(bin) = cur
        && matches!(bin.operator, BinaryOperator::Division | BinaryOperator::Multiplication)
    {
        let left_u = unwrap_expr(&bin.left);
        if let Expression::BinaryExpression(sub) = left_u
            && sub.operator == BinaryOperator::Subtraction
        {
            push_unique(unknown_reasons, "non-integer arithmetic on remaining timer delay".to_string());
            cur = left_u;
        }
    }

    if let Expression::BinaryExpression(bin) = cur
        && bin.operator == BinaryOperator::Subtraction
    {
        let left = unwrap_expr(&bin.left);
        let right = unwrap_expr(&bin.right);
        if expr_contains_wall_clock(left) || expr_contains_wall_clock(right) {
            return Some(CountdownMode::WallClock {
                reason: "unmodeled wall-clock recurrence (`Date.now()` / `performance.now()`) without algebraic chunk delta".to_string(),
            });
        }
        let d_name = expr_var_name(left, is_class)?;
        let e_name = expr_var_name(right, is_class)?;
        if mutable_vars.contains(&e_name) || is_class {
            return Some(CountdownMode::Accumulator { delay_var: d_name, elapsed_var: e_name });
        }
    }

    None
}

fn expr_var_name(expr: &Expression<'_>, is_class: bool) -> Option<String> {
    match unwrap_expr(expr) {
        Expression::Identifier(id) => Some(id.name.as_str().to_string()),
        Expression::StaticMemberExpression(mem) if is_class && matches!(unwrap_expr(&mem.object), Expression::ThisExpression(_)) => {
            Some(mem.property.name.as_str().to_string())
        }
        _ => None,
    }
}

fn target_var_name(target: &AssignmentTarget<'_>, is_class: bool) -> Option<String> {
    match target {
        AssignmentTarget::AssignmentTargetIdentifier(id) => Some(id.name.as_str().to_string()),
        AssignmentTarget::StaticMemberExpression(mem) if is_class && matches!(unwrap_expr(&mem.object), Expression::ThisExpression(_)) => {
            Some(mem.property.name.as_str().to_string())
        }
        _ => None,
    }
}

fn is_zero_expr(expr: &Expression<'_>) -> bool {
    matches!(unwrap_expr(expr), Expression::NumericLiteral(n) if n.value == 0.0)
}

// ---------------------------------------------------------------------------
// Timer Callback Analysis
// ---------------------------------------------------------------------------

struct CallbackAnalysis {
    credit: CreditExpr,
    continue_cond: ContinueCond,
    continue_target_name: Option<String>,
    resets_via_arg: bool,
    continue_site: Option<CountdownSite>,
    has_terminal_action: bool,
    terminal_site: Option<CountdownSite>,
}

impl Default for CallbackAnalysis {
    fn default() -> Self {
        Self {
            credit: CreditExpr::None,
            continue_cond: ContinueCond::Unmodeled,
            continue_target_name: None,
            resets_via_arg: false,
            continue_site: None,
            has_terminal_action: false,
            terminal_site: None,
        }
    }
}

fn resolve_callback_stmts<'a>(cb_arg: &'a Expression<'a>, all_fns: &[RawFn<'a>]) -> Option<&'a [Statement<'a>]> {
    match unwrap_expr(cb_arg) {
        Expression::ArrowFunctionExpression(arrow) => arrow_body_stmts(&arrow.body),
        Expression::FunctionExpression(f) => f.body.as_ref().map(|b| b.statements.as_slice()),
        Expression::Identifier(id) => all_fns.iter().find(|f| f.name == id.name.as_str()).map(|f| f.stmts),
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_callback<'a>(
    stmts: &'a [Statement<'a>],
    mode: &CountdownMode,
    chunk_var: Option<&str>,
    rem_var: Option<&str>,
    cap_var: Option<&str>,
    cap_val: &CapValue,
    is_class: bool,
    local_consts: &BTreeMap<String, ResolvedConst>,
    outer_objs: &BTreeMap<String, BTreeMap<String, ResolvedConst>>,
    ctx: &FileCtx<'_>,
    unknown_reasons: &mut Vec<String>,
) -> CallbackAnalysis {
    let mut out = CallbackAnalysis::default();

    if stmts_contain_wall_clock(stmts) {
        push_unique(unknown_reasons, "unmodeled wall-clock call inside timer callback".to_string());
    }

    if let CountdownMode::Accumulator { delay_var, .. } = mode
        && stmts_write_var(stmts, delay_var, is_class)
    {
        push_unique(unknown_reasons, format!("hidden write to delay `{delay_var}` inside timer callback"));
    }

    let mut cb_locals: BTreeMap<String, &'a Expression<'a>> = BTreeMap::new();
    for stmt in stmts {
        if let Statement::VariableDeclaration(vd) = stmt {
            for decl in &vd.declarations {
                if let (Some(name), Some(init)) = (binding_ident_name(&decl.id), &decl.init) {
                    cb_locals.insert(name.to_string(), unwrap_expr(init));
                }
            }
        }
    }

    if let CountdownMode::Accumulator { elapsed_var, .. } = mode {
        let mut credits: Vec<CreditExpr> = Vec::new();
        collect_elapsed_credits(stmts, elapsed_var, chunk_var, cap_var, cap_val, is_class, local_consts, outer_objs, ctx, &mut credits);
        out.credit = match credits.len() {
            0 => CreditExpr::None,
            1 => credits.into_iter().next().unwrap(),
            _ => CreditExpr::Unmodeled(format!("multiple writes to `{elapsed_var}` inside timer callback")),
        };
        if let CreditExpr::Unmodeled(ref reason) = out.credit {
            push_unique(unknown_reasons, reason.clone());
        }
    }

    for (idx, stmt) in stmts.iter().enumerate() {
        match stmt {
            Statement::IfStatement(i) => {
                let tail = &stmts[idx + 1..];
                let cons_call = find_continuation_call_in_stmt(&i.consequent, is_class);
                let alt_call = i.alternate.as_ref().and_then(|a| find_continuation_call_in_stmt(a, is_class));
                let tail_call = tail.iter().find_map(|s| find_continuation_call_in_stmt(s, is_class));
                let cons_returns = stmt_ends_with_return(&i.consequent);

                if let Some(call_hit) = cons_call {
                    out.continue_cond =
                        classify_continue_cond(&i.test, false, mode, chunk_var, rem_var, cap_var, cap_val, is_class, &cb_locals);
                    out.continue_target_name = Some(call_hit.target_name);
                    out.continue_site = Some(make_site(ctx.path, ctx.text, &ctx.lines, call_hit.span, "continuation call"));
                    apply_param_remaining_credit(
                        call_hit.call,
                        mode,
                        chunk_var,
                        cap_var,
                        cap_val,
                        &cb_locals,
                        local_consts,
                        outer_objs,
                        ctx,
                        &mut out,
                        unknown_reasons,
                    );
                    if let Some(alt) = &i.alternate {
                        out.has_terminal_action = !stmt_is_empty(alt);
                        out.terminal_site = Some(make_site(ctx.path, ctx.text, &ctx.lines, alt.span(), "terminal expiry action"));
                    } else if !tail.is_empty() {
                        out.has_terminal_action = true;
                        out.terminal_site = Some(make_site(ctx.path, ctx.text, &ctx.lines, tail[0].span(), "terminal expiry action"));
                    }
                    if let CountdownMode::Accumulator { elapsed_var, .. } = mode
                        && matches!(out.credit, CreditExpr::None)
                    {
                        let mut branch_credits = Vec::new();
                        collect_elapsed_credits_in_stmt(
                            &i.consequent,
                            elapsed_var,
                            chunk_var,
                            cap_var,
                            cap_val,
                            is_class,
                            local_consts,
                            outer_objs,
                            ctx,
                            &mut branch_credits,
                        );
                        if let Some(c) = branch_credits.into_iter().next() {
                            if let CreditExpr::Unmodeled(ref reason) = c {
                                push_unique(unknown_reasons, reason.clone());
                            }
                            out.credit = c;
                        }
                    }
                    return out;
                } else if let Some(call_hit) = alt_call {
                    out.continue_cond =
                        classify_continue_cond(&i.test, true, mode, chunk_var, rem_var, cap_var, cap_val, is_class, &cb_locals);
                    out.continue_target_name = Some(call_hit.target_name);
                    out.continue_site = Some(make_site(ctx.path, ctx.text, &ctx.lines, call_hit.span, "continuation call"));
                    apply_param_remaining_credit(
                        call_hit.call,
                        mode,
                        chunk_var,
                        cap_var,
                        cap_val,
                        &cb_locals,
                        local_consts,
                        outer_objs,
                        ctx,
                        &mut out,
                        unknown_reasons,
                    );
                    out.has_terminal_action = !stmt_is_empty(&i.consequent);
                    out.terminal_site = Some(make_site(ctx.path, ctx.text, &ctx.lines, i.consequent.span(), "terminal expiry action"));
                    if let CountdownMode::Accumulator { elapsed_var, .. } = mode
                        && matches!(out.credit, CreditExpr::None)
                        && let Some(alt) = &i.alternate
                    {
                        let mut branch_credits = Vec::new();
                        collect_elapsed_credits_in_stmt(
                            alt,
                            elapsed_var,
                            chunk_var,
                            cap_var,
                            cap_val,
                            is_class,
                            local_consts,
                            outer_objs,
                            ctx,
                            &mut branch_credits,
                        );
                        if let Some(c) = branch_credits.into_iter().next() {
                            if let CreditExpr::Unmodeled(ref reason) = c {
                                push_unique(unknown_reasons, reason.clone());
                            }
                            out.credit = c;
                        }
                    }
                    return out;
                } else if cons_returns && let Some(call_hit) = tail_call {
                    out.continue_cond =
                        classify_continue_cond(&i.test, true, mode, chunk_var, rem_var, cap_var, cap_val, is_class, &cb_locals);
                    out.continue_target_name = Some(call_hit.target_name);
                    out.continue_site = Some(make_site(ctx.path, ctx.text, &ctx.lines, call_hit.span, "continuation call"));
                    apply_param_remaining_credit(
                        call_hit.call,
                        mode,
                        chunk_var,
                        cap_var,
                        cap_val,
                        &cb_locals,
                        local_consts,
                        outer_objs,
                        ctx,
                        &mut out,
                        unknown_reasons,
                    );
                    out.has_terminal_action = !stmt_is_empty(&i.consequent);
                    out.terminal_site = Some(make_site(ctx.path, ctx.text, &ctx.lines, i.consequent.span(), "terminal expiry action"));
                    return out;
                }
            }
            Statement::ExpressionStatement(e) => {
                if let Expression::ConditionalExpression(cond) = unwrap_expr(&e.expression) {
                    let cons_call = extract_call_hit(&cond.consequent, is_class);
                    let alt_call = extract_call_hit(&cond.alternate, is_class);
                    if let Some(hit) = cons_call {
                        out.continue_cond =
                            classify_continue_cond(&cond.test, false, mode, chunk_var, rem_var, cap_var, cap_val, is_class, &cb_locals);
                        out.continue_target_name = Some(hit.target_name);
                        out.continue_site = Some(make_site(ctx.path, ctx.text, &ctx.lines, hit.span, "continuation call"));
                        apply_param_remaining_credit(
                            hit.call,
                            mode,
                            chunk_var,
                            cap_var,
                            cap_val,
                            &cb_locals,
                            local_consts,
                            outer_objs,
                            ctx,
                            &mut out,
                            unknown_reasons,
                        );
                        out.has_terminal_action = true;
                        out.terminal_site =
                            Some(make_site(ctx.path, ctx.text, &ctx.lines, cond.alternate.span(), "terminal expiry action"));
                        return out;
                    } else if let Some(hit) = alt_call {
                        out.continue_cond =
                            classify_continue_cond(&cond.test, true, mode, chunk_var, rem_var, cap_var, cap_val, is_class, &cb_locals);
                        out.continue_target_name = Some(hit.target_name);
                        out.continue_site = Some(make_site(ctx.path, ctx.text, &ctx.lines, hit.span, "continuation call"));
                        apply_param_remaining_credit(
                            hit.call,
                            mode,
                            chunk_var,
                            cap_var,
                            cap_val,
                            &cb_locals,
                            local_consts,
                            outer_objs,
                            ctx,
                            &mut out,
                            unknown_reasons,
                        );
                        out.has_terminal_action = true;
                        out.terminal_site =
                            Some(make_site(ctx.path, ctx.text, &ctx.lines, cond.consequent.span(), "terminal expiry action"));
                        return out;
                    }
                }
            }
            _ => {}
        }
    }

    if let Some(hit) = stmts.iter().find_map(|s| find_continuation_call_in_stmt(s, is_class)) {
        out.continue_cond = ContinueCond::Always;
        out.continue_target_name = Some(hit.target_name);
        out.continue_site = Some(make_site(ctx.path, ctx.text, &ctx.lines, hit.span, "unconditional continuation call"));
        apply_param_remaining_credit(
            hit.call,
            mode,
            chunk_var,
            cap_var,
            cap_val,
            &cb_locals,
            local_consts,
            outer_objs,
            ctx,
            &mut out,
            unknown_reasons,
        );
    }

    out
}

#[allow(clippy::too_many_arguments)]
fn apply_param_remaining_credit<'a>(
    call: &'a CallExpression<'a>,
    mode: &CountdownMode,
    chunk_var: Option<&str>,
    cap_var: Option<&str>,
    cap_val: &CapValue,
    cb_locals: &BTreeMap<String, &'a Expression<'a>>,
    local_consts: &BTreeMap<String, ResolvedConst>,
    outer_objs: &BTreeMap<String, BTreeMap<String, ResolvedConst>>,
    ctx: &FileCtx<'_>,
    out: &mut CallbackAnalysis,
    unknown_reasons: &mut Vec<String>,
) {
    let CountdownMode::ParamRemaining { rem_param, param_index } = mode else { return };
    let Some(arg_expr) = call.arguments.get(*param_index).and_then(Argument::as_expression) else {
        out.credit = CreditExpr::Unmodeled("missing remaining argument in recursive continuation call".to_string());
        return;
    };
    let mut arg = unwrap_expr(arg_expr);
    if let Expression::Identifier(id) = arg
        && let Some(&init) = cb_locals.get(id.name.as_str())
    {
        arg = unwrap_expr(init);
    }

    if let Expression::Identifier(id) = arg {
        if id.name.as_str() == rem_param {
            out.credit = CreditExpr::None;
        } else {
            out.credit = CreditExpr::Chunk;
            out.resets_via_arg = true;
        }
        return;
    }
    if let Expression::BinaryExpression(bin) = arg
        && bin.operator == BinaryOperator::Subtraction
        && matches!(unwrap_expr(&bin.left), Expression::Identifier(id) if id.name.as_str() == rem_param)
    {
        let sub = unwrap_expr(&bin.right);
        if matches_var_opt(sub, chunk_var) {
            out.credit = CreditExpr::Chunk;
        } else if matches_var_opt(sub, cap_var) || matches_known_cap(sub, cap_val, local_consts, outer_objs, ctx) {
            out.credit = CreditExpr::Cap;
        } else if let ConstEval::Int(k) = eval_const_expr(sub, ctx.text, local_consts, outer_objs, 0)
            && let Ok(k64) = i64::try_from(k)
        {
            out.credit = CreditExpr::Constant(k64);
        } else {
            let reason = format!("unmodeled remaining delta `{}`", span_text(ctx.text, bin.span));
            push_unique(unknown_reasons, reason.clone());
            out.credit = CreditExpr::Unmodeled(reason);
        }
        return;
    }
    let reason = format!("unmodeled recursive delay expression `{}`", span_text(ctx.text, arg.span()));
    push_unique(unknown_reasons, reason.clone());
    out.credit = CreditExpr::Unmodeled(reason);
}

#[allow(clippy::too_many_arguments)]
fn collect_elapsed_credits(
    stmts: &[Statement<'_>],
    elapsed_var: &str,
    chunk_var: Option<&str>,
    cap_var: Option<&str>,
    cap_val: &CapValue,
    is_class: bool,
    local_consts: &BTreeMap<String, ResolvedConst>,
    outer_objs: &BTreeMap<String, BTreeMap<String, ResolvedConst>>,
    ctx: &FileCtx<'_>,
    out: &mut Vec<CreditExpr>,
) {
    for stmt in stmts {
        if matches!(stmt, Statement::IfStatement(_)) {
            continue;
        }
        collect_elapsed_credits_in_stmt(stmt, elapsed_var, chunk_var, cap_var, cap_val, is_class, local_consts, outer_objs, ctx, out);
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_elapsed_credits_in_stmt(
    stmt: &Statement<'_>,
    elapsed_var: &str,
    chunk_var: Option<&str>,
    cap_var: Option<&str>,
    cap_val: &CapValue,
    is_class: bool,
    local_consts: &BTreeMap<String, ResolvedConst>,
    outer_objs: &BTreeMap<String, BTreeMap<String, ResolvedConst>>,
    ctx: &FileCtx<'_>,
    out: &mut Vec<CreditExpr>,
) {
    match stmt {
        Statement::ExpressionStatement(e) => {
            if let Expression::AssignmentExpression(a) = unwrap_expr(&e.expression)
                && target_var_name(&a.left, is_class).as_deref() == Some(elapsed_var)
            {
                let rhs = unwrap_expr(&a.right);
                let credit = match a.operator {
                    AssignmentOperator::Addition => classify_credit_delta(rhs, chunk_var, cap_var, cap_val, local_consts, outer_objs, ctx),
                    AssignmentOperator::Assign => {
                        if let Expression::BinaryExpression(bin) = rhs
                            && bin.operator == BinaryOperator::Addition
                        {
                            let l_is_e = expr_var_name(&bin.left, is_class).as_deref() == Some(elapsed_var);
                            let r_is_e = expr_var_name(&bin.right, is_class).as_deref() == Some(elapsed_var);
                            if l_is_e {
                                classify_credit_delta(&bin.right, chunk_var, cap_var, cap_val, local_consts, outer_objs, ctx)
                            } else if r_is_e {
                                classify_credit_delta(&bin.left, chunk_var, cap_var, cap_val, local_consts, outer_objs, ctx)
                            } else {
                                CreditExpr::Unmodeled(format!("unmodeled elapsed assignment `{}`", span_text(ctx.text, a.span)))
                            }
                        } else {
                            CreditExpr::Unmodeled(format!("unmodeled elapsed assignment `{}`", span_text(ctx.text, a.span)))
                        }
                    }
                    _ => CreditExpr::Unmodeled(format!("unmodeled elapsed update `{}`", span_text(ctx.text, a.span))),
                };
                out.push(credit);
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                collect_elapsed_credits_in_stmt(s, elapsed_var, chunk_var, cap_var, cap_val, is_class, local_consts, outer_objs, ctx, out);
            }
        }
        _ => {}
    }
}

fn classify_credit_delta(
    delta: &Expression<'_>,
    chunk_var: Option<&str>,
    cap_var: Option<&str>,
    cap_val: &CapValue,
    local_consts: &BTreeMap<String, ResolvedConst>,
    outer_objs: &BTreeMap<String, BTreeMap<String, ResolvedConst>>,
    ctx: &FileCtx<'_>,
) -> CreditExpr {
    let delta = unwrap_expr(delta);
    if expr_contains_wall_clock(delta) {
        return CreditExpr::Unmodeled("wall-clock elapsed delta".to_string());
    }
    if matches_var_opt(delta, chunk_var) {
        return CreditExpr::Chunk;
    }
    if matches_var_opt(delta, cap_var) || matches_known_cap(delta, cap_val, local_consts, outer_objs, ctx) {
        return CreditExpr::Cap;
    }
    match eval_const_expr(delta, ctx.text, local_consts, outer_objs, 0) {
        ConstEval::Int(k) if i64::try_from(k).is_ok() => CreditExpr::Constant(k as i64),
        ConstEval::Invalid { reason, .. } => CreditExpr::Unmodeled(reason),
        _ => CreditExpr::Unmodeled(format!("unmodeled elapsed delta `{}`", span_text(ctx.text, delta.span()))),
    }
}

fn matches_var_opt(expr: &Expression<'_>, var: Option<&str>) -> bool {
    let Some(name) = var else { return false };
    matches!(unwrap_expr(expr), Expression::Identifier(id) if id.name.as_str() == name)
}

fn matches_known_cap(
    expr: &Expression<'_>,
    cap_val: &CapValue,
    local_consts: &BTreeMap<String, ResolvedConst>,
    outer_objs: &BTreeMap<String, BTreeMap<String, ResolvedConst>>,
    ctx: &FileCtx<'_>,
) -> bool {
    let CapValue::Known(cap) = cap_val else { return false };
    matches!(eval_const_expr(expr, ctx.text, local_consts, outer_objs, 0), ConstEval::Int(v) if v == i128::from(*cap))
}

#[allow(clippy::too_many_arguments)]
fn classify_continue_cond<'a>(
    test: &'a Expression<'a>,
    negated: bool,
    mode: &CountdownMode,
    chunk_var: Option<&str>,
    rem_var: Option<&str>,
    cap_var: Option<&str>,
    cap_val: &CapValue,
    is_class: bool,
    cb_locals: &BTreeMap<String, &'a Expression<'a>>,
) -> ContinueCond {
    let mut expr = unwrap_expr(test);
    let mut neg = negated;
    while let Expression::UnaryExpression(u) = expr
        && u.operator == UnaryOperator::LogicalNot
    {
        neg = !neg;
        expr = unwrap_expr(&u.argument);
    }
    if let Expression::Identifier(id) = expr
        && let Some(&init) = cb_locals.get(id.name.as_str())
    {
        expr = unwrap_expr(init);
    }

    let Expression::BinaryExpression(bin) = expr else {
        return ContinueCond::Unmodeled;
    };
    let op = if neg { invert_cmp(bin.operator) } else { Some(bin.operator) };
    let Some(op) = op else { return ContinueCond::Unmodeled };

    let mut left = unwrap_expr(&bin.left);
    let mut right = unwrap_expr(&bin.right);
    if let Expression::Identifier(id) = left
        && let Some(&init) = cb_locals.get(id.name.as_str())
    {
        left = unwrap_expr(init);
    }
    if let Expression::Identifier(id) = right
        && let Some(&init) = cb_locals.get(id.name.as_str())
    {
        right = unwrap_expr(init);
    }

    if let CountdownMode::Accumulator { delay_var, elapsed_var } = mode {
        let l_e = expr_var_name(left, is_class).as_deref() == Some(elapsed_var.as_str());
        let r_d = expr_var_name(right, is_class).as_deref() == Some(delay_var.as_str());
        let l_d = expr_var_name(left, is_class).as_deref() == Some(delay_var.as_str());
        let r_e = expr_var_name(right, is_class).as_deref() == Some(elapsed_var.as_str());
        if l_e && r_d {
            return match op {
                BinaryOperator::LessThan => ContinueCond::ElapsedLtDelay,
                BinaryOperator::LessEqualThan => ContinueCond::ElapsedLeDelay,
                _ => ContinueCond::Unmodeled,
            };
        }
        if l_d && r_e {
            return match op {
                BinaryOperator::GreaterThan => ContinueCond::ElapsedLtDelay,
                BinaryOperator::GreaterEqualThan => ContinueCond::ElapsedLeDelay,
                _ => ContinueCond::Unmodeled,
            };
        }
        if is_sub_of(left, delay_var, elapsed_var, is_class) && is_zero_expr(right) {
            return match op {
                BinaryOperator::GreaterThan => ContinueCond::ElapsedLtDelay,
                BinaryOperator::GreaterEqualThan => ContinueCond::ElapsedLeDelay,
                _ => ContinueCond::Unmodeled,
            };
        }
        if is_zero_expr(left) && is_sub_of(right, delay_var, elapsed_var, is_class) {
            return match op {
                BinaryOperator::LessThan => ContinueCond::ElapsedLtDelay,
                BinaryOperator::LessEqualThan => ContinueCond::ElapsedLeDelay,
                _ => ContinueCond::Unmodeled,
            };
        }
    }

    let rem_name = match mode {
        CountdownMode::ParamRemaining { rem_param, .. } => Some(rem_param.as_str()),
        _ => rem_var,
    };
    if let Some(rn) = rem_name {
        let l_rem = matches!(left, Expression::Identifier(id) if id.name.as_str() == rn);
        let r_rem = matches!(right, Expression::Identifier(id) if id.name.as_str() == rn);
        let r_cap_or_chunk = matches_var_opt(right, cap_var)
            || matches_var_opt(right, chunk_var)
            || matches!(cap_val, CapValue::Known(c) if matches!(right, Expression::NumericLiteral(n) if n.value == *c as f64));
        let l_cap_or_chunk = matches_var_opt(left, cap_var)
            || matches_var_opt(left, chunk_var)
            || matches!(cap_val, CapValue::Known(c) if matches!(left, Expression::NumericLiteral(n) if n.value == *c as f64));

        if l_rem && r_cap_or_chunk {
            return match op {
                BinaryOperator::GreaterThan => ContinueCond::RemainingGtCap,
                BinaryOperator::GreaterEqualThan => ContinueCond::RemainingGeCap,
                _ => ContinueCond::Unmodeled,
            };
        }
        if l_cap_or_chunk && r_rem {
            return match op {
                BinaryOperator::LessThan => ContinueCond::RemainingGtCap,
                BinaryOperator::LessEqualThan => ContinueCond::RemainingGeCap,
                _ => ContinueCond::Unmodeled,
            };
        }
        if let Some(cv) = chunk_var {
            if is_sub_of(left, rn, cv, false) && is_zero_expr(right) {
                return match op {
                    BinaryOperator::GreaterThan => ContinueCond::RemainingGtCap,
                    BinaryOperator::GreaterEqualThan => ContinueCond::RemainingGeCap,
                    _ => ContinueCond::Unmodeled,
                };
            }
            if is_zero_expr(left) && is_sub_of(right, rn, cv, false) {
                return match op {
                    BinaryOperator::LessThan => ContinueCond::RemainingGtCap,
                    BinaryOperator::LessEqualThan => ContinueCond::RemainingGeCap,
                    _ => ContinueCond::Unmodeled,
                };
            }
        }
        if let Some(cv) = cap_var
            && is_sub_of(left, rn, cv, false)
            && is_zero_expr(right)
        {
            return match op {
                BinaryOperator::GreaterThan => ContinueCond::RemainingGtCap,
                BinaryOperator::GreaterEqualThan => ContinueCond::RemainingGeCap,
                _ => ContinueCond::Unmodeled,
            };
        }
    }

    ContinueCond::Unmodeled
}

fn invert_cmp(op: BinaryOperator) -> Option<BinaryOperator> {
    match op {
        BinaryOperator::LessThan => Some(BinaryOperator::GreaterEqualThan),
        BinaryOperator::LessEqualThan => Some(BinaryOperator::GreaterThan),
        BinaryOperator::GreaterThan => Some(BinaryOperator::LessEqualThan),
        BinaryOperator::GreaterEqualThan => Some(BinaryOperator::LessThan),
        _ => None,
    }
}

fn is_sub_of(expr: &Expression<'_>, lhs_name: &str, rhs_name: &str, is_class: bool) -> bool {
    let Expression::BinaryExpression(bin) = unwrap_expr(expr) else { return false };
    bin.operator == BinaryOperator::Subtraction
        && expr_var_name(&bin.left, is_class).as_deref() == Some(lhs_name)
        && expr_var_name(&bin.right, is_class).as_deref() == Some(rhs_name)
}

struct CallHit<'a> {
    target_name: String,
    call: &'a CallExpression<'a>,
    span: Span,
}

fn extract_call_hit<'a>(expr: &'a Expression<'a>, is_class: bool) -> Option<CallHit<'a>> {
    let Expression::CallExpression(call) = unwrap_expr(expr) else { return None };
    let target_name = match unwrap_expr(&call.callee) {
        Expression::Identifier(id) => id.name.as_str().to_string(),
        Expression::StaticMemberExpression(mem) if is_class && matches!(unwrap_expr(&mem.object), Expression::ThisExpression(_)) => {
            mem.property.name.as_str().to_string()
        }
        _ => return None,
    };
    Some(CallHit { target_name, call, span: call.span })
}

fn find_continuation_call_in_stmt<'a>(stmt: &'a Statement<'a>, is_class: bool) -> Option<CallHit<'a>> {
    match stmt {
        Statement::ReturnStatement(r) => r.argument.as_ref().and_then(|a| extract_call_hit(a, is_class)),
        Statement::ExpressionStatement(e) => extract_call_hit(&e.expression, is_class),
        Statement::BlockStatement(b) => b.body.iter().rev().find_map(|s| find_continuation_call_in_stmt(s, is_class)),
        _ => None,
    }
}

fn stmt_ends_with_return(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(_) => true,
        Statement::BlockStatement(b) => b.body.last().is_some_and(stmt_ends_with_return),
        _ => false,
    }
}

fn stmt_is_empty(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::EmptyStatement(_) => true,
        Statement::BlockStatement(b) => b.body.is_empty(),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Wrapper Parsing & Call Graph Helpers
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn parse_wrapper_fn(
    raw: &RawFn<'_>,
    elapsed_var: Option<&str>,
    fn_by_name: &BTreeMap<&str, usize>,
    raw_to_local: &BTreeMap<usize, usize>,
    is_class: bool,
    param_remaining_mode: bool,
    ctx: &FileCtx<'_>,
    unknown_reasons: &mut Vec<String>,
) -> CountdownFnBody {
    if stmts_contain_wall_clock(raw.stmts) {
        push_unique(unknown_reasons, format!("unmodeled wall-clock call inside wrapper `{}`", raw.name));
    }

    let mut resets_elapsed = param_remaining_mode;
    let mut reset_site = None;
    let mut clears_timer = false;
    let mut next_fn: Option<usize> = None;

    for stmt in raw.stmts {
        if stmt_has_clear_timeout(stmt) {
            clears_timer = true;
        }
        if let Some(ev) = elapsed_var
            && let Some((is_zero, sp)) = find_direct_assign_to_var(stmt, ev, is_class)
        {
            if is_zero {
                resets_elapsed = true;
                reset_site = Some(make_site(ctx.path, ctx.text, &ctx.lines, sp, format!("resets `{ev} = 0`")));
            } else {
                return CountdownFnBody::Opaque { reason: format!("non-zero elapsed assignment in wrapper `{}`", raw.name) };
            }
        }
        for called in direct_called_sibling_names(std::slice::from_ref(stmt), is_class) {
            if let Some(&ri) = fn_by_name.get(called.as_str())
                && let Some(&li) = raw_to_local.get(&ri)
            {
                next_fn = Some(li);
            }
        }
    }

    match next_fn {
        Some(nf) => CountdownFnBody::Wrapper { resets_elapsed, reset_site, clears_timer, next_fn: nf },
        None => CountdownFnBody::Opaque { reason: format!("wrapper `{}` has no modeled delegation edge", raw.name) },
    }
}

fn find_direct_assign_to_var(stmt: &Statement<'_>, var: &str, is_class: bool) -> Option<(bool, Span)> {
    match stmt {
        Statement::ExpressionStatement(e) => {
            let Expression::AssignmentExpression(a) = unwrap_expr(&e.expression) else { return None };
            if target_var_name(&a.left, is_class).as_deref() == Some(var) {
                return Some((a.operator == AssignmentOperator::Assign && is_zero_expr(&a.right), a.span));
            }
            None
        }
        Statement::BlockStatement(b) => b.body.iter().find_map(|s| find_direct_assign_to_var(s, var, is_class)),
        _ => None,
    }
}

fn wrapper_calls_any_target(stmts: &[Statement<'_>], targets: &BTreeSet<&str>, is_class: bool) -> bool {
    direct_called_sibling_names(stmts, is_class).iter().any(|n| targets.contains(n.as_str()))
}

fn direct_called_sibling_names(stmts: &[Statement<'_>], is_class: bool) -> Vec<String> {
    let mut out = Vec::new();
    for stmt in stmts {
        collect_direct_calls_in_stmt(stmt, is_class, &mut out);
    }
    out
}

fn collect_direct_calls_in_stmt(stmt: &Statement<'_>, is_class: bool, out: &mut Vec<String>) {
    match stmt {
        Statement::ExpressionStatement(e) => collect_direct_calls_in_expr(&e.expression, is_class, out),
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                collect_direct_calls_in_expr(arg, is_class, out);
            }
        }
        Statement::IfStatement(i) => {
            collect_direct_calls_in_stmt(&i.consequent, is_class, out);
            if let Some(alt) = &i.alternate {
                collect_direct_calls_in_stmt(alt, is_class, out);
            }
        }
        Statement::BlockStatement(b) => {
            for s in &b.body {
                collect_direct_calls_in_stmt(s, is_class, out);
            }
        }
        Statement::TryStatement(t) => {
            for s in &t.block.body {
                collect_direct_calls_in_stmt(s, is_class, out);
            }
        }
        _ => {}
    }
}

fn collect_direct_calls_in_expr(expr: &Expression<'_>, is_class: bool, out: &mut Vec<String>) {
    let expr = unwrap_expr(expr);
    if let Some(hit) = extract_call_hit(expr, is_class) {
        out.push(hit.target_name);
        return;
    }
    match expr {
        Expression::ConditionalExpression(c) => {
            collect_direct_calls_in_expr(&c.consequent, is_class, out);
            collect_direct_calls_in_expr(&c.alternate, is_class, out);
        }
        Expression::LogicalExpression(l) => {
            collect_direct_calls_in_expr(&l.left, is_class, out);
            collect_direct_calls_in_expr(&l.right, is_class, out);
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn pick_entry_fn(
    container_stmts: &[Statement<'_>],
    all_fns: &[RawFn<'_>],
    kept_raw: &[usize],
    raw_to_local: &BTreeMap<usize, usize>,
    functions_ir: &[CountdownFnIr],
    scheduler_local: usize,
    is_class: bool,
    ctx: &FileCtx<'_>,
) -> (usize, Vec<CountdownSite>) {
    let comp_names: BTreeMap<&str, usize> =
        kept_raw.iter().filter_map(|&ri| raw_to_local.get(&ri).map(|&li| (all_fns[ri].name.as_str(), li))).collect();

    let comp_spans: BTreeSet<(u32, u32)> = kept_raw.iter().map(|&ri| (all_fns[ri].span.start, all_fns[ri].span.end)).collect();
    let mut call_counts: BTreeMap<usize, Vec<CountdownSite>> = BTreeMap::new();
    collect_external_calls_in_stmts(container_stmts, &comp_names, &comp_spans, is_class, ctx, &mut call_counts);

    let mut best_entry: Option<(u8, usize)> = None;
    for (local_idx, f) in functions_ir.iter().enumerate() {
        let is_wrapper = matches!(f.body, CountdownFnBody::Wrapper { .. });
        let resets = matches!(f.body, CountdownFnBody::Wrapper { resets_elapsed: true, .. });
        let has_ext_call = call_counts.contains_key(&local_idx);
        let is_exported = kept_raw.get(local_idx).is_some_and(|&ri| all_fns[ri].is_exported);
        let score = match (is_wrapper, resets, has_ext_call, is_exported) {
            (true, true, true, _) => 10,
            (true, false, true, _) => 9,
            (true, true, false, true) => 8,
            (true, true, false, false) => 7,
            (true, false, false, true) => 6,
            (true, false, false, false) => 5,
            (false, _, true, _) => 4,
            (false, _, false, true) => 3,
            (false, _, false, false) => 2,
        };
        if best_entry.is_none_or(|(best_score, _)| score > best_score) {
            best_entry = Some((score, local_idx));
        }
    }

    let entry = best_entry.map_or(scheduler_local, |(_, idx)| idx);
    let sites = call_counts.remove(&entry).unwrap_or_default();
    (entry, sites)
}

fn collect_external_calls_in_stmts(
    stmts: &[Statement<'_>],
    comp_names: &BTreeMap<&str, usize>,
    comp_spans: &BTreeSet<(u32, u32)>,
    is_class: bool,
    ctx: &FileCtx<'_>,
    out: &mut BTreeMap<usize, Vec<CountdownSite>>,
) {
    for stmt in stmts {
        let sp = stmt.span();
        if comp_spans.contains(&(sp.start, sp.end)) {
            continue;
        }
        collect_external_calls_in_stmt(stmt, comp_names, comp_spans, is_class, ctx, out);
    }
}

fn collect_external_calls_in_stmt(
    stmt: &Statement<'_>,
    comp_names: &BTreeMap<&str, usize>,
    comp_spans: &BTreeSet<(u32, u32)>,
    is_class: bool,
    ctx: &FileCtx<'_>,
    out: &mut BTreeMap<usize, Vec<CountdownSite>>,
) {
    match stmt {
        Statement::ExpressionStatement(e) => collect_external_calls_in_expr(&e.expression, comp_names, comp_spans, is_class, ctx, out),
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                collect_external_calls_in_expr(arg, comp_names, comp_spans, is_class, ctx, out);
            }
        }
        Statement::VariableDeclaration(vd) => {
            for decl in &vd.declarations {
                if comp_spans.contains(&(decl.span.start, decl.span.end)) {
                    continue;
                }
                if let Some(init) = &decl.init {
                    collect_external_calls_in_expr(init, comp_names, comp_spans, is_class, ctx, out);
                }
            }
        }
        Statement::BlockStatement(b) => collect_external_calls_in_stmts(&b.body, comp_names, comp_spans, is_class, ctx, out),
        Statement::IfStatement(i) => {
            collect_external_calls_in_stmt(&i.consequent, comp_names, comp_spans, is_class, ctx, out);
            if let Some(alt) = &i.alternate {
                collect_external_calls_in_stmt(alt, comp_names, comp_spans, is_class, ctx, out);
            }
        }
        Statement::FunctionDeclaration(f) => {
            if let Some(body) = &f.body {
                collect_external_calls_in_stmts(&body.statements, comp_names, comp_spans, is_class, ctx, out);
            }
        }
        Statement::ExportDeclaration(en) => match &en.declaration {
            Declaration::FunctionDeclaration(f) => {
                if !comp_spans.contains(&(f.span.start, f.span.end))
                    && let Some(body) = &f.body
                {
                    collect_external_calls_in_stmts(&body.statements, comp_names, comp_spans, is_class, ctx, out);
                }
            }
            Declaration::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if !comp_spans.contains(&(decl.span.start, decl.span.end))
                        && let Some(init) = &decl.init
                    {
                        collect_external_calls_in_expr(init, comp_names, comp_spans, is_class, ctx, out);
                    }
                }
            }
            _ => {}
        },
        _ => {}
    }
}

fn collect_external_calls_in_expr(
    expr: &Expression<'_>,
    comp_names: &BTreeMap<&str, usize>,
    comp_spans: &BTreeSet<(u32, u32)>,
    is_class: bool,
    ctx: &FileCtx<'_>,
    out: &mut BTreeMap<usize, Vec<CountdownSite>>,
) {
    let expr = unwrap_expr(expr);
    if let Some(hit) = extract_call_hit(expr, is_class)
        && let Some(&local_idx) = comp_names.get(hit.target_name.as_str())
    {
        let list = out.entry(local_idx).or_default();
        if list.len() < 4 {
            list.push(make_site(ctx.path, ctx.text, &ctx.lines, hit.span, format!("entry call to `{}`", hit.target_name)));
        }
    }
    match expr {
        Expression::CallExpression(call) => {
            collect_external_calls_in_expr(&call.callee, comp_names, comp_spans, is_class, ctx, out);
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    collect_external_calls_in_expr(e, comp_names, comp_spans, is_class, ctx, out);
                }
            }
        }
        Expression::ArrowFunctionExpression(a) => {
            if let ArrowFunctionBody::FunctionBody(b) = &a.body {
                collect_external_calls_in_stmts(&b.statements, comp_names, comp_spans, is_class, ctx, out);
            } else if let Some(e) = a.body.as_expression() {
                collect_external_calls_in_expr(e, comp_names, comp_spans, is_class, ctx, out);
            }
        }
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                collect_external_calls_in_stmts(&body.statements, comp_names, comp_spans, is_class, ctx, out);
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop {
                    collect_external_calls_in_expr(&p.value, comp_names, comp_spans, is_class, ctx, out);
                }
            }
        }
        Expression::ConditionalExpression(c) => {
            collect_external_calls_in_expr(&c.consequent, comp_names, comp_spans, is_class, ctx, out);
            collect_external_calls_in_expr(&c.alternate, comp_names, comp_spans, is_class, ctx, out);
        }
        Expression::LogicalExpression(l) => {
            collect_external_calls_in_expr(&l.left, comp_names, comp_spans, is_class, ctx, out);
            collect_external_calls_in_expr(&l.right, comp_names, comp_spans, is_class, ctx, out);
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// External Hazard Scanner (Hidden Writes & Overlapping Timer Owners)
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn check_external_hazards(
    container_stmts: &[Statement<'_>],
    all_fns: &[RawFn<'_>],
    comp_raw_fns: &BTreeSet<usize>,
    elapsed_var: Option<&str>,
    delay_var: Option<&str>,
    timer_var: Option<&str>,
    functions_ir: &[CountdownFnIr],
    kept_raw: &[usize],
    is_class: bool,
    ctx: &FileCtx<'_>,
    unknown_reasons: &mut Vec<String>,
) {
    let comp_spans: BTreeSet<(u32, u32)> = comp_raw_fns.iter().map(|&i| (all_fns[i].span.start, all_fns[i].span.end)).collect();
    let resetting_entry_names: BTreeSet<&str> = functions_ir
        .iter()
        .enumerate()
        .filter_map(|(i, f)| {
            let resets = match &f.body {
                CountdownFnBody::Wrapper { resets_elapsed: true, .. } => true,
                CountdownFnBody::Scheduler(s) => s.resets_elapsed,
                _ => false,
            };
            resets.then(|| kept_raw.get(i).map(|&ri| all_fns[ri].name.as_str())).flatten()
        })
        .collect();

    if is_class {
        for (idx, raw) in all_fns.iter().enumerate() {
            if comp_raw_fns.contains(&idx) {
                continue;
            }
            if let Some(ev) = elapsed_var
                && stmts_write_var(raw.stmts, ev, true)
            {
                push_unique(unknown_reasons, format!("hidden external write to `{ev}` in method `{}`", raw.name));
            }
            if let Some(dv) = delay_var
                && stmts_write_var(raw.stmts, dv, true)
                && !stmts_call_any_named(raw.stmts, &resetting_entry_names, true)
            {
                push_unique(unknown_reasons, format!("hidden external write to delay `{dv}` in method `{}`", raw.name));
            }
            if stmts_have_overlapping_timer(raw.stmts, elapsed_var, timer_var, true) {
                push_unique(unknown_reasons, format!("overlapping uncancelled timer owner in method `{}`", raw.name));
            }
        }
        return;
    }

    scan_external_stmts(
        container_stmts,
        &comp_spans,
        false,
        elapsed_var,
        delay_var,
        timer_var,
        &resetting_entry_names,
        ctx,
        unknown_reasons,
    );
}

#[allow(clippy::too_many_arguments)]
fn scan_external_stmts(
    stmts: &[Statement<'_>],
    comp_spans: &BTreeSet<(u32, u32)>,
    inside_nested_fn: bool,
    elapsed_var: Option<&str>,
    delay_var: Option<&str>,
    timer_var: Option<&str>,
    resetting_entries: &BTreeSet<&str>,
    ctx: &FileCtx<'_>,
    unknown_reasons: &mut Vec<String>,
) {
    for stmt in stmts {
        let sp = stmt.span();
        if comp_spans.contains(&(sp.start, sp.end)) {
            continue;
        }
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    check_nested_fn_hazards(&body.statements, elapsed_var, delay_var, timer_var, resetting_entries, ctx, unknown_reasons);
                }
            }
            Statement::ExportDeclaration(en) => match &en.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if !comp_spans.contains(&(f.span.start, f.span.end))
                        && let Some(body) = &f.body
                    {
                        check_nested_fn_hazards(
                            &body.statements,
                            elapsed_var,
                            delay_var,
                            timer_var,
                            resetting_entries,
                            ctx,
                            unknown_reasons,
                        );
                    }
                }
                Declaration::VariableDeclaration(vd) => {
                    for decl in &vd.declarations {
                        if !comp_spans.contains(&(decl.span.start, decl.span.end))
                            && let Some(init) = &decl.init
                        {
                            scan_external_expr(
                                init,
                                inside_nested_fn,
                                elapsed_var,
                                delay_var,
                                timer_var,
                                resetting_entries,
                                ctx,
                                unknown_reasons,
                            );
                        }
                    }
                }
                _ => {}
            },
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if comp_spans.contains(&(decl.span.start, decl.span.end)) {
                        continue;
                    }
                    if let Some(init) = &decl.init {
                        scan_external_expr(
                            init,
                            inside_nested_fn,
                            elapsed_var,
                            delay_var,
                            timer_var,
                            resetting_entries,
                            ctx,
                            unknown_reasons,
                        );
                    }
                }
            }
            Statement::ExpressionStatement(e) => {
                scan_external_expr(
                    &e.expression,
                    inside_nested_fn,
                    elapsed_var,
                    delay_var,
                    timer_var,
                    resetting_entries,
                    ctx,
                    unknown_reasons,
                );
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    scan_external_expr(arg, inside_nested_fn, elapsed_var, delay_var, timer_var, resetting_entries, ctx, unknown_reasons);
                }
            }
            Statement::BlockStatement(b) => {
                scan_external_stmts(
                    &b.body,
                    comp_spans,
                    inside_nested_fn,
                    elapsed_var,
                    delay_var,
                    timer_var,
                    resetting_entries,
                    ctx,
                    unknown_reasons,
                );
            }
            Statement::IfStatement(i) => {
                scan_external_stmts(
                    std::slice::from_ref(&i.consequent),
                    comp_spans,
                    inside_nested_fn,
                    elapsed_var,
                    delay_var,
                    timer_var,
                    resetting_entries,
                    ctx,
                    unknown_reasons,
                );
                if let Some(alt) = &i.alternate {
                    scan_external_stmts(
                        std::slice::from_ref(alt),
                        comp_spans,
                        inside_nested_fn,
                        elapsed_var,
                        delay_var,
                        timer_var,
                        resetting_entries,
                        ctx,
                        unknown_reasons,
                    );
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_external_expr(
    expr: &Expression<'_>,
    inside_nested_fn: bool,
    elapsed_var: Option<&str>,
    delay_var: Option<&str>,
    timer_var: Option<&str>,
    resetting_entries: &BTreeSet<&str>,
    ctx: &FileCtx<'_>,
    unknown_reasons: &mut Vec<String>,
) {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::AssignmentExpression(a) => {
            if let Some(name) = target_var_name(&a.left, false) {
                if elapsed_var == Some(name.as_str()) {
                    let loc = ctx.lines.span(a.span.start, a.span.end);
                    push_unique(unknown_reasons, format!("hidden external write to `{name}` at {}:{}", ctx.path, loc.line));
                }
                if inside_nested_fn && delay_var == Some(name.as_str()) {
                    let loc = ctx.lines.span(a.span.start, a.span.end);
                    push_unique(unknown_reasons, format!("hidden external write to delay `{name}` at {}:{}", ctx.path, loc.line));
                }
            }
            scan_external_expr(&a.right, inside_nested_fn, elapsed_var, delay_var, timer_var, resetting_entries, ctx, unknown_reasons);
        }
        Expression::UpdateExpression(u) => {
            if let oxc_ast::ast::SimpleAssignmentTarget::AssignmentTargetIdentifier(id) = &u.argument {
                let name = id.name.as_str();
                if elapsed_var == Some(name) || (inside_nested_fn && delay_var == Some(name)) {
                    let loc = ctx.lines.span(u.span.start, u.span.end);
                    push_unique(unknown_reasons, format!("hidden external write to `{name}` at {}:{}", ctx.path, loc.line));
                }
            }
        }
        Expression::ArrowFunctionExpression(a) => {
            if let ArrowFunctionBody::FunctionBody(b) = &a.body {
                check_nested_fn_hazards(&b.statements, elapsed_var, delay_var, timer_var, resetting_entries, ctx, unknown_reasons);
            } else if let Some(e) = a.body.as_expression() {
                scan_external_expr(e, true, elapsed_var, delay_var, timer_var, resetting_entries, ctx, unknown_reasons);
            }
        }
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                check_nested_fn_hazards(&body.statements, elapsed_var, delay_var, timer_var, resetting_entries, ctx, unknown_reasons);
            }
        }
        Expression::CallExpression(call) => {
            if is_set_interval_call(call) && call_touches_any(call, elapsed_var, timer_var) {
                push_unique(unknown_reasons, "overlapping uncancelled setInterval owner sharing countdown state".to_string());
            } else if is_set_timeout_call(call, &BTreeSet::new())
                && !ctx.claimed_timers.contains(&(call.span.start, call.span.end))
                && call_touches_any(call, elapsed_var, timer_var)
            {
                push_unique(unknown_reasons, "overlapping uncancelled timer owner sharing countdown state".to_string());
            }
            scan_external_expr(&call.callee, inside_nested_fn, elapsed_var, delay_var, timer_var, resetting_entries, ctx, unknown_reasons);
            for arg in &call.arguments {
                if let Some(e) = arg.as_expression() {
                    scan_external_expr(e, inside_nested_fn, elapsed_var, delay_var, timer_var, resetting_entries, ctx, unknown_reasons);
                }
            }
        }
        Expression::ObjectExpression(obj) => {
            for prop in &obj.properties {
                if let ObjectPropertyKind::ObjectProperty(p) = prop {
                    scan_external_expr(
                        &p.value,
                        inside_nested_fn,
                        elapsed_var,
                        delay_var,
                        timer_var,
                        resetting_entries,
                        ctx,
                        unknown_reasons,
                    );
                }
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn check_nested_fn_hazards(
    stmts: &[Statement<'_>],
    elapsed_var: Option<&str>,
    delay_var: Option<&str>,
    timer_var: Option<&str>,
    resetting_entries: &BTreeSet<&str>,
    ctx: &FileCtx<'_>,
    unknown_reasons: &mut Vec<String>,
) {
    if let Some(ev) = elapsed_var
        && stmts_write_var(stmts, ev, false)
    {
        push_unique(unknown_reasons, format!("hidden external write to `{ev}` in closure at {}", ctx.path));
    }
    if let Some(dv) = delay_var
        && stmts_write_var(stmts, dv, false)
        && !stmts_call_any_named(stmts, resetting_entries, false)
    {
        push_unique(unknown_reasons, format!("hidden external write to delay `{dv}` without timer reset at {}", ctx.path));
    }
    if stmts_have_overlapping_timer(stmts, elapsed_var, timer_var, false) {
        push_unique(unknown_reasons, "overlapping uncancelled timer owner sharing countdown state".to_string());
    }
}

fn call_touches_any(call: &CallExpression<'_>, elapsed_var: Option<&str>, timer_var: Option<&str>) -> bool {
    let Some(cb) = call.arguments.first().and_then(Argument::as_expression) else { return false };
    let stmts = match unwrap_expr(cb) {
        Expression::ArrowFunctionExpression(a) => arrow_body_stmts(&a.body).unwrap_or(&[]),
        Expression::FunctionExpression(f) => f.body.as_ref().map_or(&[][..], |b| b.statements.as_slice()),
        _ => return false,
    };
    elapsed_var.is_some_and(|ev| stmts_write_var(stmts, ev, false)) || timer_var.is_some_and(|tv| stmts_write_var(stmts, tv, false))
}

fn stmts_have_overlapping_timer(stmts: &[Statement<'_>], elapsed_var: Option<&str>, timer_var: Option<&str>, is_class: bool) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::ExpressionStatement(e) => {
                if expr_has_overlapping_timer(&e.expression, elapsed_var, timer_var, is_class) {
                    return true;
                }
            }
            Statement::BlockStatement(b) => {
                if stmts_have_overlapping_timer(&b.body, elapsed_var, timer_var, is_class) {
                    return true;
                }
            }
            Statement::IfStatement(i)
                if stmts_have_overlapping_timer(std::slice::from_ref(&i.consequent), elapsed_var, timer_var, is_class)
                    || i.alternate
                        .as_ref()
                        .is_some_and(|a| stmts_have_overlapping_timer(std::slice::from_ref(a), elapsed_var, timer_var, is_class)) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn expr_has_overlapping_timer(expr: &Expression<'_>, elapsed_var: Option<&str>, timer_var: Option<&str>, is_class: bool) -> bool {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::CallExpression(call) => {
            (is_set_interval_call(call) || is_set_timeout_call(call, &BTreeSet::new())) && call_touches_any(call, elapsed_var, timer_var)
        }
        Expression::AssignmentExpression(a) => {
            let writes_timer = timer_var.is_some_and(|tv| target_var_name(&a.left, is_class).as_deref() == Some(tv));
            let rhs_is_timer = matches!(unwrap_expr(&a.right), Expression::CallExpression(c) if is_set_timeout_call(c, &BTreeSet::new()) || is_set_interval_call(c));
            (writes_timer && rhs_is_timer) || expr_has_overlapping_timer(&a.right, elapsed_var, timer_var, is_class)
        }
        _ => false,
    }
}

fn stmts_write_var(stmts: &[Statement<'_>], var: &str, is_class: bool) -> bool {
    stmts.iter().any(|s| stmt_writes_var(s, var, is_class))
}

fn stmt_writes_var(stmt: &Statement<'_>, var: &str, is_class: bool) -> bool {
    match stmt {
        Statement::ExpressionStatement(e) => expr_writes_var(&e.expression, var, is_class),
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(|a| expr_writes_var(a, var, is_class)),
        Statement::VariableDeclaration(vd) => {
            vd.declarations.iter().any(|d| d.init.as_ref().is_some_and(|i| expr_writes_var(i, var, is_class)))
        }
        Statement::BlockStatement(b) => stmts_write_var(&b.body, var, is_class),
        Statement::IfStatement(i) => {
            expr_writes_var(&i.test, var, is_class)
                || stmt_writes_var(&i.consequent, var, is_class)
                || i.alternate.as_ref().is_some_and(|a| stmt_writes_var(a, var, is_class))
        }
        Statement::TryStatement(t) => {
            stmts_write_var(&t.block.body, var, is_class)
                || t.handler.as_ref().is_some_and(|h| stmts_write_var(&h.body.body, var, is_class))
                || t.finalizer.as_ref().is_some_and(|f| stmts_write_var(&f.body, var, is_class))
        }
        Statement::FunctionDeclaration(f) => f.body.as_ref().is_some_and(|b| stmts_write_var(&b.statements, var, is_class)),
        _ => false,
    }
}

fn expr_writes_var(expr: &Expression<'_>, var: &str, is_class: bool) -> bool {
    let expr = unwrap_expr(expr);
    match expr {
        Expression::AssignmentExpression(a) => {
            target_var_name(&a.left, is_class).as_deref() == Some(var) || expr_writes_var(&a.right, var, is_class)
        }
        Expression::UpdateExpression(u) => match &u.argument {
            oxc_ast::ast::SimpleAssignmentTarget::AssignmentTargetIdentifier(id) => id.name.as_str() == var,
            oxc_ast::ast::SimpleAssignmentTarget::StaticMemberExpression(mem)
                if is_class && matches!(unwrap_expr(&mem.object), Expression::ThisExpression(_)) =>
            {
                mem.property.name.as_str() == var
            }
            _ => false,
        },
        Expression::CallExpression(c) => {
            expr_writes_var(&c.callee, var, is_class)
                || c.arguments.iter().any(|a| a.as_expression().is_some_and(|e| expr_writes_var(e, var, is_class)))
        }
        Expression::ArrowFunctionExpression(a) => {
            if let ArrowFunctionBody::FunctionBody(b) = &a.body {
                stmts_write_var(&b.statements, var, is_class)
            } else {
                a.body.as_expression().is_some_and(|e| expr_writes_var(e, var, is_class))
            }
        }
        Expression::FunctionExpression(f) => f.body.as_ref().is_some_and(|b| stmts_write_var(&b.statements, var, is_class)),
        Expression::ObjectExpression(obj) => {
            obj.properties.iter().any(|p| matches!(p, ObjectPropertyKind::ObjectProperty(op) if expr_writes_var(&op.value, var, is_class)))
        }
        Expression::ConditionalExpression(c) => {
            expr_writes_var(&c.test, var, is_class)
                || expr_writes_var(&c.consequent, var, is_class)
                || expr_writes_var(&c.alternate, var, is_class)
        }
        Expression::SequenceExpression(s) => s.expressions.iter().any(|e| expr_writes_var(e, var, is_class)),
        _ => false,
    }
}

fn stmts_call_any_named(stmts: &[Statement<'_>], names: &BTreeSet<&str>, is_class: bool) -> bool {
    if names.is_empty() {
        return false;
    }
    direct_called_sibling_names(stmts, is_class).iter().any(|n| names.contains(n.as_str()))
}
