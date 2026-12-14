//! Front-end transitivity-checked multi-pass stable sort analyzer and linear bin-scatter
//! synthesizer (`redundant-sort-pass` / `CollapseStableSorts`).
//!
//! All `oxc_*` AST inspection stays inside `src/front/`; `src/plan/stable_sort.rs` consumes only
//! plain-data `StableSortOpportunity` and `RewriteCandidate` structs.

use super::{
    RewriteCandidate, TextReplacement, fresh_ident, line_indent, newline, statement_deletion_bounds, valid_after_edits, with_semantic,
};
use crate::finding::{MODULE_ANCHOR, Span};
use crate::front::local::LineIndex;
use crate::model::{ExportSource, FileId, FileKind, Program, RepoPath};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrayExpressionElement, ArrowFunctionBody, AssignmentOperator, BinaryOperator, BindingPattern, CallExpression, Declaration,
    Expression, FormalParameters, FunctionBody, ImportDeclaration, ImportDeclarationSpecifier, ImportOrExportKind, LogicalOperator,
    PropertyKey, Statement, TSSignature, TSType, TSTypeName, UnaryOperator, VariableDeclaration,
};
use oxc_semantic::{Semantic, SymbolId};
use oxc_span::{GetSpan, Span as OxcSpan};
use std::collections::{BTreeMap, BTreeSet};

const MIN_COLLAPSIBLE_PASSES: usize = 3;
const MAX_COLLAPSIBLE_PASSES: usize = 30;
const MAX_LINEAR_BIN_PASSES: usize = 6;

/// One detected redundant stable boolean-promotion `.sort()` suffix on an array expression.
#[derive(Clone, Debug)]
pub struct StableSortOpportunity {
    pub file: FileId,
    pub span: Span,
    pub anchor: String,
    pub target_expr: String,
    pub collapsed_passes: usize,
    pub preserved_prefix_count: usize,
    pub preserved_prefix_name: Option<String>,
    pub witness_span: Option<Span>,
    pub chain_span: (u32, u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Polarity {
    /// `true` precedes `false` (`makeFirst`).
    PromoteTrue,
    /// `false` precedes `true` (`makeLast`).
    PromoteFalse,
}

impl Polarity {
    fn flipped(self) -> Self {
        match self {
            Self::PromoteTrue => Self::PromoteFalse,
            Self::PromoteFalse => Self::PromoteTrue,
        }
    }
}

#[derive(Clone, Debug)]
struct FactoryHelper {
    file: FileId,
    name: String,
    exported: bool,
    polarity: Polarity,
}

#[derive(Clone, Debug)]
struct PureHelperInfo {
    file: FileId,
    name: String,
    exported: bool,
    returns_strict_boolean: bool,
}

#[derive(Clone, Debug)]
struct TypeBoolFields {
    strict_bool_fields: BTreeSet<String>,
}

/// Fast text pre-filter: a file can only contain a collapsible `>= 3` `.sort(` chain if it
/// mentions `.sort(` (or `.sort (`) at least three times.
fn has_at_least_three_sorts(text: &str) -> bool {
    let mut count = 0usize;
    for pat in [".sort(", ".sort ("] {
        count += text.matches(pat).count();
        if count >= MIN_COLLAPSIBLE_PASSES {
            return true;
        }
    }
    false
}

/// Fast text pre-filter for comparator factory helpers.
fn may_declare_helper(text: &str) -> bool {
    text.contains("function ") || text.contains("=>")
}

/// Collect the transitive closure of source files reachable via imports from `roots` (depth-capped).
fn reachable_helper_files(program: &Program, roots: &[FileId]) -> BTreeSet<FileId> {
    let mut visited: BTreeSet<FileId> = roots.iter().copied().collect();
    let mut frontier: Vec<FileId> = roots.to_vec();
    for _ in 0..4 {
        let mut next = Vec::new();
        for file in frontier {
            for (_, target, _) in program.imports.of(file) {
                if visited.insert(target) {
                    next.push(target);
                }
            }
        }
        if next.is_empty() {
            break;
        }
        frontier = next;
    }
    visited
}

/// Collect both comparator factories and pure helpers from `relevant_files` in one parse per file.
fn collect_helpers_for_files(program: &Program, relevant_files: &BTreeSet<FileId>) -> (Vec<FactoryHelper>, Vec<PureHelperInfo>) {
    let mut factories = Vec::new();
    let mut pure_helpers = Vec::new();
    for &file in relevant_files {
        let facts = &program.files[file];
        if facts.kind != FileKind::Source {
            continue;
        }
        let Some(text) = program.snapshot.text(&facts.path) else { continue };
        if !may_declare_helper(text) {
            continue;
        }
        if let Some((f, p)) = with_semantic(&facts.path, text, |prog, sem| {
            (extract_factories_in_file(file, prog), extract_pure_helpers_in_file(file, prog, sem))
        }) {
            factories.extend(f);
            pure_helpers.extend(p);
        }
    }
    (factories, pure_helpers)
}

/// Scan the whole program for transitivity-checked collapsible stable sort suffixes.
pub fn find_opportunities(program: &Program) -> Vec<StableSortOpportunity> {
    let mut sort_files = Vec::new();
    for (file, facts) in program.files.iter().enumerate() {
        if facts.kind != FileKind::Source {
            continue;
        }
        let Some(text) = program.snapshot.text(&facts.path) else { continue };
        if has_at_least_three_sorts(text) {
            sort_files.push(file);
        }
    }
    if sort_files.is_empty() {
        return Vec::new();
    }

    let relevant = reachable_helper_files(program, &sort_files);
    let (factories, pure_helpers) = collect_helpers_for_files(program, &relevant);
    let mut opportunities = Vec::new();

    for file in sort_files {
        let facts = &program.files[file];
        let Some(text) = program.snapshot.text(&facts.path) else { continue };
        let found = analyze_file_chains(program, file, &facts.path, text, &factories, &pure_helpers, false);
        opportunities.extend(found.into_iter().map(|c| c.opportunity));
    }

    opportunities
}

/// Synthesize one Judge-verifiable O(n) stable bin-scatter `RewriteCandidate` for `opportunity`.
pub fn synthesize_stable_sort(program: &Program, opportunity: &StableSortOpportunity) -> Option<RewriteCandidate> {
    let facts = &program.files[opportunity.file];
    let text = program.snapshot.text(&facts.path)?;
    let relevant = reachable_helper_files(program, &[opportunity.file]);
    let (factories, pure_helpers) = collect_helpers_for_files(program, &relevant);
    let chains = analyze_file_chains(program, opportunity.file, &facts.path, text, &factories, &pure_helpers, true);
    let chain = chains.into_iter().find(|c| c.opportunity.chain_span == opportunity.chain_span)?;
    let edits = chain.edits?;

    let raw: Vec<(u32, u32, &str)> = edits.iter().map(|e| (e.start, e.end, e.text.as_str())).collect();
    if !valid_after_edits(&facts.path, text, &raw) {
        return None;
    }

    let step = match (&opportunity.preserved_prefix_name, opportunity.preserved_prefix_count) {
        (Some(prefix), _) => format!(
            "collapse {} pure boolean `.sort()` passes on `{}` into one O(n) stable bin-scatter pass while preserving `{prefix}`",
            opportunity.collapsed_passes, opportunity.target_expr
        ),
        (None, n) if n > 0 => format!(
            "collapse {} pure boolean `.sort()` passes on `{}` into one O(n) stable bin-scatter pass while preserving {n} leading comparator{}",
            opportunity.collapsed_passes,
            opportunity.target_expr,
            if n == 1 { "" } else { "s" }
        ),
        _ => format!(
            "collapse {} consecutive pure boolean `.sort()` passes on `{}` into one O(n) stable bin-scatter pass",
            opportunity.collapsed_passes, opportunity.target_expr
        ),
    };
    let preview = edits.first().map(|e| e.text.clone());
    Some(RewriteCandidate { strategy: "stable-sort-bin-scatter", step, edits, text: preview, cascading: false })
}

// ============================================================================
// 1. Program-Wide Comparator Factory & Pure Helper Discovery
// ============================================================================

struct CandidateFn<'a> {
    name: String,
    exported: bool,
    params: &'a FormalParameters<'a>,
    return_type: Option<&'a TSType<'a>>,
    body: Option<&'a FunctionBody<'a>>,
    expr_body: Option<&'a Expression<'a>>,
    is_async: bool,
    is_generator: bool,
}

fn collect_top_level_candidates<'a>(prog: &'a oxc_ast::ast::Program<'a>) -> Vec<CandidateFn<'a>> {
    let mut out = Vec::new();
    let exported_names = collect_export_named_locals(prog);
    for stmt in &prog.body {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id {
                    let name = id.name.to_string();
                    let exported = exported_names.contains(&name);
                    out.push(CandidateFn {
                        name,
                        exported,
                        params: &f.params,
                        return_type: f.return_type.as_ref().map(|rt| &rt.type_annotation),
                        body: f.body.as_deref(),
                        expr_body: None,
                        is_async: f.r#async,
                        is_generator: f.generator,
                    });
                }
            }
            Statement::VariableDeclaration(v) => {
                collect_var_candidates(v, false, &exported_names, &mut out);
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id {
                        out.push(CandidateFn {
                            name: id.name.to_string(),
                            exported: true,
                            params: &f.params,
                            return_type: f.return_type.as_ref().map(|rt| &rt.type_annotation),
                            body: f.body.as_deref(),
                            expr_body: None,
                            is_async: f.r#async,
                            is_generator: f.generator,
                        });
                    }
                }
                Declaration::VariableDeclaration(v) => {
                    collect_var_candidates(v, true, &exported_names, &mut out);
                }
                _ => {}
            },
            _ => {}
        }
    }
    out
}

fn collect_export_named_locals(prog: &oxc_ast::ast::Program<'_>) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for stmt in &prog.body {
        if let Statement::ExportNamedDeclaration(exp) = stmt
            && exp.export_kind == ImportOrExportKind::Value
        {
            for spec in &exp.specifiers {
                if spec.export_kind == ImportOrExportKind::Value {
                    out.insert(spec.local.name().to_string());
                }
            }
        }
    }
    out
}

fn collect_var_candidates<'a>(
    v: &'a VariableDeclaration<'a>,
    exported_decl: bool,
    exported_names: &BTreeSet<String>,
    out: &mut Vec<CandidateFn<'a>>,
) {
    for d in &v.declarations {
        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
        let Some(init) = &d.init else { continue };
        let name = id.name.to_string();
        let exported = exported_decl || exported_names.contains(&name);
        match unwrap_ts_expr(init) {
            Expression::ArrowFunctionExpression(arr) => {
                let (body, expr_body) = match &arr.body {
                    ArrowFunctionBody::FunctionBody(b) => (Some(b.as_ref()), None),
                    other => (None, other.as_expression()),
                };
                out.push(CandidateFn {
                    name,
                    exported,
                    params: &arr.params,
                    return_type: arr.return_type.as_ref().map(|rt| &rt.type_annotation),
                    body,
                    expr_body,
                    is_async: arr.r#async,
                    is_generator: false,
                });
            }
            Expression::FunctionExpression(f) => {
                out.push(CandidateFn {
                    name,
                    exported,
                    params: &f.params,
                    return_type: f.return_type.as_ref().map(|rt| &rt.type_annotation),
                    body: f.body.as_deref(),
                    expr_body: None,
                    is_async: f.r#async,
                    is_generator: f.generator,
                });
            }
            _ => {}
        }
    }
}

fn extract_factories_in_file(file: FileId, prog: &oxc_ast::ast::Program<'_>) -> Vec<FactoryHelper> {
    let candidates = collect_top_level_candidates(prog);
    let mut found: BTreeMap<String, FactoryHelper> = BTreeMap::new();

    // Pass 1: direct factories returning a 2-arg comparator `(a, b) => ...`.
    for cand in &candidates {
        if let Some(polarity) = prove_direct_factory(cand) {
            found.insert(cand.name.clone(), FactoryHelper { file, name: cand.name.clone(), exported: cand.exported, polarity });
        }
    }

    // Pass 2: delegating factories like `makeLast(pred) => makeFirst(x => !pred(x))`.
    let pass1: BTreeMap<String, Polarity> = found.iter().map(|(k, v)| (k.clone(), v.polarity)).collect();
    for cand in &candidates {
        if found.contains_key(&cand.name) {
            continue;
        }
        if let Some(polarity) = prove_delegating_factory(cand, &pass1) {
            found.insert(cand.name.clone(), FactoryHelper { file, name: cand.name.clone(), exported: cand.exported, polarity });
        }
    }

    found.into_values().collect()
}

fn factory_param_forbids_boolean(params: &FormalParameters<'_>) -> bool {
    let Some(p0) = params.items.first() else { return true };
    let Some(ta) = &p0.type_annotation else { return false };
    let TSType::TSFunctionType(ft) = &ta.type_annotation else { return false };
    !ts_type_allows_boolean(&ft.return_type.type_annotation)
}

fn ts_type_allows_boolean(ty: &TSType<'_>) -> bool {
    match ty {
        TSType::TSBooleanKeyword(_) | TSType::TSAnyKeyword(_) | TSType::TSUnknownKeyword(_) => true,
        TSType::TSParenthesizedType(p) => ts_type_allows_boolean(&p.type_annotation),
        TSType::TSUnionType(u) => u.types.iter().any(ts_type_allows_boolean),
        TSType::TSTypePredicate(_) => true,
        _ => false,
    }
}

fn ts_type_is_strict_boolean(ty: &TSType<'_>) -> bool {
    match ty {
        TSType::TSBooleanKeyword(_) | TSType::TSTypePredicate(_) => true,
        TSType::TSParenthesizedType(p) => ts_type_is_strict_boolean(&p.type_annotation),
        _ => false,
    }
}

/// Prove that `cand` is a 1-arg factory `(pred) => (a, b) => -1 | 0 | 1` implementing a strict
/// boolean promotion total preorder on `{true, false} x {true, false}`.
fn prove_direct_factory(cand: &CandidateFn<'_>) -> Option<Polarity> {
    if cand.is_async || cand.is_generator || cand.params.rest.is_some() || cand.params.items.len() != 1 {
        return None;
    }
    if factory_param_forbids_boolean(cand.params) {
        return None;
    }
    let pred_param = cand.params.items[0].pattern.get_binding_identifier()?.name.as_str();
    let returned = match (cand.expr_body, cand.body) {
        (Some(e), _) => e,
        (None, Some(b)) => block_single_return_expr(&b.statements)?,
        (None, None) => return None,
    };
    let (a_param, b_param, cmp_body, cmp_expr) = match unwrap_ts_expr(returned) {
        Expression::ArrowFunctionExpression(arr) if !arr.r#async && arr.params.rest.is_none() && arr.params.items.len() == 2 => {
            let a = arr.params.items[0].pattern.get_binding_identifier()?.name.as_str();
            let b = arr.params.items[1].pattern.get_binding_identifier()?.name.as_str();
            let (body, expr) = match &arr.body {
                ArrowFunctionBody::FunctionBody(fb) => (Some(fb.as_ref()), None),
                other => (None, other.as_expression()),
            };
            (a, b, body, expr)
        }
        Expression::FunctionExpression(f) if !f.r#async && !f.generator && f.params.rest.is_none() && f.params.items.len() == 2 => {
            let a = f.params.items[0].pattern.get_binding_identifier()?.name.as_str();
            let b = f.params.items[1].pattern.get_binding_identifier()?.name.as_str();
            (a, b, f.body.as_deref(), None)
        }
        _ => return None,
    };
    if a_param == b_param || a_param == pred_param || b_param == pred_param {
        return None;
    }

    let evaluator = FactoryCmpEval { pred_param, a_param, b_param };
    prove_truth_table(|va, vb| evaluator.eval_comparator(cmp_body, cmp_expr, va, vb))
}

/// Prove delegating factories like Vike's `makeLast(getValue) => makeFirst(el => { const v = getValue(el); return v === null ? null : !v; })`.
fn prove_delegating_factory(cand: &CandidateFn<'_>, known: &BTreeMap<String, Polarity>) -> Option<Polarity> {
    if cand.is_async || cand.is_generator || cand.params.rest.is_some() || cand.params.items.len() != 1 {
        return None;
    }
    if factory_param_forbids_boolean(cand.params) {
        return None;
    }
    let pred_param = cand.params.items[0].pattern.get_binding_identifier()?.name.as_str();
    let returned = match (cand.expr_body, cand.body) {
        (Some(e), _) => e,
        (None, Some(b)) => block_single_return_expr(&b.statements)?,
        (None, None) => return None,
    };
    let Expression::CallExpression(call) = unwrap_ts_expr(returned) else { return None };
    let callee_name = ident_name(unwrap_ts_expr(&call.callee))?;
    let base_polarity = *known.get(callee_name)?;
    if call.arguments.len() != 1 {
        return None;
    }
    let arg = call.arguments[0].as_expression()?;
    let (el_param, body, expr) = match unwrap_ts_expr(arg) {
        Expression::ArrowFunctionExpression(arr) if !arr.r#async && arr.params.rest.is_none() && arr.params.items.len() == 1 => {
            let p = arr.params.items[0].pattern.get_binding_identifier()?.name.as_str();
            let (b, e) = match &arr.body {
                ArrowFunctionBody::FunctionBody(fb) => (Some(fb.as_ref()), None),
                other => (None, other.as_expression()),
            };
            (p, b, e)
        }
        Expression::FunctionExpression(f) if !f.r#async && !f.generator && f.params.rest.is_none() && f.params.items.len() == 1 => {
            let p = f.params.items[0].pattern.get_binding_identifier()?.name.as_str();
            (p, f.body.as_deref(), None)
        }
        _ => return None,
    };
    let eval_on = |v: bool| -> Option<bool> {
        let mut env = BTreeMap::new();
        let sym_call = |expr: &Expression<'_>| -> Option<SymVal> {
            let Expression::CallExpression(c) = unwrap_ts_expr(expr) else { return None };
            if ident_name(unwrap_ts_expr(&c.callee)) == Some(pred_param)
                && c.arguments.len() == 1
                && c.arguments[0].as_expression().and_then(|a| ident_name(unwrap_ts_expr(a))) == Some(el_param)
            {
                Some(SymVal::Bool(v))
            } else {
                None
            }
        };
        let out = match (body, expr) {
            (Some(b), _) => eval_block_stmts(&b.statements, &mut env, &sym_call)?,
            (None, Some(e)) => eval_sym_expr(e, &env, &sym_call)?,
            (None, None) => return None,
        };
        match out {
            SymVal::Bool(b) => Some(b),
            _ => None,
        }
    };
    match (eval_on(true)?, eval_on(false)?) {
        (true, false) => Some(base_polarity),
        (false, true) => Some(base_polarity.flipped()),
        _ => None,
    }
}

/// 4-point total preorder verifier over `(true, true), (false, false), (true, false), (false, true)`.
fn prove_truth_table(mut eval_pair: impl FnMut(bool, bool) -> Option<f64>) -> Option<Polarity> {
    let tt = eval_pair(true, true)?;
    let ff = eval_pair(false, false)?;
    let tf = eval_pair(true, false)?;
    let ft = eval_pair(false, true)?;
    if tt != 0.0 || ff != 0.0 || !tf.is_finite() || !ft.is_finite() {
        return None;
    }
    if tf < 0.0 && ft > 0.0 {
        Some(Polarity::PromoteTrue)
    } else if tf > 0.0 && ft < 0.0 {
        Some(Polarity::PromoteFalse)
    } else {
        None
    }
}

#[derive(Clone, Debug, PartialEq)]
enum SymVal {
    Bool(bool),
    Num(f64),
    Null,
    Array(Vec<SymVal>),
}

impl SymVal {
    fn truthy(&self) -> bool {
        match self {
            Self::Bool(b) => *b,
            Self::Num(n) => *n != 0.0 && !n.is_nan(),
            Self::Null => false,
            Self::Array(_) => true,
        }
    }

    fn to_num(&self) -> Option<f64> {
        match self {
            Self::Bool(b) => Some(if *b { 1.0 } else { 0.0 }),
            Self::Num(n) => Some(*n),
            Self::Null => Some(0.0),
            Self::Array(_) => None,
        }
    }
}

struct FactoryCmpEval<'a> {
    pred_param: &'a str,
    a_param: &'a str,
    b_param: &'a str,
}

impl FactoryCmpEval<'_> {
    fn eval_comparator(&self, body: Option<&FunctionBody<'_>>, expr: Option<&Expression<'_>>, va: bool, vb: bool) -> Option<f64> {
        let mut env = BTreeMap::new();
        let resolve = |e: &Expression<'_>| -> Option<SymVal> {
            let Expression::CallExpression(c) = unwrap_ts_expr(e) else { return None };
            if ident_name(unwrap_ts_expr(&c.callee)) != Some(self.pred_param) || c.arguments.len() != 1 {
                return None;
            }
            let arg = c.arguments[0].as_expression().and_then(|a| ident_name(unwrap_ts_expr(a)))?;
            if arg == self.a_param {
                Some(SymVal::Bool(va))
            } else if arg == self.b_param {
                Some(SymVal::Bool(vb))
            } else {
                None
            }
        };
        let out = match (body, expr) {
            (Some(b), _) => eval_block_stmts(&b.statements, &mut env, &resolve)?,
            (None, Some(e)) => eval_sym_expr(e, &env, &resolve)?,
            (None, None) => return None,
        };
        match out {
            SymVal::Num(n) => Some(n),
            _ => None,
        }
    }
}

fn eval_block_stmts(
    stmts: &[Statement<'_>],
    env: &mut BTreeMap<String, SymVal>,
    resolve: &dyn Fn(&Expression<'_>) -> Option<SymVal>,
) -> Option<SymVal> {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    let id = d.id.get_binding_identifier()?;
                    let init = d.init.as_ref()?;
                    let val = eval_sym_expr(init, env, resolve)?;
                    env.insert(id.name.to_string(), val);
                }
            }
            Statement::ReturnStatement(r) => {
                let arg = r.argument.as_ref()?;
                return eval_sym_expr(arg, env, resolve);
            }
            Statement::IfStatement(i) => {
                let cond = eval_sym_expr(&i.test, env, resolve)?;
                if cond.truthy() {
                    if let Some(v) = eval_stmt_branch(&i.consequent, env, resolve)? {
                        return Some(v);
                    }
                } else if let Some(alt) = &i.alternate
                    && let Some(v) = eval_stmt_branch(alt, env, resolve)?
                {
                    return Some(v);
                }
            }
            Statement::ExpressionStatement(e) => {
                // Allow pure runtime assertions like `assert([true, false, null].includes(val1))`.
                let Expression::CallExpression(c) = unwrap_ts_expr(&e.expression) else {
                    return None;
                };
                let callee = ident_name(unwrap_ts_expr(&c.callee))?;
                if !matches!(callee, "assert" | "invariant") || c.arguments.is_empty() {
                    return None;
                }
                let cond = eval_sym_expr(c.arguments[0].as_expression()?, env, resolve)?;
                if !cond.truthy() {
                    return None;
                }
            }
            Statement::BlockStatement(b) => {
                if let Some(v) = eval_block_stmts(&b.body, env, resolve) {
                    return Some(v);
                }
            }
            _ => return None,
        }
    }
    None
}

fn eval_stmt_branch(
    stmt: &Statement<'_>,
    env: &mut BTreeMap<String, SymVal>,
    resolve: &dyn Fn(&Expression<'_>) -> Option<SymVal>,
) -> Option<Option<SymVal>> {
    match stmt {
        Statement::ReturnStatement(r) => Some(Some(eval_sym_expr(r.argument.as_ref()?, env, resolve)?)),
        Statement::BlockStatement(b) => {
            // Execute block statements; `None` inside means either fallthrough or error.
            let mut local = env.clone();
            for s in &b.body {
                match s {
                    Statement::ReturnStatement(r) => {
                        return Some(Some(eval_sym_expr(r.argument.as_ref()?, &local, resolve)?));
                    }
                    Statement::IfStatement(_) | Statement::VariableDeclaration(_) | Statement::ExpressionStatement(_) => {
                        if let Some(v) = eval_block_stmts(std::slice::from_ref(s), &mut local, resolve) {
                            return Some(Some(v));
                        }
                    }
                    _ => return None,
                }
            }
            Some(None)
        }
        Statement::IfStatement(_) => {
            if let Some(v) = eval_block_stmts(std::slice::from_ref(stmt), env, resolve) {
                Some(Some(v))
            } else {
                Some(None)
            }
        }
        _ => None,
    }
}

fn eval_sym_expr(
    expr: &Expression<'_>,
    env: &BTreeMap<String, SymVal>,
    resolve: &dyn Fn(&Expression<'_>) -> Option<SymVal>,
) -> Option<SymVal> {
    let expr = unwrap_ts_expr(expr);
    if let Some(v) = resolve(expr) {
        return Some(v);
    }
    match expr {
        Expression::BooleanLiteral(b) => Some(SymVal::Bool(b.value)),
        Expression::NumericLiteral(n) => Some(SymVal::Num(n.value)),
        Expression::NullLiteral(_) => Some(SymVal::Null),
        Expression::Identifier(id) => env.get(id.name.as_str()).cloned(),
        Expression::ArrayExpression(arr) => {
            let mut elems = Vec::with_capacity(arr.elements.len());
            for el in &arr.elements {
                elems.push(eval_sym_expr(el.as_expression()?, env, resolve)?);
            }
            Some(SymVal::Array(elems))
        }
        Expression::UnaryExpression(u) => {
            let v = eval_sym_expr(&u.argument, env, resolve)?;
            match u.operator {
                UnaryOperator::LogicalNot => Some(SymVal::Bool(!v.truthy())),
                UnaryOperator::UnaryNegation => Some(SymVal::Num(-v.to_num()?)),
                UnaryOperator::UnaryPlus => Some(SymVal::Num(v.to_num()?)),
                _ => None,
            }
        }
        Expression::BinaryExpression(b) => {
            let l = eval_sym_expr(&b.left, env, resolve)?;
            let r = eval_sym_expr(&b.right, env, resolve)?;
            match b.operator {
                BinaryOperator::StrictEquality | BinaryOperator::Equality => Some(SymVal::Bool(l == r)),
                BinaryOperator::StrictInequality | BinaryOperator::Inequality => Some(SymVal::Bool(l != r)),
                BinaryOperator::Subtraction => Some(SymVal::Num(l.to_num()? - r.to_num()?)),
                BinaryOperator::Addition => Some(SymVal::Num(l.to_num()? + r.to_num()?)),
                BinaryOperator::Multiplication => Some(SymVal::Num(l.to_num()? * r.to_num()?)),
                BinaryOperator::LessThan => Some(SymVal::Bool(l.to_num()? < r.to_num()?)),
                BinaryOperator::LessEqualThan => Some(SymVal::Bool(l.to_num()? <= r.to_num()?)),
                BinaryOperator::GreaterThan => Some(SymVal::Bool(l.to_num()? > r.to_num()?)),
                BinaryOperator::GreaterEqualThan => Some(SymVal::Bool(l.to_num()? >= r.to_num()?)),
                _ => None,
            }
        }
        Expression::LogicalExpression(l) => {
            let lv = eval_sym_expr(&l.left, env, resolve)?;
            match l.operator {
                LogicalOperator::And => {
                    if lv.truthy() {
                        eval_sym_expr(&l.right, env, resolve)
                    } else {
                        Some(lv)
                    }
                }
                LogicalOperator::Or => {
                    if lv.truthy() {
                        Some(lv)
                    } else {
                        eval_sym_expr(&l.right, env, resolve)
                    }
                }
                LogicalOperator::Coalesce => {
                    if lv == SymVal::Null {
                        eval_sym_expr(&l.right, env, resolve)
                    } else {
                        Some(lv)
                    }
                }
            }
        }
        Expression::ConditionalExpression(c) => {
            if eval_sym_expr(&c.test, env, resolve)?.truthy() {
                eval_sym_expr(&c.consequent, env, resolve)
            } else {
                eval_sym_expr(&c.alternate, env, resolve)
            }
        }
        Expression::CallExpression(c) => {
            if let Some(name) = ident_name(unwrap_ts_expr(&c.callee))
                && c.arguments.len() == 1
            {
                let arg = eval_sym_expr(c.arguments[0].as_expression()?, env, resolve)?;
                if name == "Number" {
                    return Some(SymVal::Num(arg.to_num()?));
                }
                if name == "Boolean" {
                    return Some(SymVal::Bool(arg.truthy()));
                }
            }
            if let Expression::StaticMemberExpression(m) = unwrap_ts_expr(&c.callee)
                && m.property.name == "includes"
                && c.arguments.len() == 1
                && let SymVal::Array(items) = eval_sym_expr(&m.object, env, resolve)?
            {
                let needle = eval_sym_expr(c.arguments[0].as_expression()?, env, resolve)?;
                return Some(SymVal::Bool(items.iter().any(|x| x == &needle)));
            }
            None
        }
        _ => None,
    }
}

// ============================================================================
// 2. Program-Wide Pure Helper & Boolean Type Discovery
// ============================================================================

fn extract_pure_helpers_in_file(file: FileId, prog: &oxc_ast::ast::Program<'_>, sem: &Semantic<'_>) -> Vec<PureHelperInfo> {
    let candidates = collect_top_level_candidates(prog);
    let type_fields = collect_type_bool_fields(prog);
    let mut known: BTreeMap<String, bool> = BTreeMap::new();
    let mut out = Vec::new();

    // Two passes allow pure helpers calling another pure helper in the same module.
    for _ in 0..2 {
        for cand in &candidates {
            if known.contains_key(&cand.name) || cand.is_async || cand.is_generator {
                continue;
            }
            let param_syms: BTreeSet<SymbolId> =
                cand.params.items.iter().filter_map(|p| p.pattern.get_binding_identifier()?.symbol_id.get()).collect();
            let param_bool_fields = build_param_bool_fields(cand.params, &type_fields);
            let purity_cx = PurityCx {
                sem,
                forbidden_root_sym: None,
                local_pure_fns: &known,
                allowed_locals: &param_syms,
                param_bool_fields: &param_bool_fields,
                type_fields: &type_fields,
            };
            let pure = match (cand.expr_body, cand.body) {
                (Some(e), _) => is_pure_expr(&purity_cx, e),
                (None, Some(b)) => is_pure_function_body(&purity_cx, b),
                (None, None) => false,
            };
            if !pure {
                continue;
            }
            let explicit_non_bool = cand.return_type.is_some_and(|rt| !ts_type_is_strict_boolean(rt));
            let returns_strict_boolean = !explicit_non_bool
                && match (cand.expr_body, cand.body) {
                    (Some(e), _) => is_strict_boolean_expr(&purity_cx, e),
                    (None, Some(b)) => body_returns_strict_boolean(&purity_cx, b),
                    (None, None) => false,
                };
            known.insert(cand.name.clone(), returns_strict_boolean);
            out.push(PureHelperInfo { file, name: cand.name.clone(), exported: cand.exported, returns_strict_boolean });
        }
    }
    out
}

fn collect_type_bool_fields(prog: &oxc_ast::ast::Program<'_>) -> BTreeMap<String, TypeBoolFields> {
    let mut out = BTreeMap::new();
    for stmt in &prog.body {
        match stmt {
            Statement::TSInterfaceDeclaration(i) => {
                out.insert(i.id.name.to_string(), extract_bool_fields(&i.body.body));
            }
            Statement::TSTypeAliasDeclaration(t) => {
                if let TSType::TSTypeLiteral(lit) = &t.type_annotation {
                    out.insert(t.id.name.to_string(), extract_bool_fields(&lit.members));
                }
            }
            Statement::ExportDeclaration(e) => {
                collect_decl_type_bool_fields(&e.declaration, &mut out);
            }
            _ => {}
        }
    }
    out
}

fn collect_decl_type_bool_fields(decl: &Declaration<'_>, out: &mut BTreeMap<String, TypeBoolFields>) {
    match decl {
        Declaration::TSInterfaceDeclaration(i) => {
            out.insert(i.id.name.to_string(), extract_bool_fields(&i.body.body));
        }
        Declaration::TSTypeAliasDeclaration(t) => {
            if let TSType::TSTypeLiteral(lit) = &t.type_annotation {
                out.insert(t.id.name.to_string(), extract_bool_fields(&lit.members));
            }
        }
        _ => {}
    }
}

fn extract_bool_fields(members: &[TSSignature<'_>]) -> TypeBoolFields {
    let mut strict_bool_fields = BTreeSet::new();
    for sig in members {
        if let TSSignature::TSPropertySignature(p) = sig
            && !p.optional
            && let Some(ta) = &p.type_annotation
            && ts_type_is_strict_boolean(&ta.type_annotation)
            && let Some(name) = property_key_name(&p.key)
        {
            strict_bool_fields.insert(name);
        }
    }
    TypeBoolFields { strict_bool_fields }
}

fn property_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.to_string()),
        PropertyKey::StringLiteral(s) => Some(s.value.as_str()?.to_string()),
        _ => None,
    }
}

fn build_param_bool_fields(
    params: &FormalParameters<'_>,
    type_fields: &BTreeMap<String, TypeBoolFields>,
) -> BTreeMap<SymbolId, BTreeSet<String>> {
    let mut map = BTreeMap::new();
    for p in &params.items {
        let Some(id) = p.pattern.get_binding_identifier() else { continue };
        let Some(sym) = id.symbol_id.get() else { continue };
        let Some(ta) = &p.type_annotation else { continue };
        if let Some(fields) = bool_fields_of_ts_type(&ta.type_annotation, type_fields) {
            map.insert(sym, fields);
        }
    }
    map
}

fn bool_fields_of_ts_type(ty: &TSType<'_>, type_fields: &BTreeMap<String, TypeBoolFields>) -> Option<BTreeSet<String>> {
    match ty {
        TSType::TSTypeReference(r) => {
            let TSTypeName::IdentifierReference(id) = &r.type_name else { return None };
            if matches!(id.name.as_str(), "Readonly")
                && let Some(args) = &r.type_arguments
                && let Some(first) = args.params.first()
            {
                return bool_fields_of_ts_type(first, type_fields);
            }
            type_fields.get(id.name.as_str()).map(|t| t.strict_bool_fields.clone())
        }
        TSType::TSTypeLiteral(lit) => Some(extract_bool_fields(&lit.members).strict_bool_fields),
        TSType::TSParenthesizedType(p) => bool_fields_of_ts_type(&p.type_annotation, type_fields),
        _ => None,
    }
}

fn array_elem_bool_fields(ty: &TSType<'_>, type_fields: &BTreeMap<String, TypeBoolFields>) -> Option<BTreeSet<String>> {
    match ty {
        TSType::TSArrayType(arr) => bool_fields_of_ts_type(&arr.element_type, type_fields),
        TSType::TSTypeReference(r) => {
            let TSTypeName::IdentifierReference(id) = &r.type_name else { return None };
            if matches!(id.name.as_str(), "Array" | "ReadonlyArray")
                && let Some(args) = &r.type_arguments
                && let Some(first) = args.params.first()
            {
                return bool_fields_of_ts_type(first, type_fields);
            }
            None
        }
        TSType::TSParenthesizedType(p) => array_elem_bool_fields(&p.type_annotation, type_fields),
        _ => None,
    }
}

// ============================================================================
// 3. Purity & Strict-Boolean Prover
// ============================================================================

struct PurityCx<'a> {
    sem: &'a Semantic<'a>,
    forbidden_root_sym: Option<SymbolId>,
    /// Local or imported pure helper names -> whether the helper returns strictly `boolean`.
    local_pure_fns: &'a BTreeMap<String, bool>,
    /// Parameter symbols allowed to be read inside the predicate/helper.
    allowed_locals: &'a BTreeSet<SymbolId>,
    /// Known strict-boolean fields on typed parameter symbols (e.g. `item: Item` -> `active`).
    param_bool_fields: &'a BTreeMap<SymbolId, BTreeSet<String>>,
    type_fields: &'a BTreeMap<String, TypeBoolFields>,
}

const IMPURE_METHOD_NAMES: &[&str] = &[
    "push",
    "pop",
    "shift",
    "unshift",
    "splice",
    "sort",
    "reverse",
    "fill",
    "copyWithin",
    "set",
    "add",
    "delete",
    "clear",
    "write",
    "emit",
    "send",
    "log",
    "warn",
    "error",
    "info",
    "debug",
    "trace",
];

const PURE_METHODS_ANY: &[&str] = &[
    "startsWith",
    "endsWith",
    "includes",
    "indexOf",
    "lastIndexOf",
    "slice",
    "substring",
    "toLowerCase",
    "toUpperCase",
    "trim",
    "trimStart",
    "trimEnd",
    "charAt",
    "charCodeAt",
    "codePointAt",
    "split",
    "join",
    "has",
    "get",
    "at",
    "concat",
    "replace",
    "replaceAll",
    "match",
];

const PURE_BOOL_METHODS: &[&str] = &["startsWith", "endsWith", "includes", "has"];

const PURE_MATH_METHODS: &[&str] = &["abs", "min", "max", "floor", "ceil", "round", "trunc", "sign", "clz32", "sqrt"];

const PURE_GLOBAL_FNS: &[&str] = &["Boolean", "Number", "String", "isNaN", "isFinite", "parseInt", "parseFloat"];

fn is_pure_function_body(cx: &PurityCx<'_>, body: &FunctionBody<'_>) -> bool {
    let mut local_syms = cx.allowed_locals.clone();
    is_pure_stmts(cx, &body.statements, &mut local_syms)
}

fn is_pure_stmts(cx: &PurityCx<'_>, stmts: &[Statement<'_>], local_syms: &mut BTreeSet<SymbolId>) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(init) = &d.init
                        && !is_pure_expr(cx, init)
                    {
                        return false;
                    }
                    collect_binding_syms(&d.id, local_syms);
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument
                    && !is_pure_expr(cx, arg)
                {
                    return false;
                }
            }
            Statement::IfStatement(i) => {
                if !is_pure_expr(cx, &i.test) {
                    return false;
                }
                if !is_pure_single_stmt(cx, &i.consequent, local_syms) {
                    return false;
                }
                if let Some(alt) = &i.alternate
                    && !is_pure_single_stmt(cx, alt, local_syms)
                {
                    return false;
                }
            }
            Statement::BlockStatement(b) => {
                let mut inner = local_syms.clone();
                if !is_pure_stmts(cx, &b.body, &mut inner) {
                    return false;
                }
            }
            Statement::ForOfStatement(f) => {
                if f.r#await || !is_pure_expr(cx, &f.right) {
                    return false;
                }
                let mut inner = local_syms.clone();
                if let oxc_ast::ast::ForStatementLeft::VariableDeclaration(v) = &f.left {
                    for d in &v.declarations {
                        collect_binding_syms(&d.id, &mut inner);
                    }
                } else {
                    return false;
                }
                if !is_pure_single_stmt(cx, &f.body, &mut inner) {
                    return false;
                }
            }
            Statement::ForStatement(f) => {
                let mut inner = local_syms.clone();
                if let Some(init) = &f.init {
                    match init {
                        oxc_ast::ast::ForStatementInit::VariableDeclaration(v) => {
                            for d in &v.declarations {
                                if let Some(e) = &d.init
                                    && !is_pure_expr(cx, e)
                                {
                                    return false;
                                }
                                collect_binding_syms(&d.id, &mut inner);
                            }
                        }
                        _ => return false,
                    }
                }
                if let Some(test) = &f.test
                    && !is_pure_expr(cx, test)
                {
                    return false;
                }
                if let Some(update) = &f.update
                    && !is_pure_local_update(cx, update, &inner)
                {
                    return false;
                }
                if !is_pure_single_stmt(cx, &f.body, &mut inner) {
                    return false;
                }
            }
            Statement::ExpressionStatement(e) => {
                if !is_pure_local_update(cx, &e.expression, local_syms) {
                    return false;
                }
            }
            Statement::BreakStatement(_) | Statement::ContinueStatement(_) | Statement::EmptyStatement(_) => {}
            _ => return false,
        }
    }
    true
}

fn is_pure_single_stmt(cx: &PurityCx<'_>, stmt: &Statement<'_>, local_syms: &mut BTreeSet<SymbolId>) -> bool {
    is_pure_stmts(cx, std::slice::from_ref(stmt), local_syms)
}

fn is_pure_local_update(cx: &PurityCx<'_>, expr: &Expression<'_>, local_syms: &BTreeSet<SymbolId>) -> bool {
    match unwrap_ts_expr(expr) {
        Expression::UpdateExpression(u) => {
            matches!(
                &u.argument,
                oxc_ast::ast::SimpleAssignmentTarget::AssignmentTargetIdentifier(id)
                    if id.reference_id.get().and_then(|r| cx.sem.scoping().get_reference(r).symbol_id()).is_some_and(|s| local_syms.contains(&s))
            )
        }
        Expression::AssignmentExpression(a) => {
            let lhs_local = matches!(
                &a.left,
                oxc_ast::ast::AssignmentTarget::AssignmentTargetIdentifier(id)
                    if id.reference_id.get().and_then(|r| cx.sem.scoping().get_reference(r).symbol_id()).is_some_and(|s| local_syms.contains(&s))
            );
            lhs_local && is_pure_expr(cx, &a.right)
        }
        _ => false,
    }
}

fn collect_binding_syms(pat: &BindingPattern<'_>, out: &mut BTreeSet<SymbolId>) {
    match pat {
        BindingPattern::BindingIdentifier(id) => {
            if let Some(s) = id.symbol_id.get() {
                out.insert(s);
            }
        }
        BindingPattern::ObjectPattern(o) => {
            for p in &o.properties {
                collect_binding_syms(&p.value, out);
            }
            if let Some(r) = &o.rest {
                collect_binding_syms(&r.argument, out);
            }
        }
        BindingPattern::ArrayPattern(a) => {
            for el in &a.elements {
                if let Some(pat) = el.as_binding_pattern() {
                    collect_binding_syms(pat, out);
                }
            }
            if let Some(r) = &a.rest {
                collect_binding_syms(&r.argument, out);
            }
        }
        BindingPattern::AssignmentPattern(a) => collect_binding_syms(&a.left, out),
    }
}

fn is_pure_expr(cx: &PurityCx<'_>, expr: &Expression<'_>) -> bool {
    match unwrap_ts_expr(expr) {
        Expression::BooleanLiteral(_)
        | Expression::NullLiteral(_)
        | Expression::NumericLiteral(_)
        | Expression::BigIntLiteral(_)
        | Expression::StringLiteral(_)
        | Expression::RegExpLiteral(_)
        | Expression::ThisExpression(_) => true,
        Expression::Identifier(id) => {
            let sym = id.reference_id.get().and_then(|r| cx.sem.scoping().get_reference(r).symbol_id());
            if let (Some(forbid), Some(s)) = (cx.forbidden_root_sym, sym)
                && forbid == s
            {
                return false;
            }
            // Reject reading mutable global clocks/randomness directly if referenced as bare global.
            !matches!(id.name.as_str(), "eval")
        }
        Expression::TemplateLiteral(t) => t.expressions.iter().all(|e| is_pure_expr(cx, e)),
        Expression::ArrayExpression(arr) => arr.elements.iter().all(|el| match el {
            ArrayExpressionElement::SpreadElement(sp) => is_pure_expr(cx, &sp.argument),
            ArrayExpressionElement::Elision(_) => true,
            other => other.as_expression().is_some_and(|e| is_pure_expr(cx, e)),
        }),
        Expression::UnaryExpression(u) => {
            if u.operator == UnaryOperator::Delete {
                return false;
            }
            is_pure_expr(cx, &u.argument)
        }
        Expression::BinaryExpression(b) => is_pure_expr(cx, &b.left) && is_pure_expr(cx, &b.right),
        Expression::LogicalExpression(l) => is_pure_expr(cx, &l.left) && is_pure_expr(cx, &l.right),
        Expression::ConditionalExpression(c) => {
            is_pure_expr(cx, &c.test) && is_pure_expr(cx, &c.consequent) && is_pure_expr(cx, &c.alternate)
        }
        Expression::StaticMemberExpression(m) => {
            if let Expression::Identifier(obj) = unwrap_ts_expr(&m.object)
                && matches!(obj.name.as_str(), "console" | "process" | "document" | "window")
            {
                return false;
            }
            is_pure_expr(cx, &m.object)
        }
        Expression::ComputedMemberExpression(m) => is_pure_expr(cx, &m.object) && is_pure_expr(cx, &m.expression),
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::CallExpression(call) => is_pure_call(cx, call),
            oxc_ast::ast::ChainElement::StaticMemberExpression(m) => is_pure_expr(cx, &m.object),
            oxc_ast::ast::ChainElement::ComputedMemberExpression(m) => is_pure_expr(cx, &m.object) && is_pure_expr(cx, &m.expression),
            _ => false,
        },
        Expression::CallExpression(call) => is_pure_call(cx, call),
        // Reject assignments, updates (`++`/`--`), `new`, `await`, `yield`, sequence, opaque nodes.
        _ => false,
    }
}

fn is_pure_call(cx: &PurityCx<'_>, call: &CallExpression<'_>) -> bool {
    if !call.arguments.iter().all(|a| match a {
        Argument::SpreadElement(sp) => is_pure_expr(cx, &sp.argument),
        other => other.as_expression().is_some_and(|e| is_pure_expr(cx, e)),
    }) {
        return false;
    }
    match unwrap_ts_expr(&call.callee) {
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            PURE_GLOBAL_FNS.contains(&name) || cx.local_pure_fns.contains_key(name)
        }
        Expression::StaticMemberExpression(m) => {
            let prop = m.property.name.as_str();
            if IMPURE_METHOD_NAMES.contains(&prop) {
                return false;
            }
            if let Expression::Identifier(obj) = unwrap_ts_expr(&m.object) {
                match obj.name.as_str() {
                    "Math" => return PURE_MATH_METHODS.contains(&prop),
                    "Number" => return matches!(prop, "isNaN" | "isFinite" | "isInteger" | "isSafeInteger"),
                    "Array" => return prop == "isArray",
                    "Object" => return matches!(prop, "hasOwn" | "is" | "keys" | "values" | "entries"),
                    "Date" | "performance" | "crypto" | "console" | "fs" | "process" => return false,
                    _ => {}
                }
            }
            if prop == "test"
                && let Expression::RegExpLiteral(re) = unwrap_ts_expr(&m.object)
            {
                // Stateful `g` / `y` regex mutates `lastIndex` on `.test()`.
                let flags = re.regex.flags;
                return !flags.contains(oxc_ast::ast::RegExpFlags::G) && !flags.contains(oxc_ast::ast::RegExpFlags::Y);
            }
            if matches!(prop, "some" | "every")
                && call.arguments.len() == 1
                && is_pure_expr(cx, &m.object)
                && let Some(cb) = call.arguments[0].as_expression()
            {
                return is_pure_inline_callback(cx, cb);
            }
            PURE_METHODS_ANY.contains(&prop) && is_pure_expr(cx, &m.object)
        }
        _ => false,
    }
}

fn is_pure_inline_callback(cx: &PurityCx<'_>, expr: &Expression<'_>) -> bool {
    match unwrap_ts_expr(expr) {
        Expression::ArrowFunctionExpression(arr) if !arr.r#async => match &arr.body {
            ArrowFunctionBody::FunctionBody(b) => is_pure_function_body(cx, b),
            other => other.as_expression().is_some_and(|e| is_pure_expr(cx, e)),
        },
        Expression::FunctionExpression(f) if !f.r#async && !f.generator => f.body.as_deref().is_some_and(|b| is_pure_function_body(cx, b)),
        Expression::Identifier(id) => cx.local_pure_fns.contains_key(id.name.as_str()),
        _ => false,
    }
}

fn is_strict_boolean_expr(cx: &PurityCx<'_>, expr: &Expression<'_>) -> bool {
    match unwrap_ts_expr(expr) {
        Expression::BooleanLiteral(_) => true,
        Expression::UnaryExpression(u) => u.operator == UnaryOperator::LogicalNot,
        Expression::BinaryExpression(b) => matches!(
            b.operator,
            BinaryOperator::StrictEquality
                | BinaryOperator::StrictInequality
                | BinaryOperator::Equality
                | BinaryOperator::Inequality
                | BinaryOperator::LessThan
                | BinaryOperator::LessEqualThan
                | BinaryOperator::GreaterThan
                | BinaryOperator::GreaterEqualThan
                | BinaryOperator::In
                | BinaryOperator::Instanceof
        ),
        Expression::LogicalExpression(l) if matches!(l.operator, LogicalOperator::And | LogicalOperator::Or) => {
            is_strict_boolean_expr(cx, &l.left) && is_strict_boolean_expr(cx, &l.right)
        }
        Expression::ConditionalExpression(c) => is_strict_boolean_expr(cx, &c.consequent) && is_strict_boolean_expr(cx, &c.alternate),
        Expression::StaticMemberExpression(m) => {
            if let Expression::Identifier(obj) = unwrap_ts_expr(&m.object)
                && let Some(sym) = obj.reference_id.get().and_then(|r| cx.sem.scoping().get_reference(r).symbol_id())
                && let Some(fields) = cx.param_bool_fields.get(&sym)
            {
                return fields.contains(m.property.name.as_str());
            }
            false
        }
        Expression::CallExpression(call) => is_strict_boolean_call(cx, call),
        _ => false,
    }
}

fn is_strict_boolean_call(cx: &PurityCx<'_>, call: &CallExpression<'_>) -> bool {
    match unwrap_ts_expr(&call.callee) {
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            name == "Boolean" || matches!(cx.local_pure_fns.get(name), Some(true))
        }
        Expression::StaticMemberExpression(m) => {
            let prop = m.property.name.as_str();
            if let Expression::Identifier(obj) = unwrap_ts_expr(&m.object) {
                match obj.name.as_str() {
                    "Number" => return matches!(prop, "isNaN" | "isFinite" | "isInteger" | "isSafeInteger"),
                    "Array" => return prop == "isArray",
                    "Object" => return matches!(prop, "hasOwn" | "is"),
                    _ => {}
                }
            }
            if prop == "test" && matches!(unwrap_ts_expr(&m.object), Expression::RegExpLiteral(_)) {
                return true;
            }
            PURE_BOOL_METHODS.contains(&prop) || matches!(prop, "some" | "every")
        }
        _ => false,
    }
}

fn body_returns_strict_boolean(cx: &PurityCx<'_>, body: &FunctionBody<'_>) -> bool {
    let mut saw_return = false;
    let mut local_bool_syms = BTreeSet::new();
    let ok = stmts_return_strict_boolean(cx, &body.statements, &mut saw_return, &mut local_bool_syms);
    ok && saw_return && stmts_definitely_return(&body.statements)
}

fn stmts_return_strict_boolean(
    cx: &PurityCx<'_>,
    stmts: &[Statement<'_>],
    saw_return: &mut bool,
    local_bool_syms: &mut BTreeSet<SymbolId>,
) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let BindingPattern::BindingIdentifier(id) = &d.id
                        && let Some(sym) = id.symbol_id.get()
                        && let Some(init) = &d.init
                        && is_strict_boolean_expr(cx, init)
                    {
                        local_bool_syms.insert(sym);
                    }
                }
            }
            Statement::ReturnStatement(r) => {
                *saw_return = true;
                let Some(arg) = &r.argument else { return false };
                let is_local_bool = matches!(
                    unwrap_ts_expr(arg),
                    Expression::Identifier(id)
                        if id.reference_id.get().and_then(|ref_id| cx.sem.scoping().get_reference(ref_id).symbol_id()).is_some_and(|s| local_bool_syms.contains(&s))
                );
                if !is_local_bool && !is_strict_boolean_expr(cx, arg) {
                    return false;
                }
            }
            Statement::IfStatement(i) => {
                if !stmts_return_strict_boolean(cx, std::slice::from_ref(&i.consequent), saw_return, local_bool_syms) {
                    return false;
                }
                if let Some(alt) = &i.alternate
                    && !stmts_return_strict_boolean(cx, std::slice::from_ref(alt), saw_return, local_bool_syms)
                {
                    return false;
                }
            }
            Statement::BlockStatement(b) => {
                let mut inner = local_bool_syms.clone();
                if !stmts_return_strict_boolean(cx, &b.body, saw_return, &mut inner) {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
}

fn stmts_definitely_return(stmts: &[Statement<'_>]) -> bool {
    for stmt in stmts {
        match stmt {
            Statement::ReturnStatement(_) | Statement::ThrowStatement(_) => return true,
            Statement::IfStatement(i) => {
                if let Some(alt) = &i.alternate
                    && stmts_definitely_return(std::slice::from_ref(&i.consequent))
                    && stmts_definitely_return(std::slice::from_ref(alt))
                {
                    return true;
                }
            }
            Statement::BlockStatement(b) if stmts_definitely_return(&b.body) => return true,
            _ => {}
        }
    }
    false
}

// ============================================================================
// 4. Chain Discovery, Comparator Proof, and O(n) Bin-Scatter Synthesis
// ============================================================================

struct AnalyzedChain {
    opportunity: StableSortOpportunity,
    edits: Option<Vec<TextReplacement>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct TargetKey {
    root_sym: Option<SymbolId>,
    root_name: String,
    props: Vec<String>,
}

#[derive(Clone, Debug)]
struct SortCallInfo<'a> {
    call_span: OxcSpan,
    arg: &'a Expression<'a>,
}

#[derive(Clone, Debug)]
enum PredSource {
    /// Existing pure boolean function reference, e.g. `isSpecial` -> `isSpecial(item)`.
    FnRef(String),
    /// Inline expression with parameter already substituted by a placeholder `\0ITEM\0`.
    ExprTemplate { text: String, needs_bool_wrap: bool },
    /// Multi-statement block predicate kept as a local const `predFn(item)`.
    BlockFnText(String),
}

#[derive(Clone, Debug)]
struct ProvenPass {
    polarity: Polarity,
    pred: PredSource,
    factory_sym: Option<SymbolId>,
}

enum PassVerdict {
    Collapsible(ProvenPass),
    NonCollapsible { name: Option<String>, span: OxcSpan },
}

#[derive(Clone, Copy, Debug)]
enum ChainContext {
    /// One or more consecutive expression statements `xs.sort(...); ...` (in a statement list).
    StmtList { needs_block: bool },
    /// `return xs.sort(...);` (optional prefix statements precede it).
    ReturnStmt { needs_block: bool },
    /// `const/let/var decl = xs.sort(...);` (single declarator).
    VarDecl { decl_prefix_end: u32, needs_block: bool },
    /// `lhs = xs.sort(...);`
    AssignStmt { lhs_end: u32, needs_block: bool },
    /// Concise arrow expression body `(...) => xs.sort(...)`
    ArrowExprBody,
}

struct FileAnalyzeCx<'a> {
    program: &'a Program,
    file: FileId,
    path: &'a RepoPath,
    text: &'a str,
    lines: &'a LineIndex<'a>,
    prog: &'a oxc_ast::ast::Program<'a>,
    sem: &'a Semantic<'a>,
    local_factories: BTreeMap<String, Polarity>,
    local_pure_fns: BTreeMap<String, bool>,
    type_fields: BTreeMap<String, TypeBoolFields>,
    /// Resolved `SymbolId` of array variables/params -> element's strict-boolean fields.
    array_elem_fields: BTreeMap<SymbolId, BTreeSet<String>>,
    /// Same-file named comparator functions `(a, b) => ...` for resolving `xs.sort(cmpFn)`.
    same_file_fns: BTreeMap<String, CandidateFn<'a>>,
    build_edits: bool,
}

fn analyze_file_chains(
    program: &Program,
    file: FileId,
    path: &RepoPath,
    text: &str,
    factories: &[FactoryHelper],
    pure_helpers: &[PureHelperInfo],
    build_edits: bool,
) -> Vec<AnalyzedChain> {
    let lines = LineIndex::new(text);
    with_semantic(path, text, |prog, sem| {
        let local_factories = resolve_file_factories(program, file, prog, factories);
        let local_pure_fns = resolve_file_pure_helpers(program, file, prog, pure_helpers);
        let type_fields = collect_type_bool_fields(prog);
        let array_elem_fields = collect_array_elem_fields(sem, &type_fields);
        let same_file_fns: BTreeMap<String, CandidateFn<'_>> =
            collect_top_level_candidates(prog).into_iter().map(|c| (c.name.clone(), c)).collect();

        let cx = FileAnalyzeCx {
            program,
            file,
            path,
            text,
            lines: &lines,
            prog,
            sem,
            local_factories,
            local_pure_fns,
            type_fields,
            array_elem_fields,
            same_file_fns,
            build_edits,
        };
        let mut out = Vec::new();
        scan_stmt_list(&cx, &prog.body, &mut out);
        out
    })
    .unwrap_or_default()
}

fn resolve_file_factories(
    program: &Program,
    file: FileId,
    prog: &oxc_ast::ast::Program<'_>,
    factories: &[FactoryHelper],
) -> BTreeMap<String, Polarity> {
    let mut map = BTreeMap::new();
    for f in factories {
        if f.file == file {
            map.insert(f.name.clone(), f.polarity);
        }
    }
    for stmt in &prog.body {
        let Statement::ImportDeclaration(imp) = stmt else { continue };
        if imp.import_kind == ImportOrExportKind::Type {
            continue;
        }
        let Some(spec) = imp.source.value.as_str() else { continue };
        let Some(target_file) = resolve_import_target(program, file, spec) else {
            continue;
        };
        let Some(specifiers) = &imp.specifiers else { continue };
        for spec in specifiers {
            if let ImportDeclarationSpecifier::ImportSpecifier(s) = spec
                && s.import_kind != ImportOrExportKind::Type
                && let Some(polarity) = find_exported_factory(program, target_file, s.imported.name().as_str(), factories, 0)
            {
                map.insert(s.local.name.to_string(), polarity);
            }
        }
    }
    map
}

fn find_exported_factory(program: &Program, file: FileId, name: &str, factories: &[FactoryHelper], depth: u8) -> Option<Polarity> {
    if depth > 3 {
        return None;
    }
    if let Some(f) = factories.iter().find(|f| f.file == file && f.exported && f.name == name) {
        return Some(f.polarity);
    }
    for exp in &program.files[file].exports {
        if exp.name != name {
            continue;
        }
        if let ExportSource::Reexport { import, name: orig_name } = &exp.source
            && let Some(next) = program.imports.target(file, *import)
        {
            return find_exported_factory(program, next, orig_name, factories, depth + 1);
        }
    }
    None
}

fn resolve_file_pure_helpers(
    program: &Program,
    file: FileId,
    prog: &oxc_ast::ast::Program<'_>,
    helpers: &[PureHelperInfo],
) -> BTreeMap<String, bool> {
    let mut map = BTreeMap::new();
    for h in helpers {
        if h.file == file {
            map.insert(h.name.clone(), h.returns_strict_boolean);
        }
    }
    for stmt in &prog.body {
        let Statement::ImportDeclaration(imp) = stmt else { continue };
        if imp.import_kind == ImportOrExportKind::Type {
            continue;
        }
        let Some(spec) = imp.source.value.as_str() else { continue };
        let Some(target_file) = resolve_import_target(program, file, spec) else {
            continue;
        };
        let Some(specifiers) = &imp.specifiers else { continue };
        for spec in specifiers {
            if let ImportDeclarationSpecifier::ImportSpecifier(s) = spec
                && s.import_kind != ImportOrExportKind::Type
                && let Some(is_bool) = find_exported_pure_helper(program, target_file, s.imported.name().as_str(), helpers, 0)
            {
                map.insert(s.local.name.to_string(), is_bool);
            }
        }
    }
    map
}

fn find_exported_pure_helper(program: &Program, file: FileId, name: &str, helpers: &[PureHelperInfo], depth: u8) -> Option<bool> {
    if depth > 3 {
        return None;
    }
    if let Some(h) = helpers.iter().find(|h| h.file == file && h.exported && h.name == name) {
        return Some(h.returns_strict_boolean);
    }
    for exp in &program.files[file].exports {
        if exp.name != name {
            continue;
        }
        if let ExportSource::Reexport { import, name: orig_name } = &exp.source
            && let Some(next) = program.imports.target(file, *import)
        {
            return find_exported_pure_helper(program, next, orig_name, helpers, depth + 1);
        }
    }
    None
}

fn resolve_import_target(program: &Program, file: FileId, spec: &str) -> Option<FileId> {
    let facts = &program.files[file];
    for (idx, imp) in facts.imports.iter().enumerate() {
        if imp.specifier == spec {
            return program.imports.target(file, idx);
        }
    }
    None
}

fn collect_array_elem_fields(sem: &Semantic<'_>, type_fields: &BTreeMap<String, TypeBoolFields>) -> BTreeMap<SymbolId, BTreeSet<String>> {
    let mut map = BTreeMap::new();
    // Map type parameter names (`T extends RouteMatch`) to their constraint's bool fields.
    let mut type_param_fields: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for node in sem.nodes().iter() {
        if let AstKind::TSTypeParameter(tp) = node.kind()
            && let Some(constraint) = &tp.constraint
            && let Some(fields) = bool_fields_of_ts_type(constraint, type_fields)
        {
            type_param_fields.insert(tp.name.name.to_string(), fields);
        }
    }
    let lookup_elem = |ty: &TSType<'_>| -> Option<BTreeSet<String>> {
        if let Some(f) = array_elem_bool_fields(ty, type_fields) {
            return Some(f);
        }
        if let TSType::TSArrayType(arr) = ty
            && let TSType::TSTypeReference(r) = &arr.element_type
            && let TSTypeName::IdentifierReference(id) = &r.type_name
        {
            return type_param_fields.get(id.name.as_str()).cloned();
        }
        None
    };
    for node in sem.nodes().iter() {
        match node.kind() {
            AstKind::FormalParameter(p) => {
                if let Some(id) = p.pattern.get_binding_identifier()
                    && let Some(sym) = id.symbol_id.get()
                    && let Some(ta) = &p.type_annotation
                    && let Some(fields) = lookup_elem(&ta.type_annotation)
                {
                    map.insert(sym, fields);
                }
            }
            AstKind::VariableDeclarator(d) => {
                if let Some(id) = d.id.get_binding_identifier()
                    && let Some(sym) = id.symbol_id.get()
                    && let Some(ta) = &d.type_annotation
                    && let Some(fields) = lookup_elem(&ta.type_annotation)
                {
                    map.insert(sym, fields);
                }
            }
            _ => {}
        }
    }
    map
}

/// Recursively scan a statement list for consecutive or fluent `.sort()` chains, as well as nested
/// blocks and function bodies.
fn scan_stmt_list(cx: &FileAnalyzeCx<'_>, stmts: &[Statement<'_>], out: &mut Vec<AnalyzedChain>) {
    let mut i = 0usize;
    while i < stmts.len() {
        // Try to match a run of >= 1 consecutive `target.sort(...)...` expression statements
        // (optionally ending with `return target.sort(...)`).
        if let Some((target, mut calls, start_stmt_idx)) = match_expr_stmt_sort(cx, &stmts[i], i) {
            let mut end_stmt_idx = i;
            let mut ends_with_return = false;
            let mut stmt_pass_ends: Vec<(usize, usize)> = vec![(i, calls.len())];
            while end_stmt_idx + 1 < stmts.len() {
                let next_idx = end_stmt_idx + 1;
                if let Some((next_target, next_calls, _)) = match_expr_stmt_sort(cx, &stmts[next_idx], next_idx)
                    && next_target == target
                {
                    calls.extend(next_calls);
                    end_stmt_idx = next_idx;
                    stmt_pass_ends.push((next_idx, calls.len()));
                    continue;
                }
                if let Statement::ReturnStatement(ret) = &stmts[next_idx]
                    && let Some(arg) = &ret.argument
                    && let Some((ret_target, ret_calls)) = unwind_sort_chain(cx, arg)
                    && ret_target == target
                {
                    calls.extend(ret_calls);
                    end_stmt_idx = next_idx;
                    ends_with_return = true;
                    stmt_pass_ends.push((next_idx, calls.len()));
                }
                break;
            }
            if calls.len() >= MIN_COLLAPSIBLE_PASSES {
                let ctx = if ends_with_return {
                    ChainContext::ReturnStmt { needs_block: false }
                } else {
                    ChainContext::StmtList { needs_block: false }
                };
                if let Some(chain) =
                    evaluate_and_build_run(cx, &target, &calls, &stmts[start_stmt_idx..=end_stmt_idx], &stmt_pass_ends, ctx)
                {
                    out.push(chain);
                    i = end_stmt_idx + 1;
                    continue;
                }
            }
        }

        // Check standalone `return expr.sort(...)...;`, `const x = expr.sort(...)...;`, `x = expr.sort(...)...;`.
        if !try_match_single_stmt_chain(cx, &stmts[i], false, out) {
            // Recurse into child statements and functions inside this statement.
            recurse_stmt(cx, &stmts[i], out);
        }
        i += 1;
    }
}

fn match_expr_stmt_sort<'a>(
    cx: &FileAnalyzeCx<'a>,
    stmt: &'a Statement<'a>,
    idx: usize,
) -> Option<(TargetKey, Vec<SortCallInfo<'a>>, usize)> {
    let Statement::ExpressionStatement(es) = stmt else { return None };
    let (target, calls) = unwind_sort_chain(cx, &es.expression)?;
    Some((target, calls, idx))
}

fn try_match_single_stmt_chain(cx: &FileAnalyzeCx<'_>, stmt: &Statement<'_>, needs_block: bool, out: &mut Vec<AnalyzedChain>) -> bool {
    match stmt {
        Statement::ExpressionStatement(es) => {
            if let Some((target, calls)) = unwind_sort_chain(cx, &es.expression)
                && calls.len() >= MIN_COLLAPSIBLE_PASSES
                && let Some(chain) = evaluate_and_build_run(
                    cx,
                    &target,
                    &calls,
                    std::slice::from_ref(stmt),
                    &[(0, calls.len())],
                    ChainContext::StmtList { needs_block },
                )
            {
                out.push(chain);
                return true;
            }
            if let Expression::AssignmentExpression(a) = unwrap_ts_expr(&es.expression)
                && a.operator == AssignmentOperator::Assign
                && let Some((target, calls)) = unwind_sort_chain(cx, &a.right)
                && calls.len() >= MIN_COLLAPSIBLE_PASSES
                && let Some(chain) = evaluate_and_build_run(
                    cx,
                    &target,
                    &calls,
                    std::slice::from_ref(stmt),
                    &[(0, calls.len())],
                    ChainContext::AssignStmt { lhs_end: a.left.span().end, needs_block },
                )
            {
                out.push(chain);
                return true;
            }
        }
        Statement::ReturnStatement(ret) => {
            if let Some(arg) = &ret.argument
                && let Some((target, calls)) = unwind_sort_chain(cx, arg)
                && calls.len() >= MIN_COLLAPSIBLE_PASSES
                && let Some(chain) = evaluate_and_build_run(
                    cx,
                    &target,
                    &calls,
                    std::slice::from_ref(stmt),
                    &[(0, calls.len())],
                    ChainContext::ReturnStmt { needs_block },
                )
            {
                out.push(chain);
                return true;
            }
        }
        Statement::VariableDeclaration(v) if v.declarations.len() == 1 => {
            let d = &v.declarations[0];
            if let Some(init) = &d.init
                && let Some((target, calls)) = unwind_sort_chain(cx, init)
                && calls.len() >= MIN_COLLAPSIBLE_PASSES
            {
                let decl_prefix_end = d.type_annotation.as_ref().map_or(d.id.span().end, |ta| ta.span.end);
                if let Some(chain) = evaluate_and_build_run(
                    cx,
                    &target,
                    &calls,
                    std::slice::from_ref(stmt),
                    &[(0, calls.len())],
                    ChainContext::VarDecl { decl_prefix_end, needs_block },
                ) {
                    out.push(chain);
                    return true;
                }
            }
        }
        _ => {}
    }
    false
}

fn recurse_stmt(cx: &FileAnalyzeCx<'_>, stmt: &Statement<'_>, out: &mut Vec<AnalyzedChain>) {
    match stmt {
        Statement::BlockStatement(b) => scan_stmt_list(cx, &b.body, out),
        Statement::FunctionDeclaration(f) => {
            if let Some(b) = &f.body {
                scan_stmt_list(cx, &b.statements, out);
            }
        }
        Statement::ExportDefaultDeclaration(e) => match &e.declaration {
            oxc_ast::ast::ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                if let Some(b) = &f.body {
                    scan_stmt_list(cx, &b.statements, out);
                }
            }
            other => {
                if let Some(expr) = other.as_expression() {
                    recurse_expr(cx, expr, out);
                }
            }
        },
        Statement::ExportDeclaration(e) => recurse_decl(cx, &e.declaration, out),
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(init) = &d.init {
                    recurse_expr(cx, init, out);
                }
            }
        }
        Statement::ExpressionStatement(e) => recurse_expr(cx, &e.expression, out),
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                recurse_expr(cx, arg, out);
            }
        }
        Statement::IfStatement(i) => {
            scan_single_slot_stmt(cx, &i.consequent, out);
            if let Some(alt) = &i.alternate {
                scan_single_slot_stmt(cx, alt, out);
            }
        }
        Statement::ForStatement(f) => scan_single_slot_stmt(cx, &f.body, out),
        Statement::ForInStatement(f) => scan_single_slot_stmt(cx, &f.body, out),
        Statement::ForOfStatement(f) => scan_single_slot_stmt(cx, &f.body, out),
        Statement::WhileStatement(w) => scan_single_slot_stmt(cx, &w.body, out),
        Statement::DoWhileStatement(w) => scan_single_slot_stmt(cx, &w.body, out),
        Statement::SwitchStatement(s) => {
            for case in &s.cases {
                scan_stmt_list(cx, &case.consequent, out);
            }
        }
        Statement::TryStatement(t) => {
            scan_stmt_list(cx, &t.block.body, out);
            if let Some(h) = &t.handler {
                scan_stmt_list(cx, &h.body.body, out);
            }
            if let Some(f) = &t.finalizer {
                scan_stmt_list(cx, &f.body, out);
            }
        }
        Statement::ClassDeclaration(c) => recurse_class_body(cx, &c.body.body, out),
        _ => {}
    }
}

fn scan_single_slot_stmt(cx: &FileAnalyzeCx<'_>, stmt: &Statement<'_>, out: &mut Vec<AnalyzedChain>) {
    if matches!(stmt, Statement::BlockStatement(_)) || !try_match_single_stmt_chain(cx, stmt, true, out) {
        recurse_stmt(cx, stmt, out);
    }
}

fn recurse_decl(cx: &FileAnalyzeCx<'_>, decl: &Declaration<'_>, out: &mut Vec<AnalyzedChain>) {
    match decl {
        Declaration::FunctionDeclaration(f) => {
            if let Some(b) = &f.body {
                scan_stmt_list(cx, &b.statements, out);
            }
        }
        Declaration::VariableDeclaration(v) => {
            for d in &v.declarations {
                if let Some(init) = &d.init {
                    recurse_expr(cx, init, out);
                }
            }
        }
        Declaration::ClassDeclaration(c) => recurse_class_body(cx, &c.body.body, out),
        _ => {}
    }
}

fn recurse_class_body(cx: &FileAnalyzeCx<'_>, elements: &[oxc_ast::ast::ClassElement<'_>], out: &mut Vec<AnalyzedChain>) {
    for el in elements {
        match el {
            oxc_ast::ast::ClassElement::MethodDefinition(m) => {
                if let Some(b) = &m.value.body {
                    scan_stmt_list(cx, &b.statements, out);
                }
            }
            oxc_ast::ast::ClassElement::PropertyDefinition(p) => {
                if let Some(v) = &p.value {
                    recurse_expr(cx, v, out);
                }
            }
            oxc_ast::ast::ClassElement::StaticBlock(sb) => scan_stmt_list(cx, &sb.body, out),
            _ => {}
        }
    }
}

fn recurse_expr(cx: &FileAnalyzeCx<'_>, expr: &Expression<'_>, out: &mut Vec<AnalyzedChain>) {
    match unwrap_ts_expr(expr) {
        Expression::ArrowFunctionExpression(arr) => match &arr.body {
            ArrowFunctionBody::FunctionBody(b) => scan_stmt_list(cx, &b.statements, out),
            other => {
                if let Some(body_expr) = other.as_expression() {
                    if let Some((target, calls)) = unwind_sort_chain(cx, body_expr)
                        && calls.len() >= MIN_COLLAPSIBLE_PASSES
                        && let Some(chain) = evaluate_and_build_arrow_expr(cx, &target, &calls, body_expr.span())
                    {
                        out.push(chain);
                        return;
                    }
                    recurse_expr(cx, body_expr, out);
                }
            }
        },
        Expression::FunctionExpression(f) => {
            if let Some(b) = &f.body {
                scan_stmt_list(cx, &b.statements, out);
            }
        }
        Expression::CallExpression(c) => {
            recurse_expr(cx, &c.callee, out);
            for arg in &c.arguments {
                if let Some(e) = arg.as_expression() {
                    recurse_expr(cx, e, out);
                }
            }
        }
        Expression::ObjectExpression(o) => {
            for p in &o.properties {
                if let oxc_ast::ast::ObjectPropertyKind::ObjectProperty(prop) = p {
                    recurse_expr(cx, &prop.value, out);
                }
            }
        }
        Expression::ArrayExpression(a) => {
            for el in &a.elements {
                if let Some(e) = el.as_expression() {
                    recurse_expr(cx, e, out);
                }
            }
        }
        Expression::ClassExpression(c) => recurse_class_body(cx, &c.body.body, out),
        _ => {}
    }
}

/// Unwind `target.sort(c1).sort(c2)...` into `(TargetKey, [c1, c2, ...])` in execution order.
fn unwind_sort_chain<'a>(cx: &FileAnalyzeCx<'a>, expr: &'a Expression<'a>) -> Option<(TargetKey, Vec<SortCallInfo<'a>>)> {
    let mut rev_calls = Vec::new();
    let mut cur = unwrap_ts_expr(expr);
    while let Expression::CallExpression(call) = cur {
        if call.optional || call.arguments.len() != 1 {
            break;
        }
        let Expression::StaticMemberExpression(m) = unwrap_ts_expr(&call.callee) else {
            break;
        };
        if m.optional || m.property.name != "sort" {
            break;
        }
        let arg = call.arguments[0].as_expression()?;
        rev_calls.push(SortCallInfo { call_span: call.span, arg });
        cur = unwrap_ts_expr(&m.object);
    }
    if rev_calls.is_empty() {
        return None;
    }
    let target = extract_target_key(cx.sem, cur)?;
    rev_calls.reverse();
    Some((target, rev_calls))
}

/// Only accept pure repeatable dense array references (`xs` or `a.b.c` / `this.items`).
fn extract_target_key(sem: &Semantic<'_>, expr: &Expression<'_>) -> Option<TargetKey> {
    let mut props = Vec::new();
    let mut cur = unwrap_ts_expr(expr);
    while let Expression::StaticMemberExpression(m) = cur {
        if m.optional {
            return None;
        }
        props.push(m.property.name.to_string());
        cur = unwrap_ts_expr(&m.object);
    }
    props.reverse();
    match cur {
        Expression::Identifier(id) => {
            let root_sym = id.reference_id.get().and_then(|r| sem.scoping().get_reference(r).symbol_id());
            Some(TargetKey { root_sym, root_name: id.name.to_string(), props })
        }
        Expression::ThisExpression(_) if !props.is_empty() => Some(TargetKey { root_sym: None, root_name: "this".to_string(), props }),
        _ => None,
    }
}

impl TargetKey {
    fn render(&self) -> String {
        if self.props.is_empty() { self.root_name.clone() } else { format!("{}.{}", self.root_name, self.props.join(".")) }
    }
}

// ============================================================================
// 5. Comparator Classification (Factory + Inline 4-Point Truth Table)
// ============================================================================

fn classify_sort_arg(cx: &FileAnalyzeCx<'_>, target: &TargetKey, arg: &Expression<'_>) -> PassVerdict {
    let inner = unwrap_ts_expr(arg);
    // 1. Wrapper factory call: `makeFirst(pred)` / `makeLast(pred)` / `byBoolean(pred)`.
    if let Expression::CallExpression(call) = inner
        && !call.optional
        && call.arguments.len() == 1
        && let Expression::Identifier(callee) = unwrap_ts_expr(&call.callee)
        && let Some(&polarity) = cx.local_factories.get(callee.name.as_str())
        && let Some(pred_arg) = call.arguments[0].as_expression()
    {
        let factory_sym = callee.reference_id.get().and_then(|r| cx.sem.scoping().get_reference(r).symbol_id());
        if let Some(pred) = prove_strict_bool_predicate(cx, target, pred_arg) {
            return PassVerdict::Collapsible(ProvenPass { polarity, pred, factory_sym });
        }
        return PassVerdict::NonCollapsible { name: Some(callee.name.to_string()), span: call.span };
    }

    // 2. Inline arrow/function comparator `(a, b) => ...`.
    if let Some(pass) = prove_inline_comparator(cx, target, inner) {
        return PassVerdict::Collapsible(pass);
    }

    // 3. Same-file named comparator identifier `xs.sort(cmpFn)`.
    if let Expression::Identifier(id) = inner {
        if let Some(cand) = cx.same_file_fns.get(id.name.as_str())
            && let Some(pass) = prove_candidate_comparator(cx, target, cand)
        {
            return PassVerdict::Collapsible(pass);
        }
        return PassVerdict::NonCollapsible { name: Some(id.name.to_string()), span: id.span };
    }

    PassVerdict::NonCollapsible { name: None, span: arg.span() }
}

/// Prove that `pred_arg` passed to `makeFirst(pred_arg)` is pure, target-independent, and
/// returns strictly `boolean` (never `null` or `undefined`).
fn prove_strict_bool_predicate(cx: &FileAnalyzeCx<'_>, target: &TargetKey, pred_arg: &Expression<'_>) -> Option<PredSource> {
    let elem_fields = target.root_sym.and_then(|s| cx.array_elem_fields.get(&s)).cloned();
    match unwrap_ts_expr(pred_arg) {
        Expression::Identifier(id) => {
            let name = id.name.as_str();
            if matches!(cx.local_pure_fns.get(name), Some(true)) { Some(PredSource::FnRef(name.to_string())) } else { None }
        }
        Expression::ArrowFunctionExpression(arr) if !arr.r#async && arr.params.rest.is_none() && arr.params.items.len() == 1 => {
            if arr.return_type.as_ref().is_some_and(|rt| !ts_type_is_strict_boolean(&rt.type_annotation)) {
                return None;
            }
            let p0 = &arr.params.items[0];
            let param_id = p0.pattern.get_binding_identifier()?;
            let param_sym = param_id.symbol_id.get()?;
            let mut param_bool_fields = build_param_bool_fields(&arr.params, &cx.type_fields);
            if let Some(ef) = elem_fields {
                param_bool_fields.entry(param_sym).or_default().extend(ef);
            }
            let mut allowed = BTreeSet::new();
            allowed.insert(param_sym);
            let purity_cx = PurityCx {
                sem: cx.sem,
                forbidden_root_sym: target.root_sym,
                local_pure_fns: &cx.local_pure_fns,
                allowed_locals: &allowed,
                param_bool_fields: &param_bool_fields,
                type_fields: &cx.type_fields,
            };
            match &arr.body {
                ArrowFunctionBody::FunctionBody(b) => {
                    if !is_pure_function_body(&purity_cx, b) || !body_returns_strict_boolean(&purity_cx, b) {
                        return None;
                    }
                    if let Some(single) = block_single_return_expr(&b.statements) {
                        let text = substitute_pred_expr(&purity_cx, cx.text, single, param_sym);
                        Some(PredSource::ExprTemplate { text, needs_bool_wrap: false })
                    } else {
                        Some(PredSource::BlockFnText(arr.span.source_text(cx.text).to_string()))
                    }
                }
                other => {
                    let body_expr = other.as_expression()?;
                    if !is_pure_expr(&purity_cx, body_expr) || !is_strict_boolean_expr(&purity_cx, body_expr) {
                        return None;
                    }
                    let text = substitute_pred_expr(&purity_cx, cx.text, body_expr, param_sym);
                    Some(PredSource::ExprTemplate { text, needs_bool_wrap: false })
                }
            }
        }
        Expression::FunctionExpression(f) if !f.r#async && !f.generator && f.params.rest.is_none() && f.params.items.len() == 1 => {
            if f.return_type.as_ref().is_some_and(|rt| !ts_type_is_strict_boolean(&rt.type_annotation)) {
                return None;
            }
            let body = f.body.as_deref()?;
            let p0 = &f.params.items[0];
            let param_id = p0.pattern.get_binding_identifier()?;
            let param_sym = param_id.symbol_id.get()?;
            let mut param_bool_fields = build_param_bool_fields(&f.params, &cx.type_fields);
            if let Some(ef) = elem_fields {
                param_bool_fields.entry(param_sym).or_default().extend(ef);
            }
            let mut allowed = BTreeSet::new();
            allowed.insert(param_sym);
            let purity_cx = PurityCx {
                sem: cx.sem,
                forbidden_root_sym: target.root_sym,
                local_pure_fns: &cx.local_pure_fns,
                allowed_locals: &allowed,
                param_bool_fields: &param_bool_fields,
                type_fields: &cx.type_fields,
            };
            if !is_pure_function_body(&purity_cx, body) || !body_returns_strict_boolean(&purity_cx, body) {
                return None;
            }
            if let Some(single) = block_single_return_expr(&body.statements) {
                let text = substitute_pred_expr(&purity_cx, cx.text, single, param_sym);
                Some(PredSource::ExprTemplate { text, needs_bool_wrap: false })
            } else {
                Some(PredSource::BlockFnText(f.span.source_text(cx.text).to_string()))
            }
        }
        _ => None,
    }
}

fn prove_inline_comparator(cx: &FileAnalyzeCx<'_>, target: &TargetKey, expr: &Expression<'_>) -> Option<ProvenPass> {
    match expr {
        Expression::ArrowFunctionExpression(arr) if !arr.r#async && arr.params.rest.is_none() && arr.params.items.len() == 2 => {
            let (body, expr_body) = match &arr.body {
                ArrowFunctionBody::FunctionBody(b) => (Some(b.as_ref()), None),
                other => (None, other.as_expression()),
            };
            prove_two_param_comparator(cx, target, &arr.params, body, expr_body)
        }
        Expression::FunctionExpression(f) if !f.r#async && !f.generator && f.params.rest.is_none() && f.params.items.len() == 2 => {
            prove_two_param_comparator(cx, target, &f.params, f.body.as_deref(), None)
        }
        _ => None,
    }
}

fn prove_candidate_comparator(cx: &FileAnalyzeCx<'_>, target: &TargetKey, cand: &CandidateFn<'_>) -> Option<ProvenPass> {
    if cand.is_async || cand.is_generator || cand.params.rest.is_some() || cand.params.items.len() != 2 {
        return None;
    }
    prove_two_param_comparator(cx, target, cand.params, cand.body, cand.expr_body)
}

/// Prove an inline 2-param comparator `(a, b) => ...` reduces to a single pure boolean predicate
/// `P(x)` with a strict 4-point boolean promotion truth table.
fn prove_two_param_comparator(
    cx: &FileAnalyzeCx<'_>,
    target: &TargetKey,
    params: &FormalParameters<'_>,
    body: Option<&FunctionBody<'_>>,
    expr_body: Option<&Expression<'_>>,
) -> Option<ProvenPass> {
    let a_id = params.items[0].pattern.get_binding_identifier()?;
    let b_id = params.items[1].pattern.get_binding_identifier()?;
    let sym_a = a_id.symbol_id.get()?;
    let sym_b = b_id.symbol_id.get()?;
    if sym_a == sym_b {
        return None;
    }

    // Extract candidate predicate expressions referencing only `a` or only `b`.
    let mut a_leaves: Vec<&Expression<'_>> = Vec::new();
    let mut b_leaves: Vec<&Expression<'_>> = Vec::new();
    let mut a_var_binds: BTreeMap<String, &Expression<'_>> = BTreeMap::new();
    let mut b_var_binds: BTreeMap<String, &Expression<'_>> = BTreeMap::new();
    let mut uses_strict_value_ops = false;

    if let Some(expr) = expr_body {
        collect_comparator_leaves(cx.sem, expr, sym_a, sym_b, &mut a_leaves, &mut b_leaves, &mut uses_strict_value_ops);
    } else {
        let b = body?;
        for stmt in &b.statements {
            if let Statement::VariableDeclaration(v) = stmt {
                for d in &v.declarations {
                    if let Some(id) = d.id.get_binding_identifier()
                        && let Some(init) = &d.init
                    {
                        let inner = unwrap_ts_expr(init);
                        let (ha, hb) = expr_mentions_syms(cx.sem, inner, sym_a, sym_b);
                        if ha && !hb {
                            a_var_binds.insert(id.name.to_string(), inner);
                            a_leaves.push(inner);
                        } else if hb && !ha {
                            b_var_binds.insert(id.name.to_string(), inner);
                            b_leaves.push(inner);
                        }
                    }
                }
            }
            let mut collector = LeafCollector {
                sem: cx.sem,
                sym_a,
                sym_b,
                a_vars: &a_var_binds,
                b_vars: &b_var_binds,
                a_leaves: &mut a_leaves,
                b_leaves: &mut b_leaves,
                uses_strict_value_ops: &mut uses_strict_value_ops,
            };
            collector.visit_stmt(stmt);
        }
    }

    if a_leaves.is_empty() || b_leaves.is_empty() {
        return None;
    }

    // All `a`-leaves and `b`-leaves must normalize to the EXACT SAME single predicate template!
    let template = substitute_param_in_expr(cx.text, cx.sem, a_leaves[0], sym_a);
    let mut a_spans: BTreeSet<(u32, u32)> = BTreeSet::new();
    let mut b_spans: BTreeSet<(u32, u32)> = BTreeSet::new();
    for leaf in &a_leaves {
        if substitute_param_in_expr(cx.text, cx.sem, leaf, sym_a) != template {
            return None;
        }
        a_spans.insert((leaf.span().start, leaf.span().end));
    }
    for leaf in &b_leaves {
        if substitute_param_in_expr(cx.text, cx.sem, leaf, sym_b) != template {
            return None;
        }
        b_spans.insert((leaf.span().start, leaf.span().end));
    }

    // Verify purity & strict-boolean-ness of the extracted predicate on `a`.
    let mut param_bool_fields = build_param_bool_fields(params, &cx.type_fields);
    if let Some(ef) = target.root_sym.and_then(|s| cx.array_elem_fields.get(&s)) {
        param_bool_fields.entry(sym_a).or_default().extend(ef.iter().cloned());
    }
    let mut allowed = BTreeSet::new();
    allowed.insert(sym_a);
    let purity_cx = PurityCx {
        sem: cx.sem,
        forbidden_root_sym: target.root_sym,
        local_pure_fns: &cx.local_pure_fns,
        allowed_locals: &allowed,
        param_bool_fields: &param_bool_fields,
        type_fields: &cx.type_fields,
    };
    if !is_pure_expr(&purity_cx, a_leaves[0]) {
        return None;
    }
    let strict_bool = is_strict_boolean_expr(&purity_cx, a_leaves[0]);
    if uses_strict_value_ops && !strict_bool {
        // e.g. `Number(b.score) - Number(a.score)` or `a.flag === b.flag` requires strictly boolean!
        return None;
    }

    // Evaluate the 4-point truth table by substituting `a_spans -> va`, `b_spans -> vb`.
    let polarity = prove_truth_table(|va, vb| {
        let mut env = BTreeMap::new();
        let resolve = |e: &Expression<'_>| -> Option<SymVal> {
            let key = (e.span().start, e.span().end);
            if a_spans.contains(&key) {
                Some(SymVal::Bool(va))
            } else if b_spans.contains(&key) {
                Some(SymVal::Bool(vb))
            } else {
                None
            }
        };
        let val = match (body, expr_body) {
            (Some(b), _) => eval_block_stmts(&b.statements, &mut env, &resolve)?,
            (None, Some(e)) => eval_sym_expr(e, &env, &resolve)?,
            (None, None) => return None,
        };
        match val {
            SymVal::Num(n) => Some(n),
            _ => None,
        }
    })?;

    Some(ProvenPass { polarity, pred: PredSource::ExprTemplate { text: template, needs_bool_wrap: !strict_bool }, factory_sym: None })
}

struct LeafCollector<'s, 'a> {
    sem: &'s Semantic<'s>,
    sym_a: SymbolId,
    sym_b: SymbolId,
    a_vars: &'s BTreeMap<String, &'a Expression<'a>>,
    b_vars: &'s BTreeMap<String, &'a Expression<'a>>,
    a_leaves: &'s mut Vec<&'a Expression<'a>>,
    b_leaves: &'s mut Vec<&'a Expression<'a>>,
    uses_strict_value_ops: &'s mut bool,
}

impl<'a> LeafCollector<'_, 'a> {
    fn visit_stmt(&mut self, stmt: &'a Statement<'a>) {
        match stmt {
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    self.visit_expr(arg);
                }
            }
            Statement::IfStatement(i) => {
                self.visit_expr(&i.test);
                self.visit_stmt(&i.consequent);
                if let Some(alt) = &i.alternate {
                    self.visit_stmt(alt);
                }
            }
            Statement::BlockStatement(b) => {
                for s in &b.body {
                    self.visit_stmt(s);
                }
            }
            _ => {}
        }
    }

    fn visit_expr(&mut self, expr: &'a Expression<'a>) {
        let inner = unwrap_ts_expr(expr);
        let (ha, hb) = expr_mentions_syms_or_vars(self.sem, inner, self.sym_a, self.sym_b, self.a_vars, self.b_vars);
        if !ha && !hb {
            return;
        }
        match inner {
            Expression::BinaryExpression(b) => {
                if matches!(
                    b.operator,
                    BinaryOperator::StrictEquality
                        | BinaryOperator::StrictInequality
                        | BinaryOperator::Equality
                        | BinaryOperator::Inequality
                        | BinaryOperator::Subtraction
                        | BinaryOperator::Addition
                        | BinaryOperator::LessThan
                        | BinaryOperator::LessEqualThan
                        | BinaryOperator::GreaterThan
                        | BinaryOperator::GreaterEqualThan
                ) && ha
                    && hb
                {
                    *self.uses_strict_value_ops = true;
                    self.visit_expr(&b.left);
                    self.visit_expr(&b.right);
                    return;
                }
                if matches!(b.operator, BinaryOperator::Subtraction | BinaryOperator::Addition) && (ha || hb) {
                    self.visit_expr(&b.left);
                    self.visit_expr(&b.right);
                    return;
                }
            }
            Expression::LogicalExpression(l) if ha && hb => {
                self.visit_expr(&l.left);
                self.visit_expr(&l.right);
                return;
            }
            Expression::ConditionalExpression(c) => {
                let branches_numeric = is_numeric_or_comparator_branch(&c.consequent) && is_numeric_or_comparator_branch(&c.alternate);
                if (ha && hb) || branches_numeric {
                    self.visit_expr(&c.test);
                    self.visit_expr(&c.consequent);
                    self.visit_expr(&c.alternate);
                    return;
                }
            }
            Expression::CallExpression(c) if c.arguments.len() == 1 => {
                if let Some(name) = ident_name(unwrap_ts_expr(&c.callee))
                    && matches!(name, "Number" | "Boolean")
                    && let Some(arg) = c.arguments[0].as_expression()
                {
                    if name == "Number" {
                        *self.uses_strict_value_ops = true;
                    }
                    self.visit_expr(arg);
                    return;
                }
            }
            Expression::UnaryExpression(u) if matches!(u.operator, UnaryOperator::UnaryPlus | UnaryOperator::UnaryNegation) => {
                *self.uses_strict_value_ops = true;
                self.visit_expr(&u.argument);
                return;
            }
            Expression::UnaryExpression(u)
                if u.operator == UnaryOperator::LogicalNot && (ha && hb || is_var_ref(inner, self.a_vars, self.b_vars)) =>
            {
                self.visit_expr(&u.argument);
                return;
            }
            Expression::Identifier(id) if self.a_vars.contains_key(id.name.as_str()) || self.b_vars.contains_key(id.name.as_str()) => {
                return;
            }
            _ => {}
        }

        if let Expression::UnaryExpression(u) = inner
            && u.operator == UnaryOperator::LogicalNot
            && (ha ^ hb)
        {
            let arg = unwrap_ts_expr(&u.argument);
            if matches!(arg, Expression::CallExpression(_) | Expression::StaticMemberExpression(_) | Expression::Identifier(_)) {
                if ha {
                    self.a_leaves.push(arg);
                } else {
                    self.b_leaves.push(arg);
                }
                return;
            }
        }

        if ha && !hb {
            self.a_leaves.push(inner);
        } else if hb && !ha {
            self.b_leaves.push(inner);
        }
    }
}

fn collect_comparator_leaves<'a>(
    sem: &Semantic<'_>,
    expr: &'a Expression<'a>,
    sym_a: SymbolId,
    sym_b: SymbolId,
    a_leaves: &mut Vec<&'a Expression<'a>>,
    b_leaves: &mut Vec<&'a Expression<'a>>,
    uses_strict_value_ops: &mut bool,
) {
    let empty = BTreeMap::new();
    let mut collector = LeafCollector { sem, sym_a, sym_b, a_vars: &empty, b_vars: &empty, a_leaves, b_leaves, uses_strict_value_ops };
    collector.visit_expr(expr);
}

fn is_var_ref(expr: &Expression<'_>, a_vars: &BTreeMap<String, &Expression<'_>>, b_vars: &BTreeMap<String, &Expression<'_>>) -> bool {
    let Expression::UnaryExpression(u) = expr else { return false };
    ident_name(unwrap_ts_expr(&u.argument)).is_some_and(|n| a_vars.contains_key(n) || b_vars.contains_key(n))
}

fn is_numeric_or_comparator_branch(expr: &Expression<'_>) -> bool {
    match unwrap_ts_expr(expr) {
        Expression::NumericLiteral(_) => true,
        Expression::UnaryExpression(u)
            if matches!(u.operator, UnaryOperator::UnaryNegation | UnaryOperator::UnaryPlus)
                && matches!(unwrap_ts_expr(&u.argument), Expression::NumericLiteral(_)) =>
        {
            true
        }
        Expression::ConditionalExpression(c) => {
            is_numeric_or_comparator_branch(&c.consequent) && is_numeric_or_comparator_branch(&c.alternate)
        }
        _ => false,
    }
}

fn expr_mentions_syms(sem: &Semantic<'_>, expr: &Expression<'_>, sym_a: SymbolId, sym_b: SymbolId) -> (bool, bool) {
    let empty = BTreeMap::new();
    expr_mentions_syms_or_vars(sem, expr, sym_a, sym_b, &empty, &empty)
}

fn expr_mentions_syms_or_vars(
    sem: &Semantic<'_>,
    expr: &Expression<'_>,
    sym_a: SymbolId,
    sym_b: SymbolId,
    a_vars: &BTreeMap<String, &Expression<'_>>,
    b_vars: &BTreeMap<String, &Expression<'_>>,
) -> (bool, bool) {
    let span = expr.span();
    let mut ha = false;
    let mut hb = false;
    for r in sem.scoping().get_resolved_references(sym_a) {
        let s = sem.nodes().kind(r.node_id()).span();
        if span.start <= s.start && s.end <= span.end {
            ha = true;
            break;
        }
    }
    for r in sem.scoping().get_resolved_references(sym_b) {
        let s = sem.nodes().kind(r.node_id()).span();
        if span.start <= s.start && s.end <= span.end {
            hb = true;
            break;
        }
    }
    if (!a_vars.is_empty() || !b_vars.is_empty()) && !(ha && hb) {
        for node in sem.nodes().iter() {
            if let AstKind::IdentifierReference(id) = node.kind()
                && span.start <= id.span.start
                && id.span.end <= span.end
            {
                if a_vars.contains_key(id.name.as_str()) {
                    ha = true;
                }
                if b_vars.contains_key(id.name.as_str()) {
                    hb = true;
                }
            }
        }
    }
    (ha, hb)
}

const ITEM_PLACEHOLDER: &str = "\0ITEM\0";

/// Substitute `param_sym` -> `ITEM_PLACEHOLDER` while simplifying redundant `boolExpr === true` /
/// `boolExpr === false` comparisons so inlining predicates never introduces `redundant-boolean-comparison`.
fn substitute_pred_expr(cx: &PurityCx<'_>, text: &str, expr: &Expression<'_>, param_sym: SymbolId) -> String {
    match unwrap_ts_expr(expr) {
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::StrictEquality => {
            if let Expression::BooleanLiteral(lit) = unwrap_ts_expr(&b.right)
                && is_strict_boolean_expr(cx, &b.left)
            {
                let inner = substitute_pred_expr(cx, text, &b.left, param_sym);
                return if lit.value { inner } else { negate_template(&b.left, inner) };
            }
            if let Expression::BooleanLiteral(lit) = unwrap_ts_expr(&b.left)
                && is_strict_boolean_expr(cx, &b.right)
            {
                let inner = substitute_pred_expr(cx, text, &b.right, param_sym);
                return if lit.value { inner } else { negate_template(&b.right, inner) };
            }
        }
        Expression::LogicalExpression(l)
            if matches!(l.operator, LogicalOperator::And | LogicalOperator::Or) && has_redundant_bool_eq(cx, expr) =>
        {
            let op = if l.operator == LogicalOperator::And { "&&" } else { "||" };
            let left = substitute_pred_expr(cx, text, &l.left, param_sym);
            let right = substitute_pred_expr(cx, text, &l.right, param_sym);
            return format!("{left} {op} {right}");
        }
        _ => {}
    }
    substitute_param_in_expr(text, cx.sem, expr, param_sym)
}

fn has_redundant_bool_eq(cx: &PurityCx<'_>, expr: &Expression<'_>) -> bool {
    match unwrap_ts_expr(expr) {
        Expression::BinaryExpression(b) if b.operator == BinaryOperator::StrictEquality => {
            (matches!(unwrap_ts_expr(&b.right), Expression::BooleanLiteral(_)) && is_strict_boolean_expr(cx, &b.left))
                || (matches!(unwrap_ts_expr(&b.left), Expression::BooleanLiteral(_)) && is_strict_boolean_expr(cx, &b.right))
        }
        Expression::LogicalExpression(l) if matches!(l.operator, LogicalOperator::And | LogicalOperator::Or) => {
            has_redundant_bool_eq(cx, &l.left) || has_redundant_bool_eq(cx, &l.right)
        }
        _ => false,
    }
}

fn negate_template(expr: &Expression<'_>, rendered: String) -> String {
    match unwrap_ts_expr(expr) {
        Expression::CallExpression(_) | Expression::StaticMemberExpression(_) | Expression::Identifier(_) => {
            format!("!{rendered}")
        }
        _ => format!("!({rendered})"),
    }
}

/// Replace every resolved reference to `param_sym` inside `expr` with `ITEM_PLACEHOLDER`.
fn substitute_param_in_expr(text: &str, sem: &Semantic<'_>, expr: &Expression<'_>, param_sym: SymbolId) -> String {
    let base = expr.span();
    let mut refs: Vec<(usize, usize)> = sem
        .scoping()
        .get_resolved_references(param_sym)
        .filter_map(|r| {
            let s = sem.nodes().kind(r.node_id()).span();
            (base.start <= s.start && s.end <= base.end).then(|| ((s.start - base.start) as usize, (s.end - base.start) as usize))
        })
        .collect();
    refs.sort_unstable();
    let raw = base.source_text(text);
    let mut out = String::with_capacity(raw.len() + 16);
    let mut cursor = 0usize;
    for (s, e) in refs {
        if s < cursor || e > raw.len() {
            continue;
        }
        out.push_str(&raw[cursor..s]);
        out.push_str(ITEM_PLACEHOLDER);
        cursor = e;
    }
    out.push_str(&raw[cursor..]);
    out
}

// ============================================================================
// 6. Maximal Safe Suffix Selection & Byte-Exact Code Generation
// ============================================================================

fn evaluate_and_build_run(
    cx: &FileAnalyzeCx<'_>,
    target: &TargetKey,
    calls: &[SortCallInfo<'_>],
    stmts: &[Statement<'_>],
    stmt_pass_ends: &[(usize, usize)],
    ctx: ChainContext,
) -> Option<AnalyzedChain> {
    let verdicts: Vec<PassVerdict> = calls.iter().map(|c| classify_sort_arg(cx, target, c.arg)).collect();

    // Transitivity guard: walk backwards from the end, stopping at the first non-collapsible pass.
    let mut suffix_start = verdicts.len();
    while suffix_start > 0 && matches!(verdicts[suffix_start - 1], PassVerdict::Collapsible(_)) {
        suffix_start -= 1;
    }
    let collapsed_passes = verdicts.len() - suffix_start;
    if !(MIN_COLLAPSIBLE_PASSES..=MAX_COLLAPSIBLE_PASSES).contains(&collapsed_passes) {
        return None;
    }

    let preserved_prefix_count = suffix_start;
    let (preserved_prefix_name, witness_span) = if suffix_start > 0 {
        match &verdicts[suffix_start - 1] {
            PassVerdict::NonCollapsible { name, span } => (name.clone(), Some(cx.lines.span(span.start, span.end))),
            PassVerdict::Collapsible(_) => (None, None),
        }
    } else {
        (None, None)
    };

    // Determine exact byte range to replace:
    // If sequential statements have a prefix whose statements end cleanly at `suffix_start`, leave
    // those leading statements completely untouched and replace ONLY the suffix statements!
    let mut untouched_stmt_count = 0usize;
    if preserved_prefix_count > 0 && stmts.len() > 1 {
        for &(stmt_idx, end_pass) in stmt_pass_ends {
            if end_pass <= suffix_start {
                untouched_stmt_count = stmt_idx + 1 - stmt_pass_ends[0].0;
            }
        }
    }

    let replace_start = stmts[untouched_stmt_count].span().start;
    let replace_end = stmts[stmts.len() - 1].span().end;
    let report_span = cx.lines.span(replace_start, replace_end);
    let anchor = enclosing_anchor(&cx.program.files[cx.file].functions, report_span);
    let target_expr = target.render();

    let opportunity = StableSortOpportunity {
        file: cx.file,
        span: report_span,
        anchor,
        target_expr: target_expr.clone(),
        collapsed_passes,
        preserved_prefix_count,
        preserved_prefix_name,
        witness_span,
        chain_span: (replace_start, replace_end),
    };

    if !cx.build_edits {
        return Some(AnalyzedChain { opportunity, edits: None });
    }

    let collapsed: Vec<&ProvenPass> = verdicts[suffix_start..]
        .iter()
        .filter_map(|v| match v {
            PassVerdict::Collapsible(p) => Some(p),
            PassVerdict::NonCollapsible { .. } => None,
        })
        .collect();

    // Any remaining prefix passes that share the first replaced statement (fluent chain with prefix).
    let prefix_pass_start = if untouched_stmt_count == 0 { 0 } else { stmt_pass_ends[untouched_stmt_count - 1].1 };
    let inline_prefix_calls = &calls[prefix_pass_start..suffix_start];

    let indent = line_indent(cx.text, replace_start as usize);
    let nl = newline(cx.text);
    let is_ts = is_ts_path(cx.path);
    let replacement = render_replacement(cx.text, &target_expr, inline_prefix_calls, &collapsed, ctx, replace_start, indent, nl, is_ts);

    let mut edits = vec![TextReplacement { file: cx.file, start: replace_start, end: replace_end, text: replacement }];
    add_unused_factory_cleanup_edits(cx, &collapsed, replace_start, replace_end, &mut edits);

    Some(AnalyzedChain { opportunity, edits: Some(edits) })
}

fn evaluate_and_build_arrow_expr(
    cx: &FileAnalyzeCx<'_>,
    target: &TargetKey,
    calls: &[SortCallInfo<'_>],
    body_span: OxcSpan,
) -> Option<AnalyzedChain> {
    let verdicts: Vec<PassVerdict> = calls.iter().map(|c| classify_sort_arg(cx, target, c.arg)).collect();
    let mut suffix_start = verdicts.len();
    while suffix_start > 0 && matches!(verdicts[suffix_start - 1], PassVerdict::Collapsible(_)) {
        suffix_start -= 1;
    }
    let collapsed_passes = verdicts.len() - suffix_start;
    if !(MIN_COLLAPSIBLE_PASSES..=MAX_COLLAPSIBLE_PASSES).contains(&collapsed_passes) {
        return None;
    }
    let preserved_prefix_count = suffix_start;
    let (preserved_prefix_name, witness_span) = if suffix_start > 0 {
        match &verdicts[suffix_start - 1] {
            PassVerdict::NonCollapsible { name, span } => (name.clone(), Some(cx.lines.span(span.start, span.end))),
            PassVerdict::Collapsible(_) => (None, None),
        }
    } else {
        (None, None)
    };
    let report_span = cx.lines.span(body_span.start, body_span.end);
    let anchor = enclosing_anchor(&cx.program.files[cx.file].functions, report_span);
    let target_expr = target.render();
    let opportunity = StableSortOpportunity {
        file: cx.file,
        span: report_span,
        anchor,
        target_expr: target_expr.clone(),
        collapsed_passes,
        preserved_prefix_count,
        preserved_prefix_name,
        witness_span,
        chain_span: (body_span.start, body_span.end),
    };
    if !cx.build_edits {
        return Some(AnalyzedChain { opportunity, edits: None });
    }
    let collapsed: Vec<&ProvenPass> = verdicts[suffix_start..]
        .iter()
        .filter_map(|v| match v {
            PassVerdict::Collapsible(p) => Some(p),
            PassVerdict::NonCollapsible { .. } => None,
        })
        .collect();
    let indent = line_indent(cx.text, body_span.start as usize);
    let nl = newline(cx.text);
    let is_ts = is_ts_path(cx.path);
    let replacement = render_replacement(
        cx.text,
        &target_expr,
        &calls[..suffix_start],
        &collapsed,
        ChainContext::ArrowExprBody,
        body_span.start,
        indent,
        nl,
        is_ts,
    );
    let mut edits = vec![TextReplacement { file: cx.file, start: body_span.start, end: body_span.end, text: replacement }];
    add_unused_factory_cleanup_edits(cx, &collapsed, body_span.start, body_span.end, &mut edits);
    Some(AnalyzedChain { opportunity, edits: Some(edits) })
}

#[allow(clippy::too_many_arguments)]
fn render_replacement(
    text: &str,
    target_expr: &str,
    inline_prefix_calls: &[SortCallInfo<'_>],
    collapsed: &[&ProvenPass],
    ctx: ChainContext,
    replace_start: u32,
    outer_indent: &str,
    nl: &str,
    is_ts: bool,
) -> String {
    let mut used = BTreeSet::new();
    let alloc = |used: &mut BTreeSet<String>, base: &str| -> String {
        let name = fresh_ident(used, text, base);
        used.insert(name.clone());
        name
    };
    let buckets_var = alloc(&mut used, "buckets");
    let item_var = alloc(&mut used, "item");
    let rank_fn_var = alloc(&mut used, "rankOf");
    let rank_var = alloc(&mut used, "rank");
    let bucket_var = alloc(&mut used, "bucket");
    let write_idx_var = alloc(&mut used, "writeIndex");
    let bin_rank_var = alloc(&mut used, "binRank");

    let needs_braces = matches!(
        ctx,
        ChainContext::StmtList { needs_block: true }
            | ChainContext::ReturnStmt { needs_block: true }
            | ChainContext::VarDecl { needs_block: true, .. }
            | ChainContext::AssignStmt { needs_block: true, .. }
            | ChainContext::ArrowExprBody
    );
    let indent = if needs_braces { format!("{outer_indent}  ") } else { outer_indent.to_string() };
    let mut lines: Vec<String> = Vec::new();

    // 1. Preserve any leading non-transitive comparator(s) intact.
    if !inline_prefix_calls.is_empty() {
        let mut prefix_stmt = target_expr.to_string();
        for c in inline_prefix_calls {
            prefix_stmt.push_str(".sort(");
            prefix_stmt.push_str(c.arg.span().source_text(text));
            prefix_stmt.push(')');
        }
        prefix_stmt.push(';');
        lines.push(prefix_stmt);
    }

    // 2. Bind any multi-statement block predicates before the linear scatter loop.
    let mut pred_terms: Vec<String> = Vec::with_capacity(collapsed.len());
    for (idx, pass) in collapsed.iter().enumerate() {
        let weight = 1u64 << idx;
        let eval_expr = match &pass.pred {
            PredSource::FnRef(name) => format!("{name}({item_var})"),
            PredSource::ExprTemplate { text: tmpl, needs_bool_wrap } => {
                let substituted = tmpl.replace(ITEM_PLACEHOLDER, &item_var);
                if *needs_bool_wrap { format!("Boolean({substituted})") } else { substituted }
            }
            PredSource::BlockFnText(fn_src) => {
                let pred_var = alloc(&mut used, &format!("sortPred{}", idx + 1));
                lines.push(format!("const {pred_var} = {fn_src};"));
                format!("{pred_var}({item_var})")
            }
        };
        let bit_expr = match pass.polarity {
            Polarity::PromoteTrue => format!("Number(!({eval_expr}))"),
            Polarity::PromoteFalse => format!("Number({eval_expr})"),
        };
        let weighted = if weight == 1 { bit_expr } else { format!("{bit_expr} * {weight}") };
        pred_terms.push(weighted);
    }

    // 3. Emit exact O(n) stable bin-scatter pass preserving full tie-breaker order and identity.
    let rank_fn = if is_ts {
        format!("const {rank_fn_var} = ({item_var}: (typeof {target_expr})[number]): number => {};", pred_terms.join(" + "))
    } else {
        format!("const {rank_fn_var} = ({item_var}) => {};", pred_terms.join(" + "))
    };
    lines.push(rank_fn);
    let map_init = if is_ts {
        format!("const {buckets_var} = new Map<number, (typeof {target_expr})[number][]>();")
    } else {
        format!("const {buckets_var} = new Map();")
    };
    lines.push(map_init);
    lines.push(format!("for (const {item_var} of {target_expr}) {{"));
    lines.push(format!("  const {rank_var} = {rank_fn_var}({item_var});"));
    lines.push(format!("  const {bucket_var} = {buckets_var}.get({rank_var}) ?? [];"));
    lines.push(format!("  {bucket_var}.push({item_var});"));
    lines.push(format!("  {buckets_var}.set({rank_var}, {bucket_var});"));
    lines.push("}".to_string());

    lines.push(format!("let {write_idx_var} = 0;"));
    if collapsed.len() <= MAX_LINEAR_BIN_PASSES {
        let bucket_count = 1u64 << collapsed.len();
        lines.push(format!("for (let {bin_rank_var} = 0; {bin_rank_var} < {bucket_count}; {bin_rank_var}++) {{"));
    } else {
        let ordered_var = alloc(&mut used, "orderedRanks");
        lines.push(format!("const {ordered_var} = Array.from({buckets_var}.keys()).sort((a, b) => a - b);"));
        lines.push(format!("for (const {bin_rank_var} of {ordered_var}) {{"));
    }
    lines.push(format!("  for (const {item_var} of {buckets_var}.get({bin_rank_var}) ?? []) {{"));
    lines.push(format!("    {target_expr}[{write_idx_var}++] = {item_var};"));
    lines.push("  }".to_string());
    lines.push("}".to_string());

    // 4. Emit trailing return / declaration / assignment preserving exact return value.
    match ctx {
        ChainContext::StmtList { .. } => {}
        ChainContext::ReturnStmt { .. } | ChainContext::ArrowExprBody => {
            lines.push(format!("return {target_expr};"));
        }
        ChainContext::VarDecl { decl_prefix_end, .. } => {
            let prefix = &text[replace_start as usize..decl_prefix_end as usize];
            lines.push(format!("{prefix} = {target_expr};"));
        }
        ChainContext::AssignStmt { lhs_end, .. } => {
            let lhs = &text[replace_start as usize..lhs_end as usize];
            lines.push(format!("{lhs} = {target_expr};"));
        }
    }

    if needs_braces {
        let mut out = String::from("{");
        for line in &lines {
            out.push_str(nl);
            out.push_str(&indent);
            out.push_str(line);
        }
        out.push_str(nl);
        out.push_str(outer_indent);
        out.push('}');
        out
    } else {
        let mut out = String::new();
        for (idx, line) in lines.iter().enumerate() {
            if idx > 0 {
                out.push_str(nl);
                out.push_str(&indent);
            }
            out.push_str(line);
        }
        out
    }
}

/// Remove import specifiers or private local factory helpers that were ONLY referenced inside
/// the collapsed sort suffix, preventing `unused-binding` regressions.
fn add_unused_factory_cleanup_edits(
    cx: &FileAnalyzeCx<'_>,
    collapsed: &[&ProvenPass],
    replace_start: u32,
    replace_end: u32,
    edits: &mut Vec<TextReplacement>,
) {
    let candidate_syms: BTreeSet<SymbolId> = collapsed.iter().filter_map(|p| p.factory_sym).collect();
    if candidate_syms.is_empty() {
        return;
    }

    let exported_locals = collect_export_named_locals(cx.prog);
    // Track spans that will be removed (starts with the collapsed sort chain, grows via fixed point
    // when removing a private delegating helper like `makeLast` drops the last reference to `makeFirst`).
    let mut removed_ranges: Vec<(u32, u32)> = vec![(replace_start, replace_end)];
    let mut dead_syms: BTreeSet<SymbolId> = BTreeSet::new();
    let mut deleted_decl_syms: BTreeSet<SymbolId> = BTreeSet::new();

    let is_removed = |ranges: &[(u32, u32)], s: OxcSpan| ranges.iter().any(|&(rs, re)| rs <= s.start && s.end <= re);

    loop {
        let mut changed = false;
        for &sym in &candidate_syms {
            if dead_syms.contains(&sym) {
                continue;
            }
            let all_removed = cx.sem.scoping().get_resolved_references(sym).all(|r| {
                let s = cx.sem.nodes().kind(r.node_id()).span();
                is_removed(&removed_ranges, s)
            });
            if all_removed {
                dead_syms.insert(sym);
                changed = true;
                for stmt in &cx.prog.body {
                    match stmt {
                        Statement::FunctionDeclaration(f)
                            if f.id.as_ref().and_then(|id| id.symbol_id.get()) == Some(sym)
                                && !f.id.as_ref().is_some_and(|id| exported_locals.contains(id.name.as_str())) =>
                        {
                            removed_ranges.push((f.span.start, f.span.end));
                            deleted_decl_syms.insert(sym);
                        }
                        Statement::VariableDeclaration(v)
                            if v.declarations.len() == 1
                                && v.declarations[0].id.get_binding_identifier().and_then(|id| id.symbol_id.get()) == Some(sym)
                                && !v.declarations[0]
                                    .id
                                    .get_binding_identifier()
                                    .is_some_and(|id| exported_locals.contains(id.name.as_str())) =>
                        {
                            removed_ranges.push((v.span.start, v.span.end));
                            deleted_decl_syms.insert(sym);
                        }
                        _ => {}
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    if dead_syms.is_empty() {
        return;
    }

    for stmt in &cx.prog.body {
        match stmt {
            Statement::ImportDeclaration(imp) => {
                if let Some(edit) = prune_import_specifiers(cx, imp, &dead_syms) {
                    edits.push(edit);
                }
            }
            Statement::FunctionDeclaration(f) => {
                if let Some(sym) = f.id.as_ref().and_then(|id| id.symbol_id.get())
                    && deleted_decl_syms.contains(&sym)
                {
                    let (ds, de) = statement_deletion_bounds(cx.text, f.span.start as usize, f.span.end as usize);
                    edits.push(TextReplacement { file: cx.file, start: ds as u32, end: de as u32, text: String::new() });
                }
            }
            Statement::VariableDeclaration(v) if v.declarations.len() == 1 => {
                if let Some(sym) = v.declarations[0].id.get_binding_identifier().and_then(|id| id.symbol_id.get())
                    && deleted_decl_syms.contains(&sym)
                {
                    let (ds, de) = statement_deletion_bounds(cx.text, v.span.start as usize, v.span.end as usize);
                    edits.push(TextReplacement { file: cx.file, start: ds as u32, end: de as u32, text: String::new() });
                }
            }
            _ => {}
        }
    }
}

fn prune_import_specifiers(cx: &FileAnalyzeCx<'_>, imp: &ImportDeclaration<'_>, dead_syms: &BTreeSet<SymbolId>) -> Option<TextReplacement> {
    let specifiers = imp.specifiers.as_ref()?;
    let mut kept_default: Option<&str> = None;
    let mut kept_namespace: Option<&str> = None;
    let mut kept_named: Vec<&str> = Vec::new();
    let mut removed_any = false;

    for spec in specifiers {
        match spec {
            ImportDeclarationSpecifier::ImportSpecifier(s) => {
                if s.local.symbol_id.get().is_some_and(|sym| dead_syms.contains(&sym)) {
                    removed_any = true;
                } else {
                    kept_named.push(s.span.source_text(cx.text));
                }
            }
            ImportDeclarationSpecifier::ImportDefaultSpecifier(d) => {
                if d.local.symbol_id.get().is_some_and(|sym| dead_syms.contains(&sym)) {
                    removed_any = true;
                } else {
                    kept_default = Some(d.span.source_text(cx.text));
                }
            }
            ImportDeclarationSpecifier::ImportNamespaceSpecifier(n) => {
                if n.local.symbol_id.get().is_some_and(|sym| dead_syms.contains(&sym)) {
                    removed_any = true;
                } else {
                    kept_namespace = Some(n.span.source_text(cx.text));
                }
            }
        }
    }
    if !removed_any {
        return None;
    }
    if kept_default.is_none() && kept_namespace.is_none() && kept_named.is_empty() {
        let (ds, de) = statement_deletion_bounds(cx.text, imp.span.start as usize, imp.span.end as usize);
        return Some(TextReplacement { file: cx.file, start: ds as u32, end: de as u32, text: String::new() });
    }
    let orig = imp.span.source_text(cx.text);
    let semi = if orig.trim_end().ends_with(';') { ";" } else { "" };
    let source_raw = imp.source.span.source_text(cx.text);
    let type_kw = if imp.import_kind == ImportOrExportKind::Type { "type " } else { "" };
    let mut clause_parts = Vec::new();
    if let Some(def) = kept_default {
        clause_parts.push(def.to_string());
    }
    if let Some(ns) = kept_namespace {
        clause_parts.push(ns.to_string());
    }
    if !kept_named.is_empty() {
        clause_parts.push(format!("{{ {} }}", kept_named.join(", ")));
    }
    let rewritten = format!("import {type_kw}{} from {source_raw}{semi}", clause_parts.join(", "));
    Some(TextReplacement { file: cx.file, start: imp.span.start, end: imp.span.end, text: rewritten })
}

// ============================================================================
// 7. Small Shared AST Helpers
// ============================================================================

fn unwrap_ts_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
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

fn ident_name<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match expr {
        Expression::Identifier(id) => Some(id.name.as_str()),
        _ => None,
    }
}

fn block_single_return_expr<'a>(stmts: &'a [Statement<'a>]) -> Option<&'a Expression<'a>> {
    if stmts.len() != 1 {
        return None;
    }
    match &stmts[0] {
        Statement::ReturnStatement(r) => r.argument.as_ref(),
        _ => None,
    }
}

fn enclosing_anchor(functions: &[crate::model::Function], span: Span) -> String {
    functions
        .iter()
        .filter(|f| f.span.contains(span))
        .min_by_key(|f| f.span.end - f.span.start)
        .map_or_else(|| MODULE_ANCHOR.to_string(), |f| f.anchor.clone())
}

fn is_ts_path(path: &RepoPath) -> bool {
    matches!(path.as_str().rsplit('.').next(), Some("ts" | "tsx" | "mts" | "cts"))
}
