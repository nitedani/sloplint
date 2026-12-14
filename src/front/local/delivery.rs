//! First-principles prover for `stale-snapshot-before-mutation`.
//!
//! Detects synchronous complete projections of a mutable container (`Headers`, `Map`, `Set`,
//! `Array`, or plain object) into a fresh local snapshot before subsequent mutations on the same
//! source container (or its local alias) when the stale snapshot is returned or delivered.

use super::Cx;
use crate::finding::{Finding, Witness};
use crate::rules::{Category, Lane, Priority, Rule, Run};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrayExpressionElement, ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BindingPattern, CallExpression, Declaration,
    Expression, ForStatementLeft, ObjectPropertyKind, PropertyKey, SimpleAssignmentTarget, Statement, UnaryOperator, VariableDeclaration,
    VariableDeclarationKind,
};
use oxc_semantic::{NodeId, Semantic, SymbolId};
use oxc_span::{GetSpan, Span as OxcSpan};
use std::collections::{BTreeMap, BTreeSet};

pub static RULE: Rule = Rule {
    id: "stale-snapshot-before-mutation",
    summary: "A container is copied into a local snapshot before mutating the original container and returning the stale snapshot",
    help: "apply all mutations to the original container before copying it into the returned snapshot",
    profile: None,
    priority: Priority::P1,
    category: Category::Correctness,
    lane: Lane::Local,
    shadows: &[],
    suppressible: true,
    max: None,
    run: Run::Local(check),
    rewitness: None,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ContainerKind {
    Headers,
    Map,
    Set,
    Array,
    Object,
    Unknown,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Root {
    Sym(SymbolId),
    This,
    Name(String),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct TargetKey {
    pub root: Root,
    pub props: Vec<String>,
}

impl TargetKey {
    fn is_prefix_of(&self, other: &TargetKey) -> bool {
        self.root == other.root && self.props.len() <= other.props.len() && other.props[..self.props.len()] == self.props[..]
    }
}

/// Byte-level reordering plan for one `stale-snapshot-before-mutation` finding.
#[derive(Clone, Debug)]
pub(crate) struct ReorderPlan {
    pub move_start: u32,
    pub move_end: u32,
    pub intervening_start: u32,
    pub last_mut_end: u32,
    pub next_stmt_start: Option<u32>,
}

/// One proven stale-snapshot finding with its optional verified reorder plan.
#[derive(Clone, Debug)]
pub(crate) struct StaleSnapshot {
    pub dst_name: String,
    pub src_display: String,
    pub finding_span: OxcSpan,
    pub mutation_span: OxcSpan,
    pub mutation_desc: String,
    pub delivery_span: OxcSpan,
    pub reorder: Option<ReorderPlan>,
}

fn check(cx: &Cx, out: &mut Vec<Finding>) {
    let findings = analyze_program(cx.semantic, cx.text());
    for hit in findings {
        let Some(node_id) = find_node_for_span(cx.semantic, hit.finding_span) else { continue };
        let mut_line = cx.span(hit.mutation_span.start, hit.mutation_span.end).line;
        let message = format!(
            "`{}` snapshots `{}` before `{}` on line {mut_line}, so the returned snapshot misses that mutation",
            hit.dst_name, hit.src_display, hit.mutation_desc
        );
        let mut finding = cx.finding(&RULE, node_id, message);
        finding.witness.push(Witness {
            path: cx.path().clone(),
            span: cx.span(hit.mutation_span.start, hit.mutation_span.end),
            note: format!("`{}` is mutated here after `{}` was copied", hit.src_display, hit.dst_name),
        });
        finding.witness.push(Witness {
            path: cx.path().clone(),
            span: cx.span(hit.delivery_span.start, hit.delivery_span.end),
            note: format!("stale snapshot `{}` is delivered here", hit.dst_name),
        });
        out.push(finding);
    }
}

fn find_node_for_span(sem: &Semantic<'_>, target: OxcSpan) -> Option<NodeId> {
    sem.nodes()
        .iter()
        .find(|n| {
            n.kind().span() == target
                && matches!(
                    n.kind(),
                    AstKind::ExpressionStatement(_)
                        | AstKind::VariableDeclaration(_)
                        | AstKind::ForOfStatement(_)
                        | AstKind::VariableDeclarator(_)
                        | AstKind::CallExpression(_)
                )
        })
        .or_else(|| sem.nodes().iter().find(|n| !matches!(n.kind(), AstKind::Program(_)) && n.kind().span() == target))
        .map(|n| n.id())
}

/// Analyze every function and block in `sem` for stale snapshots before mutation.
pub(crate) fn analyze_program<'a>(sem: &'a Semantic<'a>, text: &'a str) -> Vec<StaleSnapshot> {
    let mut out = Vec::new();
    let program = sem.nodes().program();
    let empty_aliases = BTreeMap::new();
    let empty_kinds = BTreeMap::new();
    analyze_block_list(sem, text, &program.body, &empty_aliases, &empty_kinds, None, &mut out);
    out
}

fn analyze_block_list<'a>(
    sem: &'a Semantic<'a>,
    text: &'a str,
    stmts: &'a [Statement<'a>],
    outer_aliases: &BTreeMap<SymbolId, TargetKey>,
    outer_kinds: &BTreeMap<TargetKey, ContainerKind>,
    enclosing_fn_name: Option<&'a str>,
    out: &mut Vec<StaleSnapshot>,
) {
    let mut aliases = outer_aliases.clone();
    let mut kinds = outer_kinds.clone();

    // First collect local alias bindings and container kinds in statement order,
    // and also detect snapshot projections for variables declared directly in `stmts`.
    let mut fresh_containers: BTreeMap<SymbolId, FreshDecl> = BTreeMap::new();
    let mut snapshots: Vec<SnapshotInfo> = Vec::new();

    for (idx, stmt) in stmts.iter().enumerate() {
        record_aliases_and_kinds(sem, text, stmt, &mut aliases, &mut kinds);

        for decl in extract_fresh_empty_decls(stmt, idx) {
            fresh_containers.insert(decl.dst_sym, decl);
        }

        if let Some(snap) = extract_single_stmt_snapshot(sem, text, stmt, idx, &aliases, &kinds) {
            snapshots.push(snap);
            continue;
        }

        if let Some(snap) = extract_projection_stmt(sem, text, stmt, idx, &fresh_containers, &aliases, &kinds) {
            snapshots.push(snap);
        }
    }

    for snap in snapshots {
        if let Some(hit) = evaluate_snapshot(sem, text, stmts, &snap, &aliases, enclosing_fn_name) {
            out.push(hit);
        }
    }

    // Recurse into nested functions and blocks.
    for stmt in stmts {
        recurse_stmt(sem, text, stmt, &aliases, &kinds, enclosing_fn_name, out);
    }
}

fn recurse_stmt<'a>(
    sem: &'a Semantic<'a>,
    text: &'a str,
    stmt: &'a Statement<'a>,
    aliases: &BTreeMap<SymbolId, TargetKey>,
    kinds: &BTreeMap<TargetKey, ContainerKind>,
    enclosing_fn_name: Option<&'a str>,
    out: &mut Vec<StaleSnapshot>,
) {
    match stmt {
        Statement::BlockStatement(b) => analyze_block_list(sem, text, &b.body, aliases, kinds, enclosing_fn_name, out),
        Statement::IfStatement(i) => {
            recurse_stmt(sem, text, &i.consequent, aliases, kinds, enclosing_fn_name, out);
            if let Some(alt) = &i.alternate {
                recurse_stmt(sem, text, alt, aliases, kinds, enclosing_fn_name, out);
            }
        }
        Statement::TryStatement(t) => {
            analyze_block_list(sem, text, &t.block.body, aliases, kinds, enclosing_fn_name, out);
            if let Some(h) = &t.handler {
                analyze_block_list(sem, text, &h.body.body, aliases, kinds, enclosing_fn_name, out);
            }
            if let Some(f) = &t.finalizer {
                analyze_block_list(sem, text, &f.body, aliases, kinds, enclosing_fn_name, out);
            }
        }
        Statement::SwitchStatement(s) => {
            for case in &s.cases {
                analyze_block_list(sem, text, &case.consequent, aliases, kinds, enclosing_fn_name, out);
            }
        }
        Statement::ForStatement(f) => recurse_stmt(sem, text, &f.body, aliases, kinds, enclosing_fn_name, out),
        Statement::ForInStatement(f) => recurse_stmt(sem, text, &f.body, aliases, kinds, enclosing_fn_name, out),
        Statement::ForOfStatement(f) => recurse_stmt(sem, text, &f.body, aliases, kinds, enclosing_fn_name, out),
        Statement::WhileStatement(w) => recurse_stmt(sem, text, &w.body, aliases, kinds, enclosing_fn_name, out),
        Statement::DoWhileStatement(w) => recurse_stmt(sem, text, &w.body, aliases, kinds, enclosing_fn_name, out),
        Statement::LabeledStatement(l) => recurse_stmt(sem, text, &l.body, aliases, kinds, enclosing_fn_name, out),
        Statement::FunctionDeclaration(f) => {
            if let Some(body) = &f.body {
                let mut fn_kinds = kinds.clone();
                collect_param_kinds(sem, text, &f.params, &mut fn_kinds);
                let name = f.id.as_ref().map(|id| id.name.as_str());
                analyze_block_list(sem, text, &body.statements, aliases, &fn_kinds, name, out);
            }
        }
        Statement::ExportDefaultDeclaration(e) => match &e.declaration {
            oxc_ast::ast::ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    let mut fn_kinds = kinds.clone();
                    collect_param_kinds(sem, text, &f.params, &mut fn_kinds);
                    let name = f.id.as_ref().map(|id| id.name.as_str());
                    analyze_block_list(sem, text, &body.statements, aliases, &fn_kinds, name, out);
                }
            }
            oxc_ast::ast::ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                recurse_class(sem, text, c, aliases, kinds, out);
            }
            _ => {
                if let Some(expr) = e.declaration.as_expression() {
                    recurse_expr(sem, text, expr, aliases, kinds, None, out);
                }
            }
        },
        Statement::ExportDeclaration(e) => {
            recurse_decl(sem, text, &e.declaration, aliases, kinds, out);
        }
        Statement::ClassDeclaration(c) => recurse_class(sem, text, c, aliases, kinds, out),
        Statement::VariableDeclaration(v) => {
            for d in &v.declarations {
                let name = d.id.get_binding_identifier().map(|id| id.name.as_str());
                if let Some(init) = &d.init {
                    recurse_expr(sem, text, init, aliases, kinds, name, out);
                }
            }
        }
        Statement::ExpressionStatement(e) => recurse_expr(sem, text, &e.expression, aliases, kinds, None, out),
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                recurse_expr(sem, text, arg, aliases, kinds, None, out);
            }
        }
        _ => {}
    }
}

fn recurse_decl<'a>(
    sem: &'a Semantic<'a>,
    text: &'a str,
    decl: &'a Declaration<'a>,
    aliases: &BTreeMap<SymbolId, TargetKey>,
    kinds: &BTreeMap<TargetKey, ContainerKind>,
    out: &mut Vec<StaleSnapshot>,
) {
    match decl {
        Declaration::FunctionDeclaration(f) => {
            if let Some(body) = &f.body {
                let mut fn_kinds = kinds.clone();
                collect_param_kinds(sem, text, &f.params, &mut fn_kinds);
                let name = f.id.as_ref().map(|id| id.name.as_str());
                analyze_block_list(sem, text, &body.statements, aliases, &fn_kinds, name, out);
            }
        }
        Declaration::ClassDeclaration(c) => recurse_class(sem, text, c, aliases, kinds, out),
        Declaration::VariableDeclaration(v) => {
            for d in &v.declarations {
                let name = d.id.get_binding_identifier().map(|id| id.name.as_str());
                if let Some(init) = &d.init {
                    recurse_expr(sem, text, init, aliases, kinds, name, out);
                }
            }
        }
        _ => {}
    }
}

fn recurse_class<'a>(
    sem: &'a Semantic<'a>,
    text: &'a str,
    class: &'a oxc_ast::ast::Class<'a>,
    aliases: &BTreeMap<SymbolId, TargetKey>,
    kinds: &BTreeMap<TargetKey, ContainerKind>,
    out: &mut Vec<StaleSnapshot>,
) {
    for elem in &class.body.body {
        match elem {
            oxc_ast::ast::ClassElement::MethodDefinition(m) => {
                if let Some(body) = &m.value.body {
                    let mut fn_kinds = kinds.clone();
                    collect_param_kinds(sem, text, &m.value.params, &mut fn_kinds);
                    let name = prop_key_name(&m.key);
                    analyze_block_list(sem, text, &body.statements, aliases, &fn_kinds, name, out);
                }
            }
            oxc_ast::ast::ClassElement::PropertyDefinition(p) => {
                if let Some(v) = &p.value {
                    recurse_expr(sem, text, v, aliases, kinds, prop_key_name(&p.key), out);
                }
            }
            oxc_ast::ast::ClassElement::StaticBlock(b) => {
                analyze_block_list(sem, text, &b.body, aliases, kinds, None, out);
            }
            _ => {}
        }
    }
}

fn recurse_expr<'a>(
    sem: &'a Semantic<'a>,
    text: &'a str,
    expr: &'a Expression<'a>,
    aliases: &BTreeMap<SymbolId, TargetKey>,
    kinds: &BTreeMap<TargetKey, ContainerKind>,
    name_hint: Option<&'a str>,
    out: &mut Vec<StaleSnapshot>,
) {
    match expr.get_inner_expression() {
        Expression::ArrowFunctionExpression(a) => {
            let mut fn_kinds = kinds.clone();
            collect_param_kinds(sem, text, &a.params, &mut fn_kinds);
            if let ArrowFunctionBody::FunctionBody(body) = &a.body {
                analyze_block_list(sem, text, &body.statements, aliases, &fn_kinds, name_hint, out);
            } else if let Some(inner) = a.body.as_expression() {
                recurse_expr(sem, text, inner, aliases, &fn_kinds, None, out);
            }
        }
        Expression::FunctionExpression(f) => {
            if let Some(body) = &f.body {
                let mut fn_kinds = kinds.clone();
                collect_param_kinds(sem, text, &f.params, &mut fn_kinds);
                let name = f.id.as_ref().map(|id| id.name.as_str()).or(name_hint);
                analyze_block_list(sem, text, &body.statements, aliases, &fn_kinds, name, out);
            }
        }
        Expression::CallExpression(c) => {
            recurse_expr(sem, text, &c.callee, aliases, kinds, None, out);
            for arg in &c.arguments {
                if let Some(e) = arg.as_expression() {
                    recurse_expr(sem, text, e, aliases, kinds, None, out);
                }
            }
        }
        Expression::NewExpression(n) => {
            for arg in &n.arguments {
                if let Some(e) = arg.as_expression() {
                    recurse_expr(sem, text, e, aliases, kinds, None, out);
                }
            }
        }
        Expression::ObjectExpression(o) => {
            for prop in &o.properties {
                match prop {
                    ObjectPropertyKind::ObjectProperty(p) => {
                        recurse_expr(sem, text, &p.value, aliases, kinds, prop_key_name(&p.key), out);
                    }
                    ObjectPropertyKind::MethodProperty(m) => {
                        if let Some(body) = &m.value.body {
                            let mut fn_kinds = kinds.clone();
                            collect_param_kinds(sem, text, &m.value.params, &mut fn_kinds);
                            analyze_block_list(sem, text, &body.statements, aliases, &fn_kinds, prop_key_name(&m.key), out);
                        }
                    }
                    ObjectPropertyKind::SpreadProperty(s) => {
                        recurse_expr(sem, text, &s.argument, aliases, kinds, None, out);
                    }
                }
            }
        }
        Expression::ArrayExpression(a) => {
            for el in &a.elements {
                if let Some(e) = el.as_expression() {
                    recurse_expr(sem, text, e, aliases, kinds, None, out);
                }
            }
        }
        Expression::AssignmentExpression(a) => recurse_expr(sem, text, &a.right, aliases, kinds, None, out),
        Expression::ConditionalExpression(c) => {
            recurse_expr(sem, text, &c.consequent, aliases, kinds, None, out);
            recurse_expr(sem, text, &c.alternate, aliases, kinds, None, out);
        }
        Expression::LogicalExpression(l) => {
            recurse_expr(sem, text, &l.left, aliases, kinds, None, out);
            recurse_expr(sem, text, &l.right, aliases, kinds, None, out);
        }
        Expression::AwaitExpression(a) => recurse_expr(sem, text, &a.argument, aliases, kinds, None, out),
        Expression::ChainExpression(c) => {
            if let oxc_ast::ast::ChainElement::CallExpression(call) = &c.expression {
                for arg in &call.arguments {
                    if let Some(e) = arg.as_expression() {
                        recurse_expr(sem, text, e, aliases, kinds, None, out);
                    }
                }
            }
        }
        _ => {}
    }
}

// ============================================================================
// Alias & Container Kind Tracking
// ============================================================================

fn collect_param_kinds(
    sem: &Semantic<'_>,
    text: &str,
    params: &oxc_ast::ast::FormalParameters<'_>,
    kinds: &mut BTreeMap<TargetKey, ContainerKind>,
) {
    for param in &params.items {
        if let Some(ta) = &param.type_annotation {
            let ty_text = ta.type_annotation.span().source_text(text);
            if let Some(id) = param.pattern.get_binding_identifier()
                && let Some(sym) = id.symbol_id.get()
            {
                let key = TargetKey { root: Root::Sym(sym), props: Vec::new() };
                if let Some(kind) = infer_kind_from_type_text(ty_text) {
                    kinds.insert(key, kind);
                } else if let oxc_ast::ast::TSType::TSTypeLiteral(lit) = &ta.type_annotation {
                    for sig in &lit.members {
                        if let oxc_ast::ast::TSSignature::TSPropertySignature(ps) = sig
                            && let Some(prop) = prop_key_name(&ps.key)
                            && let Some(pta) = &ps.type_annotation
                            && let Some(pk) = infer_kind_from_type_text(pta.type_annotation.span().source_text(text))
                        {
                            kinds.insert(TargetKey { root: Root::Sym(sym), props: vec![prop.to_string()] }, pk);
                        }
                    }
                }
            }
        }
    }
    let _ = sem;
}

fn infer_kind_from_type_text(ty: &str) -> Option<ContainerKind> {
    let t = ty.trim();
    if t == "Headers" || t.starts_with("Headers ") || t.starts_with("Headers|") || t.contains("| Headers") {
        return Some(ContainerKind::Headers);
    }
    if t.starts_with("Map<") || t.starts_with("ReadonlyMap<") {
        return Some(ContainerKind::Map);
    }
    if t.starts_with("Set<") || t.starts_with("ReadonlySet<") {
        return Some(ContainerKind::Set);
    }
    if t.ends_with("[]") || t.starts_with("Array<") || t.starts_with("ReadonlyArray<") {
        return Some(ContainerKind::Array);
    }
    None
}

fn infer_kind_from_expr(expr: &Expression<'_>) -> Option<ContainerKind> {
    match expr.get_inner_expression() {
        Expression::NewExpression(n) => match n.callee.get_inner_expression() {
            Expression::Identifier(id) => match id.name.as_str() {
                "Headers" => Some(ContainerKind::Headers),
                "Map" => Some(ContainerKind::Map),
                "Set" => Some(ContainerKind::Set),
                "Array" => Some(ContainerKind::Array),
                _ => None,
            },
            _ => None,
        },
        Expression::ArrayExpression(_) => Some(ContainerKind::Array),
        Expression::ObjectExpression(_) => Some(ContainerKind::Object),
        Expression::LogicalExpression(l)
            if matches!(l.operator, oxc_ast::ast::LogicalOperator::Or | oxc_ast::ast::LogicalOperator::Coalesce) =>
        {
            infer_kind_from_expr(&l.left).or_else(|| infer_kind_from_expr(&l.right))
        }
        _ => None,
    }
}

fn record_aliases_and_kinds(
    sem: &Semantic<'_>,
    text: &str,
    stmt: &Statement<'_>,
    aliases: &mut BTreeMap<SymbolId, TargetKey>,
    kinds: &mut BTreeMap<TargetKey, ContainerKind>,
) {
    let Statement::VariableDeclaration(v) = stmt else { return };
    for d in &v.declarations {
        let Some(init) = &d.init else { continue };
        match &d.id {
            BindingPattern::BindingIdentifier(id) => {
                let Some(sym) = id.symbol_id.get() else { continue };
                let is_const = v.kind == VariableDeclarationKind::Const;
                let never_written = is_const || sem.scoping().get_resolved_references(sym).all(|r| !r.is_write());
                let kind_from_ann =
                    d.type_annotation.as_ref().and_then(|ta| infer_kind_from_type_text(ta.type_annotation.span().source_text(text)));
                let kind_from_init = infer_kind_from_expr(init);
                let sym_key = TargetKey { root: Root::Sym(sym), props: Vec::new() };
                if let Some(k) = kind_from_ann.or(kind_from_init) {
                    kinds.insert(sym_key.clone(), k);
                }

                if never_written {
                    let unwrapped = match init.get_inner_expression() {
                        Expression::LogicalExpression(l)
                            if matches!(l.operator, oxc_ast::ast::LogicalOperator::Or | oxc_ast::ast::LogicalOperator::Coalesce) =>
                        {
                            &l.left
                        }
                        other => other,
                    };
                    if let Some(target) = canonical_key(sem, unwrapped, aliases) {
                        if let Some(k) = kind_from_ann.or(kind_from_init) {
                            kinds.entry(target.clone()).or_insert(k);
                        } else if let Some(&k) = kinds.get(&target) {
                            kinds.insert(sym_key, k);
                        }
                        aliases.insert(sym, target);
                    }
                }
            }
            BindingPattern::ObjectPattern(obj) => {
                let Some(base) = canonical_key(sem, init, aliases) else { continue };
                for prop in &obj.properties {
                    let Some(prop_name) = prop_key_name(&prop.key) else { continue };
                    let BindingPattern::BindingIdentifier(id) = &prop.value else { continue };
                    let Some(sym) = id.symbol_id.get() else { continue };
                    let never_written =
                        v.kind == VariableDeclarationKind::Const || sem.scoping().get_resolved_references(sym).all(|r| !r.is_write());
                    if never_written {
                        let mut target = base.clone();
                        target.props.push(prop_name.to_string());
                        aliases.insert(sym, target);
                    }
                }
            }
            _ => {}
        }
    }
}

fn canonical_key(sem: &Semantic<'_>, expr: &Expression<'_>, aliases: &BTreeMap<SymbolId, TargetKey>) -> Option<TargetKey> {
    canonical_key_depth(sem, expr, aliases, 0)
}

fn canonical_key_depth(sem: &Semantic<'_>, expr: &Expression<'_>, aliases: &BTreeMap<SymbolId, TargetKey>, depth: u8) -> Option<TargetKey> {
    if depth > 4 {
        return None;
    }
    let inner = match expr.get_inner_expression() {
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::StaticMemberExpression(m) => {
                let mut base = canonical_key_depth(sem, &m.object, aliases, depth + 1)?;
                base.props.push(m.property.name.to_string());
                return Some(base);
            }
            oxc_ast::ast::ChainElement::ComputedMemberExpression(m) => {
                let Expression::StringLiteral(s) = m.expression.get_inner_expression() else { return None };
                let mut base = canonical_key_depth(sem, &m.object, aliases, depth + 1)?;
                base.props.push(s.value.as_str()?.to_string());
                return Some(base);
            }
            _ => return None,
        },
        other => other,
    };
    match inner {
        Expression::Identifier(id) => {
            if let Some(sym) = id.reference_id.get().and_then(|r| sem.scoping().get_reference(r).symbol_id()) {
                if let Some(aliased) = aliases.get(&sym) {
                    return Some(aliased.clone());
                }
                return Some(TargetKey { root: Root::Sym(sym), props: Vec::new() });
            }
            Some(TargetKey { root: Root::Name(id.name.to_string()), props: Vec::new() })
        }
        Expression::ThisExpression(_) => Some(TargetKey { root: Root::This, props: Vec::new() }),
        Expression::StaticMemberExpression(m) => {
            let mut base = canonical_key_depth(sem, &m.object, aliases, depth + 1)?;
            base.props.push(m.property.name.to_string());
            Some(base)
        }
        Expression::ComputedMemberExpression(m) => {
            let Expression::StringLiteral(s) = m.expression.get_inner_expression() else { return None };
            let mut base = canonical_key_depth(sem, &m.object, aliases, depth + 1)?;
            base.props.push(s.value.as_str()?.to_string());
            Some(base)
        }
        _ => None,
    }
}

// ============================================================================
// Snapshot Extraction
// ============================================================================

#[derive(Clone, Debug)]
struct FreshDecl {
    dst_sym: SymbolId,
    dst_name: String,
    decl_stmt_idx: usize,
    single_declarator: bool,
    dst_kind: ContainerKind,
}

#[derive(Clone, Debug)]
struct SnapshotInfo {
    dst_sym: SymbolId,
    dst_name: String,
    src_key: TargetKey,
    src_display: String,
    src_expr_sym: Option<SymbolId>,
    src_kind: ContainerKind,
    is_header_like: bool,
    decl_stmt_idx: usize,
    proj_stmt_idx: usize,
    single_declarator: bool,
    finding_span: OxcSpan,
    overridden_keys: BTreeSet<String>,
    pure_projection: bool,
}

fn extract_fresh_empty_decls(stmt: &Statement<'_>, idx: usize) -> Vec<FreshDecl> {
    let Statement::VariableDeclaration(v) = stmt else { return Vec::new() };
    let single_declarator = v.declarations.len() == 1;
    let mut out = Vec::new();
    for d in &v.declarations {
        let BindingPattern::BindingIdentifier(id) = &d.id else { continue };
        let Some(dst_sym) = id.symbol_id.get() else { continue };
        let Some(init) = d.init.as_ref().map(Expression::get_inner_expression) else { continue };
        let dst_kind = match init {
            Expression::ArrayExpression(a) if a.elements.is_empty() => ContainerKind::Array,
            Expression::ObjectExpression(o) if o.properties.is_empty() => ContainerKind::Object,
            Expression::NewExpression(n) if n.arguments.is_empty() => match n.callee.get_inner_expression() {
                Expression::Identifier(cid) => match cid.name.as_str() {
                    "Map" => ContainerKind::Map,
                    "Set" => ContainerKind::Set,
                    "Headers" => ContainerKind::Headers,
                    "Array" => ContainerKind::Array,
                    _ => continue,
                },
                _ => continue,
            },
            Expression::CallExpression(c) if is_object_create_null(c) => ContainerKind::Object,
            _ => continue,
        };
        out.push(FreshDecl { dst_sym, dst_name: id.name.to_string(), decl_stmt_idx: idx, single_declarator, dst_kind });
    }
    out
}

fn is_object_create_null(c: &CallExpression<'_>) -> bool {
    let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression() else { return false };
    let Expression::Identifier(obj) = m.object.get_inner_expression() else { return false };
    obj.name == "Object"
        && m.property.name == "create"
        && c.arguments.len() == 1
        && matches!(c.arguments[0].as_expression().map(Expression::get_inner_expression), Some(Expression::NullLiteral(_)))
}

struct SnapshotSource<'a> {
    src_expr: &'a Expression<'a>,
    src_kind: ContainerKind,
    overridden_keys: BTreeSet<String>,
    pure_projection: bool,
}

fn extract_snapshot_expr<'a>(expr: &'a Expression<'a>) -> Option<SnapshotSource<'a>> {
    match expr.get_inner_expression() {
        // Array.from(src) / Array.from(src.entries()) / Object.fromEntries(src) / Object.assign({}, src) / Object.entries(src) / src.slice() / structuredClone(src)
        Expression::CallExpression(c) => {
            if let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression() {
                if let Expression::Identifier(obj) = m.object.get_inner_expression() {
                    if obj.name == "Array" && m.property.name == "from" && !c.arguments.is_empty() && c.arguments.len() <= 2 {
                        let first = c.arguments[0].as_expression()?;
                        let (src, kind) = unwrap_iter_projection(first);
                        let pure_map = c.arguments.get(1).is_none_or(|a| a.as_expression().is_some_and(expr_looks_pure));
                        return Some(SnapshotSource {
                            src_expr: src,
                            src_kind: kind,
                            overridden_keys: BTreeSet::new(),
                            pure_projection: pure_map,
                        });
                    }
                    if obj.name == "Object" && m.property.name == "fromEntries" && c.arguments.len() == 1 {
                        let first = c.arguments[0].as_expression()?;
                        let (src, kind) = unwrap_iter_projection(first);
                        return Some(SnapshotSource {
                            src_expr: src,
                            src_kind: kind,
                            overridden_keys: BTreeSet::new(),
                            pure_projection: true,
                        });
                    }
                    if obj.name == "Object" && m.property.name == "entries" && c.arguments.len() == 1 {
                        let first = c.arguments[0].as_expression()?;
                        return Some(SnapshotSource {
                            src_expr: first,
                            src_kind: ContainerKind::Object,
                            overridden_keys: BTreeSet::new(),
                            pure_projection: true,
                        });
                    }
                    if obj.name == "Object" && m.property.name == "assign" && c.arguments.len() == 2 {
                        let first = c.arguments[0].as_expression()?.get_inner_expression();
                        if matches!(first, Expression::ObjectExpression(o) if o.properties.is_empty()) {
                            let second = c.arguments[1].as_expression()?;
                            return Some(SnapshotSource {
                                src_expr: second,
                                src_kind: ContainerKind::Object,
                                overridden_keys: BTreeSet::new(),
                                pure_projection: true,
                            });
                        }
                    }
                }
                if m.property.name == "slice"
                    && (c.arguments.is_empty()
                        || (c.arguments.len() == 1
                            && matches!(
                                c.arguments[0].as_expression().map(Expression::get_inner_expression),
                                Some(Expression::NumericLiteral(n)) if n.value == 0.0
                            )))
                {
                    return Some(SnapshotSource {
                        src_expr: &m.object,
                        src_kind: ContainerKind::Array,
                        overridden_keys: BTreeSet::new(),
                        pure_projection: true,
                    });
                }
            }
            if let Expression::Identifier(id) = c.callee.get_inner_expression()
                && id.name == "structuredClone"
                && c.arguments.len() == 1
            {
                let first = c.arguments[0].as_expression()?;
                return Some(SnapshotSource {
                    src_expr: first,
                    src_kind: ContainerKind::Unknown,
                    overridden_keys: BTreeSet::new(),
                    pure_projection: true,
                });
            }
            None
        }
        // new Headers(src) / new Map(src) / new Set(src)
        Expression::NewExpression(n) if n.arguments.len() == 1 => {
            let Expression::Identifier(id) = n.callee.get_inner_expression() else { return None };
            let kind = match id.name.as_str() {
                "Headers" => ContainerKind::Headers,
                "Map" => ContainerKind::Map,
                "Set" => ContainerKind::Set,
                _ => return None,
            };
            let first = n.arguments[0].as_expression()?;
            let (src, _) = unwrap_iter_projection(first);
            Some(SnapshotSource { src_expr: src, src_kind: kind, overridden_keys: BTreeSet::new(), pure_projection: true })
        }
        // [...src] / [...src.entries()]
        Expression::ArrayExpression(arr) if arr.elements.len() == 1 => {
            let ArrayExpressionElement::SpreadElement(sp) = &arr.elements[0] else { return None };
            let (src, kind) = unwrap_iter_projection(&sp.argument);
            Some(SnapshotSource { src_expr: src, src_kind: kind, overridden_keys: BTreeSet::new(), pure_projection: true })
        }
        // { ...src } / { ...src, extra: 1 }
        Expression::ObjectExpression(obj) => {
            let mut spread_src = None;
            let mut spread_count = 0usize;
            let mut overridden = BTreeSet::new();
            for prop in &obj.properties {
                match prop {
                    ObjectPropertyKind::SpreadProperty(sp) => {
                        spread_count += 1;
                        spread_src = Some(&sp.argument);
                    }
                    ObjectPropertyKind::ObjectProperty(p) => {
                        if let Some(name) = prop_key_name(&p.key) {
                            overridden.insert(name.to_string());
                        }
                    }
                    ObjectPropertyKind::MethodProperty(m) => {
                        if let Some(name) = prop_key_name(&m.key) {
                            overridden.insert(name.to_string());
                        }
                    }
                }
            }
            if spread_count == 1
                && let Some(src) = spread_src
            {
                return Some(SnapshotSource {
                    src_expr: src,
                    src_kind: ContainerKind::Object,
                    overridden_keys: overridden,
                    pure_projection: true,
                });
            }
            None
        }
        _ => None,
    }
}

fn unwrap_iter_projection<'a>(expr: &'a Expression<'a>) -> (&'a Expression<'a>, ContainerKind) {
    if let Expression::CallExpression(c) = expr.get_inner_expression()
        && c.arguments.is_empty()
        && let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression()
        && matches!(m.property.name.as_str(), "entries" | "values" | "keys")
    {
        return (&m.object, ContainerKind::Unknown);
    }
    (expr, ContainerKind::Unknown)
}

fn expr_looks_pure(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(b) => b.statements.len() == 1 && matches!(b.statements[0], Statement::ReturnStatement(_)),
            _ => true,
        },
        _ => false,
    }
}

fn extract_single_stmt_snapshot(
    sem: &Semantic<'_>,
    text: &str,
    stmt: &Statement<'_>,
    idx: usize,
    aliases: &BTreeMap<SymbolId, TargetKey>,
    kinds: &BTreeMap<TargetKey, ContainerKind>,
) -> Option<SnapshotInfo> {
    let Statement::VariableDeclaration(v) = stmt else { return None };
    let single_declarator = v.declarations.len() == 1;
    let d = v.declarations.first()?;
    let BindingPattern::BindingIdentifier(id) = &d.id else { return None };
    let dst_sym = id.symbol_id.get()?;
    let init = d.init.as_ref()?;
    let source = extract_snapshot_expr(init)?;
    let src_key = canonical_key(sem, source.src_expr, aliases)?;
    let src_expr_sym = direct_ident_sym(sem, source.src_expr);
    let src_display = source.src_expr.span().source_text(text).trim().to_string();
    let inferred = kinds.get(&src_key).copied().unwrap_or(source.src_kind);
    let is_header_like = inferred == ContainerKind::Headers || looks_header_like(&src_display) || looks_header_like(&id.name);

    Some(SnapshotInfo {
        dst_sym,
        dst_name: id.name.to_string(),
        src_key,
        src_display,
        src_expr_sym,
        src_kind: inferred,
        is_header_like,
        decl_stmt_idx: idx,
        proj_stmt_idx: idx,
        single_declarator,
        finding_span: stmt.span(),
        overridden_keys: source.overridden_keys,
        pure_projection: source.pure_projection,
    })
}

fn extract_projection_stmt(
    sem: &Semantic<'_>,
    text: &str,
    stmt: &Statement<'_>,
    idx: usize,
    fresh: &BTreeMap<SymbolId, FreshDecl>,
    aliases: &BTreeMap<SymbolId, TargetKey>,
    kinds: &BTreeMap<TargetKey, ContainerKind>,
) -> Option<SnapshotInfo> {
    match stmt {
        Statement::ExpressionStatement(es) => {
            let Expression::CallExpression(call) = es.expression.get_inner_expression() else { return None };
            let Expression::StaticMemberExpression(member) = call.callee.get_inner_expression() else { return None };
            if member.property.name != "forEach" || call.arguments.len() != 1 {
                return None;
            }
            let cb = call.arguments[0].as_expression()?;
            let dst_sym = extract_foreach_dst(sem, cb)?;
            let decl = fresh.get(&dst_sym)?;
            let src_key = canonical_key(sem, &member.object, aliases)?;
            if src_key == (TargetKey { root: Root::Sym(dst_sym), props: Vec::new() }) {
                return None;
            }
            let src_expr_sym = direct_ident_sym(sem, &member.object);
            let src_display = member.object.span().source_text(text).trim().to_string();
            let inferred = kinds.get(&src_key).copied().unwrap_or(ContainerKind::Unknown);
            let is_header_like = inferred == ContainerKind::Headers
                || decl.dst_kind == ContainerKind::Headers
                || looks_header_like(&src_display)
                || looks_header_like(&decl.dst_name);
            Some(SnapshotInfo {
                dst_sym,
                dst_name: decl.dst_name.clone(),
                src_key,
                src_display,
                src_expr_sym,
                src_kind: inferred,
                is_header_like,
                decl_stmt_idx: decl.decl_stmt_idx,
                proj_stmt_idx: idx,
                single_declarator: decl.single_declarator,
                finding_span: stmt.span(),
                overridden_keys: BTreeSet::new(),
                pure_projection: true,
            })
        }
        Statement::ForOfStatement(fo) => {
            let (src_expr, _) = unwrap_iter_projection(&fo.right);
            let dst_sym = extract_for_of_dst(sem, &fo.left, &fo.body)?;
            let decl = fresh.get(&dst_sym)?;
            let src_key = canonical_key(sem, src_expr, aliases)?;
            if src_key == (TargetKey { root: Root::Sym(dst_sym), props: Vec::new() }) {
                return None;
            }
            let src_expr_sym = direct_ident_sym(sem, src_expr);
            let src_display = src_expr.span().source_text(text).trim().to_string();
            let inferred = kinds.get(&src_key).copied().unwrap_or(ContainerKind::Unknown);
            let is_header_like = inferred == ContainerKind::Headers
                || decl.dst_kind == ContainerKind::Headers
                || looks_header_like(&src_display)
                || looks_header_like(&decl.dst_name);
            Some(SnapshotInfo {
                dst_sym,
                dst_name: decl.dst_name.clone(),
                src_key,
                src_display,
                src_expr_sym,
                src_kind: inferred,
                is_header_like,
                decl_stmt_idx: decl.decl_stmt_idx,
                proj_stmt_idx: idx,
                single_declarator: decl.single_declarator,
                finding_span: stmt.span(),
                overridden_keys: BTreeSet::new(),
                pure_projection: true,
            })
        }
        _ => None,
    }
}

/// Match `src.forEach((v, k) => dst.push([k, v]))`, `dst.set(k, v)`, `dst.append(k, v)`,
/// `dst.add(v)`, or `dst[k] = v`.
fn extract_foreach_dst(sem: &Semantic<'_>, cb: &Expression<'_>) -> Option<SymbolId> {
    let (params, single_expr) = match cb.get_inner_expression() {
        Expression::ArrowFunctionExpression(a) => {
            let expr = match &a.body {
                ArrowFunctionBody::FunctionBody(b) => single_body_expr(&b.statements)?,
                other => other.as_expression()?,
            };
            (&a.params, expr)
        }
        Expression::FunctionExpression(f) => {
            let body = f.body.as_deref()?;
            (&f.params, single_body_expr(&body.statements)?)
        }
        _ => return None,
    };
    let mut param_syms = BTreeSet::new();
    for p in &params.items {
        collect_binding_syms(&p.pattern, &mut param_syms);
    }
    if param_syms.is_empty() {
        return None;
    }
    extract_projection_write_dst(sem, single_expr, &param_syms)
}

fn extract_for_of_dst(sem: &Semantic<'_>, left: &ForStatementLeft<'_>, body: &Statement<'_>) -> Option<SymbolId> {
    let mut param_syms = BTreeSet::new();
    if let ForStatementLeft::VariableDeclaration(v) = left {
        for d in &v.declarations {
            collect_binding_syms(&d.id, &mut param_syms);
        }
    }
    if param_syms.is_empty() {
        return None;
    }
    let expr = match body {
        Statement::BlockStatement(b) => single_body_expr(&b.body)?,
        Statement::ExpressionStatement(e) => &e.expression,
        _ => return None,
    };
    extract_projection_write_dst(sem, expr, &param_syms)
}

fn collect_binding_syms(pat: &BindingPattern<'_>, out: &mut BTreeSet<SymbolId>) {
    match pat {
        BindingPattern::BindingIdentifier(id) => {
            if let Some(sym) = id.symbol_id.get() {
                out.insert(sym);
            }
        }
        BindingPattern::ArrayPattern(a) => {
            for el in &a.elements {
                if let Some(pat) = el.as_binding_pattern() {
                    collect_binding_syms(pat, out);
                }
            }
        }
        BindingPattern::ObjectPattern(o) => {
            for p in &o.properties {
                collect_binding_syms(&p.value, out);
            }
        }
        BindingPattern::AssignmentPattern(a) => collect_binding_syms(&a.left, out),
    }
}

fn single_body_expr<'a>(stmts: &'a [Statement<'a>]) -> Option<&'a Expression<'a>> {
    if stmts.len() != 1 {
        return None;
    }
    match &stmts[0] {
        Statement::ExpressionStatement(e) => Some(&e.expression),
        Statement::ReturnStatement(r) => r.argument.as_ref(),
        _ => None,
    }
}

fn extract_projection_write_dst(sem: &Semantic<'_>, expr: &Expression<'_>, param_syms: &BTreeSet<SymbolId>) -> Option<SymbolId> {
    match expr.get_inner_expression() {
        Expression::CallExpression(c) => {
            let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression() else { return None };
            let method = m.property.name.as_str();
            if !matches!(method, "push" | "set" | "append" | "add") {
                return None;
            }
            let dst_sym = direct_ident_sym(sem, &m.object)?;
            let uses_param = c.arguments.iter().filter_map(Argument::as_expression).any(|a| expr_uses_any_sym(sem, a, param_syms));
            uses_param.then_some(dst_sym)
        }
        Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Assign => {
            let AssignmentTarget::ComputedMemberExpression(m) = &a.left else { return None };
            let dst_sym = direct_ident_sym(sem, &m.object)?;
            let uses_param = expr_uses_any_sym(sem, &m.expression, param_syms) && expr_uses_any_sym(sem, &a.right, param_syms);
            uses_param.then_some(dst_sym)
        }
        _ => None,
    }
}

fn expr_uses_any_sym(sem: &Semantic<'_>, expr: &Expression<'_>, syms: &BTreeSet<SymbolId>) -> bool {
    match expr.get_inner_expression() {
        Expression::Identifier(id) => {
            id.reference_id.get().and_then(|r| sem.scoping().get_reference(r).symbol_id()).is_some_and(|s| syms.contains(&s))
        }
        Expression::ArrayExpression(a) => a.elements.iter().filter_map(|e| e.as_expression()).any(|e| expr_uses_any_sym(sem, e, syms)),
        Expression::ObjectExpression(o) => o.properties.iter().any(|p| match p {
            ObjectPropertyKind::ObjectProperty(p) => expr_uses_any_sym(sem, &p.value, syms),
            ObjectPropertyKind::SpreadProperty(s) => expr_uses_any_sym(sem, &s.argument, syms),
            ObjectPropertyKind::MethodProperty(_) => false,
        }),
        Expression::StaticMemberExpression(m) => expr_uses_any_sym(sem, &m.object, syms),
        Expression::ComputedMemberExpression(m) => expr_uses_any_sym(sem, &m.object, syms) || expr_uses_any_sym(sem, &m.expression, syms),
        Expression::CallExpression(c) => {
            expr_uses_any_sym(sem, &c.callee, syms)
                || c.arguments.iter().filter_map(Argument::as_expression).any(|a| expr_uses_any_sym(sem, a, syms))
        }
        _ => false,
    }
}

fn direct_ident_sym(sem: &Semantic<'_>, expr: &Expression<'_>) -> Option<SymbolId> {
    let Expression::Identifier(id) = expr.get_inner_expression() else { return None };
    id.reference_id.get().and_then(|r| sem.scoping().get_reference(r).symbol_id())
}

// ============================================================================
// Path-Sensitive Mutation & Delivery Evaluation
// ============================================================================

#[derive(Clone, Debug)]
struct MutationRecord {
    top_stmt_idx: usize,
    span: OxcSpan,
    desc: String,
    key: Option<String>,
    is_clear_or_drain: bool,
    is_conditional: bool,
}

#[derive(Clone, Debug)]
struct FlowState {
    mutations: Vec<MutationRecord>,
    src_reassigned: bool,
    dst_carriers: BTreeSet<SymbolId>,
}

struct EvalCx<'a> {
    sem: &'a Semantic<'a>,
    text: &'a str,
    snap: &'a SnapshotInfo,
    aliases: &'a BTreeMap<SymbolId, TargetKey>,
    paired_or_compared: bool,
    stale_delivery: Option<StaleDelivery>,
}

#[derive(Clone, Debug)]
struct StaleDelivery {
    first_mutation: MutationRecord,
    last_mut_stmt_idx: usize,
    delivery_span: OxcSpan,
    delivery_top_stmt_idx: usize,
}

fn evaluate_snapshot<'a>(
    sem: &'a Semantic<'a>,
    text: &'a str,
    stmts: &'a [Statement<'a>],
    snap: &'a SnapshotInfo,
    aliases: &'a BTreeMap<SymbolId, TargetKey>,
    enclosing_fn_name: Option<&'a str>,
) -> Option<StaleSnapshot> {
    if snap.proj_stmt_idx + 1 >= stmts.len() {
        return None;
    }

    let mut eval = EvalCx { sem, text, snap, aliases, paired_or_compared: false, stale_delivery: None };

    let mut state = FlowState { mutations: Vec::new(), src_reassigned: false, dst_carriers: BTreeSet::new() };

    for (top_idx, stmt) in stmts.iter().enumerate().skip(snap.proj_stmt_idx + 1) {
        let completes = walk_stmt(&mut eval, stmt, &mut state, top_idx, false, false);
        if eval.paired_or_compared {
            return None;
        }
        if !completes {
            break;
        }
    }

    if eval.paired_or_compared {
        return None;
    }

    let delivery = eval.stale_delivery?;

    // Suppress intentional drain/flush/take-and-clear helpers (e.g. `function drain(s) { const copy = [...s]; s.clear(); return copy; }`).
    if delivery.first_mutation.is_clear_or_drain
        && !delivery.first_mutation.is_conditional
        && (is_backup_name(&snap.dst_name) || enclosing_fn_name.is_some_and(is_drain_fn_name))
    {
        return None;
    }

    let reorder = compute_safe_reorder(sem, text, stmts, snap, &delivery);

    Some(StaleSnapshot {
        dst_name: snap.dst_name.clone(),
        src_display: snap.src_display.clone(),
        finding_span: snap.finding_span,
        mutation_span: delivery.first_mutation.span,
        mutation_desc: delivery.first_mutation.desc,
        delivery_span: delivery.delivery_span,
        reorder,
    })
}

fn walk_stmt<'a>(
    eval: &mut EvalCx<'a>,
    stmt: &'a Statement<'a>,
    state: &mut FlowState,
    top_idx: usize,
    conditional: bool,
    in_catch: bool,
) -> bool {
    match stmt {
        Statement::BlockStatement(b) => {
            for s in &b.body {
                if !walk_stmt(eval, s, state, top_idx, conditional, in_catch) {
                    return false;
                }
            }
            true
        }
        Statement::IfStatement(i) => {
            inspect_expr_for_guards_and_mutations(eval, &i.test, state, top_idx, conditional, in_catch);
            let mut then_state = state.clone();
            let then_completes = walk_stmt(eval, &i.consequent, &mut then_state, top_idx, true, in_catch);
            let mut else_state = state.clone();
            let else_completes = match &i.alternate {
                Some(alt) => walk_stmt(eval, alt, &mut else_state, top_idx, true, in_catch),
                None => true,
            };
            merge_states(state, then_completes.then_some(then_state), else_completes.then_some(else_state));
            then_completes || else_completes
        }
        Statement::TryStatement(t) => {
            let mut try_state = state.clone();
            let mut try_completes = true;
            for s in &t.block.body {
                if !walk_stmt(eval, s, &mut try_state, top_idx, conditional, in_catch) {
                    try_completes = false;
                    break;
                }
            }
            let (catch_state, catch_completes) = if let Some(h) = &t.handler {
                let mut cs = state.clone();
                let mut cc = true;
                for s in &h.body.body {
                    if !walk_stmt(eval, s, &mut cs, top_idx, true, true) {
                        cc = false;
                        break;
                    }
                }
                (Some(cs), cc)
            } else {
                (None, false)
            };
            merge_states(state, try_completes.then_some(try_state), catch_completes.then_some(catch_state).flatten());
            let mut completes = try_completes || catch_completes;
            if let Some(fin) = &t.finalizer {
                for s in &fin.body {
                    if !walk_stmt(eval, s, state, top_idx, conditional, in_catch) {
                        completes = false;
                        break;
                    }
                }
            }
            completes
        }
        Statement::SwitchStatement(s) => {
            inspect_expr_for_guards_and_mutations(eval, &s.discriminant, state, top_idx, conditional, in_catch);
            let has_default = s.cases.iter().any(|c| c.test.is_none());
            let mut completing_states = Vec::new();
            if !has_default {
                completing_states.push(state.clone());
            }
            for case in &s.cases {
                let mut cs = state.clone();
                let mut case_completes = true;
                for st in &case.consequent {
                    match st {
                        Statement::BreakStatement(_) => break,
                        _ => {
                            if !walk_stmt(eval, st, &mut cs, top_idx, true, in_catch) {
                                case_completes = false;
                                break;
                            }
                        }
                    }
                }
                if case_completes {
                    completing_states.push(cs);
                }
            }
            if completing_states.is_empty() {
                return false;
            }
            let mut iter = completing_states.into_iter();
            if let Some(first) = iter.next() {
                *state = first;
                for other in iter {
                    merge_two_into(state, other);
                }
            }
            true
        }
        Statement::ForStatement(f) => {
            if let Some(test) = &f.test {
                inspect_expr_for_guards_and_mutations(eval, test, state, top_idx, true, in_catch);
            }
            let mut body_state = state.clone();
            let _ = walk_stmt(eval, &f.body, &mut body_state, top_idx, true, in_catch);
            merge_two_into(state, body_state);
            true
        }
        Statement::ForInStatement(f) => {
            let mut body_state = state.clone();
            let _ = walk_stmt(eval, &f.body, &mut body_state, top_idx, true, in_catch);
            merge_two_into(state, body_state);
            true
        }
        Statement::ForOfStatement(f) => {
            // Check if this is a recopy loop `for (const ... of src) dst.push(...)`.
            if is_recopy_for_of(eval, f) {
                state.mutations.clear();
                return true;
            }
            let mut body_state = state.clone();
            let _ = walk_stmt(eval, &f.body, &mut body_state, top_idx, true, in_catch);
            merge_two_into(state, body_state);
            true
        }
        Statement::WhileStatement(w) => {
            inspect_expr_for_guards_and_mutations(eval, &w.test, state, top_idx, true, in_catch);
            let mut body_state = state.clone();
            let _ = walk_stmt(eval, &w.body, &mut body_state, top_idx, true, in_catch);
            merge_two_into(state, body_state);
            true
        }
        Statement::DoWhileStatement(w) => {
            let _ = walk_stmt(eval, &w.body, state, top_idx, true, in_catch);
            inspect_expr_for_guards_and_mutations(eval, &w.test, state, top_idx, true, in_catch);
            true
        }
        Statement::LabeledStatement(l) => walk_stmt(eval, &l.body, state, top_idx, conditional, in_catch),
        Statement::ReturnStatement(r) => {
            if let Some(arg) = &r.argument {
                inspect_expr_for_guards_and_mutations(eval, arg, state, top_idx, conditional, in_catch);
                let refs_dst = expr_references_dst_or_carrier(eval, arg, state);
                let refs_src = expr_references_src(eval, arg);
                if refs_dst && refs_src {
                    eval.paired_or_compared = true;
                } else if refs_dst && !state.mutations.is_empty() {
                    if in_catch && is_backup_name(&eval.snap.dst_name) {
                        eval.paired_or_compared = true;
                    } else {
                        record_stale_delivery(eval, state, r.span, top_idx);
                    }
                }
            }
            false
        }
        Statement::ThrowStatement(t) => {
            inspect_expr_for_guards_and_mutations(eval, &t.argument, state, top_idx, conditional, in_catch);
            false
        }
        Statement::BreakStatement(_) | Statement::ContinueStatement(_) => false,
        Statement::VariableDeclaration(v) => {
            handle_var_decl(eval, v, state, top_idx, conditional, in_catch);
            true
        }
        Statement::ExpressionStatement(e) => {
            handle_expr_stmt(eval, &e.expression, state, top_idx, conditional, in_catch);
            true
        }
        _ => true,
    }
}

fn merge_states(out: &mut FlowState, a: Option<FlowState>, b: Option<FlowState>) {
    match (a, b) {
        (Some(sa), Some(sb)) => {
            *out = sa;
            merge_two_into(out, sb);
        }
        (Some(sa), None) => *out = sa,
        (None, Some(sb)) => *out = sb,
        (None, None) => {}
    }
}

fn merge_two_into(dst: &mut FlowState, other: FlowState) {
    for m in other.mutations {
        if !dst.mutations.iter().any(|e| e.span == m.span) {
            dst.mutations.push(m);
        }
    }
    dst.src_reassigned = dst.src_reassigned && other.src_reassigned;
    dst.dst_carriers.extend(other.dst_carriers);
}

fn record_stale_delivery(eval: &mut EvalCx<'_>, state: &FlowState, delivery_span: OxcSpan, delivery_top_stmt_idx: usize) {
    let Some(first) = state.mutations.first().cloned() else { return };
    let last_mut_stmt_idx = state.mutations.iter().map(|m| m.top_stmt_idx).max().unwrap_or(first.top_stmt_idx);
    match &mut eval.stale_delivery {
        None => {
            eval.stale_delivery = Some(StaleDelivery { first_mutation: first, last_mut_stmt_idx, delivery_span, delivery_top_stmt_idx });
        }
        Some(existing) => {
            // Keep the furthest mutation index reachable before delivery for reorder placement.
            if last_mut_stmt_idx > existing.last_mut_stmt_idx {
                existing.last_mut_stmt_idx = last_mut_stmt_idx;
            }
        }
    }
}

fn handle_var_decl<'a>(
    eval: &mut EvalCx<'a>,
    v: &'a VariableDeclaration<'a>,
    state: &mut FlowState,
    top_idx: usize,
    conditional: bool,
    in_catch: bool,
) {
    for d in &v.declarations {
        let Some(init) = &d.init else { continue };
        inspect_expr_for_guards_and_mutations(eval, init, state, top_idx, conditional, in_catch);
        let refs_dst = expr_references_dst_or_carrier(eval, init, state);
        let refs_src = expr_references_src(eval, init);
        if refs_dst && refs_src {
            eval.paired_or_compared = true;
            return;
        }
        if refs_dst
            && let BindingPattern::BindingIdentifier(id) = &d.id
            && let Some(sym) = id.symbol_id.get()
        {
            state.dst_carriers.insert(sym);
        }
    }
}

fn handle_expr_stmt<'a>(
    eval: &mut EvalCx<'a>,
    expr: &'a Expression<'a>,
    state: &mut FlowState,
    top_idx: usize,
    conditional: bool,
    in_catch: bool,
) {
    // 1. Check for recopy via `src.forEach((v, k) => dst.push(...))`
    if let Expression::CallExpression(call) = expr.get_inner_expression()
        && let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
        && m.property.name == "forEach"
        && call.arguments.len() == 1
        && canonical_key(eval.sem, &m.object, eval.aliases).as_ref() == Some(&eval.snap.src_key)
        && let Some(cb) = call.arguments[0].as_expression()
        && extract_foreach_dst(eval.sem, cb) == Some(eval.snap.dst_sym)
    {
        state.mutations.clear();
        return;
    }

    // 2. Check for `dst = <fresh value>` (reassignment / recopy of dst)
    if let Expression::AssignmentExpression(a) = expr.get_inner_expression()
        && a.operator == AssignmentOperator::Assign
        && let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
        && id.reference_id.get().and_then(|r| eval.sem.scoping().get_reference(r).symbol_id()) == Some(eval.snap.dst_sym)
    {
        if !expr_references_dst_or_carrier(eval, &a.right, state) {
            state.mutations.clear();
        }
        return;
    }

    // 3. Check for delivery by assigning `dst` to a non-local target (`res.headers = dst`, `ctx.out = dst`)
    if let Expression::AssignmentExpression(a) = expr.get_inner_expression()
        && a.operator == AssignmentOperator::Assign
        && expr_references_dst_or_carrier(eval, &a.right, state)
    {
        if expr_references_src(eval, &a.right) {
            eval.paired_or_compared = true;
            return;
        }
        if is_external_assignment_target(eval, &a.left) && !state.mutations.is_empty() && !is_backup_name(&eval.snap.dst_name) {
            record_stale_delivery(eval, state, a.span, top_idx);
            return;
        }
    }

    // 4. Inspect expression for guards, mirror updates, src reassignments, src mutations, and delivery calls
    inspect_expr_for_guards_and_mutations(eval, expr, state, top_idx, conditional, in_catch);
}

fn is_external_assignment_target(eval: &EvalCx<'_>, target: &AssignmentTarget<'_>) -> bool {
    match target {
        AssignmentTarget::StaticMemberExpression(m) => {
            if direct_ident_sym(eval.sem, &m.object) == Some(eval.snap.dst_sym) {
                return false;
            }
            if canonical_key(eval.sem, &m.object, eval.aliases).as_ref() == Some(&eval.snap.src_key) {
                return false;
            }
            true
        }
        AssignmentTarget::ComputedMemberExpression(m) => direct_ident_sym(eval.sem, &m.object) != Some(eval.snap.dst_sym),
        _ => false,
    }
}

fn is_recopy_for_of(eval: &EvalCx<'_>, fo: &oxc_ast::ast::ForOfStatement<'_>) -> bool {
    let (src_expr, _) = unwrap_iter_projection(&fo.right);
    canonical_key(eval.sem, src_expr, eval.aliases).as_ref() == Some(&eval.snap.src_key)
        && extract_for_of_dst(eval.sem, &fo.left, &fo.body) == Some(eval.snap.dst_sym)
}

fn inspect_expr_for_guards_and_mutations<'a>(
    eval: &mut EvalCx<'a>,
    expr: &'a Expression<'a>,
    state: &mut FlowState,
    top_idx: usize,
    conditional: bool,
    in_catch: bool,
) {
    let inner = expr.get_inner_expression();
    match inner {
        Expression::BinaryExpression(b) => {
            // Comparing `dst` with `src` (or lengths/sizes of both) signals intentional before/after comparison.
            if (expr_references_dst_or_carrier(eval, &b.left, state) && expr_references_src(eval, &b.right))
                || (expr_references_src(eval, &b.left) && expr_references_dst_or_carrier(eval, &b.right, state))
            {
                eval.paired_or_compared = true;
                return;
            }
            inspect_expr_for_guards_and_mutations(eval, &b.left, state, top_idx, conditional, in_catch);
            inspect_expr_for_guards_and_mutations(eval, &b.right, state, top_idx, conditional, in_catch);
        }
        Expression::LogicalExpression(l) => {
            inspect_expr_for_guards_and_mutations(eval, &l.left, state, top_idx, conditional, in_catch);
            let mut right_state = state.clone();
            inspect_expr_for_guards_and_mutations(eval, &l.right, &mut right_state, top_idx, true, in_catch);
            merge_two_into(state, right_state);
        }
        Expression::ConditionalExpression(c) => {
            inspect_expr_for_guards_and_mutations(eval, &c.test, state, top_idx, conditional, in_catch);
            let mut s1 = state.clone();
            inspect_expr_for_guards_and_mutations(eval, &c.consequent, &mut s1, top_idx, true, in_catch);
            let mut s2 = state.clone();
            inspect_expr_for_guards_and_mutations(eval, &c.alternate, &mut s2, top_idx, true, in_catch);
            merge_states(state, Some(s1), Some(s2));
        }
        Expression::SequenceExpression(seq) => {
            for e in &seq.expressions {
                inspect_expr_for_guards_and_mutations(eval, e, state, top_idx, conditional, in_catch);
            }
        }
        Expression::UnaryExpression(u) => {
            if u.operator == UnaryOperator::Delete {
                handle_delete_expr(eval, u, state, top_idx, conditional);
                return;
            }
            inspect_expr_for_guards_and_mutations(eval, &u.argument, state, top_idx, conditional, in_catch);
        }
        Expression::AssignmentExpression(a) => {
            inspect_expr_for_guards_and_mutations(eval, &a.right, state, top_idx, conditional, in_catch);
            handle_assignment_target(eval, a, state, top_idx, conditional);
        }
        Expression::CallExpression(c) => {
            handle_call_expr(eval, c, state, top_idx, conditional, in_catch);
        }
        Expression::ChainExpression(c) => {
            if let oxc_ast::ast::ChainElement::CallExpression(call) = &c.expression {
                handle_call_expr(eval, call, state, top_idx, conditional, in_catch);
            }
        }
        Expression::AwaitExpression(a) => {
            inspect_expr_for_guards_and_mutations(eval, &a.argument, state, top_idx, conditional, in_catch);
        }
        // Do NOT descend into deferred closures/callbacks when collecting synchronous mutations.
        Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_) => {}
        _ => {}
    }
}

fn handle_delete_expr(
    eval: &mut EvalCx<'_>,
    u: &oxc_ast::ast::UnaryExpression<'_>,
    state: &mut FlowState,
    top_idx: usize,
    conditional: bool,
) {
    let (obj, key) = match u.argument.get_inner_expression() {
        Expression::StaticMemberExpression(m) => (&m.object, Some(m.property.name.to_string())),
        Expression::ComputedMemberExpression(m) => (&m.object, static_key_text(eval.text, &m.expression)),
        _ => return,
    };
    if direct_ident_sym(eval.sem, obj) == Some(eval.snap.dst_sym) {
        cancel_mirror_mutation(eval, state, key.as_deref());
        return;
    }
    if !state.src_reassigned && canonical_key(eval.sem, obj, eval.aliases).as_ref() == Some(&eval.snap.src_key) {
        let norm_key = key.as_deref().map(|k| normalize_key(k, eval.snap.is_header_like));
        state.mutations.push(MutationRecord {
            top_stmt_idx: top_idx,
            span: u.span,
            desc: compact_text(u.span.source_text(eval.text)),
            key: norm_key,
            is_clear_or_drain: false,
            is_conditional: conditional,
        });
    }
}

fn handle_assignment_target(
    eval: &mut EvalCx<'_>,
    a: &oxc_ast::ast::AssignmentExpression<'_>,
    state: &mut FlowState,
    top_idx: usize,
    conditional: bool,
) {
    // Reassignment to `src` itself or any prefix of `src`'s canonical path invalidates tracking.
    if let Some(target_key) = assignment_target_key(eval.sem, &a.left, eval.aliases)
        && target_key.is_prefix_of(&eval.snap.src_key)
    {
        state.src_reassigned = true;
        return;
    }
    if let Some(src_sym) = eval.snap.src_expr_sym
        && let AssignmentTarget::AssignmentTargetIdentifier(id) = &a.left
        && id.reference_id.get().and_then(|r| eval.sem.scoping().get_reference(r).symbol_id()) == Some(src_sym)
    {
        state.src_reassigned = true;
        return;
    }

    // Property assignment on `dst` (mirror update) or `src` (plain object mutation).
    let (obj, key) = match &a.left {
        AssignmentTarget::StaticMemberExpression(m) => (&m.object, Some(m.property.name.to_string())),
        AssignmentTarget::ComputedMemberExpression(m) => (&m.object, static_key_text(eval.text, &m.expression)),
        _ => return,
    };

    if direct_ident_sym(eval.sem, obj) == Some(eval.snap.dst_sym) {
        cancel_mirror_mutation(eval, state, key.as_deref());
        return;
    }

    if !state.src_reassigned && canonical_key(eval.sem, obj, eval.aliases).as_ref() == Some(&eval.snap.src_key) {
        if let Some(k) = &key
            && eval.snap.overridden_keys.contains(k)
        {
            return;
        }
        let is_clear_or_drain =
            key.as_deref() == Some("length") && matches!(a.right.get_inner_expression(), Expression::NumericLiteral(n) if n.value == 0.0);
        let norm_key = key.as_deref().map(|k| normalize_key(k, eval.snap.is_header_like));
        state.mutations.push(MutationRecord {
            top_stmt_idx: top_idx,
            span: a.span,
            desc: compact_text(a.span.source_text(eval.text)),
            key: norm_key,
            is_clear_or_drain,
            is_conditional: conditional,
        });
    }
}

fn handle_call_expr<'a>(
    eval: &mut EvalCx<'a>,
    call: &'a CallExpression<'a>,
    state: &mut FlowState,
    top_idx: usize,
    conditional: bool,
    in_catch: bool,
) {
    // 1. Check comparison / assertion / rollback / paired calls:
    //    `expect(dst)`, `diff(dst, src)`, `restore(backup)`, etc.
    let callee_name = super::callee_name(&call.callee);
    let any_arg_dst = call.arguments.iter().filter_map(Argument::as_expression).any(|a| expr_references_dst_or_carrier(eval, a, state));
    let any_arg_src = call.arguments.iter().filter_map(Argument::as_expression).any(|a| expr_references_src(eval, a));

    if any_arg_dst && any_arg_src {
        eval.paired_or_compared = true;
        return;
    }

    if any_arg_dst {
        if callee_name.is_some_and(is_comparison_or_assertion_callee) {
            eval.paired_or_compared = true;
            return;
        }
        if (in_catch || is_backup_name(&eval.snap.dst_name)) && callee_name.is_some_and(is_rollback_or_compare_callee) {
            eval.paired_or_compared = true;
            return;
        }
        // Check delivery via response/send/resolve callback (only when NOT a backup/comparison/logging call).
        if !state.mutations.is_empty()
            && !in_catch
            && !is_backup_name(&eval.snap.dst_name)
            && callee_name.is_some_and(is_delivery_sink_callee)
        {
            record_stale_delivery(eval, state, call.span, top_idx);
        }
    }

    // 2. Check `Object.assign(src, ...)` / `Object.assign(dst, ...)`
    if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
        && let Expression::Identifier(obj) = m.object.get_inner_expression()
        && obj.name == "Object"
        && m.property.name == "assign"
        && call.arguments.len() >= 2
        && let Some(target_expr) = call.arguments[0].as_expression()
    {
        if !state.src_reassigned && canonical_key(eval.sem, target_expr, eval.aliases).as_ref() == Some(&eval.snap.src_key) {
            state.mutations.push(MutationRecord {
                top_stmt_idx: top_idx,
                span: call.span,
                desc: compact_text(call.span.source_text(eval.text)),
                key: None,
                is_clear_or_drain: false,
                is_conditional: conditional,
            });
            return;
        }
        if direct_ident_sym(eval.sem, target_expr) == Some(eval.snap.dst_sym) {
            state.mutations.clear();
            return;
        }
    }

    // 3. Check method calls on `dst` (mirror mutation) or `src` (container mutation)
    if let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() {
        let method = m.property.name.as_str();

        // Mirror mutation on `dst`
        if direct_ident_sym(eval.sem, &m.object) == Some(eval.snap.dst_sym)
            && let Some(mirror_key) = extract_mirror_call_key(eval.text, method, &call.arguments)
        {
            cancel_mirror_mutation(eval, state, mirror_key.as_deref());
            return;
        }

        // Mutation on `src`
        if !state.src_reassigned
            && canonical_key(eval.sem, &m.object, eval.aliases).as_ref() == Some(&eval.snap.src_key)
            && is_mutating_method(method, eval.snap.src_kind)
        {
            let raw_key = call.arguments.first().and_then(Argument::as_expression).and_then(|e| static_key_text(eval.text, e));
            let norm_key = raw_key.as_deref().map(|k| normalize_key(k, eval.snap.is_header_like));
            let is_clear_or_drain = method == "clear"
                || (method == "splice"
                    && call.arguments.len() == 1
                    && matches!(
                        call.arguments[0].as_expression().map(Expression::get_inner_expression),
                        Some(Expression::NumericLiteral(n)) if n.value == 0.0
                    ));
            state.mutations.push(MutationRecord {
                top_stmt_idx: top_idx,
                span: call.span,
                desc: compact_text(call.span.source_text(eval.text)),
                key: norm_key,
                is_clear_or_drain,
                is_conditional: conditional,
            });
            return;
        }

        // Synchronous higher-order iteration on another collection (e.g. `items.forEach(x => src.set(...))`)
        if matches!(method, "forEach" | "map" | "filter" | "some" | "every" | "flatMap")
            && let Some(cb) = call.arguments.first().and_then(Argument::as_expression)
        {
            inspect_sync_callback(eval, cb, state, top_idx, in_catch);
            return;
        }
    }

    // Recurse into non-callback call arguments (e.g. `foo(src.set('a', '1'))` or nested calls).
    inspect_expr_for_guards_and_mutations(eval, &call.callee, state, top_idx, conditional, in_catch);
    for arg in &call.arguments {
        if let Some(e) = arg.as_expression() {
            inspect_expr_for_guards_and_mutations(eval, e, state, top_idx, conditional, in_catch);
        }
    }
}

fn inspect_sync_callback<'a>(eval: &mut EvalCx<'a>, cb: &'a Expression<'a>, state: &mut FlowState, top_idx: usize, in_catch: bool) {
    let mut cb_state = state.clone();
    match cb.get_inner_expression() {
        Expression::ArrowFunctionExpression(a) => match &a.body {
            ArrowFunctionBody::FunctionBody(b) => {
                for s in &b.statements {
                    if !walk_stmt(eval, s, &mut cb_state, top_idx, true, in_catch) {
                        break;
                    }
                }
            }
            other => {
                if let Some(e) = other.as_expression() {
                    inspect_expr_for_guards_and_mutations(eval, e, &mut cb_state, top_idx, true, in_catch);
                }
            }
        },
        Expression::FunctionExpression(f) => {
            if let Some(b) = &f.body {
                for s in &b.statements {
                    if !walk_stmt(eval, s, &mut cb_state, top_idx, true, in_catch) {
                        break;
                    }
                }
            }
        }
        _ => return,
    }
    merge_two_into(state, cb_state);
}

fn is_mutating_method(method: &str, kind: ContainerKind) -> bool {
    match kind {
        ContainerKind::Headers => matches!(method, "set" | "append" | "delete"),
        ContainerKind::Map => matches!(method, "set" | "delete" | "clear"),
        ContainerKind::Set => matches!(method, "add" | "delete" | "clear"),
        ContainerKind::Array => matches!(method, "push" | "pop" | "splice" | "shift" | "unshift" | "sort" | "reverse" | "fill"),
        ContainerKind::Object => false,
        ContainerKind::Unknown => {
            matches!(method, "set" | "append" | "delete" | "clear" | "add" | "push" | "pop" | "splice" | "shift" | "unshift")
        }
    }
}

/// Returns `Some(key)` when `dst.<method>(args)` is a mutating mirror operation on `dst`.
fn extract_mirror_call_key(text: &str, method: &str, args: &[Argument<'_>]) -> Option<Option<String>> {
    match method {
        "set" | "append" | "delete" | "add" => {
            let key = args.first().and_then(Argument::as_expression).and_then(|e| static_key_text(text, e));
            Some(key)
        }
        "push" | "unshift" => {
            // `dst.push([k, v])` mirrors `src.set(k, v)` / `src.append(k, v)`,
            // and `dst.push(v)` mirrors `src.push(v)` / `src.add(v)`.
            if let Some(first) = args.first().and_then(Argument::as_expression) {
                if let Expression::ArrayExpression(arr) = first.get_inner_expression()
                    && let Some(first_el) = arr.elements.first().and_then(|e| e.as_expression())
                {
                    return Some(static_key_text(text, first_el));
                }
                return Some(static_key_text(text, first));
            }
            Some(None)
        }
        "pop" | "shift" | "splice" | "clear" => Some(None),
        _ => None,
    }
}

fn cancel_mirror_mutation(eval: &EvalCx<'_>, state: &mut FlowState, raw_key: Option<&str>) {
    match raw_key {
        Some(k) => {
            let norm = normalize_key(k, eval.snap.is_header_like);
            state.mutations.retain(|m| m.key.as_deref() != Some(norm.as_str()));
        }
        None => {
            // Unkeyed mirror mutation (e.g. `dst.pop()` / `dst.clear()`): conservatively drop the latest unkeyed or matching mutation.
            state.mutations.pop();
        }
    }
}

fn static_key_text(text: &str, expr: &Expression<'_>) -> Option<String> {
    match expr.get_inner_expression() {
        Expression::StringLiteral(s) => s.value.as_str().map(str::to_string),
        Expression::TemplateLiteral(t) if t.expressions.is_empty() => t.quasis.first().map(|q| q.value.raw.to_string()),
        Expression::NumericLiteral(n) => Some(n.raw.as_ref().map_or_else(|| n.value.to_string(), |r| r.to_string())),
        Expression::Identifier(id) => Some(id.name.to_string()),
        other => {
            let s = other.span().source_text(text).trim();
            (!s.is_empty() && s.len() <= 40).then(|| s.to_string())
        }
    }
}

fn normalize_key(key: &str, case_fold: bool) -> String {
    if case_fold { key.to_ascii_lowercase() } else { key.to_string() }
}

fn assignment_target_key(sem: &Semantic<'_>, target: &AssignmentTarget<'_>, aliases: &BTreeMap<SymbolId, TargetKey>) -> Option<TargetKey> {
    match target {
        AssignmentTarget::AssignmentTargetIdentifier(id) => {
            let sym = id.reference_id.get().and_then(|r| sem.scoping().get_reference(r).symbol_id())?;
            Some(aliases.get(&sym).cloned().unwrap_or(TargetKey { root: Root::Sym(sym), props: Vec::new() }))
        }
        AssignmentTarget::StaticMemberExpression(m) => {
            let mut base = canonical_key(sem, &m.object, aliases)?;
            base.props.push(m.property.name.to_string());
            Some(base)
        }
        AssignmentTarget::ComputedMemberExpression(m) => {
            let Expression::StringLiteral(s) = m.expression.get_inner_expression() else { return None };
            let mut base = canonical_key(sem, &m.object, aliases)?;
            base.props.push(s.value.as_str()?.to_string());
            Some(base)
        }
        _ => None,
    }
}

fn expr_references_dst_or_carrier(eval: &EvalCx<'_>, expr: &Expression<'_>, state: &FlowState) -> bool {
    let span = expr.span();
    let scoping = eval.sem.scoping();
    let nodes = eval.sem.nodes();
    let has_sym = |sym: SymbolId| {
        scoping.get_resolved_references(sym).any(|r| {
            let s = nodes.kind(r.node_id()).span();
            span.contains_inclusive(s)
        })
    };
    has_sym(eval.snap.dst_sym) || state.dst_carriers.iter().any(|&c| has_sym(c))
}

fn expr_references_src(eval: &EvalCx<'_>, expr: &Expression<'_>) -> bool {
    let inner = expr.get_inner_expression();
    if canonical_key(eval.sem, inner, eval.aliases).as_ref() == Some(&eval.snap.src_key) {
        return true;
    }
    match inner {
        Expression::ObjectExpression(o) => o.properties.iter().any(|p| match p {
            ObjectPropertyKind::ObjectProperty(p) => expr_references_src(eval, &p.value),
            ObjectPropertyKind::SpreadProperty(s) => expr_references_src(eval, &s.argument),
            ObjectPropertyKind::MethodProperty(_) => false,
        }),
        Expression::ArrayExpression(a) => a.elements.iter().any(|e| match e {
            ArrayExpressionElement::SpreadElement(s) => expr_references_src(eval, &s.argument),
            other => other.as_expression().is_some_and(|e| expr_references_src(eval, e)),
        }),
        Expression::CallExpression(c) => {
            expr_references_src(eval, &c.callee)
                || c.arguments.iter().filter_map(Argument::as_expression).any(|a| expr_references_src(eval, a))
        }
        Expression::NewExpression(n) => n.arguments.iter().filter_map(Argument::as_expression).any(|a| expr_references_src(eval, a)),
        Expression::StaticMemberExpression(m) => expr_references_src(eval, &m.object),
        Expression::ComputedMemberExpression(m) => expr_references_src(eval, &m.object) || expr_references_src(eval, &m.expression),
        Expression::BinaryExpression(b) => expr_references_src(eval, &b.left) || expr_references_src(eval, &b.right),
        Expression::ConditionalExpression(c) => expr_references_src(eval, &c.consequent) || expr_references_src(eval, &c.alternate),
        Expression::LogicalExpression(l) => expr_references_src(eval, &l.left) || expr_references_src(eval, &l.right),
        Expression::AwaitExpression(a) => expr_references_src(eval, &a.argument),
        _ => false,
    }
}

// ============================================================================
// Auto-Reorder Safety Proof
// ============================================================================

fn compute_safe_reorder(
    sem: &Semantic<'_>,
    text: &str,
    stmts: &[Statement<'_>],
    snap: &SnapshotInfo,
    delivery: &StaleDelivery,
) -> Option<ReorderPlan> {
    if !snap.pure_projection {
        return None;
    }

    // Choose which statement(s) to move:
    // - Single-statement snapshot (`const out = Array.from(src)`): move `proj_stmt_idx` (must be single declarator).
    // - Two-statement adjacent (`const out = []; src.forEach(...)`): move both `decl_stmt_idx..=proj_stmt_idx`.
    // - Two-statement separated (`const out = []; const h = ...; h.forEach(...)`): move only `proj_stmt_idx`.
    let (move_start_idx, move_end_idx) = if snap.decl_stmt_idx == snap.proj_stmt_idx {
        if !snap.single_declarator {
            return None;
        }
        (snap.proj_stmt_idx, snap.proj_stmt_idx)
    } else if snap.decl_stmt_idx + 1 == snap.proj_stmt_idx && snap.single_declarator {
        (snap.decl_stmt_idx, snap.proj_stmt_idx)
    } else {
        // Ensure `dst` is NOT touched between `decl_stmt_idx` and `proj_stmt_idx` (would mean `dst` escaped or was pre-populated).
        let gap_start = stmts[snap.decl_stmt_idx].span().end;
        let gap_end = stmts[snap.proj_stmt_idx].span().start;
        if symbol_referenced_in_range(sem, snap.dst_sym, gap_start, gap_end) {
            return None;
        }
        (snap.proj_stmt_idx, snap.proj_stmt_idx)
    };

    let last_mut_idx = delivery.last_mut_stmt_idx;
    if last_mut_idx <= move_end_idx || last_mut_idx >= stmts.len() {
        return None;
    }
    // If delivery already happens inside or before `last_mut_idx`, we cannot move past it.
    if delivery.delivery_top_stmt_idx <= last_mut_idx {
        return None;
    }

    let moved_start = stmts[move_start_idx].span().start;
    let moved_end = stmts[move_end_idx].span().end;
    let intervening_start = stmts[move_end_idx + 1].span().start;
    let last_mut_end = stmts[last_mut_idx].span().end;

    // Safety Proof 1: `dst` is NOT read, passed to any call, mutated, captured in any callback,
    // or tested in any condition anywhere in `intervening` (`[intervening_start, last_mut_end]`).
    if symbol_referenced_in_range(sem, snap.dst_sym, intervening_start, last_mut_end) {
        return None;
    }

    // Safety Proof 2: Moving past `intervening` does not cross a `throw` (or a `return` returning `dst`,
    // already blocked by Proof 1; also reject any unconditional exit or `throw` in `intervening`).
    for stmt in &stmts[move_end_idx + 1..=last_mut_idx] {
        if stmt_contains_throw(stmt) {
            return None;
        }
    }

    // Safety Proof 3: `src` itself (and any prefix of `src`'s member chain or alias) is NOT reassigned
    // in `intervening`, and NO variable read inside `moved` is reassigned in `intervening`.
    let moved_free_syms = collect_free_read_symbols(sem, moved_start, moved_end, snap.dst_sym);
    for sym in &moved_free_syms {
        if symbol_written_in_range(sem, *sym, intervening_start, last_mut_end) {
            return None;
        }
    }
    if let Root::Sym(src_root) = snap.src_key.root
        && symbol_written_in_range(sem, src_root, intervening_start, last_mut_end)
    {
        return None;
    }
    if let Some(alias_sym) = snap.src_expr_sym
        && symbol_written_in_range(sem, alias_sym, intervening_start, last_mut_end)
    {
        return None;
    }
    if !snap.src_key.props.is_empty() && member_prefix_reassigned_in_stmts(sem, &stmts[move_end_idx + 1..=last_mut_idx], &snap.src_key) {
        return None;
    }

    let next_stmt_start = stmts.get(last_mut_idx + 1).map(|s| s.span().start);
    let _ = text;
    Some(ReorderPlan { move_start: moved_start, move_end: moved_end, intervening_start, last_mut_end, next_stmt_start })
}

fn symbol_referenced_in_range(sem: &Semantic<'_>, sym: SymbolId, start: u32, end: u32) -> bool {
    let nodes = sem.nodes();
    sem.scoping().get_resolved_references(sym).any(|r| {
        let sp = nodes.kind(r.node_id()).span();
        sp.start >= start && sp.end <= end
    })
}

fn symbol_written_in_range(sem: &Semantic<'_>, sym: SymbolId, start: u32, end: u32) -> bool {
    let nodes = sem.nodes();
    sem.scoping().get_resolved_references(sym).any(|r| {
        if !r.is_write() {
            return false;
        }
        let sp = nodes.kind(r.node_id()).span();
        sp.start >= start && sp.end <= end
    })
}

fn collect_free_read_symbols(sem: &Semantic<'_>, start: u32, end: u32, dst_sym: SymbolId) -> BTreeSet<SymbolId> {
    let mut out = BTreeSet::new();
    let scoping = sem.scoping();
    let nodes = sem.nodes();
    for node in nodes.iter() {
        let sp = node.kind().span();
        if sp.start < start || sp.end > end {
            continue;
        }
        if let AstKind::IdentifierReference(id) = node.kind()
            && let Some(ref_id) = id.reference_id.get()
            && let Some(sym) = scoping.get_reference(ref_id).symbol_id()
            && sym != dst_sym
        {
            let decl_span = nodes.kind(scoping.symbol_declaration(sym)).span();
            // Skip callback parameters / locals declared inside the moved statements themselves.
            if decl_span.start < start || decl_span.end > end {
                out.insert(sym);
            }
        }
    }
    out
}

fn stmt_contains_throw(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ThrowStatement(_) => true,
        Statement::BlockStatement(b) => b.body.iter().any(stmt_contains_throw),
        Statement::IfStatement(i) => stmt_contains_throw(&i.consequent) || i.alternate.as_ref().is_some_and(stmt_contains_throw),
        Statement::TryStatement(t) => {
            t.block.body.iter().any(stmt_contains_throw)
                || t.handler.as_ref().is_some_and(|h| h.body.body.iter().any(stmt_contains_throw))
                || t.finalizer.as_ref().is_some_and(|f| f.body.iter().any(stmt_contains_throw))
        }
        Statement::SwitchStatement(s) => s.cases.iter().any(|c| c.consequent.iter().any(stmt_contains_throw)),
        Statement::ForStatement(f) => stmt_contains_throw(&f.body),
        Statement::ForInStatement(f) => stmt_contains_throw(&f.body),
        Statement::ForOfStatement(f) => stmt_contains_throw(&f.body),
        Statement::WhileStatement(w) => stmt_contains_throw(&w.body),
        Statement::DoWhileStatement(w) => stmt_contains_throw(&w.body),
        Statement::LabeledStatement(l) => stmt_contains_throw(&l.body),
        _ => false,
    }
}

fn member_prefix_reassigned_in_stmts(sem: &Semantic<'_>, stmts: &[Statement<'_>], src_key: &TargetKey) -> bool {
    let empty = BTreeMap::new();
    let Some(first) = stmts.first() else { return false };
    let Some(last) = stmts.last() else { return false };
    let start = first.span().start;
    let end = last.span().end;
    sem.nodes().iter().any(|n| {
        let sp = n.kind().span();
        if sp.start < start || sp.end > end {
            return false;
        }
        match n.kind() {
            AstKind::AssignmentExpression(a) => assignment_target_key(sem, &a.left, &empty).is_some_and(|k| k.is_prefix_of(src_key)),
            AstKind::UpdateExpression(u) => match &u.argument {
                SimpleAssignmentTarget::StaticMemberExpression(m) => canonical_key(sem, &m.object, &empty)
                    .map(|mut k| {
                        k.props.push(m.property.name.to_string());
                        k
                    })
                    .is_some_and(|k| k.is_prefix_of(src_key)),
                _ => false,
            },
            _ => false,
        }
    })
}

// ============================================================================
// Small Naming & Text Helpers
// ============================================================================

fn prop_key_name<'a>(key: &PropertyKey<'a>) -> Option<&'a str> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str()),
        PropertyKey::StaticStringLiteral(s) => s.value.as_str(),
        _ => None,
    }
}

fn looks_header_like(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    lower.contains("header") || lower.contains("hdr")
}

fn is_backup_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    const PREFIXES: &[&str] = &["before", "prev", "initial", "old", "orig", "snapshot", "backup", "saved"];
    PREFIXES.iter().any(|p| lower.starts_with(p))
}

fn is_drain_fn_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    const PREFIXES: &[&str] = &["drain", "flush", "take", "consume", "pop", "steal", "dequeue"];
    PREFIXES.iter().any(|p| lower.starts_with(p))
}

fn is_comparison_or_assertion_callee(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    matches!(lower.as_str(), "expect" | "assert" | "diff" | "compare" | "equal" | "equals" | "isequal" | "deepequal" | "strictequal")
        || lower.starts_with("assert")
        || lower.starts_with("expect")
        || lower.starts_with("diff")
}

fn is_rollback_or_compare_callee(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    is_comparison_or_assertion_callee(name)
        || matches!(lower.as_str(), "restore" | "rollback" | "revert" | "undo" | "reset")
        || lower.starts_with("restore")
        || lower.starts_with("rollback")
        || lower.starts_with("revert")
}

fn is_delivery_sink_callee(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    matches!(lower.as_str(), "send" | "resolve" | "writehead" | "respond" | "deliver" | "reply" | "emit")
}

fn compact_text(raw: &str) -> String {
    let single: String = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if single.len() > 64 {
        let mut end = 61;
        while !single.is_char_boundary(end) {
            end -= 1;
        }
        format!("{}...", &single[..end])
    } else {
        single
    }
}
