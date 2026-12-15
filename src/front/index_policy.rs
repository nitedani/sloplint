//! Front-end Oxc extractor for locally implemented decimal-key and canonical ECMAScript
//! array-index recognizers (`divergent-index-policy`).

use super::extract::ImportBindings;
use super::local::{Cx, LineIndex};
use crate::model::{FileKind, IndexCallerContract, IndexPolicyFacts, IndexPolicyKind, IndexPolicySite};
use oxc_ast::AstKind;
use oxc_ast::ast::{
    BinaryOperator, Declaration, ExportDefaultDeclarationKind, Expression, LogicalOperator, ModuleExportName, Program as AstProgram,
    Statement, TSType, UnaryOperator, VariableDeclarationKind,
};
use oxc_semantic::{NodeId, Semantic, SymbolId};
use oxc_span::GetSpan;
use std::collections::{BTreeMap, BTreeSet};

const MAX_CONST_EVAL_DEPTH: usize = 6;

struct PrivateDecimalRegex {
    name: String,
    policy: IndexPolicyKind,
    stmt_span: (u32, u32),
    use_count: usize,
}

struct MatchedTest {
    policy: IndexPolicyKind,
    arg_name: String,
    arg_sym: SymbolId,
    call_span: (u32, u32),
    decl_stmt_span: Option<(u32, u32)>,
    decl_name: Option<String>,
}

pub fn extract(cx: &Cx, bindings: &ImportBindings) -> IndexPolicyFacts {
    if cx.kind != FileKind::Source {
        return IndexPolicyFacts::default();
    }
    let ast = cx.semantic.nodes().program();
    let has_reflection_hazard = detect_reflection_hazard(cx.semantic);
    let sites = if has_reflection_hazard { Vec::new() } else { extract_sites_from_ast(ast, cx.semantic, cx.text()) };
    IndexPolicyFacts { sites, namespace_enumerated_imports: collect_enumerated_namespaces(cx, bindings), has_reflection_hazard }
}

/// Extract all locally implemented decimal-key / canonical array-index sites from a parsed AST.
/// Used both during normal file extraction and by the independent verifier on original caller bytes.
pub(crate) fn extract_sites_from_ast(ast: &AstProgram<'_>, semantic: &Semantic<'_>, source: &str) -> Vec<IndexPolicySite> {
    if detect_reflection_hazard(semantic) {
        return Vec::new();
    }
    let line_index = LineIndex::new(source);
    let exported_syms = collect_exported_symbols(ast, semantic);
    let private_regexes = collect_private_decimal_regexes(ast, semantic, &exported_syms);
    let idx_from_key = collect_numeric_index_bindings(semantic);
    let string_annotated_syms = collect_string_annotated_symbols(semantic);

    let mut sites: Vec<IndexPolicySite> = Vec::new();
    let mut consumed_test_spans: BTreeSet<(u32, u32)> = BTreeSet::new();

    // Pass A: `DecodeNumberOrKey` — `re.test(x) ? Number(x) : x` (or negated `!re.test(x) ? x : Number(x)`).
    for node in semantic.nodes().iter() {
        let AstKind::ConditionalExpression(cond) = node.kind() else { continue };
        let Some((matched, negated)) = match_decode_conditional(cond, semantic, &private_regexes) else {
            continue;
        };
        if consumed_test_spans.insert(matched.call_span) {
            sites.push(IndexPolicySite {
                span: line_index.span(cond.span.start, cond.span.end),
                policy: matched.policy,
                contract: IndexCallerContract::DecodeNumberOrKey,
                arg_name: matched.arg_name,
                decision_span: (cond.span.start, cond.span.end),
                return_expr_span: None,
                decl_stmt_span: matched.decl_stmt_span,
                decl_name: matched.decl_name,
                needs_string_guard: false,
                negated_conditional: negated,
            });
        }
    }

    // Pass B: `ParseNumberOrThrow` — `if (!re.test(x)) { throw ... } return Number(x)`.
    for node in semantic.nodes().iter() {
        let stmts: &[Statement<'_>] = match node.kind() {
            AstKind::BlockStatement(b) => &b.body,
            AstKind::FunctionBody(b) => &b.statements,
            _ => continue,
        };
        for pair in stmts.windows(2) {
            let Statement::IfStatement(if_stmt) = &pair[0] else { continue };
            let Statement::ReturnStatement(ret_stmt) = &pair[1] else { continue };
            if if_stmt.alternate.is_some() || !stmt_always_throws(&if_stmt.consequent) {
                continue;
            }
            let Some(matched) = match_negated_decimal_test(&if_stmt.test, semantic, &private_regexes) else {
                continue;
            };
            let Some(ret_arg) = ret_stmt.argument.as_ref() else { continue };
            if !is_global_number_call_on_sym(ret_arg, matched.arg_sym, semantic) {
                continue;
            }
            let Some(rparen_end) = find_if_header_end(source, if_stmt.test.span().end, if_stmt.consequent.span().start) else {
                continue;
            };
            if consumed_test_spans.insert(matched.call_span) {
                let ret_sp = ret_arg.span();
                sites.push(IndexPolicySite {
                    span: line_index.span(if_stmt.span.start, rparen_end),
                    policy: matched.policy,
                    contract: IndexCallerContract::ParseNumberOrThrow,
                    arg_name: matched.arg_name,
                    decision_span: (if_stmt.span.start, rparen_end),
                    return_expr_span: Some((ret_sp.start, ret_sp.end)),
                    decl_stmt_span: matched.decl_stmt_span,
                    decl_name: matched.decl_name,
                    needs_string_guard: false,
                    negated_conditional: false,
                });
            }
        }
    }

    // Pass C: `BoolCheckWithParseInt` — remaining `re.test(x)` sites with adjacent numeric/array sink evidence.
    for node in semantic.nodes().iter() {
        let AstKind::CallExpression(call) = node.kind() else { continue };
        let Some(matched) = match_decimal_test_call(call, semantic, &private_regexes) else {
            continue;
        };
        if consumed_test_spans.contains(&matched.call_span) {
            continue;
        }
        if !has_adjacent_numeric_or_array_sink(semantic, node.id()) {
            continue;
        }
        if consumed_test_spans.insert(matched.call_span) {
            sites.push(IndexPolicySite {
                span: line_index.span(call.span.start, call.span.end),
                policy: matched.policy,
                contract: IndexCallerContract::BoolCheckWithParseInt,
                arg_name: matched.arg_name,
                decision_span: matched.call_span,
                return_expr_span: None,
                decl_stmt_span: matched.decl_stmt_span,
                decl_name: matched.decl_name,
                needs_string_guard: false,
                negated_conditional: false,
            });
        }
    }

    // Pass D: `CanonicalIndexBranch` — `String(i) === k && Number.isInteger(i) && i >= 0 && i < 0xFFFFFFFF`
    // (any conjunct order, with `< 4294967295` / `< 2 ** 32 - 1` / `<= 4294967294`) + array sink evidence.
    for node in semantic.nodes().iter() {
        let AstKind::LogicalExpression(log) = node.kind() else { continue };
        if log.operator != LogicalOperator::And {
            continue;
        }
        let parent = semantic.nodes().parent_node(node.id());
        if matches!(parent.kind(), AstKind::LogicalExpression(p) if p.operator == LogicalOperator::And) {
            continue;
        }
        let Some((key_sym, key_name, decision_span)) = match_canonical_array_index_chain(log, semantic, &idx_from_key) else {
            continue;
        };
        if !has_adjacent_array_sink(semantic, node.id()) {
            continue;
        }
        let needs_string_guard =
            !string_annotated_syms.contains(&key_sym) || enclosing_checks_typeof_non_string(semantic, node.id(), key_sym);
        sites.push(IndexPolicySite {
            span: line_index.span(decision_span.0, decision_span.1),
            policy: IndexPolicyKind::CanonicalArrayIndex,
            contract: IndexCallerContract::CanonicalIndexBranch,
            arg_name: key_name,
            decision_span,
            return_expr_span: None,
            decl_stmt_span: None,
            decl_name: None,
            needs_string_guard,
            negated_conditional: false,
        });
    }

    // Only keep `decl_stmt_span` removable when EVERY reference to that private const was extracted.
    let mut extracted_by_decl: BTreeMap<(u32, u32), usize> = BTreeMap::new();
    for s in &sites {
        if let Some(sp) = s.decl_stmt_span {
            *extracted_by_decl.entry(sp).or_default() += 1;
        }
    }
    let expected_by_decl: BTreeMap<(u32, u32), usize> = private_regexes.values().map(|r| (r.stmt_span, r.use_count)).collect();
    for s in &mut sites {
        if let Some(sp) = s.decl_stmt_span
            && expected_by_decl.get(&sp).copied() != extracted_by_decl.get(&sp).copied()
        {
            s.decl_stmt_span = None;
        }
    }

    sites.sort_by_key(|s| (s.decision_span.0, s.decision_span.1));
    sites
}

fn collect_exported_symbols(ast: &AstProgram<'_>, semantic: &Semantic<'_>) -> BTreeSet<SymbolId> {
    let mut exported = BTreeSet::new();
    let scoping = semantic.scoping();
    for stmt in &ast.body {
        match stmt {
            Statement::ExportDeclaration(exp) => {
                if let Declaration::VariableDeclaration(v) = &exp.declaration {
                    for d in &v.declarations {
                        if let Some(bid) = d.id.get_binding_identifier()
                            && let Some(sym) = bid.symbol_id.get()
                        {
                            exported.insert(sym);
                        }
                    }
                }
            }
            Statement::ExportNamedDeclaration(exp) => {
                for spec in &exp.specifiers {
                    if let ModuleExportName::IdentifierReference(id) = &spec.local
                        && let Some(rid) = id.reference_id.get()
                        && let Some(sym) = scoping.get_reference(rid).symbol_id()
                    {
                        exported.insert(sym);
                    }
                }
            }
            Statement::ExportDefaultDeclaration(exp) => {
                if let ExportDefaultDeclarationKind::Identifier(id) = &exp.declaration
                    && let Some(rid) = id.reference_id.get()
                    && let Some(sym) = scoping.get_reference(rid).symbol_id()
                {
                    exported.insert(sym);
                }
            }
            _ => {}
        }
    }
    exported
}

fn collect_private_decimal_regexes(
    ast: &AstProgram<'_>,
    semantic: &Semantic<'_>,
    exported_syms: &BTreeSet<SymbolId>,
) -> BTreeMap<SymbolId, PrivateDecimalRegex> {
    let mut out = BTreeMap::new();
    let scoping = semantic.scoping();
    let nodes = semantic.nodes();

    for stmt in &ast.body {
        let Statement::VariableDeclaration(var_decl) = stmt else { continue };
        if var_decl.kind != VariableDeclarationKind::Const || var_decl.declare || var_decl.declarations.len() != 1 {
            continue;
        }
        let d = &var_decl.declarations[0];
        let Some(bid) = d.id.get_binding_identifier() else { continue };
        let Some(sym) = bid.symbol_id.get() else { continue };
        if scoping.symbol_scope_id(sym) != scoping.root_scope_id() || exported_syms.contains(&sym) {
            continue;
        }
        let Some(init) = d.init.as_ref() else { continue };
        let Some(policy) = extract_decimal_regex_policy(init, semantic) else { continue };

        let mut use_count = 0usize;
        let mut all_clean_tests = true;
        for reference in scoping.get_resolved_references(sym) {
            if reference.is_write() || reference.is_type() {
                all_clean_tests = false;
                break;
            }
            let ref_span = nodes.get_node(reference.node_id()).span();
            let parent = nodes.parent_node(reference.node_id());
            let AstKind::StaticMemberExpression(mem) = parent.kind() else {
                all_clean_tests = false;
                break;
            };
            if mem.optional || mem.object.span() != ref_span || mem.property.name.as_str() != "test" {
                all_clean_tests = false;
                break;
            }
            let grand = nodes.parent_node(parent.id());
            let AstKind::CallExpression(call) = grand.kind() else {
                all_clean_tests = false;
                break;
            };
            if call.optional || call.callee.span() != mem.span || call.type_arguments.is_some() || call.arguments.len() != 1 {
                all_clean_tests = false;
                break;
            }
            use_count += 1;
        }
        if !all_clean_tests || use_count == 0 {
            continue;
        }
        out.insert(
            sym,
            PrivateDecimalRegex { name: bid.name.to_string(), policy, stmt_span: (var_decl.span.start, var_decl.span.end), use_count },
        );
    }
    out
}

pub(crate) fn extract_decimal_regex_policy(expr: &Expression<'_>, semantic: &Semantic<'_>) -> Option<IndexPolicyKind> {
    match unwrap_parens(expr) {
        Expression::RegExpLiteral(re) => IndexPolicyKind::from_regex(re.regex.pattern.text.as_str(), &re.regex.flags.to_string()),
        Expression::NewExpression(ne) if ne.type_arguments.is_none() && is_global_ident(&ne.callee, "RegExp", semantic) => {
            extract_decimal_regex_from_args(&ne.arguments)
        }
        Expression::CallExpression(ce)
            if !ce.optional && ce.type_arguments.is_none() && is_global_ident(&ce.callee, "RegExp", semantic) =>
        {
            extract_decimal_regex_from_args(&ce.arguments)
        }
        _ => None,
    }
}

fn extract_decimal_regex_from_args(args: &[oxc_ast::ast::Argument<'_>]) -> Option<IndexPolicyKind> {
    if args.is_empty() || args.len() > 2 {
        return None;
    }
    let pat = const_string_literal(args[0].as_expression()?, 0)?;
    let flags = match args.get(1) {
        Some(a) => const_string_literal(a.as_expression()?, 0)?,
        None => String::new(),
    };
    IndexPolicyKind::from_regex(&pat, &flags)
}

fn const_string_literal(expr: &Expression<'_>, depth: usize) -> Option<String> {
    if depth > MAX_CONST_EVAL_DEPTH {
        return None;
    }
    match unwrap_parens(expr) {
        Expression::StringLiteral(s) => s.value.as_str().map(str::to_owned),
        Expression::TemplateLiteral(t) if t.expressions.is_empty() => t.quasis.first()?.value.cooked.as_ref()?.as_str().map(str::to_owned),
        _ => None,
    }
}

fn match_decimal_test_call(
    call: &oxc_ast::ast::CallExpression<'_>,
    semantic: &Semantic<'_>,
    private_regexes: &BTreeMap<SymbolId, PrivateDecimalRegex>,
) -> Option<MatchedTest> {
    if call.optional || call.type_arguments.is_some() || call.arguments.len() != 1 {
        return None;
    }
    let Expression::StaticMemberExpression(mem) = unwrap_parens(&call.callee) else { return None };
    if mem.optional || mem.property.name.as_str() != "test" {
        return None;
    }
    let arg_expr = call.arguments[0].as_expression()?;
    let (arg_sym, arg_name) = local_ident_symbol(arg_expr, semantic)?;

    let (policy, decl_stmt_span, decl_name) = match unwrap_parens(&mem.object) {
        Expression::RegExpLiteral(re) => {
            let policy = IndexPolicyKind::from_regex(re.regex.pattern.text.as_str(), &re.regex.flags.to_string())?;
            (policy, None, None)
        }
        Expression::Identifier(id) => {
            let rid = id.reference_id.get()?;
            let sym = semantic.scoping().get_reference(rid).symbol_id()?;
            let entry = private_regexes.get(&sym)?;
            (entry.policy, Some(entry.stmt_span), Some(entry.name.clone()))
        }
        _ => return None,
    };

    Some(MatchedTest { policy, arg_name, arg_sym, call_span: (call.span.start, call.span.end), decl_stmt_span, decl_name })
}

fn match_negated_decimal_test(
    expr: &Expression<'_>,
    semantic: &Semantic<'_>,
    private_regexes: &BTreeMap<SymbolId, PrivateDecimalRegex>,
) -> Option<MatchedTest> {
    let Expression::UnaryExpression(un) = unwrap_parens(expr) else { return None };
    if un.operator != UnaryOperator::LogicalNot {
        return None;
    }
    let Expression::CallExpression(call) = unwrap_parens(&un.argument) else { return None };
    match_decimal_test_call(call, semantic, private_regexes)
}

fn match_decode_conditional(
    cond: &oxc_ast::ast::ConditionalExpression<'_>,
    semantic: &Semantic<'_>,
    private_regexes: &BTreeMap<SymbolId, PrivateDecimalRegex>,
) -> Option<(MatchedTest, bool)> {
    if let Expression::CallExpression(call) = unwrap_parens(&cond.test)
        && let Some(matched) = match_decimal_test_call(call, semantic, private_regexes)
        && is_global_number_call_on_sym(&cond.consequent, matched.arg_sym, semantic)
        && is_same_ident_sym(&cond.alternate, matched.arg_sym, semantic)
    {
        return Some((matched, false));
    }
    if let Some(matched) = match_negated_decimal_test(&cond.test, semantic, private_regexes)
        && is_same_ident_sym(&cond.consequent, matched.arg_sym, semantic)
        && is_global_number_call_on_sym(&cond.alternate, matched.arg_sym, semantic)
    {
        return Some((matched, true));
    }
    None
}

fn stmt_always_throws(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ThrowStatement(_) => true,
        Statement::BlockStatement(block) => {
            !block.body.is_empty()
                && !block.body.iter().any(|s| matches!(s, Statement::ReturnStatement(_)))
                && matches!(block.body.last(), Some(Statement::ThrowStatement(_)))
        }
        _ => false,
    }
}

fn find_if_header_end(source: &str, test_end: u32, consequent_start: u32) -> Option<u32> {
    let between = source.get(test_end as usize..consequent_start as usize)?;
    let rel = between.rfind(')')?;
    Some(test_end + rel as u32 + 1)
}

/// Collect `const idx = Number(key)` and `const idx = typeof key === "symbol" ? NaN : Number(key)` bindings.
fn collect_numeric_index_bindings(semantic: &Semantic<'_>) -> BTreeMap<SymbolId, SymbolId> {
    let mut out = BTreeMap::new();
    let scoping = semantic.scoping();
    for node in semantic.nodes().iter() {
        let AstKind::VariableDeclarator(decl) = node.kind() else { continue };
        let Some(bid) = decl.id.get_binding_identifier() else { continue };
        let Some(idx_sym) = bid.symbol_id.get() else { continue };
        if scoping.get_resolved_references(idx_sym).any(|r| r.is_write()) {
            continue;
        }
        let Some(init) = decl.init.as_ref() else { continue };
        if let Some(key_sym) = extract_number_from_key_expr(init, semantic)
            && !scoping.get_resolved_references(key_sym).any(|r| r.is_write())
        {
            out.insert(idx_sym, key_sym);
        }
    }
    out
}

fn extract_number_from_key_expr(expr: &Expression<'_>, semantic: &Semantic<'_>) -> Option<SymbolId> {
    match unwrap_parens(expr) {
        Expression::CallExpression(call) => global_number_call_arg_sym(call, semantic),
        Expression::ConditionalExpression(cond) => {
            if let Some((key_sym, is_eq_symbol)) = match_typeof_symbol_check(&cond.test, semantic) {
                let (nan_branch, num_branch) =
                    if is_eq_symbol { (&cond.consequent, &cond.alternate) } else { (&cond.alternate, &cond.consequent) };
                if is_nan_expr(nan_branch, semantic) && is_global_number_call_on_sym(num_branch, key_sym, semantic) {
                    return Some(key_sym);
                }
            }
            None
        }
        _ => None,
    }
}

fn match_typeof_symbol_check(expr: &Expression<'_>, semantic: &Semantic<'_>) -> Option<(SymbolId, bool)> {
    let Expression::BinaryExpression(bin) = unwrap_parens(expr) else { return None };
    let is_eq = match bin.operator {
        BinaryOperator::StrictEquality | BinaryOperator::Equality => true,
        BinaryOperator::StrictInequality | BinaryOperator::Inequality => false,
        _ => return None,
    };
    if let Some(sym) = match_typeof_ident(&bin.left, semantic)
        && is_string_lit(&bin.right, "symbol")
    {
        return Some((sym, is_eq));
    }
    if let Some(sym) = match_typeof_ident(&bin.right, semantic)
        && is_string_lit(&bin.left, "symbol")
    {
        return Some((sym, is_eq));
    }
    None
}

fn match_typeof_ident(expr: &Expression<'_>, semantic: &Semantic<'_>) -> Option<SymbolId> {
    let Expression::UnaryExpression(un) = unwrap_parens(expr) else { return None };
    if un.operator != UnaryOperator::Typeof {
        return None;
    }
    local_ident_symbol(&un.argument, semantic).map(|(sym, _)| sym)
}

fn is_nan_expr(expr: &Expression<'_>, semantic: &Semantic<'_>) -> bool {
    match unwrap_parens(expr) {
        Expression::Identifier(id) => {
            id.name.as_str() == "NaN"
                && id.reference_id.get().is_some_and(|rid| semantic.scoping().get_reference(rid).symbol_id().is_none())
        }
        Expression::StaticMemberExpression(mem) => {
            !mem.optional && mem.property.name.as_str() == "NaN" && is_global_number_obj(&mem.object, semantic)
        }
        _ => false,
    }
}

fn match_canonical_array_index_chain(
    root: &oxc_ast::ast::LogicalExpression<'_>,
    semantic: &Semantic<'_>,
    idx_from_key: &BTreeMap<SymbolId, SymbolId>,
) -> Option<(SymbolId, String, (u32, u32))> {
    let mut conjuncts: Vec<&Expression<'_>> = Vec::new();
    flatten_and_conjuncts(&root.left, &mut conjuncts);
    flatten_and_conjuncts(&root.right, &mut conjuncts);
    if conjuncts.len() < 4 {
        return None;
    }

    // Step 1: Locate `String(idx) === key` (or `key === String(idx)`).
    let mut found_roundtrip: Option<(usize, SymbolId, SymbolId, String)> = None;
    for (pos, expr) in conjuncts.iter().enumerate() {
        if let Some((idx_sym, key_sym, key_name)) = match_string_roundtrip(expr, semantic)
            && idx_from_key.get(&idx_sym) == Some(&key_sym)
        {
            found_roundtrip = Some((pos, idx_sym, key_sym, key_name));
            break;
        }
    }
    let (rt_pos, idx_sym, key_sym, key_name) = found_roundtrip?;

    // Step 2: Locate `Number.isInteger(idx)`, `idx >= 0`, and `idx < 0xFFFFFFFF` / `idx <= 4294967294`.
    let mut int_pos = None;
    let mut ge_zero_pos = None;
    let mut upper_pos = None;

    for (pos, expr) in conjuncts.iter().enumerate() {
        if pos == rt_pos {
            continue;
        }
        if int_pos.is_none() && match_number_is_integer(expr, idx_sym, semantic) {
            int_pos = Some(pos);
        } else if ge_zero_pos.is_none() && match_non_negative_check(expr, idx_sym, semantic) {
            ge_zero_pos = Some(pos);
        } else if upper_pos.is_none() && match_canonical_upper_bound(expr, idx_sym, semantic) {
            upper_pos = Some(pos);
        }
    }

    let positions = [rt_pos, int_pos?, ge_zero_pos?, upper_pos?];
    let min_pos = *positions.iter().min()?;
    let max_pos = *positions.iter().max()?;
    // Must be a contiguous 4-conjunct sub-chain so replacing `[start, end)` preserves all surrounding conjuncts.
    if max_pos - min_pos != 3 {
        return None;
    }
    let start = conjuncts[min_pos].span().start;
    let end = conjuncts[max_pos].span().end;
    Some((key_sym, key_name, (start, end)))
}

fn flatten_and_conjuncts<'a>(expr: &'a Expression<'a>, out: &mut Vec<&'a Expression<'a>>) {
    if let Expression::LogicalExpression(log) = expr
        && log.operator == LogicalOperator::And
    {
        flatten_and_conjuncts(&log.left, out);
        flatten_and_conjuncts(&log.right, out);
        return;
    }
    out.push(expr);
}

fn match_string_roundtrip(expr: &Expression<'_>, semantic: &Semantic<'_>) -> Option<(SymbolId, SymbolId, String)> {
    let Expression::BinaryExpression(bin) = unwrap_parens(expr) else { return None };
    if bin.operator != BinaryOperator::StrictEquality {
        return None;
    }
    if let Some(idx_sym) = match_global_string_call_sym(&bin.left, semantic)
        && let Some((key_sym, key_name)) = local_ident_symbol(&bin.right, semantic)
    {
        return Some((idx_sym, key_sym, key_name));
    }
    if let Some(idx_sym) = match_global_string_call_sym(&bin.right, semantic)
        && let Some((key_sym, key_name)) = local_ident_symbol(&bin.left, semantic)
    {
        return Some((idx_sym, key_sym, key_name));
    }
    None
}

fn match_global_string_call_sym(expr: &Expression<'_>, semantic: &Semantic<'_>) -> Option<SymbolId> {
    let Expression::CallExpression(call) = unwrap_parens(expr) else { return None };
    if call.optional || call.type_arguments.is_some() || call.arguments.len() != 1 {
        return None;
    }
    let is_string = is_global_ident(&call.callee, "String", semantic)
        || matches!(
            unwrap_parens(&call.callee),
            Expression::StaticMemberExpression(m)
                if !m.optional && m.property.name.as_str() == "String" && is_global_ident(&m.object, "globalThis", semantic)
        );
    if !is_string {
        return None;
    }
    local_ident_symbol(call.arguments[0].as_expression()?, semantic).map(|(sym, _)| sym)
}

fn match_number_is_integer(expr: &Expression<'_>, idx_sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    let Expression::CallExpression(call) = unwrap_parens(expr) else { return false };
    if call.optional || call.type_arguments.is_some() || call.arguments.len() != 1 {
        return false;
    }
    let Expression::StaticMemberExpression(mem) = unwrap_parens(&call.callee) else { return false };
    if mem.optional || mem.property.name.as_str() != "isInteger" || !is_global_number_obj(&mem.object, semantic) {
        return false;
    }
    call.arguments[0].as_expression().is_some_and(|a| is_same_ident_sym(a, idx_sym, semantic))
}

fn match_non_negative_check(expr: &Expression<'_>, idx_sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    let Expression::BinaryExpression(bin) = unwrap_parens(expr) else { return false };
    match bin.operator {
        BinaryOperator::GreaterEqualThan => is_same_ident_sym(&bin.left, idx_sym, semantic) && eval_uint_const(&bin.right) == Some(0),
        BinaryOperator::LessEqualThan => eval_uint_const(&bin.left) == Some(0) && is_same_ident_sym(&bin.right, idx_sym, semantic),
        _ => false,
    }
}

fn match_canonical_upper_bound(expr: &Expression<'_>, idx_sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    let Expression::BinaryExpression(bin) = unwrap_parens(expr) else { return false };
    match bin.operator {
        BinaryOperator::LessThan => {
            is_same_ident_sym(&bin.left, idx_sym, semantic) && eval_uint_const(&bin.right) == Some(crate::model::ARRAY_INDEX_LIMIT_U64)
        }
        BinaryOperator::GreaterThan => {
            eval_uint_const(&bin.left) == Some(crate::model::ARRAY_INDEX_LIMIT_U64) && is_same_ident_sym(&bin.right, idx_sym, semantic)
        }
        BinaryOperator::LessEqualThan => {
            is_same_ident_sym(&bin.left, idx_sym, semantic)
                && eval_uint_const(&bin.right) == Some(crate::model::ARRAY_INDEX_MAX_INCLUSIVE_U64)
        }
        BinaryOperator::GreaterEqualThan => {
            eval_uint_const(&bin.left) == Some(crate::model::ARRAY_INDEX_MAX_INCLUSIVE_U64)
                && is_same_ident_sym(&bin.right, idx_sym, semantic)
        }
        _ => false,
    }
}

pub(crate) fn eval_uint_const(expr: &Expression<'_>) -> Option<u64> {
    match unwrap_parens(expr) {
        Expression::NumericLiteral(n) => {
            if n.value.is_finite() && n.value >= 0.0 && n.value.fract() == 0.0 && n.value <= (u64::MAX as f64) {
                Some(n.value as u64)
            } else {
                None
            }
        }
        Expression::BinaryExpression(bin) => {
            let l = eval_uint_const(&bin.left)?;
            let r = eval_uint_const(&bin.right)?;
            match bin.operator {
                BinaryOperator::Exponential => u32::try_from(r).ok().and_then(|e| l.checked_pow(e)),
                BinaryOperator::Subtraction => l.checked_sub(r),
                BinaryOperator::Addition => l.checked_add(r),
                BinaryOperator::Multiplication => l.checked_mul(r),
                BinaryOperator::ShiftLeft => u32::try_from(r).ok().filter(|&s| s < 64).and_then(|s| l.checked_shl(s)),
                _ => None,
            }
        }
        _ => None,
    }
}

fn collect_string_annotated_symbols(semantic: &Semantic<'_>) -> BTreeSet<SymbolId> {
    let mut out = BTreeSet::new();
    for node in semantic.nodes().iter() {
        match node.kind() {
            AstKind::FormalParameter(p) => {
                if let Some(bid) = p.pattern.get_binding_identifier()
                    && let Some(sym) = bid.symbol_id.get()
                    && p.type_annotation.as_ref().is_some_and(|ta| matches!(ta.type_annotation, TSType::TSStringKeyword(_)))
                {
                    out.insert(sym);
                }
            }
            AstKind::VariableDeclarator(d) => {
                if let Some(bid) = d.id.get_binding_identifier()
                    && let Some(sym) = bid.symbol_id.get()
                    && d.type_annotation.as_ref().is_some_and(|ta| matches!(ta.type_annotation, TSType::TSStringKeyword(_)))
                {
                    out.insert(sym);
                }
            }
            _ => {}
        }
    }
    out
}

fn enclosing_checks_typeof_non_string(semantic: &Semantic<'_>, node_id: NodeId, key_sym: SymbolId) -> bool {
    let Some(fn_span) = enclosing_top_function_span(semantic, node_id) else { return true };
    for n in semantic.nodes().iter() {
        let AstKind::BinaryExpression(bin) = n.kind() else { continue };
        if !fn_span.contains_inclusive(bin.span) {
            continue;
        }
        if let Some(sym) = match_typeof_ident(&bin.left, semantic)
            && sym == key_sym
            && (is_string_lit(&bin.right, "number") || is_string_lit(&bin.right, "symbol"))
        {
            return true;
        }
        if let Some(sym) = match_typeof_ident(&bin.right, semantic)
            && sym == key_sym
            && (is_string_lit(&bin.left, "number") || is_string_lit(&bin.left, "symbol"))
        {
            return true;
        }
    }
    false
}

/// Walk up to the outermost enclosing function/method (so callbacks like `keys.every((k) => re.test(k))`
/// share sink context with the surrounding function).
fn enclosing_top_function_span(semantic: &Semantic<'_>, mut node_id: NodeId) -> Option<oxc_span::Span> {
    let nodes = semantic.nodes();
    let mut outermost = None;
    loop {
        let parent = nodes.parent_node(node_id);
        if parent.id() == node_id {
            return outermost;
        }
        match parent.kind() {
            AstKind::Function(f) => outermost = Some(f.span),
            AstKind::ArrowFunctionExpression(f) => outermost = Some(f.span),
            AstKind::MethodDefinition(m) => outermost = Some(m.span),
            AstKind::Program(_) => return outermost,
            _ => {}
        }
        node_id = parent.id();
    }
}

fn has_adjacent_numeric_or_array_sink(semantic: &Semantic<'_>, node_id: NodeId) -> bool {
    let Some(scope_span) = enclosing_top_function_span(semantic, node_id) else {
        return false;
    };
    for n in semantic.nodes().iter() {
        if !scope_span.contains_inclusive(n.kind().span()) {
            continue;
        }
        match n.kind() {
            AstKind::CallExpression(call) => {
                if is_global_ident(&call.callee, "parseInt", semantic) || is_global_number_obj(&call.callee, semantic) {
                    return true;
                }
                if let Expression::StaticMemberExpression(mem) = unwrap_parens(&call.callee) {
                    let prop = mem.property.name.as_str();
                    if prop == "splice"
                        || (prop == "isArray" && is_global_ident(&mem.object, "Array", semantic))
                        || (prop == "max" && is_global_ident(&mem.object, "Math", semantic))
                        || (prop == "parseInt" && is_global_number_obj(&mem.object, semantic))
                    {
                        return true;
                    }
                }
            }
            AstKind::NewExpression(ne) if is_global_ident(&ne.callee, "Array", semantic) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn has_adjacent_array_sink(semantic: &Semantic<'_>, node_id: NodeId) -> bool {
    let Some(scope_span) = enclosing_top_function_span(semantic, node_id) else {
        return false;
    };
    for n in semantic.nodes().iter() {
        if !scope_span.contains_inclusive(n.kind().span()) {
            continue;
        }
        match n.kind() {
            AstKind::CallExpression(call) => {
                if let Expression::StaticMemberExpression(mem) = unwrap_parens(&call.callee) {
                    let prop = mem.property.name.as_str();
                    if prop == "splice" || (prop == "isArray" && is_global_ident(&mem.object, "Array", semantic)) {
                        return true;
                    }
                }
            }
            AstKind::UnaryExpression(u) if u.operator == UnaryOperator::Delete => return true,
            _ => {}
        }
    }
    false
}

pub(crate) fn is_global_number_obj(expr: &Expression<'_>, semantic: &Semantic<'_>) -> bool {
    is_global_ident(expr, "Number", semantic)
        || matches!(
            unwrap_parens(expr),
            Expression::StaticMemberExpression(m)
                if !m.optional && m.property.name.as_str() == "Number" && is_global_ident(&m.object, "globalThis", semantic)
        )
}

fn global_number_call_arg_sym(call: &oxc_ast::ast::CallExpression<'_>, semantic: &Semantic<'_>) -> Option<SymbolId> {
    if call.optional || call.type_arguments.is_some() || call.arguments.len() != 1 || !is_global_number_obj(&call.callee, semantic) {
        return None;
    }
    local_ident_symbol(call.arguments[0].as_expression()?, semantic).map(|(sym, _)| sym)
}

fn is_global_number_call_on_sym(expr: &Expression<'_>, sym: SymbolId, semantic: &Semantic<'_>) -> bool {
    let Expression::CallExpression(call) = unwrap_parens(expr) else { return false };
    global_number_call_arg_sym(call, semantic) == Some(sym)
}

fn local_ident_symbol(expr: &Expression<'_>, semantic: &Semantic<'_>) -> Option<(SymbolId, String)> {
    let Expression::Identifier(id) = unwrap_parens(expr) else { return None };
    let rid = id.reference_id.get()?;
    let sym = semantic.scoping().get_reference(rid).symbol_id()?;
    Some((sym, id.name.to_string()))
}

fn is_same_ident_sym(expr: &Expression<'_>, expected: SymbolId, semantic: &Semantic<'_>) -> bool {
    local_ident_symbol(expr, semantic).is_some_and(|(sym, _)| sym == expected)
}

pub(crate) fn is_global_ident(expr: &Expression<'_>, name: &str, semantic: &Semantic<'_>) -> bool {
    let Expression::Identifier(id) = unwrap_parens(expr) else { return false };
    id.name.as_str() == name && id.reference_id.get().is_some_and(|rid| semantic.scoping().get_reference(rid).symbol_id().is_none())
}

fn is_string_lit(expr: &Expression<'_>, value: &str) -> bool {
    matches!(unwrap_parens(expr), Expression::StringLiteral(s) if s.value.as_str() == Some(value))
}

pub(crate) fn unwrap_parens<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    while let Expression::ParenthesizedExpression(p) = expr {
        expr = &p.expression;
    }
    expr
}

fn collect_enumerated_namespaces(cx: &Cx, bindings: &ImportBindings) -> Vec<usize> {
    let mut enumerated = BTreeSet::new();
    let scoping = cx.semantic.scoping();
    let nodes = cx.semantic.nodes();
    for (&sym_id, &(import_index, ref imported_name)) in bindings {
        if imported_name != "*" {
            continue;
        }
        for reference in scoping.get_resolved_references(sym_id) {
            if reference.is_type() {
                continue;
            }
            let parent_id = nodes.parent_id(reference.node_id());
            let safe_static_read = match nodes.get_node(parent_id).kind() {
                AstKind::StaticMemberExpression(mem) => mem.object.span() == nodes.get_node(reference.node_id()).span(),
                _ => false,
            };
            if !safe_static_read {
                enumerated.insert(import_index);
                break;
            }
        }
    }
    enumerated.into_iter().collect()
}

/// Detect dynamic reflection, `RegExp.prototype` patching, or legacy `RegExp.$1`..`$9` match global reads.
pub(crate) fn detect_reflection_hazard(semantic: &Semantic<'_>) -> bool {
    for node in semantic.nodes().iter() {
        match node.kind() {
            AstKind::WithStatement(_) => return true,
            AstKind::CallExpression(call) => {
                if let Expression::Identifier(id) = call.callee.get_inner_expression()
                    && id.name.as_str() == "eval"
                {
                    return true;
                }
            }
            AstKind::StaticMemberExpression(mem) => {
                if is_global_ident(&mem.object, "RegExp", semantic) {
                    let prop = mem.property.name.as_str();
                    if matches!(
                        prop,
                        "$1" | "$2"
                            | "$3"
                            | "$4"
                            | "$5"
                            | "$6"
                            | "$7"
                            | "$8"
                            | "$9"
                            | "$_"
                            | "input"
                            | "lastMatch"
                            | "lastParen"
                            | "leftContext"
                            | "rightContext"
                    ) {
                        return true;
                    }
                }
            }
            AstKind::AssignmentExpression(assign) => {
                if let Some(mem) = assign.left.as_simple_assignment_target().and_then(|t| t.as_member_expression())
                    && matches!(
                        mem.object().get_inner_expression(),
                        Expression::StaticMemberExpression(inner)
                            if inner.property.name.as_str() == "prototype"
                                && matches!(inner.object.get_inner_expression(), Expression::Identifier(id) if id.name.as_str() == "RegExp")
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
