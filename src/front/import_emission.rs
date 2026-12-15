//! Front-end Oxc extractor and bounded ESM module-mode round-trip prover for
//! JavaScript module-specifier import-emission fragments (`scattered-import-emission`).

use super::extract::ImportBindings;
use super::index_policy::{is_global_ident, unwrap_parens};
use super::local::{Cx, LineIndex};
use crate::model::{
    FileKind, ImportEmissionFacts, ImportEmissionForm, ImportEmissionSite, ImportSiteHost, InlineTempSite,
    MAX_IMPORT_EMISSION_FRAGMENT_CHECKS, MAX_IMPORT_EMISSION_SLOTS, RoundTripResult, SpecifierEncoding, enumerate_round_trip_inputs,
};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{BinaryOperator, Expression, Statement, TemplateLiteral, VariableDeclarationKind};
use oxc_parser::Parser;
use oxc_semantic::{NodeId, Semantic, SymbolId};
use oxc_span::{GetSpan, SourceType};
use std::collections::{BTreeMap, BTreeSet};

type RoundTripKey = (ImportEmissionForm, SpecifierEncoding, String, String);

pub fn extract(cx: &Cx, bindings: &ImportBindings) -> ImportEmissionFacts {
    if cx.kind != FileKind::Source {
        return ImportEmissionFacts::default();
    }
    let ast = cx.semantic.nodes().program();
    let has_hazard = detect_hazard(cx.semantic);
    let sites = if has_hazard { Vec::new() } else { extract_sites_from_ast(ast, cx.semantic, cx.text(), Some(bindings)) };
    ImportEmissionFacts { sites, namespace_enumerated_imports: collect_enumerated_namespaces(cx, bindings), has_hazard }
}

/// Extract all JavaScript import-emission sites from a parsed AST and prove their bounded
/// 585-string Oxc ESM module-mode round-trip behavior.
///
/// Used both during normal file extraction and by the independent symbolic emitter oracle
/// when re-parsing original caller bytes from scratch.
pub(crate) fn extract_sites_from_ast(
    _ast: &oxc_ast::ast::Program<'_>,
    semantic: &Semantic<'_>,
    source: &str,
    bindings: Option<&ImportBindings>,
) -> Vec<ImportEmissionSite> {
    if detect_hazard(semantic) {
        return Vec::new();
    }

    let line_index = LineIndex::new(source);
    let const_strings = collect_const_strings(semantic);
    let mut sites: Vec<ImportEmissionSite> = Vec::new();
    let mut consumed_expr_spans: Vec<(u32, u32)> = Vec::new();
    let mut quoted_spec_syms: BTreeSet<SymbolId> = BTreeSet::new();

    // Pass 1: Quoted module-specifier bindings (`const imported = JSON.stringify(...)` / `const imported = `"${...}"``)
    // consumed as unquoted module specifiers in import/export emission templates or `+` chains.
    extract_quoted_specifier_sites(
        semantic,
        source,
        &line_index,
        &const_strings,
        bindings,
        &mut quoted_spec_syms,
        &mut consumed_expr_spans,
        &mut sites,
    );

    // Pass 2: Direct template literals (`import ...`, `import ... from ...`, `import(...)`).
    for node in semantic.nodes().iter() {
        let AstKind::TemplateLiteral(tpl) = node.kind() else { continue };
        if tpl.expressions.is_empty() {
            continue;
        }
        let tpl_span = (tpl.span.start, tpl.span.end);
        if is_contained_in_any(tpl_span, &consumed_expr_spans) {
            continue;
        }
        let found = extract_from_template(tpl, node.id(), semantic, source, &line_index, &const_strings, bindings, &quoted_spec_syms);
        if !found.is_empty() {
            consumed_expr_spans.push(tpl_span);
            sites.extend(found);
        }
    }

    // Pass 3: Direct `+` string-concatenation chains (top-level `+` nodes only).
    for node in semantic.nodes().iter() {
        let AstKind::BinaryExpression(bin) = node.kind() else { continue };
        if bin.operator != BinaryOperator::Addition {
            continue;
        }
        let parent = semantic.nodes().parent_node(node.id());
        if matches!(parent.kind(), AstKind::BinaryExpression(p) if p.operator == BinaryOperator::Addition) {
            continue;
        }
        let bin_span = (bin.span.start, bin.span.end);
        if is_contained_in_any(bin_span, &consumed_expr_spans) {
            continue;
        }
        if let Some(site) = extract_from_concat(bin, node.id(), semantic, source, &line_index, &const_strings, bindings, &quoted_spec_syms)
        {
            consumed_expr_spans.push(bin_span);
            sites.push(site);
        }
    }

    sites.sort_by_key(|s| (s.expr_span.0, s.expr_span.1, s.span.start));

    // Run the bounded Oxc ESM module-mode round-trip check over the 585-string alphabet
    // (capped at `MAX_IMPORT_EMISSION_SLOTS` and `MAX_IMPORT_EMISSION_FRAGMENT_CHECKS`).
    let inputs = enumerate_round_trip_inputs();
    let mut cache: BTreeMap<RoundTripKey, RoundTripResult> = BTreeMap::new();
    let mut checks_budget = MAX_IMPORT_EMISSION_FRAGMENT_CHECKS;
    for site in sites.iter_mut().take(MAX_IMPORT_EMISSION_SLOTS) {
        if checks_budget < inputs.len() {
            break;
        }
        let key: RoundTripKey = (site.form, site.encoding, site.spec_static_prefix.clone(), site.spec_static_suffix.clone());
        let result = if let Some(cached) = cache.get(&key) {
            cached.clone()
        } else {
            let computed = run_round_trip_check(site.form, site.encoding, &site.spec_static_prefix, &site.spec_static_suffix, &inputs);
            cache.insert(key, computed.clone());
            computed
        };
        checks_budget = checks_budget.saturating_sub(result.checked);
        site.round_trip = result;
    }

    sites
}

/// Run the bounded Oxc ESM module-mode round-trip check for one slot over `inputs` (585 strings).
pub(crate) fn run_round_trip_check(
    form: ImportEmissionForm,
    encoding: SpecifierEncoding,
    spec_prefix: &str,
    spec_suffix: &str,
    inputs: &[String],
) -> RoundTripResult {
    let mut allocator = Allocator::default();
    let mut result = RoundTripResult { checked: inputs.len(), ..Default::default() };
    let mut expected_buf = String::new();
    let mut emitted_buf = String::new();
    let mut fragment_buf = String::new();

    for input in inputs {
        expected_buf.clear();
        expected_buf.push_str(spec_prefix);
        expected_buf.push_str(input);
        expected_buf.push_str(spec_suffix);

        emitted_buf.clear();
        match encoding {
            SpecifierEncoding::JsonStringify => {
                if let Ok(encoded) = serde_json::to_string(&expected_buf) {
                    emitted_buf.push_str(&encoded);
                }
            }
            SpecifierEncoding::RawQuotes(q) => {
                emitted_buf.push(q);
                emitted_buf.push_str(&expected_buf);
                emitted_buf.push(q);
            }
            SpecifierEncoding::Other => {
                emitted_buf.push_str(&expected_buf);
            }
        }

        fragment_buf.clear();
        match form {
            ImportEmissionForm::SideEffectImport | ImportEmissionForm::QuotedSpecifier => {
                fragment_buf.push_str("import ");
                fragment_buf.push_str(&emitted_buf);
            }
            ImportEmissionForm::DefaultImport => {
                fragment_buf.push_str("import _v from ");
                fragment_buf.push_str(&emitted_buf);
            }
            ImportEmissionForm::DynamicImport => {
                fragment_buf.push_str("import(");
                fragment_buf.push_str(&emitted_buf);
                fragment_buf.push(')');
            }
        }

        allocator.reset();
        let parsed = Parser::new(&allocator, &fragment_buf, SourceType::mjs()).parse();
        if !parsed.diagnostics.is_empty() || parsed.program.body.len() != 1 {
            result.invalid_or_wrong_shape += 1;
            if result.shortest_counterexample.is_none() {
                result.shortest_counterexample = Some(input.clone());
            }
            continue;
        }

        let decoded: Option<&str> = match (form, &parsed.program.body[0]) {
            (ImportEmissionForm::SideEffectImport | ImportEmissionForm::QuotedSpecifier, Statement::ImportDeclaration(decl))
                if decl.specifiers.as_ref().is_none_or(|s| s.is_empty()) && decl.with_clause.is_none() =>
            {
                decl.source.value.as_str()
            }
            (ImportEmissionForm::DefaultImport, Statement::ImportDeclaration(decl))
                if decl.with_clause.is_none()
                    && decl.specifiers.as_ref().is_some_and(|specs| {
                        specs.len() == 1
                            && matches!(
                                &specs[0],
                                oxc_ast::ast::ImportDeclarationSpecifier::ImportDefaultSpecifier(d) if d.local.name.as_str() == "_v"
                            )
                    }) =>
            {
                decl.source.value.as_str()
            }
            (ImportEmissionForm::DynamicImport, Statement::ExpressionStatement(es)) => {
                if let Expression::ImportExpression(ie) = unwrap_parens(&es.expression)
                    && ie.options.is_none()
                    && let Expression::StringLiteral(lit) = unwrap_parens(&ie.source)
                {
                    lit.value.as_str()
                } else {
                    None
                }
            }
            _ => None,
        };

        match decoded {
            None => {
                result.invalid_or_wrong_shape += 1;
                if result.shortest_counterexample.is_none() {
                    result.shortest_counterexample = Some(input.clone());
                }
            }
            Some(actual) if actual != expected_buf.as_str() => {
                result.different_decoded_name += 1;
                if result.shortest_counterexample.is_none() {
                    result.shortest_counterexample = Some(input.clone());
                }
            }
            Some(_) => {}
        }
    }

    result
}

/// Detect shadowed `JSON`/`String`, `eval`, `with`, or runtime patching of `JSON.stringify` / `String.prototype`.
pub(crate) fn detect_hazard(semantic: &Semantic<'_>) -> bool {
    let scoping = semantic.scoping();
    if scoping.symbol_ids().any(|sym| matches!(scoping.symbol_name(sym), "JSON" | "String")) {
        return true;
    }
    for node in semantic.nodes().iter() {
        match node.kind() {
            AstKind::WithStatement(_) => return true,
            AstKind::CallExpression(call) => {
                if let Expression::Identifier(id) = unwrap_parens(&call.callee)
                    && id.name.as_str() == "eval"
                {
                    return true;
                }
                if let Expression::StaticMemberExpression(mem) = unwrap_parens(&call.callee)
                    && !mem.optional
                    && mem.property.name.as_str() == "defineProperty"
                    && is_global_ident(&mem.object, "Object", semantic)
                    && let Some(first) = call.arguments.first().and_then(|a| a.as_expression())
                    && (is_global_ident(first, "JSON", semantic)
                        || matches!(
                            unwrap_parens(first),
                            Expression::StaticMemberExpression(m)
                                if m.property.name.as_str() == "prototype" && is_global_ident(&m.object, "String", semantic)
                        ))
                {
                    return true;
                }
            }
            AstKind::AssignmentExpression(assign) => {
                if let Some(mem) = assign.left.as_simple_assignment_target().and_then(|t| t.as_member_expression()) {
                    let obj = mem.object().get_inner_expression();
                    if is_global_ident(obj, "JSON", semantic) {
                        return true;
                    }
                    if matches!(
                        obj,
                        Expression::StaticMemberExpression(inner)
                            if inner.property.name.as_str() == "prototype"
                                && (is_global_ident(&inner.object, "String", semantic) || is_global_ident(&inner.object, "Object", semantic))
                    ) {
                        return true;
                    }
                }
            }
            _ => {}
        }
    }
    false
}

/// True if `expr` contains custom getters/coercions (`{ toString() {} }`, `new Proxy(...)`), `await`, or side-effecting assignments.
pub(crate) fn expr_has_hazard(expr: &Expression<'_>) -> bool {
    match expr {
        Expression::ParenthesizedExpression(p) => expr_has_hazard(&p.expression),
        Expression::ObjectExpression(obj) => obj.properties.iter().any(|prop| match prop {
            oxc_ast::ast::ObjectPropertyKind::ObjectProperty(p) => {
                p.key.static_name().is_some_and(|n| matches!(n.as_str(), Some("toJSON" | "toString" | "valueOf")))
                    || expr_has_hazard(&p.value)
            }
            _ => true,
        }),
        Expression::NewExpression(_)
        | Expression::AwaitExpression(_)
        | Expression::YieldExpression(_)
        | Expression::AssignmentExpression(_)
        | Expression::UpdateExpression(_) => true,
        Expression::TemplateLiteral(t) => t.expressions.iter().any(expr_has_hazard),
        Expression::BinaryExpression(b) => expr_has_hazard(&b.left) || expr_has_hazard(&b.right),
        Expression::LogicalExpression(l) => expr_has_hazard(&l.left) || expr_has_hazard(&l.right),
        Expression::ConditionalExpression(c) => expr_has_hazard(&c.test) || expr_has_hazard(&c.consequent) || expr_has_hazard(&c.alternate),
        Expression::UnaryExpression(u) => expr_has_hazard(&u.argument),
        Expression::CallExpression(c) => {
            expr_has_hazard(&c.callee) || c.arguments.iter().any(|a| a.as_expression().is_none_or(expr_has_hazard))
        }
        Expression::StaticMemberExpression(m) => expr_has_hazard(&m.object),
        Expression::ComputedMemberExpression(m) => expr_has_hazard(&m.object) || expr_has_hazard(&m.expression),
        Expression::ArrayExpression(a) => a.elements.iter().any(|e| e.as_expression().is_some_and(expr_has_hazard)),
        Expression::SequenceExpression(s) => s.expressions.iter().any(expr_has_hazard),
        Expression::TSAsExpression(t) => expr_has_hazard(&t.expression),
        Expression::TSNonNullExpression(t) => expr_has_hazard(&t.expression),
        Expression::TSSatisfiesExpression(t) => expr_has_hazard(&t.expression),
        _ => false,
    }
}

fn collect_const_strings(semantic: &Semantic<'_>) -> BTreeMap<SymbolId, String> {
    let mut out = BTreeMap::new();
    let scoping = semantic.scoping();
    for node in semantic.nodes().iter() {
        let AstKind::VariableDeclarator(decl) = node.kind() else { continue };
        let parent = semantic.nodes().parent_node(node.id());
        let AstKind::VariableDeclaration(var_decl) = parent.kind() else { continue };
        if var_decl.kind != VariableDeclarationKind::Const || var_decl.declare {
            continue;
        }
        let Some(bid) = decl.id.get_binding_identifier() else { continue };
        let Some(sym) = bid.symbol_id.get() else { continue };
        if scoping.get_resolved_references(sym).any(|r| r.is_write()) {
            continue;
        }
        let Some(init) = decl.init.as_ref() else { continue };
        if let Some(val) = eval_const_string(init, semantic, &out, 0) {
            out.insert(sym, val);
        }
    }
    out
}

fn eval_const_string(expr: &Expression<'_>, semantic: &Semantic<'_>, consts: &BTreeMap<SymbolId, String>, depth: usize) -> Option<String> {
    if depth > 6 {
        return None;
    }
    match unwrap_parens(expr) {
        Expression::StringLiteral(s) => s.value.as_str().map(str::to_owned),
        Expression::TemplateLiteral(t) if t.expressions.is_empty() => t.quasis.first()?.value.cooked.as_ref()?.as_str().map(str::to_owned),
        Expression::Identifier(id) => {
            let rid = id.reference_id.get()?;
            let sym = semantic.scoping().get_reference(rid).symbol_id()?;
            consts.get(&sym).cloned()
        }
        Expression::BinaryExpression(bin) if bin.operator == BinaryOperator::Addition => {
            let l = eval_const_string(&bin.left, semantic, consts, depth + 1)?;
            let r = eval_const_string(&bin.right, semantic, consts, depth + 1)?;
            Some(format!("{l}{r}"))
        }
        _ => None,
    }
}

/// Extract static prefix and suffix surrounding the primary dynamic slot inside a specifier expression
/// (for accurate Oxc round-trip checking of templates like `` `${id}?html-proxy&index=${index}.js` ``
/// or concatenations like `PREFIX + id`).
fn extract_spec_static_affixes(expr: &Expression<'_>, semantic: &Semantic<'_>, consts: &BTreeMap<SymbolId, String>) -> (String, String) {
    match unwrap_parens(expr) {
        Expression::TemplateLiteral(t) if !t.expressions.is_empty() => {
            let mut prefix = String::new();
            let mut suffix = String::new();
            let mut seen_dynamic = false;
            for (i, q) in t.quasis.iter().enumerate() {
                let text = q.value.cooked.as_ref().and_then(|c| c.as_str()).unwrap_or("");
                if !seen_dynamic {
                    prefix.push_str(text);
                } else {
                    suffix.push_str(text);
                }
                if let Some(sub) = t.expressions.get(i) {
                    if let Some(cval) = eval_const_string(sub, semantic, consts, 0) {
                        if !seen_dynamic {
                            prefix.push_str(&cval);
                        } else {
                            suffix.push_str(&cval);
                        }
                    } else if !seen_dynamic {
                        seen_dynamic = true;
                    } else {
                        // Secondary non-const slot (e.g. proxy index) is pinned to `"0"`.
                        suffix.push('0');
                    }
                }
            }
            (prefix, suffix)
        }
        Expression::BinaryExpression(bin) if bin.operator == BinaryOperator::Addition => {
            let mut operands = Vec::new();
            flatten_plus_operands(expr, &mut operands);
            let mut prefix = String::new();
            let mut suffix = String::new();
            let mut seen_dynamic = false;
            for op in operands {
                if let Some(cval) = eval_const_string(op, semantic, consts, 0) {
                    if !seen_dynamic {
                        prefix.push_str(&cval);
                    } else {
                        suffix.push_str(&cval);
                    }
                } else if !seen_dynamic {
                    seen_dynamic = true;
                } else {
                    suffix.push('0');
                }
            }
            (prefix, suffix)
        }
        _ => (String::new(), String::new()),
    }
}

#[allow(clippy::too_many_arguments)]
fn extract_quoted_specifier_sites(
    semantic: &Semantic<'_>,
    source: &str,
    line_index: &LineIndex,
    const_strings: &BTreeMap<SymbolId, String>,
    bindings: Option<&ImportBindings>,
    quoted_spec_syms: &mut BTreeSet<SymbolId>,
    consumed_expr_spans: &mut Vec<(u32, u32)>,
    sites: &mut Vec<ImportEmissionSite>,
) {
    let scoping = semantic.scoping();
    let nodes = semantic.nodes();

    for node in nodes.iter() {
        let AstKind::VariableDeclarator(decl) = node.kind() else { continue };
        let var_node = nodes.parent_node(node.id());
        let AstKind::VariableDeclaration(var_decl) = var_node.kind() else { continue };
        if var_decl.kind != VariableDeclarationKind::Const || var_decl.declare {
            continue;
        }
        // Skip exported top-level declarations (changing their value/type could widen or alter public API).
        if matches!(nodes.parent_node(var_node.id()).kind(), AstKind::ExportDeclaration(_)) {
            continue;
        }
        let Some(bid) = decl.id.get_binding_identifier() else { continue };
        let Some(sym) = bid.symbol_id.get() else { continue };
        let refs: Vec<_> = scoping.get_resolved_references(sym).collect();
        if refs.is_empty() || refs.iter().any(|r| r.is_write() || r.is_type()) {
            continue;
        }
        let Some(init) = decl.init.as_ref() else { continue };
        if expr_has_hazard(init) {
            continue;
        }

        // Check whether EVERY read reference of `sym` is consumed in an unquoted import/export specifier position.
        let mut has_import_or_export_consumer = false;
        let mut all_valid_consumers = true;
        for r in &refs {
            if is_consumed_as_unquoted_module_specifier(semantic, r.node_id()) {
                has_import_or_export_consumer = true;
            } else {
                all_valid_consumers = false;
                break;
            }
        }
        if !has_import_or_export_consumer || !all_valid_consumers {
            continue;
        }

        let Some((encoding, spec_expr_source, spec_static_prefix, spec_static_suffix)) =
            classify_quoted_specifier_init(init, semantic, source, const_strings)
        else {
            continue;
        };

        let init_sp = init.span();
        let expr_span = (init_sp.start, init_sp.end);
        let proof_imports = collect_proof_imports_in_span(semantic, expr_span, bindings);
        quoted_spec_syms.insert(sym);
        consumed_expr_spans.push(expr_span);
        sites.push(ImportEmissionSite {
            span: line_index.span(expr_span.0, expr_span.1),
            form: ImportEmissionForm::QuotedSpecifier,
            encoding,
            expr_span,
            host: ImportSiteHost::WholeExpr,
            spec_expr_source,
            binding_expr_source: None,
            spec_static_prefix,
            spec_static_suffix,
            inline_temp: None,
            proof_imports,
            round_trip: RoundTripResult::default(),
        });
    }
}

fn classify_quoted_specifier_init(
    init: &Expression<'_>,
    semantic: &Semantic<'_>,
    source: &str,
    const_strings: &BTreeMap<SymbolId, String>,
) -> Option<(SpecifierEncoding, String, String, String)> {
    if let Some(arg) = match_json_stringify_arg(init, semantic) {
        let sp = arg.span();
        let src = source.get(sp.start as usize..sp.end as usize)?.trim().to_string();
        let (pref, suff) = extract_spec_static_affixes(arg, semantic, const_strings);
        return Some((SpecifierEncoding::JsonStringify, src, pref, suff));
    }
    if let Some(arg) = match_global_string_arg(init, semantic) {
        let sp = arg.span();
        let src = source.get(sp.start as usize..sp.end as usize)?.trim().to_string();
        let (pref, suff) = extract_spec_static_affixes(arg, semantic, const_strings);
        return Some((SpecifierEncoding::Other, src, pref, suff));
    }
    match unwrap_parens(init) {
        Expression::TemplateLiteral(tpl) if !tpl.expressions.is_empty() => {
            let first = tpl.quasis.first()?.value.cooked.as_ref()?.as_str()?;
            let last = tpl.quasis.last()?.value.cooked.as_ref()?.as_str()?;
            let quote = first.chars().next()?;
            if (quote != '"' && quote != '\'') || !last.ends_with(quote) {
                return None;
            }
            let (pref, suff) = extract_raw_quoted_template_affixes(tpl, quote, semantic, const_strings)?;
            let inner_src = source.get(tpl.span.start as usize..tpl.span.end as usize)?.trim().to_string();
            Some((SpecifierEncoding::RawQuotes(quote), inner_src, pref, suff))
        }
        Expression::BinaryExpression(bin) if bin.operator == BinaryOperator::Addition => {
            let mut ops = Vec::new();
            flatten_plus_operands(init, &mut ops);
            if ops.len() < 3 {
                return None;
            }
            let first_lit = const_lit_str(ops.first()?)?;
            let last_lit = const_lit_str(ops.last()?)?;
            let quote = first_lit.chars().next()?;
            if (quote != '"' && quote != '\'') || !last_lit.ends_with(quote) {
                return None;
            }
            let mut prefix = first_lit[1..].to_string();
            let mut suffix = String::new();
            let mut seen_dynamic = false;
            for (idx, op) in ops.iter().enumerate().skip(1) {
                let is_last = idx + 1 == ops.len();
                if is_last {
                    let tail = &last_lit[..last_lit.len() - 1];
                    if seen_dynamic {
                        suffix.push_str(tail);
                    } else {
                        prefix.push_str(tail);
                    }
                    break;
                }
                if let Some(cval) = eval_const_string(op, semantic, const_strings, 0) {
                    if seen_dynamic {
                        suffix.push_str(&cval);
                    } else {
                        prefix.push_str(&cval);
                    }
                } else if !seen_dynamic {
                    seen_dynamic = true;
                } else {
                    suffix.push('0');
                }
            }
            if !seen_dynamic {
                return None;
            }
            let src = source.get(bin.span.start as usize..bin.span.end as usize)?.trim().to_string();
            Some((SpecifierEncoding::RawQuotes(quote), src, prefix, suffix))
        }
        _ => None,
    }
}

fn extract_raw_quoted_template_affixes(
    tpl: &TemplateLiteral<'_>,
    quote: char,
    semantic: &Semantic<'_>,
    const_strings: &BTreeMap<SymbolId, String>,
) -> Option<(String, String)> {
    let mut prefix = String::new();
    let mut suffix = String::new();
    let mut seen_dynamic = false;
    let last_idx = tpl.quasis.len().checked_sub(1)?;
    for (i, q) in tpl.quasis.iter().enumerate() {
        let mut text = q.value.cooked.as_ref()?.as_str()?;
        if i == 0 {
            text = text.strip_prefix(quote)?;
        }
        if i == last_idx {
            text = text.strip_suffix(quote)?;
        }
        if !seen_dynamic {
            prefix.push_str(text);
        } else {
            suffix.push_str(text);
        }
        if let Some(sub) = tpl.expressions.get(i) {
            if let Some(cval) = eval_const_string(sub, semantic, const_strings, 0) {
                if !seen_dynamic {
                    prefix.push_str(&cval);
                } else {
                    suffix.push_str(&cval);
                }
            } else if !seen_dynamic {
                seen_dynamic = true;
            } else {
                suffix.push('0');
            }
        }
    }
    seen_dynamic.then_some((prefix, suffix))
}

fn is_consumed_as_unquoted_module_specifier(semantic: &Semantic<'_>, ref_node_id: NodeId) -> bool {
    let nodes = semantic.nodes();
    let ref_span = nodes.get_node(ref_node_id).span();
    let parent = nodes.parent_node(ref_node_id);
    match parent.kind() {
        AstKind::TemplateLiteral(tpl) => {
            let Some(expr_idx) = tpl.expressions.iter().position(|e| e.span() == ref_span) else {
                return false;
            };
            let before = tpl.quasis.get(expr_idx).and_then(|q| q.value.cooked.as_ref()?.as_str()).unwrap_or("");
            let after = tpl.quasis.get(expr_idx + 1).and_then(|q| q.value.cooked.as_ref()?.as_str()).unwrap_or("");
            looks_like_import_or_export_specifier_slot(before, after, tpl, expr_idx)
        }
        AstKind::BinaryExpression(bin) if bin.operator == BinaryOperator::Addition => {
            // Walk up to the root `+` chain and check adjacent string operands.
            let mut cur_id = parent.id();
            loop {
                let p = nodes.parent_node(cur_id);
                if matches!(p.kind(), AstKind::BinaryExpression(pb) if pb.operator == BinaryOperator::Addition) {
                    cur_id = p.id();
                } else {
                    break;
                }
            }
            let AstKind::BinaryExpression(root) = nodes.get_node(cur_id).kind() else { return false };
            let mut ops = Vec::new();
            flatten_plus_operands_from_bin(root, &mut ops);
            let Some(pos) = ops.iter().position(|e| e.span() == ref_span) else { return false };
            let before = pos.checked_sub(1).and_then(|i| const_lit_str(ops[i])).unwrap_or("");
            let after = ops.get(pos + 1).and_then(|e| const_lit_str(e)).unwrap_or("");
            is_unquoted_specifier_prefix(before) && is_clean_specifier_tail(after, before.ends_with("import("))
        }
        _ => false,
    }
}

fn looks_like_import_or_export_specifier_slot(before: &str, after: &str, tpl: &TemplateLiteral<'_>, expr_idx: usize) -> bool {
    if before.ends_with("import(") && is_dynamic_import_boundary(before.strip_suffix("import(").unwrap_or("")) {
        return after.starts_with(')');
    }
    if before.ends_with("import ") && is_stmt_boundary(before.strip_suffix("import ").unwrap_or("")) {
        return is_clean_specifier_tail(after, false);
    }
    if before.ends_with(" from ") {
        let tail_ok = is_clean_specifier_tail(after, false);
        if !tail_ok {
            return false;
        }
        // Check that `import ` or `export ` precedes ` from ` in this template's current line.
        let mut combined = String::new();
        for i in 0..=expr_idx {
            if let Some(c) = tpl.quasis[i].value.cooked.as_ref().and_then(|s| s.as_str()) {
                combined.push_str(c);
            }
            if i < expr_idx {
                combined.push_str("__EXPR__");
            }
        }
        let line = combined.rsplit('\n').next().unwrap_or(&combined).trim_start();
        return line.starts_with("import ") || line.starts_with("export ");
    }
    false
}

fn is_unquoted_specifier_prefix(before: &str) -> bool {
    if before.ends_with("import(") && is_dynamic_import_boundary(before.strip_suffix("import(").unwrap_or("")) {
        return true;
    }
    if before.ends_with("import ") && is_stmt_boundary(before.strip_suffix("import ").unwrap_or("")) {
        return true;
    }
    if before.ends_with(" from ") {
        let line = before.rsplit('\n').next().unwrap_or(before).trim_start();
        return line.starts_with("import ") || line.starts_with("export ");
    }
    false
}

fn is_stmt_boundary(prefix: &str) -> bool {
    let last_line = prefix.rsplit('\n').next().unwrap_or(prefix);
    if last_line.contains("//") {
        return false;
    }
    let trimmed = prefix.trim_end_matches([' ', '\t']);
    trimmed.is_empty() || trimmed.ends_with(['\n', '\r', ';', '{', '}'])
}

fn is_dynamic_import_boundary(prefix: &str) -> bool {
    let last_line = prefix.rsplit('\n').next().unwrap_or(prefix);
    if last_line.contains("//") {
        return false;
    }
    match prefix.chars().last() {
        None => true,
        Some(ch) => !ch.is_ascii_alphanumeric() && ch != '_' && ch != '$' && ch != '.',
    }
}

fn is_clean_specifier_tail(after: &str, is_dynamic: bool) -> bool {
    if is_dynamic {
        return after.starts_with(')');
    }
    if after.starts_with(" from ") {
        return false;
    }
    match after.chars().next() {
        None => true,
        Some(ch) => matches!(ch, '\n' | '\r' | ';' | ' ' | '\t' | '}' | ','),
    }
}

#[allow(clippy::too_many_arguments)]
fn extract_from_template(
    tpl: &TemplateLiteral<'_>,
    tpl_node_id: NodeId,
    semantic: &Semantic<'_>,
    source: &str,
    line_index: &LineIndex,
    const_strings: &BTreeMap<SymbolId, String>,
    bindings: Option<&ImportBindings>,
    quoted_spec_syms: &BTreeSet<SymbolId>,
) -> Vec<ImportEmissionSite> {
    let mut found: Vec<ImportEmissionSite> = Vec::new();
    let tpl_span = (tpl.span.start, tpl.span.end);
    let mut expr_idx = 0usize;

    while expr_idx < tpl.expressions.len() {
        let Some(q_before) = tpl.quasis.get(expr_idx) else { break };
        let Some(before_cooked) = q_before.value.cooked.as_ref().and_then(|c| c.as_str()) else {
            expr_idx += 1;
            continue;
        };
        let before_raw = q_before.value.raw.as_str();

        // 1. Dynamic import: `import(${JSON.stringify(spec)})` or `import("${spec}")` or `import('${spec}')`
        if let Some((site, next_idx)) = try_match_tpl_dynamic_import(
            tpl,
            expr_idx,
            before_cooked,
            before_raw,
            semantic,
            source,
            line_index,
            const_strings,
            bindings,
            quoted_spec_syms,
        ) {
            found.push(site);
            expr_idx = next_idx;
            continue;
        }

        // 2. Default import: `import ${binding} from ${JSON.stringify(spec)}` / `import ${binding} from "${spec}"`
        //    or static identifier binding: `import foo from ${JSON.stringify(spec)}` / `import foo from "${spec}"`
        if let Some((site, next_idx)) = try_match_tpl_default_import(
            tpl,
            expr_idx,
            before_cooked,
            before_raw,
            semantic,
            source,
            line_index,
            const_strings,
            bindings,
            quoted_spec_syms,
        ) {
            found.push(site);
            expr_idx = next_idx;
            continue;
        }

        // 3. Side-effect import: `import ${JSON.stringify(spec)}` / `import "${spec}"` / `import '${spec}'`
        if let Some((site, next_idx)) = try_match_tpl_side_effect_import(
            tpl,
            expr_idx,
            before_cooked,
            before_raw,
            semantic,
            source,
            line_index,
            const_strings,
            bindings,
            quoted_spec_syms,
        ) {
            found.push(site);
            expr_idx = next_idx;
            continue;
        }

        expr_idx += 1;
    }

    // Attach adjacent single-use immutable temporary metadata only when the template has 1 import site.
    if found.len() == 1 {
        found[0].inline_temp = detect_inline_temp(semantic, tpl_node_id, tpl_span);
    }

    found
}

#[allow(clippy::too_many_arguments)]
fn try_match_tpl_dynamic_import(
    tpl: &TemplateLiteral<'_>,
    expr_idx: usize,
    before_cooked: &str,
    before_raw: &str,
    semantic: &Semantic<'_>,
    source: &str,
    line_index: &LineIndex,
    const_strings: &BTreeMap<SymbolId, String>,
    bindings: Option<&ImportBindings>,
    quoted_spec_syms: &BTreeSet<SymbolId>,
) -> Option<(ImportEmissionSite, usize)> {
    let q_before = &tpl.quasis[expr_idx];
    // Variant A: `import(${JSON.stringify(spec)})` or `import(${String(spec)})`
    if let Some(prefix) = before_cooked.strip_suffix("import(")
        && before_raw.ends_with("import(")
        && is_dynamic_import_boundary(prefix)
    {
        let expr = &tpl.expressions[expr_idx];
        if is_quoted_spec_ref(expr, semantic, quoted_spec_syms) || expr_has_hazard(expr) {
            return None;
        }
        let q_after = tpl.quasis.get(expr_idx + 1)?;
        let after_cooked = q_after.value.cooked.as_ref()?.as_str()?;
        let after_raw = q_after.value.raw.as_str();
        if !after_cooked.starts_with(')') || !after_raw.starts_with(')') {
            return None;
        }
        let (encoding, spec_arg) = match_specifier_encoder(expr, semantic)?;
        let sp = spec_arg.span();
        let spec_expr_source = source.get(sp.start as usize..sp.end as usize)?.trim().to_string();
        let (spec_static_prefix, spec_static_suffix) = extract_spec_static_affixes(spec_arg, semantic, const_strings);

        let frag_start = q_before.span.end - "import(".len() as u32;
        let frag_end = q_after.span.start + 1;
        let host = template_host(tpl, frag_start, frag_end);
        let expr_span = (tpl.span.start, tpl.span.end);
        let proof_imports = collect_proof_imports_in_span(semantic, (frag_start, frag_end), bindings);
        return Some((
            ImportEmissionSite {
                span: line_index.span(frag_start, frag_end),
                form: ImportEmissionForm::DynamicImport,
                encoding,
                expr_span,
                host,
                spec_expr_source,
                binding_expr_source: None,
                spec_static_prefix,
                spec_static_suffix,
                inline_temp: None,
                proof_imports,
                round_trip: RoundTripResult::default(),
            },
            expr_idx + 1,
        ));
    }

    // Variant B: `import("${...}")` or `import('${...}')`
    for quote in ['"', '\''] {
        let opener = if quote == '"' { "import(\"" } else { "import('" };
        let closer = if quote == '"' { "\")" } else { "')" };
        if let Some(prefix) = before_cooked.strip_suffix(opener)
            && before_raw.ends_with(opener)
            && is_dynamic_import_boundary(prefix)
            && let Some((end_q, close_byte_offset, spec_prefix, spec_suffix, spec_src)) =
                scan_raw_quoted_template_spec(tpl, expr_idx, quote, Some(')'), semantic, source, const_strings)
        {
            let frag_start = q_before.span.end - opener.len() as u32;
            let frag_end = tpl.quasis[end_q].span.start + close_byte_offset + closer.len() as u32;
            let host = template_host(tpl, frag_start, frag_end);
            let expr_span = (tpl.span.start, tpl.span.end);
            let proof_imports = collect_proof_imports_in_span(semantic, (frag_start, frag_end), bindings);
            return Some((
                ImportEmissionSite {
                    span: line_index.span(frag_start, frag_end),
                    form: ImportEmissionForm::DynamicImport,
                    encoding: SpecifierEncoding::RawQuotes(quote),
                    expr_span,
                    host,
                    spec_expr_source: spec_src,
                    binding_expr_source: None,
                    spec_static_prefix: spec_prefix,
                    spec_static_suffix: spec_suffix,
                    inline_temp: None,
                    proof_imports,
                    round_trip: RoundTripResult::default(),
                },
                end_q,
            ));
        }
    }

    None
}

#[allow(clippy::too_many_arguments)]
fn try_match_tpl_default_import(
    tpl: &TemplateLiteral<'_>,
    expr_idx: usize,
    before_cooked: &str,
    before_raw: &str,
    semantic: &Semantic<'_>,
    source: &str,
    line_index: &LineIndex,
    const_strings: &BTreeMap<SymbolId, String>,
    bindings: Option<&ImportBindings>,
    quoted_spec_syms: &BTreeSet<SymbolId>,
) -> Option<(ImportEmissionSite, usize)> {
    let q_before = &tpl.quasis[expr_idx];

    // Variant 1: dynamic binding `import ${binding} from ...`
    if let Some(prefix) = before_cooked.strip_suffix("import ")
        && before_raw.ends_with("import ")
        && is_stmt_boundary(prefix)
        && expr_idx + 1 < tpl.expressions.len()
    {
        let binding_expr = &tpl.expressions[expr_idx];
        if !expr_has_hazard(binding_expr)
            && match_json_stringify_arg(binding_expr, semantic).is_none()
            && let Some(q_mid) = tpl.quasis.get(expr_idx + 1)
            && let Some(mid_cooked) = q_mid.value.cooked.as_ref().and_then(|c| c.as_str())
        {
            let mid_raw = q_mid.value.raw.as_str();
            let b_sp = binding_expr.span();
            let binding_src = source.get(b_sp.start as usize..b_sp.end as usize)?.trim().to_string();
            let frag_start = q_before.span.end - "import ".len() as u32;

            // 1A: `import ${binding} from ${JSON.stringify(spec)}` / `${String(spec)}`
            if mid_cooked == " from " && mid_raw == " from " {
                let spec_node = &tpl.expressions[expr_idx + 1];
                if !is_quoted_spec_ref(spec_node, semantic, quoted_spec_syms)
                    && !expr_has_hazard(spec_node)
                    && let Some((encoding, spec_arg)) = match_specifier_encoder(spec_node, semantic)
                    && let Some(q_after) = tpl.quasis.get(expr_idx + 2)
                    && let Some(after_cooked) = q_after.value.cooked.as_ref().and_then(|c| c.as_str())
                    && is_clean_specifier_tail(after_cooked, false)
                {
                    let sp = spec_arg.span();
                    let spec_expr_source = source.get(sp.start as usize..sp.end as usize)?.trim().to_string();
                    let (spec_static_prefix, spec_static_suffix) = extract_spec_static_affixes(spec_arg, semantic, const_strings);
                    let frag_end = q_after.span.start;
                    let host = template_host(tpl, frag_start, frag_end);
                    let expr_span = (tpl.span.start, tpl.span.end);
                    let proof_imports = collect_proof_imports_in_span(semantic, (frag_start, frag_end), bindings);
                    return Some((
                        ImportEmissionSite {
                            span: line_index.span(frag_start, frag_end),
                            form: ImportEmissionForm::DefaultImport,
                            encoding,
                            expr_span,
                            host,
                            spec_expr_source,
                            binding_expr_source: Some(binding_src),
                            spec_static_prefix,
                            spec_static_suffix,
                            inline_temp: None,
                            proof_imports,
                            round_trip: RoundTripResult::default(),
                        },
                        expr_idx + 2,
                    ));
                }
            }

            // 1B: `import ${binding} from "${spec}"` / `import ${binding} from '${spec}'`
            for quote in ['"', '\''] {
                let mid_expected = if quote == '"' { " from \"" } else { " from '" };
                if mid_cooked == mid_expected
                    && mid_raw == mid_expected
                    && let Some((end_q, close_byte_offset, spec_prefix, spec_suffix, spec_src)) =
                        scan_raw_quoted_template_spec(tpl, expr_idx + 1, quote, None, semantic, source, const_strings)
                {
                    let frag_end = tpl.quasis[end_q].span.start + close_byte_offset + 1;
                    let host = template_host(tpl, frag_start, frag_end);
                    let expr_span = (tpl.span.start, tpl.span.end);
                    let proof_imports = collect_proof_imports_in_span(semantic, (frag_start, frag_end), bindings);
                    return Some((
                        ImportEmissionSite {
                            span: line_index.span(frag_start, frag_end),
                            form: ImportEmissionForm::DefaultImport,
                            encoding: SpecifierEncoding::RawQuotes(quote),
                            expr_span,
                            host,
                            spec_expr_source: spec_src,
                            binding_expr_source: Some(binding_src),
                            spec_static_prefix: spec_prefix,
                            spec_static_suffix: spec_suffix,
                            inline_temp: None,
                            proof_imports,
                            round_trip: RoundTripResult::default(),
                        },
                        end_q,
                    ));
                }
            }
        }
    }

    // Variant 2: static identifier binding `import _foo from ${JSON.stringify(spec)}` / `import _foo from "${spec}"`
    if let Some((ident, needle_len, raw_quote)) = match_static_default_import_header(before_cooked, before_raw) {
        let frag_start = q_before.span.end - needle_len as u32;
        let binding_src = serde_json::to_string(&ident).ok()?;
        match raw_quote {
            None => {
                let spec_node = &tpl.expressions[expr_idx];
                if !is_quoted_spec_ref(spec_node, semantic, quoted_spec_syms)
                    && !expr_has_hazard(spec_node)
                    && let Some((encoding, spec_arg)) = match_specifier_encoder(spec_node, semantic)
                    && let Some(q_after) = tpl.quasis.get(expr_idx + 1)
                    && let Some(after_cooked) = q_after.value.cooked.as_ref().and_then(|c| c.as_str())
                    && is_clean_specifier_tail(after_cooked, false)
                {
                    let sp = spec_arg.span();
                    let spec_expr_source = source.get(sp.start as usize..sp.end as usize)?.trim().to_string();
                    let (spec_static_prefix, spec_static_suffix) = extract_spec_static_affixes(spec_arg, semantic, const_strings);
                    let frag_end = q_after.span.start;
                    let host = template_host(tpl, frag_start, frag_end);
                    let expr_span = (tpl.span.start, tpl.span.end);
                    let proof_imports = collect_proof_imports_in_span(semantic, (frag_start, frag_end), bindings);
                    return Some((
                        ImportEmissionSite {
                            span: line_index.span(frag_start, frag_end),
                            form: ImportEmissionForm::DefaultImport,
                            encoding,
                            expr_span,
                            host,
                            spec_expr_source,
                            binding_expr_source: Some(binding_src),
                            spec_static_prefix,
                            spec_static_suffix,
                            inline_temp: None,
                            proof_imports,
                            round_trip: RoundTripResult::default(),
                        },
                        expr_idx + 1,
                    ));
                }
            }
            Some(quote) => {
                if let Some((end_q, close_byte_offset, spec_prefix, spec_suffix, spec_src)) =
                    scan_raw_quoted_template_spec(tpl, expr_idx, quote, None, semantic, source, const_strings)
                {
                    let frag_end = tpl.quasis[end_q].span.start + close_byte_offset + 1;
                    let host = template_host(tpl, frag_start, frag_end);
                    let expr_span = (tpl.span.start, tpl.span.end);
                    let proof_imports = collect_proof_imports_in_span(semantic, (frag_start, frag_end), bindings);
                    return Some((
                        ImportEmissionSite {
                            span: line_index.span(frag_start, frag_end),
                            form: ImportEmissionForm::DefaultImport,
                            encoding: SpecifierEncoding::RawQuotes(quote),
                            expr_span,
                            host,
                            spec_expr_source: spec_src,
                            binding_expr_source: Some(binding_src),
                            spec_static_prefix: spec_prefix,
                            spec_static_suffix: spec_suffix,
                            inline_temp: None,
                            proof_imports,
                            round_trip: RoundTripResult::default(),
                        },
                        end_q,
                    ));
                }
            }
        }
    }

    None
}

fn match_static_default_import_header(before_cooked: &str, before_raw: &str) -> Option<(String, usize, Option<char>)> {
    let (tail_suffix, quote) = if before_cooked.ends_with(" from \"") && before_raw.ends_with(" from \"") {
        (" from \"", Some('"'))
    } else if before_cooked.ends_with(" from '") && before_raw.ends_with(" from '") {
        (" from '", Some('\''))
    } else if before_cooked.ends_with(" from ") && before_raw.ends_with(" from ") {
        (" from ", None)
    } else {
        return None;
    };

    let head_cooked = before_cooked.strip_suffix(tail_suffix)?;
    let head_raw = before_raw.strip_suffix(tail_suffix)?;
    let ident_len = head_cooked.bytes().rev().take_while(|&b| b.is_ascii_alphanumeric() || b == b'_' || b == b'$').count();
    if ident_len == 0 {
        return None;
    }
    let ident = &head_cooked[head_cooked.len() - ident_len..];
    if ident.as_bytes()[0].is_ascii_digit() || matches!(ident, "import" | "export" | "from" | "default" | "type") {
        return None;
    }
    let before_ident_cooked = &head_cooked[..head_cooked.len() - ident_len];
    let before_ident_raw = head_raw.strip_suffix(ident)?;
    let prefix = before_ident_cooked.strip_suffix("import ")?;
    if !before_ident_raw.ends_with("import ") || !is_stmt_boundary(prefix) {
        return None;
    }
    let needle_len = "import ".len() + ident.len() + tail_suffix.len();
    Some((ident.to_string(), needle_len, quote))
}

#[allow(clippy::too_many_arguments)]
fn try_match_tpl_side_effect_import(
    tpl: &TemplateLiteral<'_>,
    expr_idx: usize,
    before_cooked: &str,
    before_raw: &str,
    semantic: &Semantic<'_>,
    source: &str,
    line_index: &LineIndex,
    const_strings: &BTreeMap<SymbolId, String>,
    bindings: Option<&ImportBindings>,
    quoted_spec_syms: &BTreeSet<SymbolId>,
) -> Option<(ImportEmissionSite, usize)> {
    let q_before = &tpl.quasis[expr_idx];

    // Variant A: `import ${JSON.stringify(spec)}` / `import ${String(spec)}`
    if let Some(prefix) = before_cooked.strip_suffix("import ")
        && before_raw.ends_with("import ")
        && is_stmt_boundary(prefix)
    {
        let expr = &tpl.expressions[expr_idx];
        if is_quoted_spec_ref(expr, semantic, quoted_spec_syms) || expr_has_hazard(expr) {
            return None;
        }
        let q_after = tpl.quasis.get(expr_idx + 1)?;
        let after_cooked = q_after.value.cooked.as_ref()?.as_str()?;
        if !is_clean_specifier_tail(after_cooked, false) {
            return None;
        }
        let (encoding, spec_arg) = match_specifier_encoder(expr, semantic)?;
        let sp = spec_arg.span();
        let spec_expr_source = source.get(sp.start as usize..sp.end as usize)?.trim().to_string();
        let (spec_static_prefix, spec_static_suffix) = extract_spec_static_affixes(spec_arg, semantic, const_strings);

        let frag_start = q_before.span.end - "import ".len() as u32;
        let frag_end = q_after.span.start;
        let host = template_host(tpl, frag_start, frag_end);
        let expr_span = (tpl.span.start, tpl.span.end);
        let proof_imports = collect_proof_imports_in_span(semantic, (frag_start, frag_end), bindings);
        return Some((
            ImportEmissionSite {
                span: line_index.span(frag_start, frag_end),
                form: ImportEmissionForm::SideEffectImport,
                encoding,
                expr_span,
                host,
                spec_expr_source,
                binding_expr_source: None,
                spec_static_prefix,
                spec_static_suffix,
                inline_temp: None,
                proof_imports,
                round_trip: RoundTripResult::default(),
            },
            expr_idx + 1,
        ));
    }

    // Variant B: `import "${spec}"` / `import '${spec}'`
    for quote in ['"', '\''] {
        let opener = if quote == '"' { "import \"" } else { "import '" };
        if let Some(prefix) = before_cooked.strip_suffix(opener)
            && before_raw.ends_with(opener)
            && is_stmt_boundary(prefix)
            && let Some((end_q, close_byte_offset, spec_prefix, spec_suffix, spec_src)) =
                scan_raw_quoted_template_spec(tpl, expr_idx, quote, None, semantic, source, const_strings)
        {
            let frag_start = q_before.span.end - opener.len() as u32;
            let frag_end = tpl.quasis[end_q].span.start + close_byte_offset + 1;
            let host = template_host(tpl, frag_start, frag_end);
            let expr_span = (tpl.span.start, tpl.span.end);
            let proof_imports = collect_proof_imports_in_span(semantic, (frag_start, frag_end), bindings);
            return Some((
                ImportEmissionSite {
                    span: line_index.span(frag_start, frag_end),
                    form: ImportEmissionForm::SideEffectImport,
                    encoding: SpecifierEncoding::RawQuotes(quote),
                    expr_span,
                    host,
                    spec_expr_source: spec_src,
                    binding_expr_source: None,
                    spec_static_prefix: spec_prefix,
                    spec_static_suffix: spec_suffix,
                    inline_temp: None,
                    proof_imports,
                    round_trip: RoundTripResult::default(),
                },
                end_q,
            ));
        }
    }

    None
}

/// Scan from `start_expr_idx` across one or more `${...}` interpolations inside raw quotes until
/// a matching closing quote (and optional `)` for `import(...)`).
fn scan_raw_quoted_template_spec(
    tpl: &TemplateLiteral<'_>,
    start_expr_idx: usize,
    quote: char,
    expected_after_quote: Option<char>,
    semantic: &Semantic<'_>,
    source: &str,
    const_strings: &BTreeMap<SymbolId, String>,
) -> Option<(usize, u32, String, String, String)> {
    let mut prefix = String::new();
    let mut suffix = String::new();
    let mut seen_dynamic = false;
    let mut spec_src = String::new();

    for i in start_expr_idx..tpl.expressions.len() {
        let expr = &tpl.expressions[i];
        if expr_has_hazard(expr) {
            return None;
        }
        if let Some(cval) = eval_const_string(expr, semantic, const_strings, 0) {
            if !seen_dynamic {
                prefix.push_str(&cval);
            } else {
                suffix.push_str(&cval);
            }
        } else if !seen_dynamic {
            seen_dynamic = true;
            let sp = expr.span();
            spec_src = source.get(sp.start as usize..sp.end as usize)?.trim().to_string();
        } else {
            suffix.push('0');
        }

        let next_q = i + 1;
        let q = tpl.quasis.get(next_q)?;
        let cooked = q.value.cooked.as_ref()?.as_str()?;
        let raw = q.value.raw.as_str();

        if let Some(q_pos_cooked) = cooked.find(quote) {
            let inside = &cooked[..q_pos_cooked];
            let after_quote = &cooked[q_pos_cooked + 1..];
            if let Some(req) = expected_after_quote {
                if !after_quote.starts_with(req) {
                    return None;
                }
            } else if !is_clean_specifier_tail(after_quote, false) {
                return None;
            }
            if !seen_dynamic {
                return None;
            }
            suffix.push_str(inside);
            let close_byte_offset = raw.find(quote)? as u32;
            return Some((next_q, close_byte_offset, prefix, suffix, spec_src));
        }
        if !seen_dynamic {
            prefix.push_str(cooked);
        } else {
            suffix.push_str(cooked);
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn extract_from_concat(
    bin: &oxc_ast::ast::BinaryExpression<'_>,
    bin_node_id: NodeId,
    semantic: &Semantic<'_>,
    source: &str,
    line_index: &LineIndex,
    const_strings: &BTreeMap<SymbolId, String>,
    bindings: Option<&ImportBindings>,
    quoted_spec_syms: &BTreeSet<SymbolId>,
) -> Option<ImportEmissionSite> {
    let mut ops = Vec::new();
    flatten_plus_operands_from_bin(bin, &mut ops);
    if ops.len() < 2 {
        return None;
    }

    let expr_span = (bin.span.start, bin.span.end);

    for i in 0..ops.len().saturating_sub(1) {
        let Some(left_lit) = const_lit_str(ops[i]) else { continue };

        // 1. Dynamic import: `'import(' + JSON.stringify(x) + ')'` or `'import("' + x + '")'`
        if let Some(prefix) = left_lit.strip_suffix("import(")
            && is_dynamic_import_boundary(prefix)
            && i + 2 < ops.len()
            && let Some(right_lit) = const_lit_str(ops[i + 2])
            && let Some(tail) = right_lit.strip_prefix(')')
            && !is_quoted_spec_ref(ops[i + 1], semantic, quoted_spec_syms)
            && !expr_has_hazard(ops[i + 1])
            && let Some((encoding, spec_arg)) = match_specifier_encoder(ops[i + 1], semantic)
        {
            let sp = spec_arg.span();
            let spec_expr_source = source.get(sp.start as usize..sp.end as usize)?.trim().to_string();
            let (spec_static_prefix, spec_static_suffix) = extract_spec_static_affixes(spec_arg, semantic, const_strings);
            let frag_start = ops[i].span().start;
            let frag_end = ops[i + 2].span().end;
            let lead_lit = (!prefix.is_empty()).then(|| prefix.to_string());
            let tail_lit = (!tail.is_empty()).then(|| tail.to_string());
            let host = if frag_start == expr_span.0 && frag_end == expr_span.1 && lead_lit.is_none() && tail_lit.is_none() {
                ImportSiteHost::WholeExpr
            } else {
                ImportSiteHost::ConcatChain { frag_start, frag_end, lead_lit, tail_lit }
            };
            let proof_imports = collect_proof_imports_in_span(semantic, (frag_start, frag_end), bindings);
            return Some(ImportEmissionSite {
                span: line_index.span(frag_start, frag_end),
                form: ImportEmissionForm::DynamicImport,
                encoding,
                expr_span,
                host,
                spec_expr_source,
                binding_expr_source: None,
                spec_static_prefix,
                spec_static_suffix,
                inline_temp: detect_inline_temp(semantic, bin_node_id, expr_span),
                proof_imports,
                round_trip: RoundTripResult::default(),
            });
        }

        // 2. Default import: `'import ' + binding + ' from ' + JSON.stringify(x)`
        if let Some(prefix) = left_lit.strip_suffix("import ")
            && is_stmt_boundary(prefix)
            && i + 3 < ops.len()
            && const_lit_str(ops[i + 2]) == Some(" from ")
            && !expr_has_hazard(ops[i + 1])
            && !expr_has_hazard(ops[i + 3])
            && !is_quoted_spec_ref(ops[i + 3], semantic, quoted_spec_syms)
            && let Some((encoding, spec_arg)) = match_specifier_encoder(ops[i + 3], semantic)
        {
            let tail_ok = ops.get(i + 4).and_then(|e| const_lit_str(e)).is_none_or(|t| is_clean_specifier_tail(t, false));
            if tail_ok {
                let b_sp = ops[i + 1].span();
                let binding_src = source.get(b_sp.start as usize..b_sp.end as usize)?.trim().to_string();
                let sp = spec_arg.span();
                let spec_expr_source = source.get(sp.start as usize..sp.end as usize)?.trim().to_string();
                let (spec_static_prefix, spec_static_suffix) = extract_spec_static_affixes(spec_arg, semantic, const_strings);
                let frag_start = ops[i].span().start;
                let frag_end = ops[i + 3].span().end;
                let lead_lit = (!prefix.is_empty()).then(|| prefix.to_string());
                let host = if frag_start == expr_span.0 && frag_end == expr_span.1 && lead_lit.is_none() {
                    ImportSiteHost::WholeExpr
                } else {
                    ImportSiteHost::ConcatChain { frag_start, frag_end, lead_lit, tail_lit: None }
                };
                let proof_imports = collect_proof_imports_in_span(semantic, (frag_start, frag_end), bindings);
                return Some(ImportEmissionSite {
                    span: line_index.span(frag_start, frag_end),
                    form: ImportEmissionForm::DefaultImport,
                    encoding,
                    expr_span,
                    host,
                    spec_expr_source,
                    binding_expr_source: Some(binding_src),
                    spec_static_prefix,
                    spec_static_suffix,
                    inline_temp: detect_inline_temp(semantic, bin_node_id, expr_span),
                    proof_imports,
                    round_trip: RoundTripResult::default(),
                });
            }
        }

        // 3. Side-effect import: `'import ' + JSON.stringify(x)` or `'import "' + x + '"'`
        if let Some(prefix) = left_lit.strip_suffix("import ")
            && is_stmt_boundary(prefix)
            && !is_quoted_spec_ref(ops[i + 1], semantic, quoted_spec_syms)
            && !expr_has_hazard(ops[i + 1])
            && let Some((encoding, spec_arg)) = match_specifier_encoder(ops[i + 1], semantic)
        {
            let tail_ok = ops.get(i + 2).and_then(|e| const_lit_str(e)).is_none_or(|t| is_clean_specifier_tail(t, false));
            if tail_ok {
                let sp = spec_arg.span();
                let spec_expr_source = source.get(sp.start as usize..sp.end as usize)?.trim().to_string();
                let (spec_static_prefix, spec_static_suffix) = extract_spec_static_affixes(spec_arg, semantic, const_strings);
                let frag_start = ops[i].span().start;
                let frag_end = ops[i + 1].span().end;
                let lead_lit = (!prefix.is_empty()).then(|| prefix.to_string());
                let host = if frag_start == expr_span.0 && frag_end == expr_span.1 && lead_lit.is_none() {
                    ImportSiteHost::WholeExpr
                } else {
                    ImportSiteHost::ConcatChain { frag_start, frag_end, lead_lit, tail_lit: None }
                };
                let proof_imports = collect_proof_imports_in_span(semantic, (frag_start, frag_end), bindings);
                return Some(ImportEmissionSite {
                    span: line_index.span(frag_start, frag_end),
                    form: ImportEmissionForm::SideEffectImport,
                    encoding,
                    expr_span,
                    host,
                    spec_expr_source,
                    binding_expr_source: None,
                    spec_static_prefix,
                    spec_static_suffix,
                    inline_temp: detect_inline_temp(semantic, bin_node_id, expr_span),
                    proof_imports,
                    round_trip: RoundTripResult::default(),
                });
            }
        }

        // 4. Raw-quoted `+` concatenations: `'import "' + x + '"'` / `'import("' + x + '")'`
        for quote in ['"', '\''] {
            let dyn_open = if quote == '"' { "import(\"" } else { "import('" };
            let dyn_close = if quote == '"' { "\")" } else { "')" };
            if let Some(prefix) = left_lit.strip_suffix(dyn_open)
                && is_dynamic_import_boundary(prefix)
                && i + 2 < ops.len()
                && !expr_has_hazard(ops[i + 1])
                && let Some(right_lit) = const_lit_str(ops[i + 2])
                && let Some(tail) = right_lit.strip_prefix(dyn_close)
            {
                let sp = ops[i + 1].span();
                let spec_expr_source = source.get(sp.start as usize..sp.end as usize)?.trim().to_string();
                let (spec_static_prefix, spec_static_suffix) = extract_spec_static_affixes(ops[i + 1], semantic, const_strings);
                let frag_start = ops[i].span().start;
                let frag_end = ops[i + 2].span().end;
                let lead_lit = (!prefix.is_empty()).then(|| prefix.to_string());
                let tail_lit = (!tail.is_empty()).then(|| tail.to_string());
                let proof_imports = collect_proof_imports_in_span(semantic, (frag_start, frag_end), bindings);
                return Some(ImportEmissionSite {
                    span: line_index.span(frag_start, frag_end),
                    form: ImportEmissionForm::DynamicImport,
                    encoding: SpecifierEncoding::RawQuotes(quote),
                    expr_span,
                    host: ImportSiteHost::ConcatChain { frag_start, frag_end, lead_lit, tail_lit },
                    spec_expr_source,
                    binding_expr_source: None,
                    spec_static_prefix,
                    spec_static_suffix,
                    inline_temp: detect_inline_temp(semantic, bin_node_id, expr_span),
                    proof_imports,
                    round_trip: RoundTripResult::default(),
                });
            }

            let side_open = if quote == '"' { "import \"" } else { "import '" };
            if let Some(prefix) = left_lit.strip_suffix(side_open)
                && is_stmt_boundary(prefix)
                && i + 2 < ops.len()
                && !expr_has_hazard(ops[i + 1])
                && let Some(right_lit) = const_lit_str(ops[i + 2])
                && let Some(tail) = right_lit.strip_prefix(quote)
                && is_clean_specifier_tail(tail, false)
            {
                let sp = ops[i + 1].span();
                let spec_expr_source = source.get(sp.start as usize..sp.end as usize)?.trim().to_string();
                let (spec_static_prefix, spec_static_suffix) = extract_spec_static_affixes(ops[i + 1], semantic, const_strings);
                let frag_start = ops[i].span().start;
                let frag_end = ops[i + 2].span().end;
                let lead_lit = (!prefix.is_empty()).then(|| prefix.to_string());
                let tail_lit = (!tail.is_empty()).then(|| tail.to_string());
                let proof_imports = collect_proof_imports_in_span(semantic, (frag_start, frag_end), bindings);
                return Some(ImportEmissionSite {
                    span: line_index.span(frag_start, frag_end),
                    form: ImportEmissionForm::SideEffectImport,
                    encoding: SpecifierEncoding::RawQuotes(quote),
                    expr_span,
                    host: ImportSiteHost::ConcatChain { frag_start, frag_end, lead_lit, tail_lit },
                    spec_expr_source,
                    binding_expr_source: None,
                    spec_static_prefix,
                    spec_static_suffix,
                    inline_temp: detect_inline_temp(semantic, bin_node_id, expr_span),
                    proof_imports,
                    round_trip: RoundTripResult::default(),
                });
            }
        }
    }

    None
}

fn template_host(tpl: &TemplateLiteral<'_>, frag_start: u32, frag_end: u32) -> ImportSiteHost {
    if frag_start == tpl.span.start + 1 && frag_end + 1 == tpl.span.end {
        ImportSiteHost::WholeExpr
    } else {
        ImportSiteHost::TemplateFragment { frag_start, frag_end }
    }
}

/// Detect an adjacent single-use immutable local temporary (`const tmp = <expr>; <next_stmt using tmp>`)
/// safe to inline at its sole read without reordering side effects.
fn detect_inline_temp(semantic: &Semantic<'_>, expr_node_id: NodeId, expr_span: (u32, u32)) -> Option<InlineTempSite> {
    let nodes = semantic.nodes();
    let scoping = semantic.scoping();

    let decl_node = nodes.parent_node(expr_node_id);
    let AstKind::VariableDeclarator(declarator) = decl_node.kind() else { return None };
    let init = declarator.init.as_ref()?;
    if (init.span().start, init.span().end) != expr_span {
        return None;
    }
    let bid = declarator.id.get_binding_identifier()?;
    let tmp_sym = bid.symbol_id.get()?;

    let var_decl_node = nodes.parent_node(decl_node.id());
    let AstKind::VariableDeclaration(var_decl) = var_decl_node.kind() else { return None };
    if var_decl.kind != VariableDeclarationKind::Const || var_decl.declarations.len() != 1 || var_decl.declare {
        return None;
    }

    let refs: Vec<_> = scoping.get_resolved_references(tmp_sym).collect();
    if refs.len() != 1 || refs[0].is_write() || refs[0].is_type() {
        return None;
    }
    let ref_node = nodes.get_node(refs[0].node_id());
    let ref_span = ref_node.span();
    // Do not inline a template/string expression inside another template literal interpolation (`${...}`).
    if matches!(nodes.parent_node(refs[0].node_id()).kind(), AstKind::TemplateLiteral(_)) {
        return None;
    }

    let container = nodes.parent_node(var_decl_node.id());
    let stmts: &[Statement<'_>] = match container.kind() {
        AstKind::BlockStatement(b) => &b.body,
        AstKind::FunctionBody(b) => &b.statements,
        _ => return None,
    };
    let pos = stmts.iter().position(|s| s.span() == var_decl.span)?;
    let next_stmt = stmts.get(pos + 1)?;
    let next_span = next_stmt.span();
    if !next_span.contains_inclusive(ref_span) {
        return None;
    }

    // Ensure no call, constructor, await, assignment, or update completes before `tmp` is read in `next_stmt`.
    for n in nodes.iter() {
        let sp = n.kind().span();
        if sp.start < next_span.start || sp.end > ref_span.start {
            continue;
        }
        if matches!(
            n.kind(),
            AstKind::CallExpression(_)
                | AstKind::NewExpression(_)
                | AstKind::AwaitExpression(_)
                | AstKind::AssignmentExpression(_)
                | AstKind::UpdateExpression(_)
        ) {
            return None;
        }
    }

    Some(InlineTempSite {
        name: bid.name.to_string(),
        decl_stmt_span: (var_decl.span.start, var_decl.span.end),
        single_use_span: (ref_span.start, ref_span.end),
    })
}

pub(crate) fn match_json_stringify_arg<'a>(expr: &'a Expression<'a>, semantic: &Semantic<'a>) -> Option<&'a Expression<'a>> {
    let Expression::CallExpression(call) = unwrap_parens(expr) else { return None };
    if call.optional || call.type_arguments.is_some() || call.arguments.len() != 1 {
        return None;
    }
    let Expression::StaticMemberExpression(mem) = unwrap_parens(&call.callee) else { return None };
    if mem.optional || mem.property.name.as_str() != "stringify" || !is_global_json_obj(&mem.object, semantic) {
        return None;
    }
    call.arguments[0].as_expression()
}

pub(crate) fn match_global_string_arg<'a>(expr: &'a Expression<'a>, semantic: &Semantic<'a>) -> Option<&'a Expression<'a>> {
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
    call.arguments[0].as_expression()
}

pub(crate) fn is_global_json_obj(expr: &Expression<'_>, semantic: &Semantic<'_>) -> bool {
    is_global_ident(expr, "JSON", semantic)
        || matches!(
            unwrap_parens(expr),
            Expression::StaticMemberExpression(m)
                if !m.optional && m.property.name.as_str() == "JSON" && is_global_ident(&m.object, "globalThis", semantic)
        )
}

fn match_specifier_encoder<'a>(expr: &'a Expression<'a>, semantic: &Semantic<'a>) -> Option<(SpecifierEncoding, &'a Expression<'a>)> {
    if let Some(arg) = match_json_stringify_arg(expr, semantic) {
        return Some((SpecifierEncoding::JsonStringify, arg));
    }
    if let Some(arg) = match_global_string_arg(expr, semantic) {
        return Some((SpecifierEncoding::Other, arg));
    }
    None
}

fn is_quoted_spec_ref(expr: &Expression<'_>, semantic: &Semantic<'_>, quoted_spec_syms: &BTreeSet<SymbolId>) -> bool {
    let Expression::Identifier(id) = unwrap_parens(expr) else { return false };
    id.reference_id
        .get()
        .and_then(|rid| semantic.scoping().get_reference(rid).symbol_id())
        .is_some_and(|sym| quoted_spec_syms.contains(&sym))
}

fn const_lit_str<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match unwrap_parens(expr) {
        Expression::StringLiteral(s) => s.value.as_str(),
        Expression::TemplateLiteral(t) if t.expressions.is_empty() => t.quasis.first()?.value.cooked.as_ref()?.as_str(),
        _ => None,
    }
}

fn flatten_plus_operands<'a>(expr: &'a Expression<'a>, out: &mut Vec<&'a Expression<'a>>) {
    if let Expression::BinaryExpression(bin) = expr
        && bin.operator == BinaryOperator::Addition
    {
        flatten_plus_operands(&bin.left, out);
        flatten_plus_operands(&bin.right, out);
        return;
    }
    out.push(expr);
}

fn flatten_plus_operands_from_bin<'a>(bin: &'a oxc_ast::ast::BinaryExpression<'a>, out: &mut Vec<&'a Expression<'a>>) {
    flatten_plus_operands(&bin.left, out);
    flatten_plus_operands(&bin.right, out);
}

fn is_contained_in_any(span: (u32, u32), containers: &[(u32, u32)]) -> bool {
    containers.iter().any(|&(s, e)| span.0 >= s && span.1 <= e)
}

fn collect_proof_imports_in_span(semantic: &Semantic<'_>, span: (u32, u32), bindings: Option<&ImportBindings>) -> Vec<usize> {
    let Some(bindings) = bindings else { return Vec::new() };
    let mut out = BTreeSet::new();
    let scoping = semantic.scoping();
    for node in semantic.nodes().iter() {
        let AstKind::IdentifierReference(id) = node.kind() else { continue };
        if id.span.start < span.0 || id.span.end > span.1 {
            continue;
        }
        if let Some(rid) = id.reference_id.get()
            && let Some(sym) = scoping.get_reference(rid).symbol_id()
            && let Some(&(imp_idx, _)) = bindings.get(&sym)
        {
            out.insert(imp_idx);
        }
    }
    out.into_iter().collect()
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::ROUND_TRIP_INPUTS_PER_SLOT;

    #[test]
    fn round_trip_prover_matches_exact_vite_counts_for_raw_vs_json_and_suffixes() {
        let inputs = enumerate_round_trip_inputs();
        assert_eq!(inputs.len(), ROUND_TRIP_INPUTS_PER_SLOT);

        // Bare raw double-quoted specifier: 429/585 failures (341 invalid + 88 decoded mismatch), shortest `"`
        let raw_bare = run_round_trip_check(ImportEmissionForm::SideEffectImport, SpecifierEncoding::RawQuotes('"'), "", "", &inputs);
        assert_eq!(raw_bare.checked, 585);
        assert_eq!(raw_bare.total_failures(), 429);
        assert_eq!(raw_bare.invalid_or_wrong_shape, 341);
        assert_eq!(raw_bare.different_decoded_name, 88);
        assert_eq!(raw_bare.shortest_counterexample.as_deref(), Some("\""));

        // Suffixed raw double-quoted specifier (e.g. proxy query suffix): 429/585 failures (302 invalid + 127 decoded mismatch)
        let raw_suffixed = run_round_trip_check(
            ImportEmissionForm::SideEffectImport,
            SpecifierEncoding::RawQuotes('"'),
            "",
            "?html-proxy&index=0.js",
            &inputs,
        );
        assert_eq!(raw_suffixed.checked, 585);
        assert_eq!(raw_suffixed.total_failures(), 429);
        assert_eq!(raw_suffixed.invalid_or_wrong_shape, 302);
        assert_eq!(raw_suffixed.different_decoded_name, 127);
        assert_eq!(raw_suffixed.shortest_counterexample.as_deref(), Some("\""));

        // 3 suffixed + 4 unsuffixed raw slots = 2,270 invalid + 733 decoded mismatch = 3,003 / 5,850 (with 3 JSON slots clean)!
        let total_invalid = 3 * raw_suffixed.invalid_or_wrong_shape + 4 * raw_bare.invalid_or_wrong_shape;
        let total_decoded = 3 * raw_suffixed.different_decoded_name + 4 * raw_bare.different_decoded_name;
        assert_eq!(total_invalid, 2_270);
        assert_eq!(total_decoded, 733);
        assert_eq!(total_invalid + total_decoded, 3_003);

        // JSON.stringify passes all 585 inputs on every form.
        for form in [
            ImportEmissionForm::SideEffectImport,
            ImportEmissionForm::DefaultImport,
            ImportEmissionForm::DynamicImport,
            ImportEmissionForm::QuotedSpecifier,
        ] {
            let safe = run_round_trip_check(form, SpecifierEncoding::JsonStringify, "/@fs/", "?proxy=0", &inputs);
            assert_eq!(safe.checked, 585);
            assert_eq!(safe.total_failures(), 0);
            assert_eq!(safe.shortest_counterexample, None);
        }
    }
}
