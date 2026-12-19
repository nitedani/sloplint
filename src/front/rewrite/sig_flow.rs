//! Semantic AST rewrite synthesis for S4:RefactorSignature + S6:ProtectMutation + S10:FlattenControlFlow (+ N04 + N17).

use super::{
    FileRewriteCx, RewriteCandidate, TextReplacement, apply_edits, fresh_ident, header_insert_offset, line_indent, newline,
    statement_deletion_bounds, valid_after_edits,
};
use crate::model::{FileId, Nullability, RepoPath, TyTag, TypeEvidence};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern, ClassElement, Expression,
    FormalParameters, IfStatement, ImportDeclarationSpecifier, ImportOrExportKind, LogicalOperator, ObjectPropertyKind,
    Program as AstProgram, Statement, SwitchStatement, TSType, UnaryOperator, VariableDeclarationKind,
};
use oxc_semantic::{NodeId, Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, Span as OxcSpan};
use std::collections::{BTreeMap, BTreeSet};

/// One call site (or member read site) in another or the same file.
pub struct CallSite<'a> {
    pub file: FileId,
    pub path: &'a RepoPath,
    pub text: &'a str,
    pub span: (u32, u32),
}

/// Read-only view of one repository file for multi-file AST synthesis.
pub struct FileSlice<'a> {
    pub file: FileId,
    pub path: &'a RepoPath,
    pub text: &'a str,
}

/// Target runtime & TypeScript edition capabilities for safe synthesis.
#[derive(Clone, Copy, Debug, Default)]
pub struct RuntimeCaps {
    pub es2023_array: bool,
    pub structured_clone: bool,
    pub object_has_own: bool,
}

/// One participating function in a `data-clump` refactor.
pub struct ClumpFn<'a> {
    pub file: FileId,
    pub path: &'a RepoPath,
    pub text: &'a str,
    pub fn_span: (u32, u32),
    pub callsites: Vec<CallSite<'a>>,
    pub import_from_owner: Option<String>,
}

// ============================================================================
// Shared validation & AST helpers
// ============================================================================

/// Parse one source file and build its Oxc `Semantic` table with full AST nodes enabled.
fn with_semantic<R>(path: &RepoPath, text: &str, f: impl for<'a> FnOnce(&AstProgram<'a>, &Semantic<'a>) -> R) -> Option<R> {
    let allocator = Allocator::default();
    let parsed = crate::front::parse(&allocator, path, text);
    if !parsed.diagnostics.is_empty() {
        return None;
    }
    let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
    Some(f(&parsed.program, &semantic))
}

fn is_ts_file(path: &RepoPath) -> bool {
    let s = path.as_str();
    s.ends_with(".ts") || s.ends_with(".tsx") || s.ends_with(".mts") || s.ends_with(".cts")
}

/// Validate a multi-file edit set: non-overlapping per file and every edited file parses cleanly.
fn validate_multi_file(files: &[(FileId, &RepoPath, &str)], edits: &[TextReplacement]) -> bool {
    if edits.is_empty() {
        return false;
    }
    let mut by_file: BTreeMap<FileId, Vec<(u32, u32, &str)>> = BTreeMap::new();
    for e in edits {
        by_file.entry(e.file).or_default().push((e.start, e.end, e.text.as_str()));
    }
    for (fid, file_edits) in by_file {
        let Some(&(_, path, text)) = files.iter().find(|&&(f, _, _)| f == fid) else {
            return false;
        };
        if !valid_after_edits(path, text, &file_edits) {
            return false;
        }
    }
    true
}

fn validate_single_file(cx: &FileRewriteCx<'_>, edits: &[TextReplacement]) -> bool {
    if edits.is_empty() {
        return false;
    }
    let raw: Vec<(u32, u32, &str)> = edits.iter().filter(|e| e.file == cx.file).map(|e| (e.start, e.end, e.text.as_str())).collect();
    raw.len() == edits.len() && valid_after_edits(cx.path, cx.text, &raw)
}

fn params_of_kind<'a>(kind: &AstKind<'a>) -> Option<&'a FormalParameters<'a>> {
    match kind {
        AstKind::Function(f) if f.body.is_some() => Some(&f.params),
        AstKind::ArrowFunctionExpression(f) => Some(&f.params),
        _ => None,
    }
}

fn find_fn_node<'a>(semantic: &'a Semantic<'a>, span: (u32, u32)) -> Option<NodeId> {
    let nodes = semantic.nodes();
    let mut best: Option<(u32, NodeId)> = None;
    for node in nodes.iter() {
        let is_fn =
            matches!(node.kind(), AstKind::Function(f) if f.body.is_some()) || matches!(node.kind(), AstKind::ArrowFunctionExpression(_));
        if !is_fn {
            continue;
        }
        let s = node.kind().span();
        if s.start == span.0 && s.end == span.1 {
            return Some(node.id());
        }
        // MethodDefinition span includes method name; inner Function starts at `(`.
        if s.start >= span.0 && s.end <= span.1 {
            let gap = (s.start - span.0) + (span.1 - s.end);
            if best.is_none_or(|(b, _)| gap < b) {
                best = Some((gap, node.id()));
            }
        }
    }
    best.map(|(_, id)| id)
}

fn fn_body_statements<'a>(kind: &AstKind<'a>) -> Option<(&'a [Statement<'a>], OxcSpan)> {
    match kind {
        AstKind::Function(f) => f.body.as_ref().map(|b| (b.statements.as_slice(), b.span)),
        AstKind::ArrowFunctionExpression(f) => match &f.body {
            ArrowFunctionBody::FunctionBody(b) => Some((b.statements.as_slice(), b.span)),
            _ => None,
        },
        _ => None,
    }
}

fn is_valid_js_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else { return false };
    (first.is_ascii_alphabetic() || first == '_' || first == '$') && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$')
}

fn capitalize(s: &str) -> String {
    let mut chars = s.chars();
    let Some(first) = chars.next() else { return String::new() };
    let mut out = String::with_capacity(s.len());
    out.extend(first.to_uppercase());
    out.push_str(chars.as_str());
    out
}

fn oracle_ts_type(facts: &crate::model::FileFacts, span: OxcSpan) -> Option<String> {
    let ev = facts.oracle_types.get(&(span.start, span.end))?;
    oracle_evidence_to_ts(ev)
}

fn oracle_evidence_to_ts(ev: &TypeEvidence) -> Option<String> {
    let (tag, nullability) = ev.declared?;
    let base = match tag {
        TyTag::Bool => "boolean",
        TyTag::Number => "number",
        TyTag::BigInt => "bigint",
        TyTag::String => "string",
        TyTag::Symbol => "symbol",
        TyTag::Null => return Some("null".to_string()),
        TyTag::Undefined => return Some("undefined".to_string()),
        TyTag::Regex => "RegExp",
        TyTag::Date => "Date",
        TyTag::Error => "Error",
        TyTag::Array => "unknown[]",
        TyTag::Map => "Map<unknown, unknown>",
        TyTag::Set => "Set<unknown>",
        TyTag::Promise => "Promise<unknown>",
        TyTag::PlainObject => "Record<string, unknown>",
        _ => return None,
    };
    Some(match nullability {
        Nullability::NonNull => base.to_string(),
        Nullability::NullOnly => format!("{base} | null"),
        Nullability::MaybeUndefined => format!("{base} | undefined"),
        Nullability::Nullable => format!("{base} | null | undefined"),
    })
}

fn top_level_decl_start(semantic: &Semantic<'_>, node_id: NodeId) -> usize {
    let nodes = semantic.nodes();
    let mut top = nodes.kind(node_id).span().start as usize;
    for anc in nodes.ancestor_ids(node_id) {
        match nodes.kind(anc) {
            AstKind::Program(_) => break,
            k => {
                if matches!(nodes.kind(nodes.parent_id(anc)), AstKind::Program(_)) {
                    top = k.span().start as usize;
                    break;
                }
            }
        }
    }
    top
}

fn dedent_block(text: &str, stmts_start: usize, stmts_end: usize, target_indent: &str) -> String {
    let raw = &text[stmts_start..stmts_end];
    let nl = newline(text);
    let lines: Vec<&str> = raw.lines().collect();
    let min_indent = lines
        .iter()
        .filter(|l| !l.trim().is_empty())
        .map(|l| l.bytes().take_while(|b| *b == b' ' || *b == b'\t').count())
        .min()
        .unwrap_or(0);
    let mut out = Vec::with_capacity(lines.len());
    for line in lines {
        if line.trim().is_empty() {
            out.push(String::new());
        } else {
            let strip = min_indent.min(line.len());
            out.push(format!("{target_indent}{}", &line[strip..]));
        }
    }
    out.join(nl)
}

/// Negate an expression cleanly for guard-clause inversion.
fn negate_expr(text: &str, expr: &Expression<'_>) -> String {
    match expr.without_parentheses() {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            u.argument.without_parentheses().span().source_text(text).to_string()
        }
        Expression::BinaryExpression(b) => {
            let inv = match b.operator {
                BinaryOperator::StrictEquality => Some("!=="),
                BinaryOperator::StrictInequality => Some("==="),
                BinaryOperator::Equality => Some("!="),
                BinaryOperator::Inequality => Some("=="),
                BinaryOperator::LessThan => Some(">="),
                BinaryOperator::LessEqualThan => Some(">"),
                BinaryOperator::GreaterThan => Some("<="),
                BinaryOperator::GreaterEqualThan => Some("<"),
                _ => None,
            };
            if let Some(op) = inv {
                let left = b.left.span().source_text(text);
                let right = b.right.span().source_text(text);
                return format!("{left} {op} {right}");
            }
            format!("!({})", expr.span().source_text(text))
        }
        Expression::Identifier(_)
        | Expression::StaticMemberExpression(_)
        | Expression::ComputedMemberExpression(_)
        | Expression::CallExpression(_)
        | Expression::ChainExpression(_) => {
            format!("!{}", expr.span().source_text(text))
        }
        _ => format!("!({})", expr.span().source_text(text)),
    }
}

fn stmt_unconditionally_exits(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ReturnStatement(_) | Statement::ThrowStatement(_) | Statement::BreakStatement(_) | Statement::ContinueStatement(_) => {
            true
        }
        Statement::BlockStatement(b) => b.body.last().is_some_and(stmt_unconditionally_exits),
        Statement::IfStatement(s) => {
            stmt_unconditionally_exits(&s.consequent) && s.alternate.as_ref().is_some_and(stmt_unconditionally_exits)
        }
        _ => false,
    }
}

/// Format an object literal property entry, using ES6 shorthand `{ a }` when arg text == param name.
fn format_prop_arg(param_name: &str, arg_text: &str) -> String {
    let trimmed = arg_text.trim();
    if trimmed == param_name { param_name.to_string() } else { format!("{param_name}: {trimmed}") }
}

struct ParamSpec {
    name: String,
    type_text: Option<String>,
    optional: bool,
    default: Option<String>,
}

fn extract_simple_params(text: &str, params: &FormalParameters<'_>, start_idx: usize) -> Option<Vec<ParamSpec>> {
    if params.rest.is_some() || start_idx >= params.items.len() {
        return None;
    }
    let mut specs = Vec::new();
    for p in &params.items[start_idx..] {
        if p.accessibility.is_some() || p.readonly {
            return None;
        }
        let id = p.pattern.get_binding_identifier()?;
        let type_text = p.type_annotation.as_ref().map(|t| t.type_annotation.span().source_text(text).to_string());
        let default = p.initializer.as_ref().map(|e| e.span().source_text(text).to_string());
        specs.push(ParamSpec { name: id.name.to_string(), type_text, optional: p.optional, default });
    }
    Some(specs)
}

fn format_options_param(specs: &[ParamSpec], is_ts: bool, default_empty: bool) -> String {
    let bindings: Vec<String> = specs
        .iter()
        .map(|p| match &p.default {
            Some(def) => format!("{} = {def}", p.name),
            None => p.name.clone(),
        })
        .collect();
    let any_typed = is_ts && specs.iter().any(|p| p.type_text.is_some());
    let mut out = format!("{{ {} }}", bindings.join(", "));
    if any_typed {
        let fields: Vec<String> = specs
            .iter()
            .map(|p| {
                let opt = if p.optional || p.default.is_some() { "?" } else { "" };
                let ty = p.type_text.as_deref().unwrap_or("unknown");
                format!("{}{opt}: {ty}", p.name)
            })
            .collect();
        out.push_str(&format!(": {{ {} }}", fields.join("; ")));
    }
    if default_empty {
        out.push_str(" = {}");
    }
    out
}

fn rewrite_call_args_to_options(
    file: FileId,
    path: &RepoPath,
    text: &str,
    call_span: (u32, u32),
    start_idx: usize,
    specs: &[ParamSpec],
) -> Option<(TextReplacement, bool)> {
    with_semantic(path, text, |_, semantic| {
        let args = find_call_or_new_args(semantic, call_span)?;
        if args.iter().any(|a| matches!(a, Argument::SpreadElement(_))) {
            return None;
        }
        if args.len() > start_idx + specs.len() {
            return None;
        }
        let arg_texts: Vec<&str> = args.iter().map(|a| a.span().source_text(text)).collect();
        let mut out_args: Vec<String> = arg_texts.iter().take(start_idx).map(|s| (*s).to_string()).collect();
        let mut props = Vec::new();
        for (offset, spec) in specs.iter().enumerate() {
            if let Some(&arg) = arg_texts.get(start_idx + offset) {
                if arg.trim() == "undefined" && (spec.optional || spec.default.is_some()) {
                    continue;
                }
                props.push(format_prop_arg(&spec.name, arg));
            }
        }
        let omitted_obj = props.is_empty() && specs.iter().all(|s| s.optional || s.default.is_some());
        if !omitted_obj {
            out_args.push(if props.is_empty() { "{}".to_string() } else { format!("{{ {} }}", props.join(", ")) });
        }
        let (open_pos, close_pos) = find_call_parens(text, call_span)?;
        let rep = TextReplacement { file, start: (open_pos + 1) as u32, end: close_pos as u32, text: out_args.join(", ") };
        Some((rep, omitted_obj))
    })?
}

fn find_call_or_new_args<'a>(semantic: &'a Semantic<'a>, span: (u32, u32)) -> Option<&'a [Argument<'a>]> {
    for node in semantic.nodes().iter() {
        match node.kind() {
            AstKind::CallExpression(c) if c.span.start == span.0 && c.span.end == span.1 => return Some(&c.arguments),
            AstKind::NewExpression(n) if n.span.start == span.0 && n.span.end == span.1 => return Some(&n.arguments),
            _ => {}
        }
    }
    None
}

/// Find the outermost `(` and matching `)` of a call or `new` expression spanning `span`.
fn find_call_parens(text: &str, span: (u32, u32)) -> Option<(usize, usize)> {
    let slice = text.get(span.0 as usize..span.1 as usize)?;
    if !slice.ends_with(')') {
        return None;
    }
    let close = span.1 as usize - 1;
    let bytes = text.as_bytes();
    let mut depth = 0i32;
    let mut i = close;
    let mut in_str: Option<u8> = None;
    while i >= span.0 as usize {
        let b = bytes[i];
        if let Some(q) = in_str {
            if b == q && (i == 0 || bytes[i - 1] != b'\\') {
                in_str = None;
            }
        } else {
            match b {
                b'\'' | b'"' | b'`' => in_str = Some(b),
                b')' => depth += 1,
                b'(' => {
                    depth -= 1;
                    if depth == 0 {
                        return Some((i, close));
                    }
                }
                _ => {}
            }
        }
        if i == span.0 as usize {
            break;
        }
        i -= 1;
    }
    None
}

// ============================================================================
// PART A — S4: RefactorSignature (11 rules + N04)
// ============================================================================

/// Convert positional parameters from `start_idx..` of a closed function into a named options object
/// and atomically rewrite every callsite across all files.
pub fn refactor_positional_to_options(
    def: &FileRewriteCx<'_>,
    fn_span: (u32, u32),
    callsites: &[CallSite<'_>],
    start_idx: usize,
    strategy: &'static str,
    step_verb: &str,
) -> Option<RewriteCandidate> {
    let is_ts = is_ts_file(def.path);
    let (param_replace_span, specs, fn_label) = with_semantic(def.path, def.text, |_, semantic| {
        let node_id = find_fn_node(semantic, fn_span)?;
        let kind = semantic.nodes().kind(node_id);
        let params = params_of_kind(&kind)?;
        let specs = extract_simple_params(def.text, params, start_idx)?;
        if specs.len() < 2 {
            return None;
        }
        let start = params.items[start_idx].span.start;
        let end = params.items.last()?.span.end;
        let label = match kind {
            AstKind::Function(f) => f.id.as_ref().map(|i| i.name.to_string()).unwrap_or_else(|| "function".to_string()),
            _ => "function".to_string(),
        };
        Some(((start, end), specs, label))
    })??;

    let mut edits = Vec::new();
    let mut any_omitted = false;
    let mut files: Vec<(FileId, &RepoPath, &str)> = vec![(def.file, def.path, def.text)];
    for cs in callsites {
        let (rep, omitted) = rewrite_call_args_to_options(cs.file, cs.path, cs.text, cs.span, start_idx, &specs)?;
        any_omitted |= omitted;
        edits.push(rep);
        if !files.iter().any(|&(f, _, _)| f == cs.file) {
            files.push((cs.file, cs.path, cs.text));
        }
    }
    let default_empty = any_omitted || specs.iter().all(|s| s.optional || s.default.is_some());
    let options_param = format_options_param(&specs, is_ts, default_empty);
    edits.push(TextReplacement { file: def.file, start: param_replace_span.0, end: param_replace_span.1, text: options_param });

    if !validate_multi_file(&files, &edits) {
        return None;
    }
    Some(RewriteCandidate {
        strategy,
        step: format!("{step_verb} `{fn_label}` to take a named options object and update {} call site(s)", callsites.len()),
        edits,
        text: None,
        cascading: false,
    })
}

/// N04: Convert a closed class `constructor(a, b, c, d, ...)` into `constructor({ a, b, c, d, ... })`
/// and atomically rewrite every `new ClassName(...)` across defining and importing files.
pub fn refactor_constructor_to_options(
    def: &FileRewriteCx<'_>,
    ctor_span: (u32, u32),
    class_name: &str,
    user_files: &[FileSlice<'_>],
) -> Option<RewriteCandidate> {
    let is_ts = is_ts_file(def.path);
    let (param_replace_span, specs, local_news) = with_semantic(def.path, def.text, |_, semantic| {
        let node_id = find_fn_node(semantic, ctor_span)?;
        let kind = semantic.nodes().kind(node_id);
        let params = params_of_kind(&kind)?;
        let specs = extract_simple_params(def.text, params, 0)?;
        if specs.len() < 2 {
            return None;
        }
        // Find class symbol and ensure every reference inside defining file is either `new Class(...)` or type-only.
        let class_sym = semantic.nodes().iter().find_map(|n| match n.kind() {
            AstKind::Class(c) if c.id.as_ref().is_some_and(|i| i.name == class_name) => c.id.as_ref()?.symbol_id.get(),
            _ => None,
        })?;
        let news = collect_new_sites_for_symbol(semantic, class_sym)?;
        let start = params.items.first()?.span.start;
        let end = params.items.last()?.span.end;
        Some(((start, end), specs, news))
    })??;

    let mut all_callsites: Vec<(FileId, &RepoPath, &str, (u32, u32))> =
        local_news.into_iter().map(|sp| (def.file, def.path, def.text, sp)).collect();

    for uf in user_files {
        if uf.file == def.file {
            continue;
        }
        let remote_news = with_semantic(uf.path, uf.text, |_, semantic| {
            let mut sites = Vec::new();
            for stmt in &semantic.nodes().program().body {
                let Statement::ImportDeclaration(imp) = stmt else { continue };
                if imp.import_kind == ImportOrExportKind::Type {
                    continue;
                }
                for spec in imp.specifiers.iter().flatten() {
                    let (imported_matches, local_sym) = match spec {
                        ImportDeclarationSpecifier::ImportSpecifier(s) => {
                            (s.imported.name() == class_name && s.import_kind != ImportOrExportKind::Type, s.local.symbol_id.get())
                        }
                        ImportDeclarationSpecifier::ImportDefaultSpecifier(s) => (true, s.local.symbol_id.get()),
                        ImportDeclarationSpecifier::ImportNamespaceSpecifier(_) => return None,
                    };
                    if imported_matches && let Some(sym) = local_sym {
                        sites.extend(collect_new_sites_for_symbol(semantic, sym)?);
                    }
                }
            }
            Some(sites)
        })??;
        for sp in remote_news {
            all_callsites.push((uf.file, uf.path, uf.text, sp));
        }
    }

    let mut edits = Vec::new();
    let mut any_omitted = false;
    let mut files: Vec<(FileId, &RepoPath, &str)> = vec![(def.file, def.path, def.text)];
    for (fid, path, text, sp) in &all_callsites {
        let (rep, omitted) = rewrite_call_args_to_options(*fid, path, text, *sp, 0, &specs)?;
        any_omitted |= omitted;
        edits.push(rep);
        if !files.iter().any(|&(f, _, _)| f == *fid) {
            files.push((*fid, path, text));
        }
    }
    let default_empty = any_omitted || specs.iter().all(|s| s.optional || s.default.is_some());
    let options_param = format_options_param(&specs, is_ts, default_empty);
    edits.push(TextReplacement { file: def.file, start: param_replace_span.0, end: param_replace_span.1, text: options_param });

    if !validate_multi_file(&files, &edits) {
        return None;
    }
    Some(RewriteCandidate {
        strategy: "constructor-positional-to-options",
        step: format!(
            "convert `new {class_name}(...)` constructor to take a named options object across {} construction site(s)",
            all_callsites.len()
        ),
        edits,
        text: None,
        cascading: false,
    })
}

/// Collect all `new Class(...)` spans for `sym`, returning `None` if `sym` escapes as a runtime value.
fn collect_new_sites_for_symbol(semantic: &Semantic<'_>, sym: SymbolId) -> Option<Vec<(u32, u32)>> {
    let nodes = semantic.nodes();
    let mut sites = Vec::new();
    for r in semantic.scoping().get_resolved_references(sym) {
        if r.is_type() && !r.is_value() {
            continue;
        }
        let parent = nodes.parent_id(r.node_id());
        match nodes.kind(parent) {
            AstKind::NewExpression(n) if n.callee.span() == nodes.kind(r.node_id()).span() => {
                if n.arguments.iter().any(|a| matches!(a, Argument::SpreadElement(_))) {
                    return None;
                }
                sites.push((n.span.start, n.span.end));
            }
            AstKind::ExportSpecifier(_) => {}
            _ => return None,
        }
    }
    Some(sites)
}

/// `mixed-positional-options`: move the options-object parameter last (or fold trailing positional
/// params into an inline options object when moving last would put an optional before a required param).
pub fn refactor_mixed_positional_options(
    def: &FileRewriteCx<'_>,
    fn_span: (u32, u32),
    callsites: &[CallSite<'_>],
) -> Option<RewriteCandidate> {
    let is_ts = is_ts_file(def.path);
    enum Plan {
        MoveLast { opts_idx: usize, new_params_text: String, param_span: (u32, u32), param_count: usize },
        FoldTrailing { opts_idx: usize, new_params_text: String, param_span: (u32, u32), trailing_names: Vec<String> },
    }
    let plan = with_semantic(def.path, def.text, |_, semantic| {
        let node_id = find_fn_node(semantic, fn_span)?;
        let params = params_of_kind(&semantic.nodes().kind(node_id))?;
        if params.rest.is_some() {
            return None;
        }
        let opts_idx = params.items.iter().position(|p| matches!(p.pattern, BindingPattern::ObjectPattern(_)))?;
        if opts_idx + 1 >= params.items.len() {
            return None;
        }
        // Only handle a single object-pattern parameter cleanly.
        if params.items[opts_idx + 1..].iter().any(|p| matches!(p.pattern, BindingPattern::ObjectPattern(_))) {
            return None;
        }
        let param_span = (params.items.first()?.span.start, params.items.last()?.span.end);
        let opts_param = &params.items[opts_idx];
        let trailing = &params.items[opts_idx + 1..];
        let trailing_any_optional = trailing.iter().any(|p| p.optional || p.initializer.is_some());
        let opts_is_optional = opts_param.optional || opts_param.initializer.is_some();

        // Strategy 1: Move options parameter to the end when no required param follows an optional param.
        if !trailing_any_optional || opts_is_optional {
            let mut reordered: Vec<&str> = Vec::with_capacity(params.items.len());
            for (i, p) in params.items.iter().enumerate() {
                if i != opts_idx {
                    reordered.push(p.span.source_text(def.text));
                }
            }
            reordered.push(opts_param.span.source_text(def.text));
            return Some(Plan::MoveLast { opts_idx, new_params_text: reordered.join(", "), param_span, param_count: params.items.len() });
        }

        // Strategy 2: Fold trailing simple positional params into inline object options parameter.
        let BindingPattern::ObjectPattern(obj_pat) = &opts_param.pattern else { return None };
        if obj_pat.rest.is_some() {
            return None;
        }
        let trailing_specs = extract_simple_params(def.text, params, opts_idx + 1)?;
        let existing_pat_inner = obj_pat.properties.iter().map(|p| p.span.source_text(def.text).to_string()).collect::<Vec<_>>();
        let mut new_pat = existing_pat_inner;
        for ts in &trailing_specs {
            new_pat.push(match &ts.default {
                Some(d) => format!("{} = {d}", ts.name),
                None => ts.name.clone(),
            });
        }
        let new_opts_text = match &opts_param.type_annotation {
            Some(ta) => {
                let TSType::TSTypeLiteral(lit) = &ta.type_annotation else { return None };
                let mut members: Vec<String> =
                    lit.members.iter().map(|m| m.span().source_text(def.text).trim_end_matches(';').to_string()).collect();
                for ts in &trailing_specs {
                    let opt = if ts.optional || ts.default.is_some() { "?" } else { "" };
                    let ty = ts.type_text.as_deref().unwrap_or("unknown");
                    members.push(format!("{}{opt}: {ty}", ts.name));
                }
                let def_init =
                    opts_param.initializer.as_ref().map(|e| format!(" = {}", e.span().source_text(def.text))).unwrap_or_default();
                format!("{{ {} }}: {{ {} }}{def_init}", new_pat.join(", "), members.join("; "))
            }
            None if !is_ts => {
                let def_init =
                    opts_param.initializer.as_ref().map(|e| format!(" = {}", e.span().source_text(def.text))).unwrap_or_default();
                format!("{{ {} }}{def_init}", new_pat.join(", "))
            }
            None => return None,
        };
        let mut rebuilt: Vec<String> = params.items[..opts_idx].iter().map(|p| p.span.source_text(def.text).to_string()).collect();
        rebuilt.push(new_opts_text);
        Some(Plan::FoldTrailing {
            opts_idx,
            new_params_text: rebuilt.join(", "),
            param_span,
            trailing_names: trailing_specs.into_iter().map(|s| s.name).collect(),
        })
    })??;

    let mut edits = Vec::new();
    let mut files: Vec<(FileId, &RepoPath, &str)> = vec![(def.file, def.path, def.text)];
    match &plan {
        Plan::MoveLast { opts_idx, new_params_text, param_span, param_count } => {
            edits.push(TextReplacement { file: def.file, start: param_span.0, end: param_span.1, text: new_params_text.clone() });
            for cs in callsites {
                let rep = with_semantic(cs.path, cs.text, |_, semantic| {
                    let args = find_call_or_new_args(semantic, cs.span)?;
                    if args.iter().any(|a| matches!(a, Argument::SpreadElement(_))) || args.len() < *param_count {
                        return None;
                    }
                    let mut reordered: Vec<&str> = Vec::with_capacity(args.len());
                    for (i, a) in args.iter().enumerate() {
                        if i != *opts_idx {
                            reordered.push(a.span().source_text(cs.text));
                        }
                    }
                    reordered.push(args[*opts_idx].span().source_text(cs.text));
                    let (open, close) = find_call_parens(cs.text, cs.span)?;
                    Some(TextReplacement { file: cs.file, start: (open + 1) as u32, end: close as u32, text: reordered.join(", ") })
                })??;
                edits.push(rep);
                if !files.iter().any(|&(f, _, _)| f == cs.file) {
                    files.push((cs.file, cs.path, cs.text));
                }
            }
        }
        Plan::FoldTrailing { opts_idx, new_params_text, param_span, trailing_names } => {
            edits.push(TextReplacement { file: def.file, start: param_span.0, end: param_span.1, text: new_params_text.clone() });
            for cs in callsites {
                let rep = with_semantic(cs.path, cs.text, |_, semantic| {
                    let args = find_call_or_new_args(semantic, cs.span)?;
                    if args.iter().any(|a| matches!(a, Argument::SpreadElement(_))) || args.len() <= *opts_idx {
                        return None;
                    }
                    let mut out_args: Vec<String> = args[..*opts_idx].iter().map(|a| a.span().source_text(cs.text).to_string()).collect();
                    let opts_arg = &args[*opts_idx];
                    let extra: Vec<String> = args[*opts_idx + 1..]
                        .iter()
                        .zip(trailing_names)
                        .map(|(a, name)| format_prop_arg(name, a.span().source_text(cs.text)))
                        .collect();
                    let merged = if extra.is_empty() {
                        opts_arg.span().source_text(cs.text).to_string()
                    } else if let Argument::ObjectExpression(obj) = opts_arg {
                        let existing: Vec<String> = obj.properties.iter().map(|p| p.span().source_text(cs.text).to_string()).collect();
                        let all: Vec<String> = existing.into_iter().chain(extra).collect();
                        format!("{{ {} }}", all.join(", "))
                    } else {
                        format!("{{ ...{}, {} }}", opts_arg.span().source_text(cs.text), extra.join(", "))
                    };
                    out_args.push(merged);
                    let (open, close) = find_call_parens(cs.text, cs.span)?;
                    Some(TextReplacement { file: cs.file, start: (open + 1) as u32, end: close as u32, text: out_args.join(", ") })
                })??;
                edits.push(rep);
                if !files.iter().any(|&(f, _, _)| f == cs.file) {
                    files.push((cs.file, cs.path, cs.text));
                }
            }
        }
    }

    if !validate_multi_file(&files, &edits) {
        return None;
    }
    Some(RewriteCandidate {
        strategy: "mixed-positional-options",
        step: format!("place the options parameter last across the declaration and {} call site(s)", callsites.len()),
        edits,
        text: None,
        cascading: false,
    })
}

/// `data-clump`: synthesize a shared interface for a recurring 3-parameter clump across closed functions
/// and rewrite every function signature + callsite atomically.
pub fn refactor_data_clump(members: &[ClumpFn<'_>], param_names: &[&str]) -> Option<RewriteCandidate> {
    if members.len() < 3 || param_names.len() != 3 {
        return None;
    }
    let owner = &members[0];
    if !is_ts_file(owner.path) {
        return None;
    }
    let cross_file = members.iter().any(|m| m.file != owner.file);
    let base_type_name = format!("{}Options", capitalize(param_names[0]));
    let used = BTreeSet::new();
    let type_name = fresh_ident(&used, owner.text, &base_type_name);

    let mut edits = Vec::new();
    let mut files: Vec<(FileId, &RepoPath, &str)> = Vec::new();
    let mut interface_fields: Option<Vec<String>> = None;
    let mut imported_in: BTreeSet<FileId> = BTreeSet::new();

    for member in members {
        if !files.iter().any(|&(f, _, _)| f == member.file) {
            files.push((member.file, member.path, member.text));
        }
        let (start_idx, replace_span, specs) = with_semantic(member.path, member.text, |_, semantic| {
            let node_id = find_fn_node(semantic, member.fn_span)?;
            let params = params_of_kind(&semantic.nodes().kind(node_id))?;
            if params.rest.is_some() {
                return None;
            }
            let start_idx = params.items.windows(3).position(|w| {
                w.iter().zip(param_names).all(|(p, expected)| p.pattern.get_binding_identifier().is_some_and(|id| id.name == *expected))
            })?;
            let mut specs = Vec::with_capacity(3);
            for p in &params.items[start_idx..start_idx + 3] {
                if p.accessibility.is_some() || p.readonly {
                    return None;
                }
                let id = p.pattern.get_binding_identifier()?;
                let ty = p.type_annotation.as_ref()?.type_annotation.span().source_text(member.text).to_string();
                let def = p.initializer.as_ref().map(|e| e.span().source_text(member.text).to_string());
                specs.push(ParamSpec { name: id.name.to_string(), type_text: Some(ty), optional: p.optional, default: def });
            }
            let span = (params.items[start_idx].span.start, params.items[start_idx + 2].span.end);
            Some((start_idx, span, specs))
        })??;

        if interface_fields.is_none() {
            interface_fields = Some(
                specs
                    .iter()
                    .map(|p| {
                        let opt = if p.optional || p.default.is_some() { "?" } else { "" };
                        format!("  {}{opt}: {};", p.name, p.type_text.as_deref().unwrap_or("unknown"))
                    })
                    .collect(),
            );
        }
        let bindings: Vec<String> = specs
            .iter()
            .map(|p| match &p.default {
                Some(d) => format!("{} = {d}", p.name),
                None => p.name.clone(),
            })
            .collect();
        edits.push(TextReplacement {
            file: member.file,
            start: replace_span.0,
            end: replace_span.1,
            text: format!("{{ {} }}: {type_name}", bindings.join(", ")),
        });

        // Add type import in sibling files once per file.
        if member.file != owner.file && imported_in.insert(member.file) {
            let spec = member.import_from_owner.as_ref()?;
            let ins = header_insert_offset(member.text) as u32;
            let nl = newline(member.text);
            edits.push(TextReplacement {
                file: member.file,
                start: ins,
                end: ins,
                text: format!("import type {{ {type_name} }} from '{spec}';{nl}"),
            });
        }

        // Rewrite every callsite of this member function.
        for cs in &member.callsites {
            let rep = with_semantic(cs.path, cs.text, |_, semantic| {
                let args = find_call_or_new_args(semantic, cs.span)?;
                if args.iter().any(|a| matches!(a, Argument::SpreadElement(_))) || args.len() < start_idx + 3 {
                    return None;
                }
                let mut out_args: Vec<String> = args[..start_idx].iter().map(|a| a.span().source_text(cs.text).to_string()).collect();
                let props: Vec<String> = args[start_idx..start_idx + 3]
                    .iter()
                    .zip(param_names)
                    .map(|(a, name)| format_prop_arg(name, a.span().source_text(cs.text)))
                    .collect();
                out_args.push(format!("{{ {} }}", props.join(", ")));
                out_args.extend(args[start_idx + 3..].iter().map(|a| a.span().source_text(cs.text).to_string()));
                let (open, close) = find_call_parens(cs.text, cs.span)?;
                Some(TextReplacement { file: cs.file, start: (open + 1) as u32, end: close as u32, text: out_args.join(", ") })
            })??;
            edits.push(rep);
            if !files.iter().any(|&(f, _, _)| f == cs.file) {
                files.push((cs.file, cs.path, cs.text));
            }
        }
    }

    let fields = interface_fields?;
    let nl = newline(owner.text);
    let export_kw = if cross_file { "export " } else { "" };
    let iface_text = format!("{export_kw}interface {type_name} {{{nl}{}{nl}}}{nl}{nl}", fields.join(nl));
    let ins = header_insert_offset(owner.text) as u32;
    edits.push(TextReplacement { file: owner.file, start: ins, end: ins, text: iface_text.clone() });

    if !validate_multi_file(&files, &edits) {
        return None;
    }
    Some(RewriteCandidate {
        strategy: "data-clump-interface",
        step: format!(
            "extract shared `{type_name}` for `{}` across {} functions and their call sites",
            param_names.join("`, `"),
            members.len()
        ),
        edits,
        text: Some(iface_text),
        cascading: false,
    })
}

/// `swapped-arguments`: swap two inverted arguments at a callsite when their identifier/property names
/// exactly match each other's formal parameter names.
pub fn fix_swapped_arguments(cx: &FileRewriteCx<'_>, call_span: (u32, u32), param_names: &[Option<String>]) -> Option<RewriteCandidate> {
    let (i_span, j_span, a_name, b_name) = with_semantic(cx.path, cx.text, |_, semantic| {
        let args = find_call_or_new_args(semantic, call_span)?;
        let n = args.len().min(param_names.len());
        let names: Vec<Option<&str>> = args.iter().map(|a| arg_role_name(a)).collect();
        for i in 0..n {
            for j in i + 1..n {
                let (Some(a), Some(b)) = (names[i], names[j]) else { continue };
                if a != b && a.len() >= 3 && b.len() >= 3 && param_names[j].as_deref() == Some(a) && param_names[i].as_deref() == Some(b) {
                    return Some((args[i].span(), args[j].span(), a.to_string(), b.to_string()));
                }
            }
        }
        None
    })??;

    let left_text = i_span.source_text(cx.text).to_string();
    let right_text = j_span.source_text(cx.text).to_string();
    let edits = vec![
        TextReplacement { file: cx.file, start: i_span.start, end: i_span.end, text: right_text },
        TextReplacement { file: cx.file, start: j_span.start, end: j_span.end, text: left_text },
    ];
    if !validate_single_file(cx, &edits) {
        return None;
    }
    Some(RewriteCandidate {
        strategy: "swap-inverted-arguments",
        step: format!("swap `{a_name}` and `{b_name}` to match the parameter order"),
        edits,
        text: None,
        cascading: false,
    })
}

fn arg_role_name<'a>(arg: &'a Argument<'a>) -> Option<&'a str> {
    match arg.as_expression()?.get_inner_expression() {
        Expression::Identifier(id) => Some(id.name.as_str()),
        Expression::StaticMemberExpression(m) => Some(m.property.name.as_str()),
        _ => None,
    }
}

/// `unused-result`: change a closed function whose callers all discard its return value to `void`
/// (or `Promise<void>` if async) and drop unused return values while preserving side effects.
pub fn fix_unused_result(def: &FileRewriteCx<'_>, fn_span: (u32, u32)) -> Option<RewriteCandidate> {
    let edits = with_semantic(def.path, def.text, |_, semantic| {
        let node_id = find_fn_node(semantic, fn_span)?;
        let kind = semantic.nodes().kind(node_id);
        let mut edits = Vec::new();
        let (is_async, ret_ann) = match kind {
            AstKind::Function(f) => (f.r#async, f.return_type.as_deref()),
            AstKind::ArrowFunctionExpression(f) => (f.r#async, f.return_type.as_deref()),
            _ => return None,
        };
        let void_ty = if is_async { "Promise<void>" } else { "void" };
        let rt = ret_ann?;
        let s = rt.type_annotation.span();
        edits.push(TextReplacement { file: def.file, start: s.start, end: s.end, text: void_ty.to_string() });
        // Rewrite return statements belonging directly to `node_id` (not nested functions).
        if let AstKind::ArrowFunctionExpression(f) = kind
            && let Some(expr) = f.body.as_expression()
        {
            let e_span = expr.span();
            let replacement = if is_pure_discardable(expr) { "{}".to_string() } else { format!("{{ {}; }}", e_span.source_text(def.text)) };
            edits.push(TextReplacement { file: def.file, start: e_span.start, end: e_span.end, text: replacement });
            return Some(edits);
        }
        let (stmts, _) = fn_body_statements(&kind)?;
        let last_span = stmts.last().map(|s| s.span());
        let nodes = semantic.nodes();
        for node in nodes.iter() {
            let AstKind::ReturnStatement(ret) = node.kind() else { continue };
            let Some(arg) = &ret.argument else { continue };
            let owner = nodes
                .ancestor_ids(node.id())
                .find(|&a| matches!(nodes.kind(a), AstKind::Function(_) | AstKind::ArrowFunctionExpression(_)));
            if owner != Some(node_id) {
                continue;
            }
            let is_tail = last_span == Some(ret.span);
            if is_pure_discardable(arg) {
                if is_tail {
                    let (ds, de) = statement_deletion_bounds(def.text, ret.span.start as usize, ret.span.end as usize);
                    edits.push(TextReplacement { file: def.file, start: ds as u32, end: de as u32, text: String::new() });
                } else {
                    edits.push(TextReplacement { file: def.file, start: ret.span.start, end: ret.span.end, text: "return;".to_string() });
                }
            } else {
                let expr_txt = arg.span().source_text(def.text);
                let rep = if is_tail { format!("{expr_txt};") } else { format!("{expr_txt}; return;") };
                edits.push(TextReplacement { file: def.file, start: ret.span.start, end: ret.span.end, text: rep });
            }
        }
        Some(edits)
    })??;

    if !validate_single_file(def, &edits) {
        return None;
    }
    Some(RewriteCandidate {
        strategy: "drop-unused-result",
        step: "change return type to `void` and drop the unused return value".to_string(),
        edits,
        text: None,
        cascading: false,
    })
}

fn is_pure_discardable(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::Identifier(_)
        | Expression::StringLiteral(_)
        | Expression::NumericLiteral(_)
        | Expression::BooleanLiteral(_)
        | Expression::NullLiteral(_) => true,
        Expression::StaticMemberExpression(m) => is_pure_discardable(&m.object),
        _ => false,
    }
}

/// `flag-parameter`: split a closed function taking a literal boolean flag parameter into two focused
/// functions (pruning the dead branch in each) and rewrite every callsite across all files.
pub fn split_flag_parameter(
    def: &FileRewriteCx<'_>,
    fn_span: (u32, u32),
    param_span: (u32, u32),
    callsites: &[CallSite<'_>],
    caller_files: &[FileSlice<'_>],
) -> Option<RewriteCandidate> {
    struct SplitSpec {
        orig_name: String,
        true_name: String,
        false_name: String,
        flag_idx: usize,
        decl_span: (u32, u32),
        true_fn_text: String,
        false_fn_text: String,
    }

    let spec = with_semantic(def.path, def.text, |_, semantic| {
        let node_id = find_fn_node(semantic, fn_span)?;
        let nodes = semantic.nodes();
        let kind = nodes.kind(node_id);
        let AstKind::Function(func) = kind else { return None };
        let fn_name = func.id.as_ref()?.name.as_str();
        let body = func.body.as_ref()?;
        let params = &func.params;
        if params.rest.is_some() {
            return None;
        }
        let flag_idx = params.items.iter().position(|p| p.span.start == param_span.0 && p.span.end == param_span.1)?;
        let flag_param = &params.items[flag_idx];
        let flag_id = flag_param.pattern.get_binding_identifier()?;
        let flag_sym = flag_id.symbol_id.get()?;
        let refs: Vec<_> = semantic.scoping().get_resolved_references(flag_sym).collect();
        if refs.len() != 1 {
            return None;
        }
        let ref_span = nodes.kind(refs[0].node_id()).span();

        // Find the top-level branch statement controlled solely by the flag parameter.
        let mut branch_edit: Option<((u32, u32), String, String)> = None;
        for stmt in &body.statements {
            match stmt {
                Statement::IfStatement(s) if s.test.without_parentheses().span() == ref_span => {
                    let alt = s.alternate.as_ref()?;
                    let indent = line_indent(def.text, s.span.start as usize);
                    let true_arm = unwrap_branch_body(def.text, &s.consequent, indent);
                    let false_arm = unwrap_branch_body(def.text, alt, indent);
                    branch_edit = Some(((s.span.start, s.span.end), true_arm, false_arm));
                    break;
                }
                Statement::ReturnStatement(r) => {
                    if let Some(Expression::ConditionalExpression(c)) = r.argument.as_ref().map(|e| e.without_parentheses())
                        && c.test.without_parentheses().span() == ref_span
                    {
                        branch_edit = Some((
                            (c.span.start, c.span.end),
                            c.consequent.span().source_text(def.text).to_string(),
                            c.alternate.span().source_text(def.text).to_string(),
                        ));
                        break;
                    }
                }
                _ => {}
            }
        }
        let (branch_span, true_arm, false_arm) = branch_edit?;

        // Determine enclosing export declaration span if `export function ...`.
        let parent_id = nodes.parent_id(node_id);
        let decl_span = match nodes.kind(parent_id) {
            AstKind::ExportDeclaration(e) => (e.span.start, e.span.end),
            _ => (func.span.start, func.span.end),
        };

        // Derive clean descriptive names for the two focused functions.
        let stem = flag_id.name.as_str().trim_start_matches("is").trim_start_matches("use").trim_start_matches("should");
        let suffix = if stem.is_empty() { capitalize(flag_id.name.as_str()) } else { capitalize(stem) };
        let mut used = BTreeSet::new();
        let true_name = fresh_ident(&used, def.text, &format!("{fn_name}{suffix}"));
        used.insert(true_name.clone());
        let false_name = fresh_ident(&used, def.text, &format!("{fn_name}Without{suffix}"));

        // Compute parameter deletion range inside params.
        let param_del = param_removal_span(params, flag_idx);
        let name_span = func.id.as_ref()?.span;

        let build_variant = |new_name: &str, arm_text: &str| -> Option<String> {
            let base = &def.text[decl_span.0 as usize..decl_span.1 as usize];
            let off = decl_span.0;
            let rel_edits = vec![
                (name_span.start - off, name_span.end - off, new_name),
                (param_del.0 - off, param_del.1 - off, ""),
                (branch_span.0 - off, branch_span.1 - off, arm_text),
            ];
            apply_edits(base, &rel_edits)
        };

        let true_fn_text = build_variant(&true_name, &true_arm)?;
        let false_fn_text = build_variant(&false_name, &false_arm)?;
        Some(SplitSpec { orig_name: fn_name.to_string(), true_name, false_name, flag_idx, decl_span, true_fn_text, false_fn_text })
    })??;

    let nl = newline(def.text);
    let mut edits = vec![TextReplacement {
        file: def.file,
        start: spec.decl_span.0,
        end: spec.decl_span.1,
        text: format!("{}{nl}{nl}{}", spec.true_fn_text, spec.false_fn_text),
    }];
    let mut files: Vec<(FileId, &RepoPath, &str)> = vec![(def.file, def.path, def.text)];
    let mut per_file_used_variants: BTreeMap<FileId, (bool, bool)> = BTreeMap::new();

    for cs in callsites {
        let (call_edits, is_true) = with_semantic(cs.path, cs.text, |_, semantic| {
            let mut target_call = None;
            for node in semantic.nodes().iter() {
                if let AstKind::CallExpression(c) = node.kind()
                    && c.span.start == cs.span.0
                    && c.span.end == cs.span.1
                {
                    target_call = Some(c);
                    break;
                }
            }
            let call = target_call?;
            if call.arguments.iter().any(|a| matches!(a, Argument::SpreadElement(_))) {
                return None;
            }
            let Argument::BooleanLiteral(b) = call.arguments.get(spec.flag_idx)? else { return None };
            let is_true = b.value;
            let new_callee = if is_true { spec.true_name.as_str() } else { spec.false_name.as_str() };
            let callee_span = match call.callee.get_inner_expression() {
                Expression::Identifier(id) => id.span,
                _ => return None,
            };
            let remaining: Vec<&str> = call
                .arguments
                .iter()
                .enumerate()
                .filter(|&(i, _)| i != spec.flag_idx)
                .map(|(_, a)| a.span().source_text(cs.text))
                .collect();
            let (open, close) = find_call_parens(cs.text, cs.span)?;
            let call_edits = vec![
                TextReplacement { file: cs.file, start: callee_span.start, end: callee_span.end, text: new_callee.to_string() },
                TextReplacement { file: cs.file, start: (open + 1) as u32, end: close as u32, text: remaining.join(", ") },
            ];
            Some((call_edits, is_true))
        })??;
        let entry = per_file_used_variants.entry(cs.file).or_insert((false, false));
        if is_true {
            entry.0 = true;
        } else {
            entry.1 = true;
        }
        edits.extend(call_edits);
        if !files.iter().any(|&(f, _, _)| f == cs.file) {
            files.push((cs.file, cs.path, cs.text));
        }
    }

    // Update imports in any external caller file importing `orig_name`.
    for (fid, (used_true, used_false)) in per_file_used_variants {
        if fid == def.file {
            continue;
        }
        let cf = caller_files.iter().find(|f| f.file == fid)?;
        let mut names = Vec::new();
        if used_true {
            names.push(spec.true_name.as_str());
        }
        if used_false {
            names.push(spec.false_name.as_str());
        }
        let imp_edit = replace_named_import(cf.file, cf.path, cf.text, &spec.orig_name, &names)?;
        edits.push(imp_edit);
    }

    if !validate_multi_file(&files, &edits) {
        return None;
    }
    Some(RewriteCandidate {
        strategy: "split-flag-parameter",
        step: format!(
            "split `{}` into `{}` and `{}` and update {} call site(s)",
            spec.orig_name,
            spec.true_name,
            spec.false_name,
            callsites.len()
        ),
        edits,
        text: None,
        cascading: false,
    })
}

fn unwrap_branch_body(text: &str, stmt: &Statement<'_>, target_indent: &str) -> String {
    match stmt {
        Statement::BlockStatement(b) => {
            if b.body.is_empty() {
                String::new()
            } else {
                let first = b.body.first().unwrap().span().start as usize;
                let last = b.body.last().unwrap().span().end as usize;
                let dedented = dedent_block(text, first, last, target_indent);
                dedented.trim_start().to_string()
            }
        }
        other => other.span().source_text(text).to_string(),
    }
}

fn param_removal_span(params: &FormalParameters<'_>, idx: usize) -> (u32, u32) {
    let p = &params.items[idx];
    if idx + 1 < params.items.len() {
        (p.span.start, params.items[idx + 1].span.start)
    } else if idx > 0 {
        (params.items[idx - 1].span.end, p.span.end)
    } else {
        (p.span.start, p.span.end)
    }
}

fn replace_named_import(file: FileId, path: &RepoPath, text: &str, old_name: &str, new_names: &[&str]) -> Option<TextReplacement> {
    with_semantic(path, text, |_, semantic| {
        for stmt in &semantic.nodes().program().body {
            let Statement::ImportDeclaration(imp) = stmt else { continue };
            for spec in imp.specifiers.iter().flatten() {
                if let ImportDeclarationSpecifier::ImportSpecifier(s) = spec
                    && s.local.name == old_name
                {
                    return Some(TextReplacement { file, start: s.span.start, end: s.span.end, text: new_names.join(", ") });
                }
            }
        }
        None
    })?
}

/// `deps-bag`: prune unused defaulted `deps.x` properties or inline defaults for members never passed by
/// closed callers, and drop `?` / `= {}` on `deps` when all closed callers pass `deps`.
pub fn fix_deps_bag(
    def: &FileRewriteCx<'_>,
    fn_span: (u32, u32),
    param_name: &str,
    never_passed_members: &[String],
    all_callers_pass_deps: bool,
) -> Option<RewriteCandidate> {
    let edits = with_semantic(def.path, def.text, |_, semantic| {
        let node_id = find_fn_node(semantic, fn_span)?;
        let nodes = semantic.nodes();
        let params = params_of_kind(&nodes.kind(node_id))?;
        let param = params.items.iter().find(|p| {
            if param_name.starts_with('{') {
                matches!(p.pattern, BindingPattern::ObjectPattern(_))
            } else {
                p.pattern.get_binding_identifier().is_some_and(|id| id.name == param_name)
            }
        })?;
        let mut edits = Vec::new();
        // Strategy 1: If all closed callers pass deps, make the parameter required (drop `?` and `= {}`).
        if all_callers_pass_deps {
            if let Some(init) = &param.initializer {
                // Remove `= {}` (from end of pattern/type annotation to end of param).
                let cut_start = param.type_annotation.as_ref().map_or(param.pattern.span().end, |ta| ta.span.end);
                edits.push(TextReplacement { file: def.file, start: cut_start, end: init.span().end, text: String::new() });
            } else if param.optional {
                let raw = param.span.source_text(def.text);
                if let Some(q) = raw.find('?') {
                    let pos = param.span.start + q as u32;
                    edits.push(TextReplacement { file: def.file, start: pos, end: pos + 1, text: String::new() });
                }
            }
            if !edits.is_empty() {
                return Some(edits);
            }
        }
        // Strategy 2: Inline defaults for `deps.member ?? fallback` where `member` is never passed by any caller,
        // or delete unused `const x = deps.member ?? fallback` declarations.
        if let BindingPattern::BindingIdentifier(binding) = &param.pattern
            && let Some(sym) = binding.symbol_id.get()
        {
            for r in semantic.scoping().get_resolved_references(sym) {
                let p1 = nodes.parent_id(r.node_id());
                let AstKind::StaticMemberExpression(mem) = nodes.kind(p1) else { continue };
                let member = mem.property.name.as_str();
                let mut parent = nodes.parent_id(p1);
                if matches!(nodes.kind(parent), AstKind::ChainExpression(_)) {
                    parent = nodes.parent_id(parent);
                }
                let AstKind::LogicalExpression(log) = nodes.kind(parent) else { continue };
                if log.operator != LogicalOperator::Coalesce {
                    continue;
                }
                // Check if this is `const local = deps.x ?? default` where `local` is completely unused.
                let gp = nodes.parent_id(parent);
                if let AstKind::VariableDeclarator(decl) = nodes.kind(gp)
                    && let Some(id) = decl.id.get_binding_identifier()
                    && let Some(lsym) = id.symbol_id.get()
                    && semantic.scoping().get_resolved_references(lsym).count() == 0
                    && let AstKind::VariableDeclaration(vd) = nodes.kind(nodes.parent_id(gp))
                    && vd.declarations.len() == 1
                {
                    let (ds, de) = statement_deletion_bounds(def.text, vd.span.start as usize, vd.span.end as usize);
                    edits.push(TextReplacement { file: def.file, start: ds as u32, end: de as u32, text: String::new() });
                    continue;
                }
                if never_passed_members.iter().any(|m| m == member) {
                    edits.push(TextReplacement {
                        file: def.file,
                        start: log.span.start,
                        end: log.span.end,
                        text: log.right.span().source_text(def.text).to_string(),
                    });
                }
            }
        }
        (!edits.is_empty()).then_some(edits)
    })??;

    if !validate_single_file(def, &edits) {
        return None;
    }
    Some(RewriteCandidate {
        strategy: "prune-deps-bag",
        step: format!("simplify injected defaults on `{param_name}`"),
        edits,
        text: None,
        cascading: false,
    })
}

/// `dto-strip`: replace `const { a: _a, b: _b, c: _c, ...rest } = obj` with an explicit allow-list
/// object literal `{ x: obj.x, y: obj.y }` when the source object's fields are known (either from
/// explicit pattern type annotation or resolved from the RHS identifier's declaration type).
pub fn fix_dto_strip(
    cx: &FileRewriteCx<'_>,
    strip_span: (u32, u32),
    dropped: &[String],
    kept_fields: &[String],
    known_type_fields: &BTreeMap<String, Vec<String>>,
) -> Option<RewriteCandidate> {
    if dropped.len() < 3 {
        return None;
    }
    let (edit, resolved_kept) = with_semantic(cx.path, cx.text, |_, semantic| {
        let nodes = semantic.nodes();
        let pat_node = nodes.iter().find(|n| {
            matches!(n.kind(), AstKind::ObjectPattern(p) if p.span.start == strip_span.0 && p.span.end == strip_span.1 && p.rest.is_some())
        })?;
        let AstKind::ObjectPattern(pat) = pat_node.kind() else { return None };
        let rest_id = pat.rest.as_ref()?.argument.get_binding_identifier()?.name.as_str();
        // Ensure no non-dropped property was also destructured into a used variable.
        for prop in &pat.properties {
            let is_dropped = matches!(&prop.value, BindingPattern::BindingIdentifier(b) if b.name.starts_with('_'));
            if !is_dropped {
                return None;
            }
        }
        let parent = nodes.parent_id(pat_node.id());
        let AstKind::VariableDeclarator(decl) = nodes.kind(parent) else { return None };
        let init = decl.init.as_ref()?;
        let src_expr = init.get_inner_expression();
        let simple_src = matches!(src_expr, Expression::Identifier(_) | Expression::StaticMemberExpression(_));
        if !simple_src {
            return None;
        }
        // Resolve kept fields from caller-supplied list or via the RHS identifier's declared TypeScript type.
        let mut kept: Vec<String> = kept_fields.to_vec();
        if kept.is_empty()
            && let Expression::Identifier(id) = src_expr
            && let Some(ref_id) = id.reference_id.get()
            && let Some(sym) = semantic.scoping().get_reference(ref_id).symbol_id()
            && let Some(ty_name) = resolve_symbol_ts_type(cx, semantic, sym)
        {
            let clean = ty_name.trim().to_string();
            if let Some(fields) = known_type_fields.get(&clean) {
                kept = fields.iter().filter(|f| !dropped.contains(f)).cloned().collect();
            }
        }
        if kept.is_empty() {
            return None;
        }
        let src_text = src_expr.span().source_text(cx.text);
        let props: Vec<String> = kept
            .iter()
            .map(|f| if is_valid_js_ident(f) { format!("{f}: {src_text}.{f}") } else { format!("'{f}': {src_text}['{f}']") })
            .collect();
        let obj_lit = format!("{{ {} }}", props.join(", "));
        // Avoid introducing a `single-use-alias` (`const rest = { ... }; return rest;`) by folding directly into `return { ... };`.
        let rest_binding = pat.rest.as_ref()?.argument.get_binding_identifier()?;
        let vd_id = nodes.parent_id(parent);
        if let AstKind::VariableDeclaration(vd) = nodes.kind(vd_id)
            && vd.declarations.len() == 1
            && let Some(sym) = rest_binding.symbol_id.get()
            && semantic.scoping().get_resolved_references(sym).count() == 1
        {
            let container = nodes.parent_id(vd_id);
            let stmts: Option<&[Statement<'_>]> = match nodes.kind(container) {
                AstKind::BlockStatement(b) => Some(&b.body),
                AstKind::FunctionBody(b) => Some(&b.statements),
                _ => None,
            };
            if let Some(stmts) = stmts
                && let Some(idx) = stmts.iter().position(|s| s.span() == vd.span)
                && let Some(Statement::ReturnStatement(ret)) = stmts.get(idx + 1)
                && matches!(
                    ret.argument.as_ref().map(Expression::get_inner_expression),
                    Some(Expression::Identifier(x)) if x.name == rest_id
                )
            {
                return Some((
                    TextReplacement { file: cx.file, start: vd.span.start, end: ret.span.end, text: format!("return {obj_lit};") },
                    kept,
                ));
            }
        }
        let replacement = format!("{rest_id} = {obj_lit}");
        Some((TextReplacement { file: cx.file, start: decl.span.start, end: decl.span.end, text: replacement }, kept))
    })??;

    let edits = vec![edit];
    if !validate_single_file(cx, &edits) {
        return None;
    }
    Some(RewriteCandidate {
        strategy: "dto-allow-list",
        step: format!("replace strip destructuring with explicit allow-list pick ({})", resolved_kept.join(", ")),
        edits,
        text: None,
        cascading: false,
    })
}

// ============================================================================
// PART B — S6: ProtectMutation (9 rules + N17)
// ============================================================================

/// `param-mutation` & `aliased-input-mutation` (+ N17 nested clone upgrade):
/// - On `arr.sort(...)` / `arr.reverse()` / `arr.splice(...)`: rewrite to ES2023 `.toSorted`/`.toReversed`/`.toSpliced`
///   when `caps.es2023_array`, else `[...arr].sort(...)` / `[...arr].reverse()`.
/// - On property assignment / delete / other array mutation on a parameter: insert a local copy on entry
///   (`const next = { ...p }`, `const next = [...p]`, or `structuredClone(p)` for nested mutations) and
///   rewrite body references to the local copy.
pub fn fix_param_mutation(
    cx: &FileRewriteCx<'_>,
    fn_span: (u32, u32),
    mutation_span: (u32, u32),
    param_idx: Option<usize>,
    caps: RuntimeCaps,
    is_aliased_input: bool,
) -> Vec<RewriteCandidate> {
    let mut out = Vec::new();
    let Some(Some(cands)) = with_semantic(cx.path, cx.text, |_, semantic| {
        let mut results = Vec::new();
        let node_id = find_fn_node(semantic, fn_span)?;
        let nodes = semantic.nodes();
        let kind = nodes.kind(node_id);
        let params = params_of_kind(&kind)?;

        // 1. Direct expression-level immutable array method rewrite for `.sort`/`.reverse`/`.splice`
        //    when the call's return value is directly used (e.g. `return arr.sort(...)`, `const x = arr.sort(...)`)
        //    and not relying on mutating `arr` for subsequent reads.
        if let Some(call_node) = find_call_at(semantic, mutation_span)
            && let AstKind::CallExpression(call) = nodes.kind(call_node)
            && let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression()
        {
            let method = mem.property.name.as_str();
            let es2023_name = match method {
                "sort" => Some("toSorted"),
                "reverse" => Some("toReversed"),
                "splice" => Some("toSpliced"),
                _ => None,
            };
            let parent_is_expr_stmt = matches!(nodes.kind(nodes.parent_id(call_node)), AstKind::ExpressionStatement(_));
            if let Some(immut) = es2023_name
                && !parent_is_expr_stmt
            {
                let obj_text = mem.object.span().source_text(cx.text);
                let args_text = call_args_text(cx.text, call.span);
                if caps.es2023_array {
                    let rep = TextReplacement {
                        file: cx.file,
                        start: mem.property.span.start,
                        end: mem.property.span.end,
                        text: immut.to_string(),
                    };
                    if validate_single_file(cx, std::slice::from_ref(&rep)) {
                        results.push(RewriteCandidate {
                            strategy: if is_aliased_input { "aliased-immutable-array" } else { "es2023-immutable-array" },
                            step: format!("replace mutating `.{method}(...)` with immutable `.{immut}(...)`"),
                            edits: vec![rep],
                            text: None,
                            cascading: false,
                        });
                    }
                }
                if method != "splice"
                    && let Some(args_inner) = args_text
                {
                    let rep = TextReplacement {
                        file: cx.file,
                        start: call.span.start,
                        end: call.span.end,
                        text: format!("[...{obj_text}].{method}({args_inner})"),
                    };
                    if validate_single_file(cx, std::slice::from_ref(&rep)) {
                        results.push(RewriteCandidate {
                            strategy: "spread-copy-array-method",
                            step: format!("copy `{obj_text}` with `[...{obj_text}]` before `.{method}(...)`"),
                            edits: vec![rep],
                            text: None,
                            cascading: false,
                        });
                    }
                }
            }
        }

        // 2. Copy-on-entry local binding for parameter (or destructured parameter binding) mutation.
        let (stmts, body_span) = fn_body_statements(&kind)?;
        let (sym, binding_name, param_type_hint, is_nullable_param) =
            resolve_mutated_param_binding(semantic, params, param_idx, mutation_span, cx.text)?;
        let refs: Vec<NodeId> = semantic.scoping().get_resolved_references(sym).map(|r| r.node_id()).collect();
        if refs.is_empty() {
            return Some(results);
        }
        // Skip copy-on-entry when the parameter is an out-parameter whose mutated value is never
        // returned or read after the final mutation (cloning would turn the writes into dead stores).
        let is_write_ref = |rid: NodeId| -> bool {
            let mut cur = rid;
            for _ in 0..4 {
                let p = nodes.parent_id(cur);
                match nodes.kind(p) {
                    AstKind::StaticMemberExpression(m) => {
                        let prop = m.property.name.as_str();
                        if matches!(
                            prop,
                            "push"
                                | "pop"
                                | "shift"
                                | "unshift"
                                | "splice"
                                | "sort"
                                | "reverse"
                                | "fill"
                                | "set"
                                | "add"
                                | "delete"
                                | "clear"
                        ) && matches!(nodes.kind(nodes.parent_id(p)), AstKind::CallExpression(_))
                        {
                            return true;
                        }
                        cur = p;
                    }
                    AstKind::ComputedMemberExpression(_) => cur = p,
                    AstKind::UpdateExpression(_) => return true,
                    AstKind::AssignmentExpression(a) if a.left.span().contains_inclusive(nodes.kind(cur).span()) => return true,
                    AstKind::UnaryExpression(u) if u.operator == oxc_syntax::operator::UnaryOperator::Delete => return true,
                    AstKind::CallExpression(c) => {
                        // Treat helper calls like `Object.assign(param, ...)` or passing an out-param into
                        // an array/object mutator call as non-consuming unless `param` is returned.
                        if let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression()
                            && matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name == "Object")
                            && m.property.name == "assign"
                            && c.arguments.first().is_some_and(|a| a.span().contains_inclusive(nodes.kind(cur).span()))
                        {
                            return true;
                        }
                        return false;
                    }
                    _ => return false,
                }
            }
            false
        };
        let is_in_assert_call = |rid: NodeId| -> bool {
            nodes.ancestor_ids(rid).take(6).any(|aid| {
                let AstKind::CallExpression(c) = nodes.kind(aid) else { return false };
                matches!(
                    c.callee.get_inner_expression(),
                    Expression::Identifier(id) if id.name.starts_with("assert") || id.name == "invariant"
                )
            })
        };
        let is_in_return = |rid: NodeId| -> bool {
            nodes.ancestor_ids(rid).take_while(|&aid| aid != node_id).any(|aid| matches!(nodes.kind(aid), AstKind::ReturnStatement(_)))
        };
        let max_write_end =
            refs.iter().filter(|&&rid| is_write_ref(rid)).map(|&rid| nodes.kind(rid).span().end).max().unwrap_or(mutation_span.1);
        let has_post_mutation_consumption = refs.iter().any(|&rid| {
            !is_write_ref(rid) && !is_in_assert_call(rid) && (is_in_return(rid) || nodes.kind(rid).span().start >= max_write_end)
        });
        if !has_post_mutation_consumption {
            return Some(results);
        }
        // Check what kind of mutation happens to `sym`: array method, shallow property write, or nested mutation.
        let mut is_array =
            param_type_hint.as_deref().is_some_and(|t| t.ends_with("[]") || t.starts_with("Array<") || t.starts_with("readonly "));
        let mut is_nested = false;
        let mut is_map = param_type_hint.as_deref().is_some_and(|t| t.starts_with("Map<"));
        let mut is_set = param_type_hint.as_deref().is_some_and(|t| t.starts_with("Set<"));
        for &rid in &refs {
            let p1 = nodes.parent_id(rid);
            if let AstKind::StaticMemberExpression(m) = nodes.kind(p1) {
                let prop = m.property.name.as_str();
                if matches!(prop, "push" | "pop" | "shift" | "unshift" | "splice" | "sort" | "reverse" | "fill") {
                    is_array = true;
                }
                if matches!(prop, "set" | "delete" | "clear")
                    && !is_set
                    && let AstKind::CallExpression(c) = nodes.kind(nodes.parent_id(p1))
                    && prop == "set"
                    && c.arguments.len() == 2
                {
                    is_map = true;
                }
                if prop == "add" {
                    is_set = true;
                }
                // Check nested chain: `param.nested.x = ...` or `param.items.push(...)`
                let p2 = nodes.parent_id(p1);
                if matches!(nodes.kind(p2), AstKind::StaticMemberExpression(_) | AstKind::ComputedMemberExpression(_)) {
                    is_nested = true;
                }
            }
        }
        // Also check oracle type for the parameter binding itself.
        let decl_node = semantic.scoping().symbol_declaration(sym);
        if let Some(ot) = cx.facts.oracle_types.get(&(nodes.kind(decl_node).span().start, nodes.kind(decl_node).span().end)) {
            match ot.declared.map(|(t, _)| t) {
                Some(TyTag::Array) => is_array = true,
                Some(TyTag::Map) => is_map = true,
                Some(TyTag::Set) => is_set = true,
                _ => {}
            }
        }

        let used = BTreeSet::new();
        let local_name = fresh_ident(&used, cx.text, &format!("next{}", capitalize(&binding_name)));
        let nl = newline(cx.text);
        let insert_pos = body_span.start + 1;
        let inner_indent = stmts
            .first()
            .map(|s| line_indent(cx.text, s.span().start as usize).to_string())
            .unwrap_or_else(|| format!("{}  ", line_indent(cx.text, fn_span.0 as usize)));

        let raw_clone_expr = if is_nested && caps.structured_clone {
            format!("structuredClone({binding_name})")
        } else if is_array {
            format!("[...{binding_name}]")
        } else if is_map {
            format!("new Map({binding_name})")
        } else if is_set {
            format!("new Set({binding_name})")
        } else {
            format!("{{ ...{binding_name} }}")
        };
        let clone_expr = if is_nullable_param { format!("{binding_name} ? {raw_clone_expr} : {binding_name}") } else { raw_clone_expr };

        let mut edits = vec![TextReplacement {
            file: cx.file,
            start: insert_pos,
            end: insert_pos,
            text: format!("{nl}{inner_indent}const {local_name} = {clone_expr};"),
        }];
        for &rid in &refs {
            let rspan = nodes.kind(rid).span();
            // Handle shorthand object property `{ p }` -> `{ p: nextP }`.
            let parent = nodes.parent_id(rid);
            if let AstKind::ObjectProperty(prop) = nodes.kind(parent)
                && prop.shorthand
                && prop.value.span() == rspan
            {
                edits.push(TextReplacement {
                    file: cx.file,
                    start: rspan.start,
                    end: rspan.end,
                    text: format!("{binding_name}: {local_name}"),
                });
            } else {
                edits.push(TextReplacement { file: cx.file, start: rspan.start, end: rspan.end, text: local_name.clone() });
            }
        }
        if validate_single_file(cx, &edits) {
            results.push(RewriteCandidate {
                strategy: if is_nested && caps.structured_clone {
                    "structured-clone-param"
                } else if is_aliased_input {
                    "copy-aliased-input"
                } else {
                    "copy-param-on-entry"
                },
                step: format!("clone `{binding_name}` as `{local_name} = {clone_expr}` before mutating it"),
                edits,
                text: None,
                cascading: false,
            });
        }
        Some(results)
    }) else {
        return out;
    };
    out.extend(cands);
    out
}

/// N17 (`nested-mutable-snapshot-clone`): upgrade shallow `{ ...meta }` snapshots inside a function to
/// `structuredClone(meta)` when the copy undergoes nested mutation (`copy.nested.x = ...`, `copy.tags.push(...)`,
/// `copy.map.set(...)`, `copy.date.setTime(...)`).
pub fn fix_nested_mutable_snapshot(cx: &FileRewriteCx<'_>, fn_span: (u32, u32), caps: RuntimeCaps) -> Vec<RewriteCandidate> {
    if !caps.structured_clone {
        return Vec::new();
    }
    let Some(Some(cands)) = with_semantic(cx.path, cx.text, |_, semantic| {
        let mut results = Vec::new();
        let node_id = find_fn_node(semantic, fn_span)?;
        let nodes = semantic.nodes();
        for node in nodes.iter() {
            let AstKind::VariableDeclarator(decl) = node.kind() else { continue };
            if !nodes.ancestor_ids(node.id()).any(|a| a == node_id) {
                continue;
            }
            let Some(id) = decl.id.get_binding_identifier() else { continue };
            let Some(sym) = id.symbol_id.get() else { continue };
            let Some(init) = &decl.init else { continue };
            let Expression::ObjectExpression(obj) = init.get_inner_expression() else { continue };
            if obj.properties.len() != 1 {
                continue;
            }
            let ObjectPropertyKind::SpreadProperty(spread) = &obj.properties[0] else { continue };
            let mut has_nested_mutation = false;
            for r in semantic.scoping().get_resolved_references(sym) {
                let p1 = nodes.parent_id(r.node_id());
                if !matches!(nodes.kind(p1), AstKind::StaticMemberExpression(_) | AstKind::ComputedMemberExpression(_)) {
                    continue;
                }
                let p2 = nodes.parent_id(p1);
                match nodes.kind(p2) {
                    AstKind::StaticMemberExpression(m2) => {
                        let p3 = nodes.parent_id(p2);
                        let mutates_nested = match nodes.kind(p3) {
                            AstKind::AssignmentExpression(a) => a.left.span() == m2.span,
                            AstKind::UnaryExpression(u) => u.operator == UnaryOperator::Delete,
                            AstKind::CallExpression(_) => matches!(
                                m2.property.name.as_str(),
                                "push"
                                    | "pop"
                                    | "shift"
                                    | "unshift"
                                    | "splice"
                                    | "sort"
                                    | "reverse"
                                    | "set"
                                    | "add"
                                    | "delete"
                                    | "clear"
                                    | "setTime"
                                    | "setFullYear"
                                    | "setUTCFullYear"
                            ),
                            _ => false,
                        };
                        if mutates_nested {
                            has_nested_mutation = true;
                            break;
                        }
                    }
                    AstKind::ComputedMemberExpression(m2) => {
                        let p3 = nodes.parent_id(p2);
                        if matches!(nodes.kind(p3), AstKind::AssignmentExpression(a) if a.left.span() == m2.span) {
                            has_nested_mutation = true;
                            break;
                        }
                    }
                    _ => {}
                }
            }
            if has_nested_mutation {
                let src = spread.argument.span().source_text(cx.text);
                let rep =
                    TextReplacement { file: cx.file, start: obj.span.start, end: obj.span.end, text: format!("structuredClone({src})") };
                if validate_single_file(cx, std::slice::from_ref(&rep)) {
                    results.push(RewriteCandidate {
                        strategy: "nested-mutable-snapshot-clone",
                        step: format!("upgrade shallow `{{ ...{src} }}` snapshot to `structuredClone({src})`"),
                        edits: vec![rep],
                        text: None,
                        cascading: false,
                    });
                }
            }
        }
        Some(results)
    }) else {
        return Vec::new();
    };
    cands
}

fn find_call_at(semantic: &Semantic<'_>, span: (u32, u32)) -> Option<NodeId> {
    for node in semantic.nodes().iter() {
        if let AstKind::CallExpression(c) = node.kind()
            && c.span.start <= span.0
            && c.span.end >= span.1
            && (c.span.start == span.0 || c.callee.span().start == span.0)
        {
            return Some(node.id());
        }
    }
    None
}

fn call_args_text(text: &str, call_span: OxcSpan) -> Option<&str> {
    let (open, close) = find_call_parens(text, (call_span.start, call_span.end))?;
    text.get(open + 1..close)
}

fn resolve_mutated_param_binding(
    semantic: &Semantic<'_>,
    params: &FormalParameters<'_>,
    param_idx: Option<usize>,
    mutation_span: (u32, u32),
    text: &str,
) -> Option<(SymbolId, String, Option<String>, bool)> {
    let is_nullish = |p: &oxc_ast::ast::FormalParameter<'_>, ty: &Option<String>| {
        p.optional || ty.as_deref().is_some_and(|t| t.contains("undefined") || t.contains("null"))
    };
    // 1. Direct named parameter at `param_idx`.
    if let Some(idx) = param_idx
        && let Some(p) = params.items.get(idx)
    {
        if let Some(id) = p.pattern.get_binding_identifier()
            && let Some(sym) = id.symbol_id.get()
        {
            let ty = p.type_annotation.as_ref().map(|t| t.type_annotation.span().source_text(text).to_string());
            let nullable = is_nullish(p, &ty);
            return Some((sym, id.name.to_string(), ty, nullable));
        }
        // Destructured object pattern parameter: find which destructured binding is referenced inside `mutation_span`.
        if let BindingPattern::ObjectPattern(obj) = &p.pattern {
            for prop in &obj.properties {
                if let Some(id) = prop.value.get_binding_identifier()
                    && let Some(sym) = id.symbol_id.get()
                {
                    let touches = semantic.scoping().get_resolved_references(sym).any(|r| {
                        let s = semantic.nodes().kind(r.node_id()).span();
                        s.start >= mutation_span.0 && s.end <= mutation_span.1
                    });
                    if touches {
                        return Some((sym, id.name.to_string(), None, false));
                    }
                }
            }
        }
    }
    // 2. Fallback: find any parameter symbol referenced inside `mutation_span`.
    for p in &params.items {
        if let Some(id) = p.pattern.get_binding_identifier()
            && let Some(sym) = id.symbol_id.get()
        {
            let touches = semantic.scoping().get_resolved_references(sym).any(|r| {
                let s = semantic.nodes().kind(r.node_id()).span();
                s.start >= mutation_span.0 && s.end <= mutation_span.1
            });
            if touches {
                let ty = p.type_annotation.as_ref().map(|t| t.type_annotation.span().source_text(text).to_string());
                let nullable = is_nullish(p, &ty);
                return Some((sym, id.name.to_string(), ty, nullable));
            }
        }
    }
    None
}

/// `unbound-method`: tournament between `obj.method.bind(obj)` and `(...args) => obj.method(...args)`.
pub fn fix_unbound_method(cx: &FileRewriteCx<'_>, span: (u32, u32)) -> Vec<RewriteCandidate> {
    let Some(Some(cands)) = with_semantic(cx.path, cx.text, |_, semantic| {
        let mut results = Vec::new();
        let node = semantic.nodes().iter().find(|n| match n.kind() {
            AstKind::StaticMemberExpression(m) => {
                (m.span.start == span.0 && m.span.end == span.1) || (m.property.span.start == span.0 && m.property.span.end == span.1)
            }
            _ => false,
        })?;
        let AstKind::StaticMemberExpression(mem) = node.kind() else { return None };
        let obj_text = mem.object.span().source_text(cx.text);
        let full_text = mem.span.source_text(cx.text);
        let simple_obj = is_simple_pure_receiver(&mem.object);

        if simple_obj {
            let bind_edit =
                TextReplacement { file: cx.file, start: mem.span.start, end: mem.span.end, text: format!("{full_text}.bind({obj_text})") };
            if validate_single_file(cx, std::slice::from_ref(&bind_edit)) {
                results.push(RewriteCandidate {
                    strategy: "bind-unbound-method",
                    step: format!("bind `{full_text}` to `{obj_text}` with `.bind({obj_text})`"),
                    edits: vec![bind_edit],
                    text: None,
                    cascading: false,
                });
            }
        }

        // Wrapper arrow tournament candidate (handles overloaded/generic methods or complex receivers).
        let wrap_text = if is_ts_file(cx.path) {
            format!("(...args: Parameters<typeof {full_text}>) => {full_text}(...args)")
        } else {
            format!("(...args) => {full_text}(...args)")
        };
        let wrap_edit = TextReplacement { file: cx.file, start: mem.span.start, end: mem.span.end, text: wrap_text };
        if validate_single_file(cx, std::slice::from_ref(&wrap_edit)) {
            results.push(RewriteCandidate {
                strategy: "wrap-unbound-method-arrow",
                step: format!("wrap `{full_text}` in an arrow function preserving receiver `{obj_text}`"),
                edits: vec![wrap_edit],
                text: None,
                cascading: false,
            });
        }
        // Untyped arrow candidate for contextually-typed callback arguments (e.g. `arr.map(obj.method)`).
        if is_ts_file(cx.path) {
            let ctx_edit = TextReplacement {
                file: cx.file,
                start: mem.span.start,
                end: mem.span.end,
                text: format!("(...args) => {full_text}(...args)"),
            };
            if validate_single_file(cx, std::slice::from_ref(&ctx_edit)) {
                results.push(RewriteCandidate {
                    strategy: "wrap-unbound-method-contextual-arrow",
                    step: format!("wrap `{full_text}` in a receiver-preserving arrow callback"),
                    edits: vec![ctx_edit],
                    text: None,
                    cascading: false,
                });
            }
        }
        Some(results)
    }) else {
        return Vec::new();
    };
    cands
}

fn is_simple_pure_receiver(expr: &Expression<'_>) -> bool {
    match expr.get_inner_expression() {
        Expression::Identifier(_) | Expression::ThisExpression(_) => true,
        Expression::StaticMemberExpression(m) => is_simple_pure_receiver(&m.object),
        _ => false,
    }
}

/// `field-leak`: add a public readonly getter on the owning class and rewrite all external reads.
pub fn fix_field_leak(
    owner: &FileRewriteCx<'_>,
    member_name: &str,
    class_span: (u32, u32),
    reads: &[CallSite<'_>],
) -> Option<RewriteCandidate> {
    if reads.is_empty() {
        return None;
    }
    let stripped = member_name.trim_start_matches('_');
    let use_getter = member_name.starts_with('_') && !stripped.is_empty() && is_valid_js_ident(stripped);
    let public_name = if use_getter { stripped.to_string() } else { format!("get{}", capitalize(member_name)) };

    let (insert_pos, getter_snippet) = with_semantic(owner.path, owner.text, |_, semantic| {
        let class_node = semantic.nodes().iter().find(|n| match n.kind() {
            AstKind::Class(c) => c.span.start == class_span.0 && c.span.end == class_span.1,
            _ => false,
        })?;
        let AstKind::Class(class) = class_node.kind() else { return None };
        // Ensure the new public getter/method name doesn't collide with any existing class member.
        let collides = class.body.body.iter().any(|el| match el {
            ClassElement::MethodDefinition(m) => m.key.static_name().as_ref().and_then(|n| n.as_str()) == Some(public_name.as_str()),
            ClassElement::PropertyDefinition(p) => p.key.static_name().as_ref().and_then(|n| n.as_str()) == Some(public_name.as_str()),
            _ => false,
        });
        if collides {
            return None;
        }
        let body_end = class.body.span.end.checked_sub(1)?;
        let class_indent = line_indent(owner.text, class.span.start as usize);
        let member_indent = class
            .body
            .body
            .first()
            .map(|el| line_indent(owner.text, el.span().start as usize).to_string())
            .unwrap_or_else(|| format!("{class_indent}  "));
        let nl = newline(owner.text);
        let snippet = if use_getter {
            format!(
                "{nl}{member_indent}get {public_name}() {{{nl}{member_indent}  return this.{member_name};{nl}{member_indent}}}{nl}{class_indent}"
            )
        } else {
            format!(
                "{nl}{member_indent}{public_name}() {{{nl}{member_indent}  return this.{member_name};{nl}{member_indent}}}{nl}{class_indent}"
            )
        };
        Some((body_end, snippet))
    })??;

    let mut edits = vec![TextReplacement { file: owner.file, start: insert_pos, end: insert_pos, text: getter_snippet }];
    let mut files: Vec<(FileId, &RepoPath, &str)> = vec![(owner.file, owner.path, owner.text)];

    for rd in reads {
        let rep = with_semantic(rd.path, rd.text, |_, semantic| {
            let nodes = semantic.nodes();
            let node = nodes.iter().find(|n| {
                matches!(n.kind(), AstKind::StaticMemberExpression(m)
                    if (m.span.start == rd.span.0 && m.span.end == rd.span.1)
                        || (m.property.span.start == rd.span.0 && m.property.span.end == rd.span.1))
            })?;
            let AstKind::StaticMemberExpression(mem) = node.kind() else { return None };
            // Never rewrite an assignment target.
            if let AstKind::AssignmentExpression(a) = nodes.kind(nodes.parent_id(node.id()))
                && a.left.span() == mem.span
            {
                return None;
            }
            let text = if use_getter { public_name.clone() } else { format!("{public_name}()") };
            Some(TextReplacement { file: rd.file, start: mem.property.span.start, end: mem.property.span.end, text })
        })??;
        edits.push(rep);
        if !files.iter().any(|&(f, _, _)| f == rd.file) {
            files.push((rd.file, rd.path, rd.text));
        }
    }

    if !validate_multi_file(&files, &edits) {
        return None;
    }
    Some(RewriteCandidate {
        strategy: "encapsulate-field-leak",
        step: format!("expose `{public_name}` on the owning class and rewrite {} external read(s) of `{member_name}`", reads.len()),
        edits,
        text: None,
        cascading: false,
    })
}

/// `imported-state-mutation`: synthesize an exported setter/mutator function in the owning module,
/// import it in the consumer module, and rewrite the cross-module mutation site. When `sole_importer`
/// is true and the consumer has no remaining reads of the state binding, drop `export` on the state
/// binding in `owner` so it becomes genuinely module-private (preventing `unused-export` regressions).
pub fn fix_imported_state_mutation(
    consumer: &FileRewriteCx<'_>,
    owner: &FileRewriteCx<'_>,
    mutation_span: (u32, u32),
    import_specifier: &str,
    sole_importer: bool,
) -> Option<RewriteCandidate> {
    let owner_is_ts = is_ts_file(owner.path);
    enum MutOp {
        AssignProp { imported_name: String, exported_name: String, prop: String, rhs: String, expr_span: (u32, u32) },
        MethodCall { imported_name: String, exported_name: String, method: String, args: String, expr_span: (u32, u32) },
        DeleteProp { imported_name: String, exported_name: String, prop: String, expr_span: (u32, u32) },
    }

    let (op, import_spec_span, only_ref) = with_semantic(consumer.path, consumer.text, |_, semantic| {
        let nodes = semantic.nodes();
        let mem_node = nodes.iter().find(|n| match n.kind() {
            AstKind::StaticMemberExpression(m) => m.span.start == mutation_span.0 && m.span.end == mutation_span.1,
            _ => false,
        })?;
        let AstKind::StaticMemberExpression(mem) = mem_node.kind() else { return None };
        let Expression::Identifier(obj_id) = mem.object.get_inner_expression() else { return None };
        let local_name = obj_id.name.as_str();
        let prop = mem.property.name.as_str();

        // Find matching import declaration, exported name, and whether `local_name` has any other references.
        let mut exported_name = None;
        let mut import_spec_span = None;
        let mut only_ref = false;
        for stmt in &nodes.program().body {
            let Statement::ImportDeclaration(imp) = stmt else { continue };
            if imp.source.value.as_str() != Some(import_specifier) || imp.import_kind == ImportOrExportKind::Type {
                continue;
            }
            for spec in imp.specifiers.iter().flatten() {
                if let ImportDeclarationSpecifier::ImportSpecifier(s) = spec
                    && s.local.name == local_name
                {
                    exported_name = Some(s.imported.name().to_string());
                    import_spec_span = Some((s.span.start, s.span.end));
                    only_ref = s.local.symbol_id.get().is_some_and(|sym| semantic.scoping().get_resolved_references(sym).count() == 1);
                    break;
                }
            }
        }
        let exported_name = exported_name?;
        let import_spec_span = import_spec_span?;

        let parent = nodes.parent_id(mem_node.id());
        let op = match nodes.kind(parent) {
            AstKind::AssignmentExpression(a) if a.operator == AssignmentOperator::Assign && a.left.span() == mem.span => {
                MutOp::AssignProp {
                    imported_name: local_name.to_string(),
                    exported_name,
                    prop: prop.to_string(),
                    rhs: a.right.span().source_text(consumer.text).to_string(),
                    expr_span: (a.span.start, a.span.end),
                }
            }
            AstKind::CallExpression(c) if c.callee.span() == mem.span => {
                let args = call_args_text(consumer.text, c.span)?.to_string();
                MutOp::MethodCall {
                    imported_name: local_name.to_string(),
                    exported_name,
                    method: prop.to_string(),
                    args,
                    expr_span: (c.span.start, c.span.end),
                }
            }
            AstKind::UnaryExpression(u) if u.operator == UnaryOperator::Delete => MutOp::DeleteProp {
                imported_name: local_name.to_string(),
                exported_name,
                prop: prop.to_string(),
                expr_span: (u.span.start, u.span.end),
            },
            _ => return None,
        };
        Some((op, import_spec_span, only_ref))
    })??;

    let used = BTreeSet::new();
    let nl = newline(owner.text);
    let (helper_name, helper_def, call_replacement) = match &op {
        MutOp::AssignProp { exported_name, prop, rhs, .. } => {
            let base = format!("set{}{}", capitalize(exported_name), capitalize(prop));
            let name = fresh_ident(&used, owner.text, &base);
            let name = fresh_ident(&used, consumer.text, &name);
            let param_ty = if owner_is_ts { format!(": typeof {exported_name}.{prop}") } else { String::new() };
            let def_fn = format!("{nl}{nl}export function {name}(value{param_ty}) {{{nl}  {exported_name}.{prop} = value;{nl}}}{nl}");
            let call = format!("{name}({rhs})");
            (name, def_fn, call)
        }
        MutOp::MethodCall { exported_name, method, args, .. } => {
            let base = format!("{method}{}", capitalize(exported_name));
            let name = fresh_ident(&used, owner.text, &base);
            let name = fresh_ident(&used, consumer.text, &name);
            let def_fn = if args.trim().is_empty() {
                format!("{nl}{nl}export function {name}() {{{nl}  return {exported_name}.{method}();{nl}}}{nl}")
            } else {
                let param_ty = if owner_is_ts { format!(": Parameters<typeof {exported_name}.{method}>") } else { String::new() };
                format!("{nl}{nl}export function {name}(...args{param_ty}) {{{nl}  return {exported_name}.{method}(...args);{nl}}}{nl}")
            };
            let call = format!("{name}({args})");
            (name, def_fn, call)
        }
        MutOp::DeleteProp { exported_name, prop, .. } => {
            let base = format!("delete{}{}", capitalize(exported_name), capitalize(prop));
            let name = fresh_ident(&used, owner.text, &base);
            let name = fresh_ident(&used, consumer.text, &name);
            let def_fn = format!("{nl}{nl}export function {name}() {{{nl}  delete {exported_name}.{prop};{nl}}}{nl}");
            let call = format!("{name}()");
            (name, def_fn, call)
        }
    };

    let (expr_span, imported_name, exported_name_str) = match &op {
        MutOp::AssignProp { expr_span, imported_name, exported_name, .. }
        | MutOp::MethodCall { expr_span, imported_name, exported_name, .. }
        | MutOp::DeleteProp { expr_span, imported_name, exported_name, .. } => (*expr_span, imported_name.as_str(), exported_name.as_str()),
    };

    let owner_end = owner.text.len() as u32;
    let import_edit = if only_ref {
        TextReplacement { file: consumer.file, start: import_spec_span.0, end: import_spec_span.1, text: helper_name.clone() }
    } else {
        TextReplacement { file: consumer.file, start: import_spec_span.1, end: import_spec_span.1, text: format!(", {helper_name}") }
    };
    let mut edits = vec![
        TextReplacement { file: owner.file, start: owner_end, end: owner_end, text: helper_def },
        import_edit,
        TextReplacement { file: consumer.file, start: expr_span.0, end: expr_span.1, text: call_replacement },
    ];
    // Drop `export ` from `export const settings = ...` in `owner` when no other importer remains.
    if only_ref
        && sole_importer
        && let Some(drop_exp) = find_export_keyword_for_binding(owner.file, owner.path, owner.text, exported_name_str)
    {
        edits.push(drop_exp);
    }
    let files = [(owner.file, owner.path, owner.text), (consumer.file, consumer.path, consumer.text)];
    if !validate_multi_file(&files, &edits) {
        return None;
    }
    Some(RewriteCandidate {
        strategy: "encapsulate-imported-state-mutation",
        step: format!("export `{helper_name}` from `{}` and call it instead of mutating `{imported_name}` directly", owner.path),
        edits,
        text: None,
        cascading: false,
    })
}

fn find_export_keyword_for_binding(file: FileId, path: &RepoPath, text: &str, name: &str) -> Option<TextReplacement> {
    with_semantic(path, text, |_, semantic| {
        for stmt in &semantic.nodes().program().body {
            let Statement::ExportDeclaration(exp) = stmt else { continue };
            let oxc_ast::ast::Declaration::VariableDeclaration(vd) = &exp.declaration else { continue };
            if vd.declarations.len() == 1 && vd.declarations[0].id.get_binding_identifier().is_some_and(|i| i.name == name) {
                return Some(TextReplacement { file, start: exp.span.start, end: vd.span.start, text: String::new() });
            }
        }
        None
    })?
}

/// `direct-state-or-prop-mutation`: rewrite `state.items.push(x); setState(state)` ->
/// `setState((s) => ({ ...s, items: [...s.items, x] }))`, `items.push(x); setItems(items)` ->
/// `setItems((prev) => [...prev, x])`, or `state.prop = v; setState(state)` -> `setState((s) => ({ ...s, prop: v }))`.
pub fn fix_direct_state_mutation(
    cx: &FileRewriteCx<'_>,
    mutation_span: (u32, u32),
    setter_span: Option<(u32, u32)>,
    caps: RuntimeCaps,
) -> Vec<RewriteCandidate> {
    let Some(Some(cands)) = with_semantic(cx.path, cx.text, |_, semantic| {
        let mut results = Vec::new();
        let nodes = semantic.nodes();

        // Find the statement containing `mutation_span`.
        let mut_stmt_node = nodes.iter().find(
            |n| matches!(n.kind(), AstKind::ExpressionStatement(e) if e.span.start <= mutation_span.0 && e.span.end >= mutation_span.1),
        );

        // Case 1: Mutate-then-setState pair (`state.items.push(x); setState(state)` or `state.k = v; setState(state)`).
        if let (Some(ms), Some(set_sp)) = (mut_stmt_node, setter_span)
            && let AstKind::ExpressionStatement(mut_es) = ms.kind()
            && let Some(set_call_node) = find_call_at(semantic, set_sp)
            && let AstKind::CallExpression(set_call) = nodes.kind(set_call_node)
            && let Some(set_stmt_node) =
                nodes.ancestor_ids(set_call_node).find(|&a| matches!(nodes.kind(a), AstKind::ExpressionStatement(_)))
        {
            let setter_callee = set_call.callee.span().source_text(cx.text);
            let set_stmt_span = nodes.kind(set_stmt_node).span();
            let mut_stmt_span = mut_es.span;
            if mut_stmt_span.end <= set_stmt_span.start {
                let replacement = match mut_es.expression.get_inner_expression() {
                    // `state.items.push(x)` -> `setState((s) => ({ ...s, items: [...s.items, x] }))`
                    // `items.push(x)` -> `setItems((s) => [...s, x])`
                    Expression::CallExpression(c) => {
                        if let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression()
                            && m.property.name == "push"
                            && let Some(args_txt) = call_args_text(cx.text, c.span)
                        {
                            match m.object.get_inner_expression() {
                                Expression::StaticMemberExpression(inner)
                                    if matches!(inner.object.get_inner_expression(), Expression::Identifier(_)) =>
                                {
                                    let field = inner.property.name.as_str();
                                    Some(format!("{setter_callee}((s) => ({{ ...s, {field}: [...s.{field}, {args_txt}] }}));"))
                                }
                                Expression::Identifier(_) => Some(format!("{setter_callee}((s) => [...s, {args_txt}]);")),
                                _ => None,
                            }
                        } else {
                            None
                        }
                    }
                    // `state.prop = val` -> `setState((s) => ({ ...s, prop: val }))`
                    Expression::AssignmentExpression(a) if a.operator == AssignmentOperator::Assign => {
                        if let AssignmentTarget::StaticMemberExpression(m) = &a.left
                            && matches!(m.object.get_inner_expression(), Expression::Identifier(_))
                        {
                            let field = m.property.name.as_str();
                            let rhs = a.right.span().source_text(cx.text);
                            Some(format!("{setter_callee}((s) => ({{ ...s, {field}: {rhs} }}));"))
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some(rep_text) = replacement {
                    let (del_s, del_e) = statement_deletion_bounds(cx.text, mut_stmt_span.start as usize, mut_stmt_span.end as usize);
                    let edits = vec![
                        TextReplacement { file: cx.file, start: del_s as u32, end: del_e as u32, text: String::new() },
                        TextReplacement { file: cx.file, start: set_stmt_span.start, end: set_stmt_span.end, text: rep_text },
                    ];
                    if validate_single_file(cx, &edits) {
                        results.push(RewriteCandidate {
                            strategy: "immutable-react-state-update",
                            step: format!("replace in-place state mutation with an immutable `{setter_callee}((s) => ...)` update"),
                            edits,
                            text: None,
                            cascading: false,
                        });
                    }
                }
            }
        }

        // Case 2: In-place `.sort`/`.reverse` on prop/state during render -> immutable copy.
        if results.is_empty()
            && let Some(call_node) = find_call_at(semantic, mutation_span)
            && let AstKind::CallExpression(call) = nodes.kind(call_node)
            && let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression()
        {
            let method = mem.property.name.as_str();
            let immut = match method {
                "sort" => Some("toSorted"),
                "reverse" => Some("toReversed"),
                _ => None,
            };
            if let Some(immut) = immut {
                if caps.es2023_array {
                    let rep = TextReplacement {
                        file: cx.file,
                        start: mem.property.span.start,
                        end: mem.property.span.end,
                        text: immut.to_string(),
                    };
                    if validate_single_file(cx, std::slice::from_ref(&rep)) {
                        results.push(RewriteCandidate {
                            strategy: "immutable-render-array",
                            step: format!("replace in-place `.{method}(...)` with `.{immut}(...)`"),
                            edits: vec![rep],
                            text: None,
                            cascading: false,
                        });
                    }
                }
                if let Some(args_txt) = call_args_text(cx.text, call.span) {
                    let obj = mem.object.span().source_text(cx.text);
                    let rep = TextReplacement {
                        file: cx.file,
                        start: call.span.start,
                        end: call.span.end,
                        text: format!("[...{obj}].{method}({args_txt})"),
                    };
                    if validate_single_file(cx, std::slice::from_ref(&rep)) {
                        results.push(RewriteCandidate {
                            strategy: "copy-render-array",
                            step: format!("copy `{obj}` before calling `.{method}(...)`"),
                            edits: vec![rep],
                            text: None,
                            cascading: false,
                        });
                    }
                }
            }
        }
        Some(results)
    }) else {
        return Vec::new();
    };
    cands
}

/// `shared-constant-mutation`: clone a module-level default array/object literal before mutating it.
pub fn fix_shared_constant_mutation(
    cx: &FileRewriteCx<'_>,
    mutation_span: (u32, u32),
    const_span: Option<(u32, u32)>,
    caps: RuntimeCaps,
) -> Vec<RewriteCandidate> {
    let Some(Some(cands)) = with_semantic(cx.path, cx.text, |_, semantic| {
        let mut results = Vec::new();
        let nodes = semantic.nodes();

        // Determine whether the module-level constant is an array or object literal.
        let mut candidates_const: Vec<(SymbolId, bool)> = Vec::new();
        for stmt in &nodes.program().body {
            let decls = match stmt {
                Statement::VariableDeclaration(v) if v.kind == VariableDeclarationKind::Const => Some(&v.declarations),
                Statement::ExportDeclaration(e) => match &e.declaration {
                    oxc_ast::ast::Declaration::VariableDeclaration(v) if v.kind == VariableDeclarationKind::Const => Some(&v.declarations),
                    _ => None,
                },
                _ => None,
            };
            let Some(decls) = decls else { continue };
            for d in decls {
                let Some(id) = d.id.get_binding_identifier() else { continue };
                let Some(sym) = id.symbol_id.get() else { continue };
                let Some(init) = &d.init else { continue };
                let (is_literal_container, is_arr) = match init.get_inner_expression() {
                    Expression::ArrayExpression(_) => (true, true),
                    Expression::ObjectExpression(_) => (true, false),
                    _ => (false, false),
                };
                if !is_literal_container {
                    continue;
                }
                if let Some(cs) = const_span
                    && d.span.start <= cs.0
                    && d.span.end >= cs.1
                {
                    candidates_const.insert(0, (sym, is_arr));
                    continue;
                }
                candidates_const.push((sym, is_arr));
            }
        }

        // Pattern 1: Local binding initialized from the constant (`const list = input ?? DEFAULTS` or `const list = DEFAULTS`).
        let enclosing_fn = nodes
            .iter()
            .filter(|n| {
                matches!(n.kind(), AstKind::Function(_) | AstKind::ArrowFunctionExpression(_))
                    && n.kind().span().start <= mutation_span.0
                    && n.kind().span().end >= mutation_span.1
            })
            .last();
        if let Some(fn_node) = enclosing_fn {
            let fn_sp = fn_node.kind().span();
            'outer: for &(sym, is_array_const) in &candidates_const {
                for r in semantic.scoping().get_resolved_references(sym) {
                    let rspan = nodes.kind(r.node_id()).span();
                    if rspan.start < fn_sp.start || rspan.end > fn_sp.end || rspan.start >= mutation_span.0 {
                        continue;
                    }
                    let parent = nodes.parent_id(r.node_id());
                    let is_fallback_or_init = matches!(
                        nodes.kind(parent),
                        AstKind::VariableDeclarator(_) | AstKind::LogicalExpression(_) | AstKind::ConditionalExpression(_)
                    );
                    if is_fallback_or_init {
                        let name = rspan.source_text(cx.text);
                        let clone_expr = if is_array_const {
                            format!("[...{name}]")
                        } else if caps.structured_clone {
                            format!("structuredClone({name})")
                        } else {
                            format!("{{ ...{name} }}")
                        };
                        let rep = TextReplacement { file: cx.file, start: rspan.start, end: rspan.end, text: clone_expr.clone() };
                        if validate_single_file(cx, std::slice::from_ref(&rep)) {
                            results.push(RewriteCandidate {
                                strategy: "clone-shared-constant-binding",
                                step: format!("clone module constant `{name}` as `{clone_expr}` instead of mutating it in place"),
                                edits: vec![rep],
                                text: None,
                                cascading: false,
                            });
                            break 'outer;
                        }
                    }
                }
            }
        }

        // Pattern 2: Direct expression-level `.sort`/`.reverse` on `DEFAULTS` or `DEFAULTS.list`.
        if results.is_empty()
            && let Some(call_node) = find_call_at(semantic, mutation_span)
            && let AstKind::CallExpression(call) = nodes.kind(call_node)
            && let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression()
        {
            let method = mem.property.name.as_str();
            let obj = mem.object.span().source_text(cx.text);
            if matches!(method, "sort" | "reverse")
                && let Some(args_txt) = call_args_text(cx.text, call.span)
            {
                let rep = TextReplacement {
                    file: cx.file,
                    start: call.span.start,
                    end: call.span.end,
                    text: format!("[...{obj}].{method}({args_txt})"),
                };
                if validate_single_file(cx, std::slice::from_ref(&rep)) {
                    results.push(RewriteCandidate {
                        strategy: "clone-shared-constant-method",
                        step: format!("clone `{obj}` before calling `.{method}(...)`"),
                        edits: vec![rep],
                        text: None,
                        cascading: false,
                    });
                }
            }
        }
        Some(results)
    }) else {
        return Vec::new();
    };
    cands
}

/// `leaky-seam`: return a defensive copy (`[...items]`, `new Map(m)`, `new Set(s)`, `{ ...obj }`)
/// from an exported getter that currently exposes module-level state by reference.
pub fn fix_leaky_seam(cx: &FileRewriteCx<'_>, return_spans: &[(u32, u32)], binding: &str, caps: RuntimeCaps) -> Option<RewriteCandidate> {
    if return_spans.is_empty() {
        return None;
    }
    #[derive(Clone, Copy)]
    enum Kind {
        Array,
        Map,
        Set,
        Object,
    }
    let (kind, edits) = with_semantic(cx.path, cx.text, |_, semantic| {
        let nodes = semantic.nodes();
        // Inspect the module-level declaration of `binding` to know its exact collection kind.
        let mut kind = None;
        for stmt in &nodes.program().body {
            let decls = match stmt {
                Statement::VariableDeclaration(v) => Some(&v.declarations),
                Statement::ExportDeclaration(e) => match &e.declaration {
                    oxc_ast::ast::Declaration::VariableDeclaration(v) => Some(&v.declarations),
                    _ => None,
                },
                _ => None,
            };
            let Some(decls) = decls else { continue };
            for d in decls {
                if d.id.get_binding_identifier().is_some_and(|i| i.name == binding)
                    && let Some(init) = &d.init
                {
                    kind = match init.get_inner_expression() {
                        Expression::ArrayExpression(_) => Some(Kind::Array),
                        Expression::ObjectExpression(_) => Some(Kind::Object),
                        Expression::NewExpression(n) => match n.callee.get_inner_expression() {
                            Expression::Identifier(i) if i.name == "Map" => Some(Kind::Map),
                            Expression::Identifier(i) if i.name == "Set" => Some(Kind::Set),
                            Expression::Identifier(i) if i.name == "Array" => Some(Kind::Array),
                            _ => None,
                        },
                        _ => None,
                    };
                }
            }
        }
        let kind = kind?;
        let copy_expr = match kind {
            Kind::Array => format!("[...{binding}]"),
            Kind::Map => format!("new Map({binding})"),
            Kind::Set => format!("new Set({binding})"),
            Kind::Object => {
                if caps.structured_clone {
                    format!("structuredClone({binding})")
                } else {
                    format!("{{ ...{binding} }}")
                }
            }
        };

        let mut edits = Vec::new();
        for &(rs, re) in return_spans {
            // Find the return statement or concise arrow expression matching (rs, re).
            let mut matched = None;
            for node in nodes.iter() {
                match node.kind() {
                    AstKind::ReturnStatement(r) if r.span.start == rs && r.span.end == re => {
                        if let Some(arg) = &r.argument
                            && arg.span().source_text(cx.text).trim() == binding
                        {
                            matched = Some((arg.span().start, arg.span().end));
                            break;
                        }
                    }
                    AstKind::ArrowFunctionExpression(f) if f.span.start == rs && f.span.end == re => {
                        if let Some(expr) = f.body.as_expression()
                            && expr.span().source_text(cx.text).trim() == binding
                        {
                            let wrapped = match kind {
                                Kind::Object => format!("({copy_expr})"),
                                _ => copy_expr.clone(),
                            };
                            edits.push(TextReplacement { file: cx.file, start: expr.span().start, end: expr.span().end, text: wrapped });
                            matched = Some((0, 0));
                            break;
                        }
                    }
                    _ => {}
                }
            }
            match matched {
                Some((0, 0)) => {}
                Some((s, e)) => edits.push(TextReplacement { file: cx.file, start: s, end: e, text: copy_expr.clone() }),
                None => return None,
            }
        }
        Some((kind, edits))
    })??;

    if !validate_single_file(cx, &edits) {
        return None;
    }
    let desc = match kind {
        Kind::Array => format!("[...{binding}]"),
        Kind::Map => format!("new Map({binding})"),
        Kind::Set => format!("new Set({binding})"),
        Kind::Object => {
            if caps.structured_clone {
                format!("structuredClone({binding})")
            } else {
                format!("{{ ...{binding} }}")
            }
        }
    };
    Some(RewriteCandidate {
        strategy: "defensive-return-copy",
        step: format!("return a defensive copy `{desc}` instead of exposing module state `{binding}` by reference"),
        edits,
        text: None,
        cascading: false,
    })
}

/// `mutable-esm-export`: wrap an exported reassigned `let` behind an exported getter function and
/// rewrite all importing modules to import and call the getter.
pub fn fix_mutable_esm_export(
    owner: &FileRewriteCx<'_>,
    export_span: (u32, u32),
    var_name: &str,
    importers: &[FileSlice<'_>],
) -> Option<RewriteCandidate> {
    let used = BTreeSet::new();
    let getter_base = format!("get{}", capitalize(var_name));
    let getter_name = fresh_ident(&used, owner.text, &getter_base);

    let owner_edit = with_semantic(owner.path, owner.text, |_, semantic| {
        for stmt in &semantic.nodes().program().body {
            let Statement::ExportDeclaration(exp) = stmt else { continue };
            if exp.span.start > export_span.0 || exp.span.end < export_span.1 {
                continue;
            }
            let oxc_ast::ast::Declaration::VariableDeclaration(vd) = &exp.declaration else { continue };
            if vd.kind != VariableDeclarationKind::Let || vd.declarations.len() != 1 {
                return None;
            }
            let decl = &vd.declarations[0];
            if !decl.id.get_binding_identifier().is_some_and(|i| i.name == var_name) {
                return None;
            }
            let nl = newline(owner.text);
            let let_text = vd.span.source_text(owner.text);
            let replacement = format!("{let_text}{nl}export function {getter_name}() {{{nl}  return {var_name};{nl}}}");
            return Some(TextReplacement { file: owner.file, start: exp.span.start, end: exp.span.end, text: replacement });
        }
        None
    })??;

    let mut edits = vec![owner_edit];
    let mut files: Vec<(FileId, &RepoPath, &str)> = vec![(owner.file, owner.path, owner.text)];

    for imp_file in importers {
        if imp_file.file == owner.file {
            continue;
        }
        let imp_edits = with_semantic(imp_file.path, imp_file.text, |_, semantic| {
            let nodes = semantic.nodes();
            let mut local_edits = Vec::new();
            for stmt in &nodes.program().body {
                let Statement::ImportDeclaration(imp) = stmt else { continue };
                if imp.import_kind == ImportOrExportKind::Type {
                    continue;
                }
                for spec in imp.specifiers.iter().flatten() {
                    let ImportDeclarationSpecifier::ImportSpecifier(s) = spec else { continue };
                    if s.imported.name() != var_name || s.import_kind == ImportOrExportKind::Type {
                        continue;
                    }
                    let Some(sym) = s.local.symbol_id.get() else { continue };
                    local_edits.push(TextReplacement {
                        file: imp_file.file,
                        start: s.span.start,
                        end: s.span.end,
                        text: getter_name.clone(),
                    });
                    for r in semantic.scoping().get_resolved_references(sym) {
                        if r.is_type() && !r.is_value() {
                            continue;
                        }
                        let rspan = nodes.kind(r.node_id()).span();
                        let parent = nodes.parent_id(r.node_id());
                        if let AstKind::ObjectProperty(prop) = nodes.kind(parent)
                            && prop.shorthand
                            && prop.value.span() == rspan
                        {
                            local_edits.push(TextReplacement {
                                file: imp_file.file,
                                start: rspan.start,
                                end: rspan.end,
                                text: format!("{}: {getter_name}()", s.local.name),
                            });
                        } else {
                            local_edits.push(TextReplacement {
                                file: imp_file.file,
                                start: rspan.start,
                                end: rspan.end,
                                text: format!("{getter_name}()"),
                            });
                        }
                    }
                }
            }
            Some(local_edits)
        })??;
        if !imp_edits.is_empty() {
            edits.extend(imp_edits);
            files.push((imp_file.file, imp_file.path, imp_file.text));
        }
    }

    if !validate_multi_file(&files, &edits) {
        return None;
    }
    Some(RewriteCandidate {
        strategy: "wrap-mutable-esm-export",
        step: format!("replace exported `let {var_name}` with `{getter_name}()` across {} file(s)", files.len()),
        edits,
        text: None,
        cascading: false,
    })
}

// ============================================================================
// PART C — S10: FlattenControlFlow (7 rules)
// ============================================================================

/// `callback-pyramid`:
/// 1. Flatten 3-deep nested `.then(...)` chains into linear `async`/`await` (adding `async` to enclosing
///    function when closed/inline).
/// 2. Flatten general 3-deep callbacks into a named sequential helper (`const step = ...` or hoisted helper
///    with types resolved from `oracle_types` when in TS).
pub fn flatten_callback_pyramid(cx: &FileRewriteCx<'_>, callback_span: (u32, u32), enclosing_closed: bool) -> Vec<RewriteCandidate> {
    let Some(Some(cands)) = with_semantic(cx.path, cx.text, |_, semantic| {
        let mut results = Vec::new();
        let inner_cb = find_fn_node(semantic, callback_span)?;

        // Strategy 1: Nested `.then(...)` pyramid -> linear `async`/`await` (sole choice when enclosing fn is already async).
        if let Some(cand) = try_flatten_then_pyramid(cx, semantic, inner_cb, enclosing_closed) {
            let already_async = cand.edits.len() == 1;
            results.push(cand);
            if already_async {
                return Some(results);
            }
        }

        // Strategy 2: Extract inner callback to a named sequential helper (`const <name> = ...`).
        if let Some(cand) = try_extract_named_callback(cx, semantic, inner_cb) {
            results.push(cand);
        }

        Some(results)
    }) else {
        return Vec::new();
    };
    cands
}

struct ThenStep {
    receiver_text: String,
    param_text: Option<String>,
}

fn try_flatten_then_pyramid(
    cx: &FileRewriteCx<'_>,
    semantic: &Semantic<'_>,
    inner_cb: NodeId,
    enclosing_closed: bool,
) -> Option<RewriteCandidate> {
    let nodes = semantic.nodes();
    // Walk up while parent is `expr.then(cb)` with 1 callback arg.
    let mut chain_calls: Vec<NodeId> = Vec::new();
    let mut cur = inner_cb;
    loop {
        let parent = nodes.parent_id(cur);
        let AstKind::CallExpression(call) = nodes.kind(parent) else { break };
        let Expression::StaticMemberExpression(mem) = call.callee.get_inner_expression() else { break };
        if mem.property.name != "then" || call.arguments.len() != 1 {
            break;
        }
        chain_calls.push(parent);
        // Move up to enclosing callback function if this `.then(...)` is its returned/only expression.
        let enclosing_fn =
            nodes.ancestor_ids(parent).find(|&a| matches!(nodes.kind(a), AstKind::Function(_) | AstKind::ArrowFunctionExpression(_)))?;
        // Check if `enclosing_fn` itself is a `.then` callback.
        let ep = nodes.parent_id(enclosing_fn);
        if let AstKind::CallExpression(outer_call) = nodes.kind(ep)
            && let Expression::StaticMemberExpression(om) = outer_call.callee.get_inner_expression()
            && om.property.name == "then"
            && outer_call.arguments.len() == 1
        {
            cur = enclosing_fn;
        } else {
            break;
        }
    }
    if chain_calls.len() < 2 {
        return None;
    }
    // `outermost_call` is the last element in `chain_calls`.
    let outermost_call = *chain_calls.last()?;
    let enclosing_fn = nodes
        .ancestor_ids(outermost_call)
        .find(|&a| matches!(nodes.kind(a), AstKind::Function(_) | AstKind::ArrowFunctionExpression(_)))?;
    let (enclosing_is_async, async_insert_pos) = match nodes.kind(enclosing_fn) {
        AstKind::Function(f) => (f.r#async, f.span.start),
        AstKind::ArrowFunctionExpression(f) => (f.r#async, f.span.start),
        _ => return None,
    };
    if !enclosing_is_async && !enclosing_closed {
        // Still allow if enclosing function directly returns the outermost `.then(...)` (already returns a Promise!).
        let returns_promise = matches!(
            nodes.kind(nodes.parent_id(outermost_call)),
            AstKind::ReturnStatement(_) | AstKind::ArrowFunctionExpression(_) | AstKind::ExpressionStatement(_)
        );
        if !returns_promise {
            return None;
        }
    }

    // Peel the nested `.then(...)` chain from outermost to innermost!
    let AstKind::CallExpression(root_call) = nodes.kind(outermost_call) else { return None };
    let mut steps: Vec<ThenStep> = Vec::new();
    let mut cur_call = root_call;
    let final_body_stmts: Vec<String>;
    loop {
        let Expression::StaticMemberExpression(mem) = cur_call.callee.get_inner_expression() else { return None };
        if mem.property.name != "then" || cur_call.arguments.len() != 1 {
            return None;
        }
        let receiver_text = mem.object.span().source_text(cx.text).to_string();
        let cb_expr = cur_call.arguments[0].as_expression()?.get_inner_expression();
        let (param_text, next_expr_or_body) = match cb_expr {
            Expression::ArrowFunctionExpression(f) => {
                if f.params.items.len() > 1 || f.params.rest.is_some() {
                    return None;
                }
                let p = f.params.items.first().map(|p| p.pattern.span().source_text(cx.text).to_string());
                let body = match &f.body {
                    ArrowFunctionBody::FunctionBody(b) => {
                        if b.statements.len() == 1 {
                            match &b.statements[0] {
                                Statement::ReturnStatement(r) => (r.argument.as_ref(), Some(b.statements.as_slice())),
                                _ => (None, Some(b.statements.as_slice())),
                            }
                        } else {
                            (None, Some(b.statements.as_slice()))
                        }
                    }
                    _ => (f.body.as_expression(), None),
                };
                (p, body)
            }
            Expression::FunctionExpression(f) => {
                if f.params.items.len() > 1 || f.params.rest.is_some() {
                    return None;
                }
                let p = f.params.items.first().map(|p| p.pattern.span().source_text(cx.text).to_string());
                let b = f.body.as_ref()?;
                let ret_expr = if b.statements.len() == 1 {
                    match &b.statements[0] {
                        Statement::ReturnStatement(r) => r.argument.as_ref(),
                        _ => None,
                    }
                } else {
                    None
                };
                (p, (ret_expr, Some(b.statements.as_slice())))
            }
            _ => return None,
        };
        steps.push(ThenStep { receiver_text, param_text });

        // Does the body continue with another `.then(...)` call?
        if let Some(Expression::CallExpression(next_call)) = next_expr_or_body.0.map(Expression::get_inner_expression)
            && let Expression::StaticMemberExpression(nm) = next_call.callee.get_inner_expression()
            && nm.property.name == "then"
            && next_call.arguments.len() == 1
        {
            cur_call = next_call.as_ref();
            continue;
        }
        // Terminal callback body.
        final_body_stmts = if let Some(stmts) = next_expr_or_body.1 {
            stmts.iter().map(|s| s.span().source_text(cx.text).to_string()).collect()
        } else {
            let expr = next_expr_or_body.0?;
            vec![format!("return {};", expr.span().source_text(cx.text))]
        };
        break;
    }

    if steps.len() < 3 {
        return None;
    }

    let nl = newline(cx.text);
    let outer_parent = nodes.parent_id(outermost_call);
    let (replace_span, indent, wrap_braces) = match nodes.kind(outer_parent) {
        AstKind::ReturnStatement(r) => (r.span, line_indent(cx.text, r.span.start as usize).to_string(), false),
        AstKind::ExpressionStatement(e) => (e.span, line_indent(cx.text, e.span.start as usize).to_string(), false),
        AstKind::ArrowFunctionExpression(f) if f.body.as_expression().is_some() => {
            (root_call.span, format!("{}  ", line_indent(cx.text, f.span.start as usize)), true)
        }
        _ => return None,
    };

    let mut lines = Vec::new();
    for step in &steps {
        match &step.param_text {
            Some(p) => lines.push(format!("const {p} = await {};", step.receiver_text)),
            None => lines.push(format!("await {};", step.receiver_text)),
        }
    }
    let is_expr_stmt = matches!(nodes.kind(outer_parent), AstKind::ExpressionStatement(_));
    for stmt in &final_body_stmts {
        if is_expr_stmt && stmt.starts_with("return ") {
            lines.push(stmt.strip_prefix("return ").unwrap_or(stmt).to_string());
        } else {
            lines.push(stmt.clone());
        }
    }
    let rendered = if wrap_braces {
        let outer_indent = line_indent(cx.text, replace_span.start as usize);
        let body = lines.iter().map(|l| format!("{indent}{l}")).collect::<Vec<_>>().join(nl);
        format!("{{{nl}{body}{nl}{outer_indent}}}")
    } else {
        lines.iter().enumerate().map(|(i, l)| if i == 0 { l.clone() } else { format!("{indent}{l}") }).collect::<Vec<_>>().join(nl)
    };

    let mut edits = vec![TextReplacement { file: cx.file, start: replace_span.start, end: replace_span.end, text: rendered }];
    if !enclosing_is_async {
        edits.push(TextReplacement { file: cx.file, start: async_insert_pos, end: async_insert_pos, text: "async ".to_string() });
    }
    if !validate_single_file(cx, &edits) {
        return None;
    }
    Some(RewriteCandidate {
        strategy: "flatten-then-pyramid-to-async",
        step: format!("flatten {}-deep `.then(...)` pyramid into linear `async`/`await`", steps.len()),
        edits,
        text: None,
        cascading: false,
    })
}

fn try_extract_named_callback(cx: &FileRewriteCx<'_>, semantic: &Semantic<'_>, inner_cb: NodeId) -> Option<RewriteCandidate> {
    let nodes = semantic.nodes();
    let cb_kind = nodes.kind(inner_cb);
    let cb_span = cb_kind.span();
    let params = params_of_kind(&cb_kind)?;

    // Ensure callback is a direct argument to a CallExpression inside a statement we can prepend a `const` to.
    let call_node = nodes.parent_id(inner_cb);
    let AstKind::CallExpression(call) = nodes.kind(call_node) else { return None };
    let stmt_node = nodes.ancestor_ids(call_node).find(|&a| {
        matches!(nodes.kind(a), AstKind::ExpressionStatement(_) | AstKind::ReturnStatement(_) | AstKind::VariableDeclaration(_))
    })?;
    // Ensure stmt_node is directly inside a BlockStatement or FunctionBody (not a single-line if without braces).
    let stmt_parent = nodes.parent_id(stmt_node);
    if !matches!(nodes.kind(stmt_parent), AstKind::BlockStatement(_) | AstKind::FunctionBody(_)) {
        return None;
    }

    // Derive a clean helper name from the callee (e.g. `onData`, `handleStep`).
    let callee_stem = match call.callee.get_inner_expression() {
        Expression::StaticMemberExpression(m) => capitalize(m.property.name.as_str()),
        Expression::Identifier(id) => capitalize(id.name.as_str()),
        _ => "Step".to_string(),
    };
    let used = BTreeSet::new();
    let helper_name = fresh_ident(&used, cx.text, &format!("handle{callee_stem}"));

    // In TS files, if any parameter lacks an explicit annotation, fill from `oracle_types` so extracting
    // out of contextual typing never triggers implicit-`any` errors!
    let mut param_edits: Vec<(u32, u32, String)> = Vec::new();
    if is_ts_file(cx.path) {
        for p in &params.items {
            if p.type_annotation.is_some() || p.initializer.is_some() {
                continue;
            }
            let id = p.pattern.get_binding_identifier()?;
            let ts_ty = oracle_ts_type(cx.facts, id.span)?;
            param_edits.push((id.span.end - cb_span.start, id.span.end - cb_span.start, format!(": {ts_ty}")));
        }
    }

    let raw_cb = cb_span.source_text(cx.text);
    let helper_expr = if param_edits.is_empty() {
        raw_cb.to_string()
    } else {
        let refs: Vec<(u32, u32, &str)> = param_edits.iter().map(|(s, e, t)| (*s, *e, t.as_str())).collect();
        apply_edits(raw_cb, &refs)?
    };
    // Wrap single-param arrow `x: T => ...` in parens `(x: T) => ...` if we added a type annotation!
    let helper_expr = if !param_edits.is_empty()
        && !helper_expr.starts_with('(')
        && !helper_expr.starts_with("async (")
        && !helper_expr.starts_with("function")
    {
        if let Some(rest) = helper_expr.strip_prefix("async ") {
            if let Some((head, tail)) = rest.split_once("=>") { format!("async ({}) =>{}", head.trim(), tail) } else { helper_expr }
        } else if let Some((head, tail)) = helper_expr.split_once("=>") {
            format!("({}) =>{}", head.trim(), tail)
        } else {
            helper_expr
        }
    } else {
        helper_expr
    };

    let stmt_span = nodes.kind(stmt_node).span();
    let indent = line_indent(cx.text, stmt_span.start as usize);
    let nl = newline(cx.text);
    let edits = vec![
        TextReplacement {
            file: cx.file,
            start: stmt_span.start,
            end: stmt_span.start,
            text: format!("const {helper_name} = {helper_expr};{nl}{indent}"),
        },
        TextReplacement { file: cx.file, start: cb_span.start, end: cb_span.end, text: helper_name.clone() },
    ];
    if !validate_single_file(cx, &edits) {
        return None;
    }
    Some(RewriteCandidate {
        strategy: "extract-named-callback-step",
        step: format!("extract nested callback into named step `{helper_name}`"),
        edits,
        text: None,
        cascading: false,
    })
}

/// `cognitive-complexity`, `deep-nesting`, `complexity-regression`:
/// 1. Iterative CFG Guard-Clause Inversion (tail `if` in function -> `if (!cond) return;`, tail `if` in loop ->
///    `if (!cond) continue;`, `if/else` with exiting arm -> early exit + unindented body).
/// 2. Cohesive single-entry single-exit block extraction (`<= 3` live inputs, `<= 1` output -> named helper).
pub fn flatten_complexity_or_nesting(cx: &FileRewriteCx<'_>, fn_span: (u32, u32), strategy_prefix: &'static str) -> Vec<RewriteCandidate> {
    let mut results = Vec::new();

    // Strategy 1: Iterative CFG Guard-Clause Inversion (up to 4 passes so deep pyramids flatten completely).
    if let Some(cand) = try_iterative_guard_inversion(cx, fn_span, strategy_prefix) {
        // Also try composing guard-clause inversion + cohesive block extraction on the already-flattened body
        // so high-complexity functions clear `max` in one unified move.
        if let [single] = cand.edits.as_slice()
            && let Some(flattened_file) = apply_edits(cx.text, &[(single.start, single.end, single.text.as_str())])
        {
            let delta = single.text.len() as isize - (single.end - single.start) as isize;
            let new_fn_end = (fn_span.1 as isize + delta).max(fn_span.0 as isize) as u32;
            let flat_cx = FileRewriteCx { file: cx.file, path: cx.path, text: &flattened_file, facts: cx.facts };
            if let Some(ext) = try_extract_cohesive_block(&flat_cx, (fn_span.0, new_fn_end))
                && ext.edits.len() == 2
            {
                let helper_insert = &ext.edits[0];
                let block_replace = &ext.edits[1];
                let rel_start = block_replace.start.checked_sub(fn_span.0);
                let rel_end = block_replace.end.checked_sub(fn_span.0);
                if let (Some(rs), Some(re)) = (rel_start, rel_end)
                    && let Some(combined_fn) = apply_edits(&single.text, &[(rs, re, block_replace.text.as_str())])
                {
                    let combined_edits = vec![
                        TextReplacement {
                            file: cx.file,
                            start: helper_insert.start,
                            end: helper_insert.end,
                            text: helper_insert.text.clone(),
                        },
                        TextReplacement { file: cx.file, start: fn_span.0, end: fn_span.1, text: combined_fn },
                    ];
                    if validate_single_file(cx, &combined_edits) {
                        results.push(RewriteCandidate {
                            strategy: "guard-inversion-and-extract-block",
                            step: format!("{} and {}", cand.step, ext.step),
                            edits: combined_edits,
                            text: ext.text,
                            cascading: false,
                        });
                    }
                }
            }
        }
        results.push(cand);
    }

    // Strategy 2: Cohesive single-entry, single-exit inner block extraction.
    if let Some(cand) = try_extract_cohesive_block(cx, fn_span) {
        results.push(cand);
    }

    results
}

fn try_iterative_guard_inversion(cx: &FileRewriteCx<'_>, fn_span: (u32, u32), strategy_prefix: &'static str) -> Option<RewriteCandidate> {
    let mut working = cx.text.to_string();
    let mut cur_fn_span = fn_span;
    let mut inversions = 0usize;

    for _ in 0..4 {
        let step_edit = with_semantic(cx.path, &working, |_, semantic| {
            let node_id = find_fn_node(semantic, cur_fn_span)?;
            let kind = semantic.nodes().kind(node_id);
            let (stmts, _) = fn_body_statements(&kind)?;
            let returns_value = function_returns_value(semantic, node_id);
            find_guard_inversion_in_stmts(&working, stmts, if returns_value { None } else { Some("return") })
        })?;
        let Some((start, end, replacement)) = step_edit else {
            break;
        };
        let next = apply_edits(&working, &[(start, end, replacement.as_str())])?;
        if next == working {
            break;
        }
        let delta = replacement.len() as isize - (end - start) as isize;
        cur_fn_span.1 = (cur_fn_span.1 as isize + delta).max(cur_fn_span.0 as isize) as u32;
        working = next;
        inversions += 1;
    }

    if inversions == 0 {
        return None;
    }
    let fn_new_text = working.get(cur_fn_span.0 as usize..cur_fn_span.1 as usize)?.to_string();
    let edit = TextReplacement { file: cx.file, start: fn_span.0, end: fn_span.1, text: fn_new_text };
    if !validate_single_file(cx, std::slice::from_ref(&edit)) {
        return None;
    }
    Some(RewriteCandidate {
        strategy: strategy_prefix,
        step: format!("invert {inversions} nested branch(es) into early guard clause(s)"),
        edits: vec![edit],
        text: None,
        cascading: false,
    })
}

fn function_returns_value(semantic: &Semantic<'_>, fn_node: NodeId) -> bool {
    let nodes = semantic.nodes();
    for node in nodes.iter() {
        let AstKind::ReturnStatement(r) = node.kind() else { continue };
        if r.argument.is_none() {
            continue;
        }
        let owner =
            nodes.ancestor_ids(node.id()).find(|&a| matches!(nodes.kind(a), AstKind::Function(_) | AstKind::ArrowFunctionExpression(_)));
        if owner == Some(fn_node) {
            return true;
        }
    }
    false
}

/// Find one high-value guard-clause inversion in `stmts` (recursing into loops and blocks).
fn find_guard_inversion_in_stmts(text: &str, stmts: &[Statement<'_>], tail_exit: Option<&str>) -> Option<(u32, u32, String)> {
    let nl = newline(text);
    for (idx, stmt) in stmts.iter().enumerate() {
        let is_last = idx + 1 == stmts.len();
        match stmt {
            Statement::IfStatement(s) => {
                let indent = line_indent(text, s.span.start as usize);
                // Case A: `if (cond) { <nested body> }` as the last statement of a void function or loop body!
                if is_last
                    && s.alternate.is_none()
                    && let Some(exit_kw) = tail_exit
                    && let Statement::BlockStatement(b) = &s.consequent
                    && !b.body.is_empty()
                    && (b.body.len() >= 2 || block_has_control_flow(&b.body))
                {
                    let neg = negate_expr(text, &s.test);
                    let first = b.body.first()?.span().start as usize;
                    let last = b.body.last()?.span().end as usize;
                    let unindented = dedent_block(text, first, last, indent);
                    let rep = format!("if ({neg}) {exit_kw};{nl}{unindented}");
                    return Some((s.span.start, s.span.end, rep));
                }
                // Case B: `if (cond) { <exits> } else { <big body> }` -> drop `else` and un-indent body!
                if let Some(Statement::BlockStatement(alt_b)) = &s.alternate
                    && !alt_b.body.is_empty()
                    && stmt_unconditionally_exits(&s.consequent)
                    && !stmt_unconditionally_exits(s.alternate.as_ref().unwrap())
                {
                    let cond = s.test.span().source_text(text);
                    let cons = s.consequent.span().source_text(text);
                    let first = alt_b.body.first()?.span().start as usize;
                    let last = alt_b.body.last()?.span().end as usize;
                    let unindented = dedent_block(text, first, last, indent);
                    let rep = format!("if ({cond}) {cons}{nl}{unindented}");
                    return Some((s.span.start, s.span.end, rep));
                }
                // Case C: `if (cond) { <big body> } else { <small exit> }` -> invert to `if (!cond) { <small exit> }` + un-indent!
                if let Some(alt) = &s.alternate
                    && !matches!(alt, Statement::IfStatement(_))
                    && stmt_unconditionally_exits(alt)
                    && let Statement::BlockStatement(cons_b) = &s.consequent
                    && !cons_b.body.is_empty()
                    && (cons_b.body.len() >= 2 || block_has_control_flow(&cons_b.body))
                {
                    let neg = negate_expr(text, &s.test);
                    let alt_txt = alt.span().source_text(text);
                    let first = cons_b.body.first()?.span().start as usize;
                    let last = cons_b.body.last()?.span().end as usize;
                    let unindented = dedent_block(text, first, last, indent);
                    let rep = format!("if ({neg}) {alt_txt}{nl}{unindented}");
                    return Some((s.span.start, s.span.end, rep));
                }
                // Recurse into consequent/alternate blocks (inheriting `tail_exit` only if this `if` is last!).
                let child_exit = if is_last { tail_exit } else { None };
                if let Statement::BlockStatement(b) = &s.consequent
                    && let Some(hit) = find_guard_inversion_in_stmts(text, &b.body, child_exit)
                {
                    return Some(hit);
                }
                if let Some(Statement::BlockStatement(b)) = &s.alternate
                    && let Some(hit) = find_guard_inversion_in_stmts(text, &b.body, child_exit)
                {
                    return Some(hit);
                }
            }
            Statement::ForStatement(l) => {
                if let Statement::BlockStatement(b) = &l.body
                    && let Some(hit) = find_guard_inversion_in_stmts(text, &b.body, Some("continue"))
                {
                    return Some(hit);
                }
            }
            Statement::ForOfStatement(l) => {
                if let Statement::BlockStatement(b) = &l.body
                    && let Some(hit) = find_guard_inversion_in_stmts(text, &b.body, Some("continue"))
                {
                    return Some(hit);
                }
            }
            Statement::ForInStatement(l) => {
                if let Statement::BlockStatement(b) = &l.body
                    && let Some(hit) = find_guard_inversion_in_stmts(text, &b.body, Some("continue"))
                {
                    return Some(hit);
                }
            }
            Statement::WhileStatement(l) => {
                if let Statement::BlockStatement(b) = &l.body
                    && let Some(hit) = find_guard_inversion_in_stmts(text, &b.body, Some("continue"))
                {
                    return Some(hit);
                }
            }
            _ => {}
        }
    }
    None
}

fn block_has_control_flow(stmts: &[Statement<'_>]) -> bool {
    stmts.iter().any(|s| {
        matches!(
            s,
            Statement::IfStatement(_)
                | Statement::ForStatement(_)
                | Statement::ForOfStatement(_)
                | Statement::ForInStatement(_)
                | Statement::WhileStatement(_)
                | Statement::DoWhileStatement(_)
                | Statement::SwitchStatement(_)
                | Statement::TryStatement(_)
        )
    })
}

/// Cohesive Single-Entry, Single-Exit Block Extraction:
/// Find the highest-complexity inner control statement inside `fn_span` with `<= 3` live inputs and
/// `<= 1` output (no `this`/`super`/`arguments`/`break`/`continue` escaping to outer loop, no unresolvable TS types)
/// and extract it into a named helper function in the same module.
fn try_extract_cohesive_block(cx: &FileRewriteCx<'_>, fn_span: (u32, u32)) -> Option<RewriteCandidate> {
    let is_ts = is_ts_file(cx.path);
    with_semantic(cx.path, cx.text, |_, semantic| {
        let fn_node = find_fn_node(semantic, fn_span)?;
        let nodes = semantic.nodes();
        let fn_kind = nodes.kind(fn_node);
        let (stmts, _) = fn_body_statements(&fn_kind)?;
        let fn_name = match fn_kind {
            AstKind::Function(f) => f.id.as_ref().map(|i| i.name.as_str()).unwrap_or("step"),
            _ => "step",
        };

        // Score direct child statements in the function body and pick the most complex extractable block.
        let mut candidates: Vec<(u32, OxcSpan, bool)> = Vec::new();
        for stmt in stmts {
            if !matches!(
                stmt,
                Statement::ForStatement(_)
                    | Statement::ForOfStatement(_)
                    | Statement::ForInStatement(_)
                    | Statement::WhileStatement(_)
                    | Statement::IfStatement(_)
                    | Statement::SwitchStatement(_)
                    | Statement::TryStatement(_)
            ) {
                continue;
            }
            let sp = stmt.span();
            let complexity = subtree_complexity(semantic, sp);
            if complexity >= 3 {
                candidates.push((complexity, sp, stmt_unconditionally_exits(stmt)));
            }
        }
        candidates.sort_by_key(|(c, sp, _)| (std::cmp::Reverse(*c), sp.start));

        for (_, blk_span, exits_all) in candidates {
            if let Some(cand) = synthesize_block_extraction(cx, semantic, fn_node, fn_name, blk_span, exits_all, is_ts) {
                return Some(cand);
            }
        }
        None
    })?
}

fn subtree_complexity(semantic: &Semantic<'_>, span: OxcSpan) -> u32 {
    let mut score = 0u32;
    for node in semantic.nodes().iter() {
        let s = node.kind().span();
        if s.start < span.start || s.end > span.end {
            continue;
        }
        score += match node.kind() {
            AstKind::IfStatement(_)
            | AstKind::ConditionalExpression(_)
            | AstKind::SwitchStatement(_)
            | AstKind::ForStatement(_)
            | AstKind::ForInStatement(_)
            | AstKind::ForOfStatement(_)
            | AstKind::WhileStatement(_)
            | AstKind::DoWhileStatement(_)
            | AstKind::CatchClause(_) => 1,
            AstKind::LogicalExpression(e) if !e.operator.is_coalesce() => 1,
            _ => 0,
        };
    }
    score
}

fn synthesize_block_extraction(
    cx: &FileRewriteCx<'_>,
    semantic: &Semantic<'_>,
    fn_node: NodeId,
    fn_name: &str,
    blk_span: OxcSpan,
    exits_all: bool,
    is_ts: bool,
) -> Option<RewriteCandidate> {
    let nodes = semantic.nodes();
    let scoping = semantic.scoping();
    let fn_span = nodes.kind(fn_node).span();

    let mut has_return = false;
    let mut has_await = false;
    for node in nodes.iter() {
        let s = node.kind().span();
        if s.start < blk_span.start || s.end > blk_span.end {
            continue;
        }
        match node.kind() {
            AstKind::ThisExpression(_) | AstKind::Super(_) | AstKind::YieldExpression(_) => return None,
            AstKind::AwaitExpression(_) => has_await = true,
            AstKind::ReturnStatement(_) => {
                // Only count returns belonging to `fn_node` (not nested callbacks inside the block).
                let owner = nodes
                    .ancestor_ids(node.id())
                    .find(|&a| matches!(nodes.kind(a), AstKind::Function(_) | AstKind::ArrowFunctionExpression(_)));
                if owner == Some(fn_node) {
                    has_return = true;
                }
            }
            AstKind::IdentifierReference(id) if id.name == "arguments" => return None,
            _ => {}
        }
    }
    // If the block contains a `return`, we can only extract it cleanly if EVERY path in the block returns
    // (single-entry, single-exit returning the value!).
    if has_return && !exits_all {
        return None;
    }

    // Collect live inputs (outer-function locals read inside `blk_span`) and live outputs (written inside and read after).
    let mut inputs: BTreeMap<SymbolId, String> = BTreeMap::new();
    let mut written_outer: BTreeSet<SymbolId> = BTreeSet::new();
    for node in nodes.iter() {
        let AstKind::IdentifierReference(id) = node.kind() else { continue };
        if id.span.start < blk_span.start || id.span.end > blk_span.end {
            continue;
        }
        let Some(ref_id) = id.reference_id.get() else { continue };
        let r = scoping.get_reference(ref_id);
        let Some(sym) = r.symbol_id() else { continue };
        // Ignore symbols declared at module/root scope or declared inside `blk_span` itself.
        if scoping.symbol_scope_id(sym) == scoping.root_scope_id() {
            continue;
        }
        let decl_span = nodes.kind(scoping.symbol_declaration(sym)).span();
        if decl_span.start >= blk_span.start && decl_span.end <= blk_span.end {
            continue;
        }
        // Only capture symbols declared inside `fn_node` (reject closures over outer functions to keep extraction clean).
        if decl_span.start < fn_span.start || decl_span.end > fn_span.end {
            return None;
        }
        if r.is_write() {
            written_outer.insert(sym);
        }
        inputs.entry(sym).or_insert_with(|| id.name.to_string());
    }

    // Allow up to 3 read-only inputs plus 1 in/out accumulator (4 total when 1 output).
    let max_inputs = if written_outer.len() == 1 { 4 } else { 3 };
    if inputs.len() > max_inputs || written_outer.len() > 1 {
        return None;
    }
    let output_sym = written_outer.into_iter().next();
    if output_sym.is_some() && has_return {
        return None;
    }

    // Resolve TypeScript types for every input parameter.
    let mut param_list = Vec::with_capacity(inputs.len());
    let mut arg_list = Vec::with_capacity(inputs.len());
    for (&sym, name) in &inputs {
        arg_list.push(name.clone());
        if is_ts {
            let ty = resolve_symbol_ts_type(cx, semantic, sym)?;
            param_list.push(format!("{name}: {ty}"));
        } else {
            param_list.push(name.clone());
        }
    }

    let used = BTreeSet::new();
    let helper_name = fresh_ident(&used, cx.text, &format!("{fn_name}Step"));
    let nl = newline(cx.text);
    let body_block = dedent_block(cx.text, blk_span.start as usize, blk_span.end as usize, "  ");
    let async_kw = if has_await { "async " } else { "" };
    let await_kw = if has_await { "await " } else { "" };

    let (helper_body, call_stmt) = if let Some(out_sym) = output_sym {
        let out_name = inputs.get(&out_sym)?.clone();
        (format!("{body_block}{nl}  return {out_name};"), format!("{out_name} = {await_kw}{helper_name}({});", arg_list.join(", ")))
    } else if has_return {
        (body_block, format!("return {await_kw}{helper_name}({});", arg_list.join(", ")))
    } else {
        (body_block, format!("{await_kw}{helper_name}({});", arg_list.join(", ")))
    };

    let helper_decl = format!("{async_kw}function {helper_name}({}) {{{nl}{helper_body}{nl}}}{nl}{nl}", param_list.join(", "));
    let insert_pos = top_level_decl_start(semantic, fn_node) as u32;
    let edits = vec![
        TextReplacement { file: cx.file, start: insert_pos, end: insert_pos, text: helper_decl.clone() },
        TextReplacement { file: cx.file, start: blk_span.start, end: blk_span.end, text: call_stmt },
    ];
    if !validate_single_file(cx, &edits) {
        return None;
    }
    Some(RewriteCandidate {
        strategy: "extract-cohesive-block",
        step: format!("extract cohesive block into `{helper_name}({})`", arg_list.join(", ")),
        edits,
        text: Some(helper_decl),
        cascading: false,
    })
}

fn resolve_symbol_ts_type(cx: &FileRewriteCx<'_>, semantic: &Semantic<'_>, sym: SymbolId) -> Option<String> {
    let nodes = semantic.nodes();
    let decl_node = semantic.scoping().symbol_declaration(sym);
    let kind = nodes.kind(decl_node);
    // 1. Check explicit type annotation on FormalParameter or VariableDeclarator.
    match kind {
        AstKind::FormalParameter(p) => {
            if let Some(ta) = &p.type_annotation {
                return Some(ta.type_annotation.span().source_text(cx.text).to_string());
            }
        }
        AstKind::VariableDeclarator(d) => {
            if let Some(ta) = &d.type_annotation {
                return Some(ta.type_annotation.span().source_text(cx.text).to_string());
            }
            if let Some(init) = &d.init {
                match init.get_inner_expression() {
                    Expression::NumericLiteral(_) => return Some("number".to_string()),
                    Expression::StringLiteral(_) => return Some("string".to_string()),
                    Expression::BooleanLiteral(_) => return Some("boolean".to_string()),
                    _ => {}
                }
            }
        }
        _ => {}
    }
    // 2. Check oracle_types on the binding identifier span.
    let span = kind.span();
    if let Some(ty) = oracle_ts_type(cx.facts, span) {
        return Some(ty);
    }
    // Check parent FormalParameter if decl_node is a BindingIdentifier.
    if let AstKind::FormalParameter(p) = nodes.kind(nodes.parent_id(decl_node))
        && let Some(ta) = &p.type_annotation
    {
        return Some(ta.type_annotation.span().source_text(cx.text).to_string());
    }
    if let AstKind::VariableDeclarator(d) = nodes.kind(nodes.parent_id(decl_node))
        && let Some(ta) = &d.type_annotation
    {
        return Some(ta.type_annotation.span().source_text(cx.text).to_string());
    }
    None
}

/// `long-condition`: split a 4+-operator `if` test into short-circuit-preserving descriptive `const` predicates
/// directly above the `if` statement.
pub fn split_long_condition(cx: &FileRewriteCx<'_>, if_span: (u32, u32)) -> Vec<RewriteCandidate> {
    let Some(Some(cands)) = with_semantic(cx.path, cx.text, |_, semantic| {
        let mut results = Vec::new();
        let nodes = semantic.nodes();
        let if_node =
            nodes.iter().find(|n| matches!(n.kind(), AstKind::IfStatement(s) if s.span.start == if_span.0 && s.span.end == if_span.1))?;
        let AstKind::IfStatement(if_stmt) = if_node.kind() else { return None };

        // Must sit directly inside a BlockStatement or FunctionBody (never an `else if` or unbraced single stmt).
        let parent = nodes.parent_id(if_node.id());
        if !matches!(nodes.kind(parent), AstKind::BlockStatement(_) | AstKind::FunctionBody(_)) {
            return None;
        }

        let Expression::LogicalExpression(root_log) = if_stmt.test.without_parentheses() else { return None };
        let op = root_log.operator;
        if op.is_coalesce() {
            return None;
        }
        let op_str = match op {
            LogicalOperator::And => "&&",
            LogicalOperator::Or => "||",
            LogicalOperator::Coalesce => return None,
        };
        let parts = flatten_logical(if_stmt.test.without_parentheses(), op);
        let indent = line_indent(cx.text, if_stmt.span.start as usize);
        let nl = newline(cx.text);

        // Candidate 1: Keep any leading type-narrowing guard (e.g. `x !== null`, `typeof x === ...`) directly in `if`
        // or extract non-narrowing sub-clauses cleanly while preserving exact left-to-right short-circuiting!
        // Specifically: chained short-circuit prefix groups of size <= 3!
        let mut used = BTreeSet::new();
        if parts.len() >= 3 {
            // Split into leftmost prefix (first 2-3 parts) and remaining parts, chaining via `prev && ...`
            // so short-circuit evaluation order is 100% preserved!
            let mut decls = Vec::new();
            let mut idx = 0usize;
            let mut prev_var: Option<String> = None;
            while idx < parts.len() {
                let remaining = parts.len() - idx;
                if prev_var.is_some() && remaining <= 2 {
                    break;
                }
                let take = if prev_var.is_none() { remaining.clamp(2, 3) } else { remaining.min(2) };
                let slice = &parts[idx..idx + take];
                let expr_parts: Vec<&str> = slice.iter().map(|e| e.span().source_text(cx.text)).collect();
                let base_name = derive_predicate_name(&expr_parts, decls.len() + 1);
                let var = fresh_ident(&used, cx.text, &base_name);
                used.insert(var.clone());
                let rhs = match &prev_var {
                    Some(prev) => format!("{prev} {op_str} {}", expr_parts.join(&format!(" {op_str} "))),
                    None => expr_parts.join(&format!(" {op_str} ")),
                };
                decls.push(format!("const {var} = {rhs};"));
                prev_var = Some(var);
                idx += take;
            }
            if let Some(prev) = prev_var {
                let final_test = if idx < parts.len() {
                    let tail: Vec<&str> = parts[idx..].iter().map(|e| e.span().source_text(cx.text)).collect();
                    format!("{prev} {op_str} {}", tail.join(&format!(" {op_str} ")))
                } else {
                    prev
                };
                let prefix_text = decls.iter().map(|d| format!("{d}{nl}{indent}")).collect::<String>();
                let edits = vec![
                    TextReplacement { file: cx.file, start: if_stmt.span.start, end: if_stmt.span.start, text: prefix_text },
                    TextReplacement { file: cx.file, start: if_stmt.test.span().start, end: if_stmt.test.span().end, text: final_test },
                ];
                if validate_single_file(cx, &edits) {
                    results.push(RewriteCandidate {
                        strategy: "split-long-condition-chained",
                        step: format!("extract {} named boolean predicate(s) above the `if` condition", decls.len()),
                        edits,
                        text: None,
                        cascading: false,
                    });
                }
            }
        }

        // Candidate 2: If there are nested opposite-operator groups like `(a || b)` inside `&&`, extract each parenthesized
        // compound sub-condition into a descriptive `const` (when pure/safe) — keeps leading null/typeof guards in `if`!
        let mut group_decls = Vec::new();
        let mut group_edits = Vec::new();
        let mut used2 = BTreeSet::new();
        for part in &parts {
            if matches!(part.without_parentheses(), Expression::LogicalExpression(_)) {
                let txt = part.without_parentheses().span().source_text(cx.text);
                let base_name = derive_predicate_name(&[txt], group_decls.len() + 1);
                let var = fresh_ident(&used2, cx.text, &base_name);
                used2.insert(var.clone());
                group_decls.push(format!("const {var} = {txt};"));
                group_edits.push(TextReplacement { file: cx.file, start: part.span().start, end: part.span().end, text: var });
            }
        }
        if !group_decls.is_empty() && !is_type_guard(parts[0]) {
            let prefix_text = group_decls.iter().map(|d| format!("{d}{nl}{indent}")).collect::<String>();
            let mut edits = vec![TextReplacement { file: cx.file, start: if_stmt.span.start, end: if_stmt.span.start, text: prefix_text }];
            edits.extend(group_edits);
            if validate_single_file(cx, &edits) {
                results.push(RewriteCandidate {
                    strategy: "split-long-condition-groups",
                    step: format!("extract {} grouped boolean sub-condition(s) into named `const` predicates", group_decls.len()),
                    edits,
                    text: None,
                    cascading: false,
                });
            }
        }

        Some(results)
    }) else {
        return Vec::new();
    };
    cands
}

fn flatten_logical<'a>(expr: &'a Expression<'a>, op: LogicalOperator) -> Vec<&'a Expression<'a>> {
    match expr.without_parentheses() {
        Expression::LogicalExpression(l) if l.operator == op => {
            let mut out = flatten_logical(&l.left, op);
            out.extend(flatten_logical(&l.right, op));
            out
        }
        other => vec![other],
    }
}

fn is_type_guard(expr: &Expression<'_>) -> bool {
    match expr.without_parentheses() {
        Expression::BinaryExpression(b) => {
            matches!(b.operator, BinaryOperator::Instanceof | BinaryOperator::In)
                || matches!(b.left.without_parentheses(), Expression::UnaryExpression(u) if u.operator == UnaryOperator::Typeof)
                || matches!(b.right.without_parentheses(), Expression::NullLiteral(_))
                || matches!(b.right.without_parentheses(), Expression::Identifier(i) if i.name == "undefined")
        }
        _ => false,
    }
}

fn derive_predicate_name(parts: &[&str], index: usize) -> String {
    for p in parts {
        let tokens: Vec<&str> = p.split(|c: char| !c.is_ascii_alphanumeric()).filter(|t| t.len() >= 2).collect();
        if let Some(&word) = tokens.iter().find(|w| !matches!(**w, "typeof" | "null" | "undefined" | "true" | "false" | "length")) {
            let cap = capitalize(word);
            return if cap.starts_with("Is") || cap.starts_with("Has") || cap.starts_with("Can") {
                format!("{}{}", cap[..1].to_ascii_lowercase(), &cap[1..])
            } else {
                format!("matches{cap}")
            };
        }
    }
    format!("matchesCondition{index}")
}

/// `control-flow-as-table`: convert 6+-branch literal `if/else if` or `switch` returning/assigning pure
/// constants into a lookup table + `Object.hasOwn` (or `Object.prototype.hasOwnProperty.call`) check.
pub fn convert_control_flow_to_table(cx: &FileRewriteCx<'_>, stmt_span: (u32, u32), caps: RuntimeCaps) -> Vec<RewriteCandidate> {
    #[derive(Clone)]
    enum TableOutcome {
        Return,
        Assign(String),
    }
    #[derive(Clone)]
    enum DefaultAction {
        Return(String),
        Assign(String, String),
        Throw(String),
    }
    struct TableSpec {
        subject: String,
        entries: Vec<(String, String, bool)>, // (key_text, value_text, is_computed_key)
        outcome: TableOutcome,
        default: Option<DefaultAction>,
        value_ts_types: BTreeSet<String>,
        numeric_keys: bool,
    }

    let Some(spec) = with_semantic(cx.path, cx.text, |_, semantic| {
        let node = semantic.nodes().iter().find(|n| n.kind().span().start == stmt_span.0 && n.kind().span().end == stmt_span.1)?;
        match node.kind() {
            AstKind::IfStatement(s) => extract_if_table(cx.text, s),
            AstKind::SwitchStatement(s) => extract_switch_table(cx.text, s),
            _ => None,
        }
    })
    .flatten() else {
        return Vec::new();
    };

    if spec.entries.len() < 6 {
        return Vec::new();
    }

    let is_ts = is_ts_file(cx.path);
    let nl = newline(cx.text);
    let indent = line_indent(cx.text, stmt_span.0 as usize);
    let used = BTreeSet::new();
    let table_stem =
        spec.subject.split(|c: char| !c.is_ascii_alphanumeric()).rfind(|s| !s.is_empty()).unwrap_or("VALUE").to_ascii_uppercase();
    let table_name = fresh_ident(&used, cx.text, &format!("{table_stem}_TABLE"));
    let has_own = |obj: &str, key: &str| {
        if caps.object_has_own {
            format!("Object.hasOwn({obj}, {key})")
        } else {
            format!("Object.prototype.hasOwnProperty.call({obj}, {key})")
        }
    };

    let entries_lines: Vec<String> = spec
        .entries
        .iter()
        .map(|(k, v, computed)| if *computed { format!("{indent}  [{k}]: {v},") } else { format!("{indent}  {k}: {v},") })
        .collect();
    let entries_body = entries_lines.join(nl);

    let key_expr = &spec.subject;
    let lookup_check = has_own(&table_name, key_expr);
    let default_tail = match &spec.default {
        Some(DefaultAction::Return(v)) => format!("{nl}{indent}return {v};"),
        Some(DefaultAction::Assign(lhs, v)) => format!(" else {{{nl}{indent}  {lhs} = {v};{nl}{indent}}}"),
        Some(DefaultAction::Throw(t)) => format!("{nl}{indent}{t}"),
        None => String::new(),
    };
    let lookup_stmt = match &spec.outcome {
        TableOutcome::Return => {
            format!("if ({lookup_check}) {{{nl}{indent}  return {table_name}[{key_expr}];{nl}{indent}}}{default_tail}")
        }
        TableOutcome::Assign(lhs) => match &spec.default {
            Some(DefaultAction::Throw(t)) => {
                format!(
                    "if ({lookup_check}) {{{nl}{indent}  {lhs} = {table_name}[{key_expr}];{nl}{indent}}} else {{{nl}{indent}  {t}{nl}{indent}}}"
                )
            }
            _ => format!("if ({lookup_check}) {{{nl}{indent}  {lhs} = {table_name}[{key_expr}];{nl}{indent}}}{default_tail}"),
        },
    };

    let mut results = Vec::new();

    // Candidate 1 (TS): typed `Record<string | number, ExactValueUnion>` so indexing by wide `string`/`number`
    // passes strict `tsrs` with zero casts while preserving narrow literal return types!
    if is_ts && !spec.value_ts_types.is_empty() {
        let key_ty = if spec.numeric_keys { "number" } else { "string" };
        let val_ty = spec.value_ts_types.iter().cloned().collect::<Vec<_>>().join(" | ");
        let table_decl = format!("const {table_name}: Record<{key_ty}, {val_ty}> = {{{nl}{entries_body}{nl}{indent}}};");
        let full = format!("{table_decl}{nl}{indent}{lookup_stmt}");
        let edit = TextReplacement { file: cx.file, start: stmt_span.0, end: stmt_span.1, text: full };
        if validate_single_file(cx, std::slice::from_ref(&edit)) {
            results.push(RewriteCandidate {
                strategy: "control-flow-as-record-table",
                step: format!("replace {}-branch lookup with `const {table_name}` + `Object.hasOwn`", spec.entries.len()),
                edits: vec![edit],
                text: None,
                cascading: false,
            });
        }
    }

    // Candidate 2: `const TABLE = { ... } as const` + `Object.hasOwn` lookup (works for narrow union keys and JS!).
    let as_const = if is_ts { " as const" } else { "" };
    let table_decl = format!("const {table_name} = {{{nl}{entries_body}{nl}{indent}}}{as_const};");
    let full = format!("{table_decl}{nl}{indent}{lookup_stmt}");
    let edit = TextReplacement { file: cx.file, start: stmt_span.0, end: stmt_span.1, text: full };
    if validate_single_file(cx, std::slice::from_ref(&edit)) {
        results.push(RewriteCandidate {
            strategy: "control-flow-as-const-table",
            step: format!("replace {}-branch lookup with `const {table_name} = {{ ... }}{as_const}`", spec.entries.len()),
            edits: vec![edit],
            text: None,
            cascading: false,
        });
    }

    return results;

    fn extract_if_table(text: &str, root: &IfStatement<'_>) -> Option<TableSpec> {
        let mut subject: Option<String> = None;
        let mut entries = Vec::new();
        let mut outcome: Option<TableOutcome> = None;
        let mut default: Option<DefaultAction> = None;
        let mut value_ts_types = BTreeSet::new();
        let mut all_numeric_keys = true;

        let mut next = Some(root);
        while let Some(branch) = next {
            let (subj, key, computed, is_num) = parse_eq_comparison(text, &branch.test)?;
            if let Some(prev) = &subject {
                if prev != &subj {
                    return None;
                }
            } else {
                subject = Some(subj);
            }
            all_numeric_keys &= is_num;
            let stmt = single_stmt(&branch.consequent)?;
            match parse_const_outcome(text, stmt)? {
                (TableOutcome::Return, val, vty) => {
                    if matches!(outcome, Some(TableOutcome::Assign(_))) {
                        return None;
                    }
                    outcome = Some(TableOutcome::Return);
                    value_ts_types.insert(vty);
                    entries.push((key, val, computed));
                }
                (TableOutcome::Assign(lhs), val, vty) => {
                    if let Some(TableOutcome::Assign(prev)) = &outcome
                        && prev != &lhs
                    {
                        return None;
                    }
                    if matches!(outcome, Some(TableOutcome::Return)) {
                        return None;
                    }
                    outcome = Some(TableOutcome::Assign(lhs));
                    value_ts_types.insert(vty);
                    entries.push((key, val, computed));
                }
            }
            next = match &branch.alternate {
                Some(Statement::IfStatement(inner)) => Some(inner),
                Some(otherwise) => {
                    let s = single_stmt(otherwise)?;
                    default = Some(parse_default_action(text, s)?);
                    None
                }
                None => None,
            };
        }
        Some(TableSpec { subject: subject?, entries, outcome: outcome?, default, value_ts_types, numeric_keys: all_numeric_keys })
    }

    fn extract_switch_table(text: &str, sw: &SwitchStatement<'_>) -> Option<TableSpec> {
        let subject = sw.discriminant.span().source_text(text).to_string();
        let mut entries = Vec::new();
        let mut outcome: Option<TableOutcome> = None;
        let mut default: Option<DefaultAction> = None;
        let mut value_ts_types = BTreeSet::new();
        let mut all_numeric_keys = true;
        let mut pending_keys: Vec<(String, bool, bool)> = Vec::new();

        for case in &sw.cases {
            if let Some(test) = &case.test {
                let (k, comp, is_num) = parse_key_literal(text, test)?;
                pending_keys.push((k, comp, is_num));
            }
            let body = match case.consequent.as_slice() {
                [first, Statement::BreakStatement(b)] if b.label.is_none() => std::slice::from_ref(first),
                b => b,
            };
            if body.is_empty() {
                continue;
            }
            if body.len() != 1 {
                return None;
            }
            let stmt = &body[0];
            if case.test.is_none() {
                default = Some(parse_default_action(text, stmt)?);
                pending_keys.clear();
                continue;
            }
            let (out_kind, val, vty) = parse_const_outcome(text, stmt)?;
            match (&outcome, &out_kind) {
                (None, _) => outcome = Some(out_kind),
                (Some(TableOutcome::Return), TableOutcome::Return) => {}
                (Some(TableOutcome::Assign(a)), TableOutcome::Assign(b)) if a == b => {}
                _ => return None,
            }
            value_ts_types.insert(vty);
            for (k, comp, is_num) in pending_keys.drain(..) {
                all_numeric_keys &= is_num;
                entries.push((k, val.clone(), comp));
            }
        }
        if !pending_keys.is_empty() {
            return None;
        }
        Some(TableSpec { subject, entries, outcome: outcome?, default, value_ts_types, numeric_keys: all_numeric_keys })
    }

    fn single_stmt<'b, 'a>(s: &'b Statement<'a>) -> Option<&'b Statement<'a>> {
        match s {
            Statement::BlockStatement(b) if b.body.len() == 1 => Some(&b.body[0]),
            Statement::BlockStatement(_) => None,
            other => Some(other),
        }
    }

    fn parse_eq_comparison(text: &str, test: &Expression<'_>) -> Option<(String, String, bool, bool)> {
        let Expression::BinaryExpression(b) = test.get_inner_expression() else { return None };
        if !matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) {
            return None;
        }
        if let Some((k, c, n)) = parse_key_literal(text, &b.right) {
            return Some((b.left.span().source_text(text).to_string(), k, c, n));
        }
        if let Some((k, c, n)) = parse_key_literal(text, &b.left) {
            return Some((b.right.span().source_text(text).to_string(), k, c, n));
        }
        None
    }

    fn parse_key_literal(text: &str, expr: &Expression<'_>) -> Option<(String, bool, bool)> {
        match expr.get_inner_expression() {
            Expression::StringLiteral(s) => Some((s.span.source_text(text).to_string(), false, false)),
            Expression::NumericLiteral(n) => Some((n.span.source_text(text).to_string(), false, true)),
            Expression::StaticMemberExpression(m) if matches!(m.object, Expression::Identifier(_)) => {
                Some((m.span.source_text(text).to_string(), true, false))
            }
            _ => None,
        }
    }

    fn parse_const_outcome(text: &str, stmt: &Statement<'_>) -> Option<(TableOutcome, String, String)> {
        match stmt {
            Statement::ReturnStatement(r) => {
                let arg = r.argument.as_ref()?;
                let (val, ty) = const_value_and_type(text, arg)?;
                Some((TableOutcome::Return, val, ty))
            }
            Statement::ExpressionStatement(e) => {
                let Expression::AssignmentExpression(a) = e.expression.get_inner_expression() else { return None };
                if a.operator != AssignmentOperator::Assign {
                    return None;
                }
                let (val, ty) = const_value_and_type(text, &a.right)?;
                Some((TableOutcome::Assign(a.left.span().source_text(text).to_string()), val, ty))
            }
            _ => None,
        }
    }

    fn parse_default_action(text: &str, stmt: &Statement<'_>) -> Option<DefaultAction> {
        match stmt {
            Statement::ReturnStatement(r) => {
                let arg = r.argument.as_ref()?;
                let (val, _) = const_value_and_type(text, arg)?;
                Some(DefaultAction::Return(val))
            }
            Statement::ThrowStatement(t) => Some(DefaultAction::Throw(t.span.source_text(text).to_string())),
            Statement::ExpressionStatement(e) => {
                let Expression::AssignmentExpression(a) = e.expression.get_inner_expression() else { return None };
                if a.operator != AssignmentOperator::Assign {
                    return None;
                }
                let (val, _) = const_value_and_type(text, &a.right)?;
                Some(DefaultAction::Assign(a.left.span().source_text(text).to_string(), val))
            }
            _ => None,
        }
    }

    fn const_value_and_type(text: &str, expr: &Expression<'_>) -> Option<(String, String)> {
        let s = expr.span().source_text(text).to_string();
        match expr.get_inner_expression() {
            Expression::StringLiteral(_) => Some((s.clone(), s)),
            Expression::TemplateLiteral(t) if t.expressions.is_empty() => Some((s, "string".to_string())),
            Expression::NumericLiteral(_) => Some((s, "number".to_string())),
            Expression::UnaryExpression(u)
                if u.operator == UnaryOperator::UnaryNegation && matches!(u.argument, Expression::NumericLiteral(_)) =>
            {
                Some((s, "number".to_string()))
            }
            Expression::BooleanLiteral(_) => Some((s, "boolean".to_string())),
            Expression::NullLiteral(_) => Some((s, "null".to_string())),
            Expression::Identifier(id) if id.name == "undefined" => Some((s, "undefined".to_string())),
            _ => None,
        }
    }
}

/// `hotspot-function`: compose guard-clause flattening + long-condition extraction + lookup-table conversion
/// inside one hotspot function so it shrinks cleanly in one unified move.
pub fn flatten_hotspot_function(cx: &FileRewriteCx<'_>, fn_span: (u32, u32), caps: RuntimeCaps) -> Vec<RewriteCandidate> {
    let mut working = cx.text.to_string();
    let mut cur_fn_span = fn_span;
    let mut applied_steps = Vec::new();

    // Pass 1: Long-condition extraction inside the hotspot function (find up to 3 long `if` conditions).
    let mut split_count = 0usize;
    for _ in 0..3 {
        let long_if = with_semantic(cx.path, &working, |_, semantic| {
            let fn_node = find_fn_node(semantic, cur_fn_span)?;
            let nodes = semantic.nodes();
            for node in nodes.iter() {
                let AstKind::IfStatement(s) = node.kind() else { continue };
                if !nodes.ancestor_ids(node.id()).any(|a| a == fn_node) {
                    continue;
                }
                if !matches!(nodes.kind(nodes.parent_id(node.id())), AstKind::BlockStatement(_) | AstKind::FunctionBody(_)) {
                    continue;
                }
                if count_logical_ops(&s.test) > 3 {
                    return Some((s.span.start, s.span.end));
                }
            }
            None
        })
        .flatten();
        let Some(if_sp) = long_if else { break };
        let tmp_cx = FileRewriteCx { file: cx.file, path: cx.path, text: &working, facts: cx.facts };
        let Some(cand) = split_long_condition(&tmp_cx, if_sp).into_iter().next() else { break };
        let raw: Vec<(u32, u32, &str)> = cand.edits.iter().map(|e| (e.start, e.end, e.text.as_str())).collect();
        let Some(next) = apply_edits(&working, &raw) else { break };
        let delta = next.len() as isize - working.len() as isize;
        cur_fn_span.1 = (cur_fn_span.1 as isize + delta).max(cur_fn_span.0 as isize) as u32;
        working = next;
        split_count += 1;
    }
    if split_count > 0 {
        applied_steps.push("split long condition");
    }

    // Pass 2: Iterative guard-clause flattening on the hotspot function.
    let tmp_cx = FileRewriteCx { file: cx.file, path: cx.path, text: &working, facts: cx.facts };
    if let Some(cand) = try_iterative_guard_inversion(&tmp_cx, cur_fn_span, "hotspot-guard-inversion") {
        let raw: Vec<(u32, u32, &str)> = cand.edits.iter().map(|e| (e.start, e.end, e.text.as_str())).collect();
        if let Some(next) = apply_edits(&working, &raw) {
            let delta = next.len() as isize - working.len() as isize;
            cur_fn_span.1 = (cur_fn_span.1 as isize + delta).max(cur_fn_span.0 as isize) as u32;
            working = next;
            applied_steps.push("invert nested guards");
        }
    }

    // Pass 3: Convert any 6+-branch lookup table inside the hotspot function.
    let table_span = with_semantic(cx.path, &working, |_, semantic| {
        let fn_node = find_fn_node(semantic, cur_fn_span)?;
        let nodes = semantic.nodes();
        for node in nodes.iter() {
            if !nodes.ancestor_ids(node.id()).any(|a| a == fn_node) {
                continue;
            }
            match node.kind() {
                AstKind::SwitchStatement(s) if s.cases.len() >= 6 => return Some((s.span.start, s.span.end)),
                AstKind::IfStatement(s) if !matches!(nodes.kind(nodes.parent_id(node.id())), AstKind::IfStatement(_)) => {
                    let mut depth = 0usize;
                    let mut cur = Some(s);
                    while let Some(b) = cur {
                        depth += 1;
                        cur = match &b.alternate {
                            Some(Statement::IfStatement(inner)) => Some(inner),
                            _ => None,
                        };
                    }
                    if depth >= 6 {
                        return Some((s.span.start, s.span.end));
                    }
                }
                _ => {}
            }
        }
        None
    })
    .flatten();
    if let Some(ts) = table_span {
        let tmp_cx = FileRewriteCx { file: cx.file, path: cx.path, text: &working, facts: cx.facts };
        if let Some(cand) = convert_control_flow_to_table(&tmp_cx, ts, caps).into_iter().next() {
            let raw: Vec<(u32, u32, &str)> = cand.edits.iter().map(|e| (e.start, e.end, e.text.as_str())).collect();
            if let Some(next) = apply_edits(&working, &raw) {
                let delta = next.len() as isize - working.len() as isize;
                cur_fn_span.1 = (cur_fn_span.1 as isize + delta).max(cur_fn_span.0 as isize) as u32;
                working = next;
                applied_steps.push("extract lookup table");
            }
        }
    }

    if applied_steps.is_empty() {
        // Fallback: try cohesive block extraction on the hotspot function.
        return try_extract_cohesive_block(cx, fn_span).into_iter().collect();
    }
    let Some(new_fn_text) = working.get(cur_fn_span.0 as usize..cur_fn_span.1 as usize).map(str::to_string) else {
        return Vec::new();
    };
    let edit = TextReplacement { file: cx.file, start: fn_span.0, end: fn_span.1, text: new_fn_text };
    if !validate_single_file(cx, std::slice::from_ref(&edit)) {
        return Vec::new();
    }
    vec![RewriteCandidate {
        strategy: "flatten-hotspot-function",
        step: format!("flatten hotspot function ({})", applied_steps.join(", ")),
        edits: vec![edit],
        text: None,
        cascading: false,
    }]
}

fn count_logical_ops(expr: &Expression<'_>) -> usize {
    match expr.without_parentheses() {
        Expression::LogicalExpression(l) if !l.operator.is_coalesce() => 1 + count_logical_ops(&l.left) + count_logical_ops(&l.right),
        Expression::UnaryExpression(u) => count_logical_ops(&u.argument),
        _ => 0,
    }
}
