//! Front-end AST transform-editor extractor and synthetic Oxc reparse verifier (`--study bindings`).
//! Keeps all Oxc parser and semantic inspection inside `src/front/`.

use super::local::{self, LineIndex};
use crate::model::{FileKind, Program};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, AssignmentTarget, BinaryOperator, BindingPattern, CallExpression, Expression, LogicalOperator, Statement, UnaryOperator,
    UpdateOperator,
};
use oxc_parser::Parser;
use oxc_semantic::{NodeId, Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, SourceType, Span};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CommaDeletionRule {
    /// Deletes the trailing comma unconditionally (e.g. `s.remove(node.start, node.end + 1)`
    /// without guarding `ArrayPattern`).
    DeletesCommaUnconditionally,
    /// Preserves the trailing comma for `ArrayPattern` elements while removing it cleanly for
    /// `ObjectPattern` properties / `VariableDeclaration`.
    PreservesArrayComma,
    /// Editor uses an opaque replacement string or unmodeled range arithmetic that cannot be
    /// statically resolved to exact comma bounds.
    Unknown,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EditorOpKind {
    Remove,
    Overwrite,
    SliceConcat,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BindingEditorSite {
    pub id_key: String,
    pub path: String,
    pub line: u32,
    pub column: u32,
    pub function_name: String,
    pub helper_name: Option<String>,
    pub op_kind: EditorOpKind,
    pub rule: CommaDeletionRule,
    pub object_deletes_comma: bool,
    pub handles_array_pattern: bool,
    pub handles_object_pattern: bool,
    pub edit_snippet: String,
    pub guard_snippet: Option<String>,
    pub unknown_reason: Option<String>,
    pub source_digest: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BindingCoord {
    Slot(usize),
    Key(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SurvivingBindingCheck {
    pub name: String,
    pub original: BindingCoord,
    pub after: Option<BindingCoord>,
    pub misbound: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SubsetReplayResult {
    pub arity: usize,
    pub removed_mask: u8,
    pub is_object: bool,
    pub deletes_comma: bool,
    pub original_source: String,
    pub edited_source: String,
    pub reparse_ok: bool,
    pub parse_error: Option<String>,
    pub surviving: Vec<SurvivingBindingCheck>,
    pub misbound_count: usize,
}

// ---------------------------------------------------------------------------
// Synthetic JS fixture generation, range deletion, and Oxc reparse verifier
// ---------------------------------------------------------------------------

/// Builds a synthetic constant-width destructuring fixture (`const [B0, B1, ...] = src()` or
/// `const { k0: B0, k1: B1, ... } = src()`), parses with Oxc for exact spans and trailing comma
/// offsets, applies the sorted deletion intervals in Rust, and reparses with Oxc to verify each
/// surviving binding's coordinate.
pub fn replay_destructuring_subset(arity: usize, removed_mask: u8, deletes_comma: bool, is_object: bool) -> SubsetReplayResult {
    let names: Vec<String> = (0..arity).map(|i| format!("B{i}")).collect();
    let name_refs: Vec<&str> = names.iter().map(String::as_str).collect();
    replay_destructuring_with_names(&name_refs, "src", removed_mask, deletes_comma, is_object)
}

/// Same pipeline as [`replay_destructuring_subset`] with caller-chosen binding names and RHS callee
/// (used for readable witnesses such as `const [First, Second, ] = usePair()`).
pub fn replay_destructuring_with_names(
    names: &[&str],
    callee: &str,
    removed_mask: u8,
    deletes_comma: bool,
    is_object: bool,
) -> SubsetReplayResult {
    let arity = names.len();
    let original_source = build_fixture_source(names, callee, is_object);
    let parsed_elements = parse_fixture_elements(&original_source, is_object);

    let mut intervals: Vec<(usize, usize)> = Vec::new();
    for (idx, elem) in parsed_elements.iter().enumerate() {
        if idx < 8 && ((removed_mask >> idx) & 1) != 0 {
            let end = if deletes_comma { elem.comma_end } else { elem.end };
            intervals.push((elem.start, end));
        }
    }
    let edited_source = apply_sorted_deletions(&original_source, &mut intervals);

    let (reparse_ok, parse_error, after_coords) = reparse_surviving_coords(&edited_source, is_object);

    let mut surviving = Vec::new();
    let mut misbound_count = 0usize;
    for (idx, elem) in parsed_elements.iter().enumerate() {
        if idx < 8 && ((removed_mask >> idx) & 1) != 0 {
            continue;
        }
        let after = if reparse_ok { after_coords.get(&elem.name).cloned() } else { None };
        let misbound = !reparse_ok || after.as_ref() != Some(&elem.coord);
        if misbound {
            misbound_count += 1;
        }
        surviving.push(SurvivingBindingCheck { name: elem.name.clone(), original: elem.coord.clone(), after, misbound });
    }

    SubsetReplayResult {
        arity,
        removed_mask,
        is_object,
        deletes_comma,
        original_source,
        edited_source,
        reparse_ok,
        parse_error,
        surviving,
        misbound_count,
    }
}

struct ParsedElementSpan {
    name: String,
    coord: BindingCoord,
    start: usize,
    end: usize,
    comma_end: usize,
}

fn build_fixture_source(names: &[&str], callee: &str, is_object: bool) -> String {
    if is_object {
        let props: Vec<String> = names.iter().enumerate().map(|(i, n)| format!("k{i}: {n}")).collect();
        format!("const {{ {}, }} = {callee}()", props.join(", "))
    } else {
        format!("const [{}, ] = {callee}()", names.join(", "))
    }
}

fn parse_fixture_elements(source: &str, is_object: bool) -> Vec<ParsedElementSpan> {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, SourceType::mjs()).parse();
    let mut out = Vec::new();
    let Some(Statement::VariableDeclaration(decl)) = parsed.program.body.first() else {
        return out;
    };
    let Some(declarator) = decl.declarations.first() else {
        return out;
    };
    let bytes = source.as_bytes();
    if is_object {
        if let BindingPattern::ObjectPattern(obj) = &declarator.id {
            for prop in &obj.properties {
                let Some(key) = local::key_name(&prop.key) else { continue };
                let BindingPattern::BindingIdentifier(id) = &prop.value else { continue };
                let start = prop.span.start as usize;
                let end = prop.span.end as usize;
                let comma_end = trailing_comma_end(bytes, end);
                out.push(ParsedElementSpan {
                    name: id.name.as_str().to_string(),
                    coord: BindingCoord::Key(key.to_string()),
                    start,
                    end,
                    comma_end,
                });
            }
        }
    } else if let BindingPattern::ArrayPattern(arr) = &declarator.id {
        for (slot, elem) in arr.elements.iter().enumerate() {
            let Some(BindingPattern::BindingIdentifier(id)) = elem.as_binding_pattern() else { continue };
            let start = id.span.start as usize;
            let end = id.span.end as usize;
            let comma_end = trailing_comma_end(bytes, end);
            out.push(ParsedElementSpan { name: id.name.as_str().to_string(), coord: BindingCoord::Slot(slot), start, end, comma_end });
        }
    }
    out
}

fn trailing_comma_end(bytes: &[u8], end: usize) -> usize {
    let mut pos = end;
    while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
        pos += 1;
    }
    if pos < bytes.len() && bytes[pos] == b',' { pos + 1 } else { end }
}

fn apply_sorted_deletions(source: &str, intervals: &mut [(usize, usize)]) -> String {
    if intervals.is_empty() {
        return source.to_string();
    }
    intervals.sort_by_key(|&(start, end)| (start, end));
    let mut merged: Vec<(usize, usize)> = Vec::with_capacity(intervals.len());
    for &(start, end) in intervals.iter() {
        let clamped_start = start.min(source.len());
        let clamped_end = end.min(source.len()).max(clamped_start);
        if let Some(last) = merged.last_mut()
            && clamped_start <= last.1
        {
            last.1 = last.1.max(clamped_end);
        } else {
            merged.push((clamped_start, clamped_end));
        }
    }
    let mut out = String::with_capacity(source.len());
    let mut cursor = 0usize;
    for (start, end) in merged {
        if start > cursor {
            out.push_str(&source[cursor..start]);
        }
        cursor = end;
    }
    if cursor < source.len() {
        out.push_str(&source[cursor..]);
    }
    out
}

fn reparse_surviving_coords(source: &str, is_object: bool) -> (bool, Option<String>, BTreeMap<String, BindingCoord>) {
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, source, SourceType::mjs()).parse();
    if let Some(err) = parsed.diagnostics.first() {
        return (false, Some(err.message.to_string()), BTreeMap::new());
    }
    let mut coords = BTreeMap::new();
    let Some(Statement::VariableDeclaration(decl)) = parsed.program.body.first() else {
        return (false, Some("reparse did not yield a VariableDeclaration".to_string()), coords);
    };
    let Some(declarator) = decl.declarations.first() else {
        return (false, Some("reparse did not yield a VariableDeclarator".to_string()), coords);
    };
    if is_object {
        let BindingPattern::ObjectPattern(obj) = &declarator.id else {
            return (false, Some("reparse lost ObjectPattern".to_string()), coords);
        };
        for prop in &obj.properties {
            let Some(key) = local::key_name(&prop.key) else { continue };
            let BindingPattern::BindingIdentifier(id) = &prop.value else { continue };
            coords.insert(id.name.as_str().to_string(), BindingCoord::Key(key.to_string()));
        }
    } else {
        let BindingPattern::ArrayPattern(arr) = &declarator.id else {
            return (false, Some("reparse lost ArrayPattern".to_string()), coords);
        };
        for (slot, elem) in arr.elements.iter().enumerate() {
            let Some(BindingPattern::BindingIdentifier(id)) = elem.as_binding_pattern() else { continue };
            coords.insert(id.name.as_str().to_string(), BindingCoord::Slot(slot));
        }
    }
    (true, None, coords)
}

// ---------------------------------------------------------------------------
// AST transform-editor extractor
// ---------------------------------------------------------------------------

/// Extracts all candidate AST destructuring range-deletion sites across production source files.
pub fn extract_program(program: &Program) -> Vec<BindingEditorSite> {
    let mut sites = Vec::new();
    for file in &program.files {
        if file.kind != FileKind::Source {
            continue;
        }
        let Some(text) = program.snapshot.text(&file.path) else { continue };
        if !might_contain_destructuring_editor(text) {
            continue;
        }
        let allocator = Allocator::default();
        let source_type = SourceType::from_path(file.path.as_str()).unwrap_or_default();
        let parsed = Parser::new(&allocator, text, source_type).parse();
        if !parsed.diagnostics.is_empty() {
            continue;
        }
        let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
        extract_file(file.path.as_str(), text, &semantic, &mut sites);
    }
    sites.sort_by(|a, b| a.path.cmp(&b.path).then_with(|| a.line.cmp(&b.line)).then_with(|| a.column.cmp(&b.column)));
    sites.dedup_by(|a, b| a.path == b.path && a.line == b.line && a.column == b.column);
    sites
}

fn might_contain_destructuring_editor(text: &str) -> bool {
    let has_ast_kind = text.contains("ArrayPattern")
        || text.contains("ObjectPattern")
        || text.contains("VariableDeclarator")
        || text.contains("VariableDeclaration")
        || text.contains("BindingPattern");
    let has_edit_op = text.contains(".remove(")
        || text.contains(".overwrite(")
        || text.contains(".update(")
        || text.contains(".replace(")
        || text.contains(".slice(")
        || text.contains(".substring(");
    has_ast_kind && has_edit_op
}

#[derive(Debug, Default, Clone)]
struct FnPatternSummary {
    handles_array_pattern: bool,
    handles_object_pattern: bool,
    handles_var_decl: bool,
    reads_elements_prop: bool,
    reads_properties_prop: bool,
    reads_id_prop: bool,
    id_identifier_only: bool,
    callees: BTreeSet<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum EndFormula {
    PreservesComma,
    DeletesComma,
    PreservesArrayDeletesObject,
    Opaque,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum GuardKind {
    IsArrayPattern,
    IsObjectOrProperty,
    IsVarDecl,
    IsNotArrayPattern,
    IsTrailingCommaCheck,
    None,
}

impl GuardKind {
    fn selects_non_array_for_comma(self) -> bool {
        matches!(self, Self::IsObjectOrProperty | Self::IsVarDecl | Self::IsNotArrayPattern)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BranchTarget {
    Both,
    ArrayOnly,
    ObjectOnly,
}

struct DetectedOp {
    outer_fn_id: NodeId,
    immediate_fn_id: NodeId,
    outer_fn_name: String,
    span: Span,
    op_kind: EditorOpKind,
    end_formula: EndFormula,
    branch_target: BranchTarget,
    opaque_reason: Option<String>,
    guard_snippet: Option<String>,
}

fn extract_file(path: &str, text: &str, semantic: &Semantic<'_>, out: &mut Vec<BindingEditorSite>) {
    let lines = LineIndex::new(text);
    let source_digest = format!("xxh3:{:032x}", xxhash_rust::xxh3::xxh3_128(text.as_bytes()));
    let fn_summaries = collect_function_summaries(semantic);

    let mut ops_by_outer: BTreeMap<NodeId, Vec<DetectedOp>> = BTreeMap::new();
    for node in semantic.nodes().iter() {
        match node.kind() {
            AstKind::CallExpression(call) => {
                if let Some(op) = inspect_call_op(semantic, text, node.id(), call) {
                    ops_by_outer.entry(op.outer_fn_id).or_default().push(op);
                }
            }
            AstKind::BinaryExpression(bin) if bin.operator == BinaryOperator::Addition => {
                if let Some(op) = inspect_slice_concat_op(semantic, text, node.id(), bin) {
                    ops_by_outer.entry(op.outer_fn_id).or_default().push(op);
                }
            }
            _ => {}
        }
    }

    for (outer_id, ops) in ops_by_outer {
        let Some(first_op) = ops.first() else { continue };
        let fn_name = first_op.outer_fn_name.clone();
        let immediate_ids: Vec<NodeId> = ops.iter().map(|o| o.immediate_fn_id).collect();
        let (summary, helper_name) = resolve_transitive_summary(&fn_name, &fn_summaries, semantic, outer_id, &immediate_ids);

        // Must operate on AST destructuring nodes (not unrelated string slicing or list removals).
        let is_destructuring_ctx = summary.handles_array_pattern
            || summary.handles_object_pattern
            || (summary.handles_var_decl && summary.reads_id_prop && !summary.id_identifier_only);
        if !is_destructuring_ctx {
            continue;
        }

        let handles_array_pattern = summary.handles_array_pattern
            || (!summary.handles_object_pattern && summary.handles_var_decl && summary.reads_id_prop && !summary.id_identifier_only);
        let handles_object_pattern = summary.handles_object_pattern
            || (!summary.handles_array_pattern && summary.handles_var_decl && summary.reads_id_prop && !summary.id_identifier_only);

        let synthesized =
            synthesize_site(path, text, &lines, &source_digest, fn_name, helper_name, handles_array_pattern, handles_object_pattern, &ops);
        if let Some(site) = synthesized {
            out.push(site);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn synthesize_site(
    path: &str,
    text: &str,
    lines: &LineIndex,
    source_digest: &str,
    function_name: String,
    helper_name: Option<String>,
    handles_array_pattern: bool,
    handles_object_pattern: bool,
    ops: &[DetectedOp],
) -> Option<BindingEditorSite> {
    let mut array_deletes_comma = false;
    let mut array_preserves_comma = false;
    let mut array_unknown: Option<String> = None;
    let mut object_deletes_comma = false;
    let mut object_preserves_comma = false;
    let mut object_unknown: Option<String> = None;
    let mut representative: Option<&DetectedOp> = None;
    let mut guard_snippet: Option<String> = None;

    for op in ops {
        if guard_snippet.is_none() && op.guard_snippet.is_some() {
            guard_snippet = op.guard_snippet.clone();
        }
        let applies_array = handles_array_pattern && op.branch_target != BranchTarget::ObjectOnly;
        let applies_object = handles_object_pattern && op.branch_target != BranchTarget::ArrayOnly;

        if applies_array {
            match op.end_formula {
                EndFormula::DeletesComma => {
                    array_deletes_comma = true;
                    representative = Some(op);
                }
                EndFormula::PreservesComma | EndFormula::PreservesArrayDeletesObject => {
                    array_preserves_comma = true;
                    if representative.is_none() {
                        representative = Some(op);
                    }
                }
                EndFormula::Opaque => {
                    if array_unknown.is_none() {
                        array_unknown = op
                            .opaque_reason
                            .clone()
                            .or_else(|| Some("unmodeled range end or replacement expression on ArrayPattern element".to_string()));
                    }
                    if representative.is_none() {
                        representative = Some(op);
                    }
                }
            }
        }
        if applies_object {
            match op.end_formula {
                EndFormula::DeletesComma | EndFormula::PreservesArrayDeletesObject => {
                    object_deletes_comma = true;
                    if representative.is_none() {
                        representative = Some(op);
                    }
                }
                EndFormula::PreservesComma => {
                    object_preserves_comma = true;
                    if representative.is_none() {
                        representative = Some(op);
                    }
                }
                EndFormula::Opaque => {
                    if object_unknown.is_none() {
                        object_unknown = op
                            .opaque_reason
                            .clone()
                            .or_else(|| Some("unmodeled range end or replacement expression on ObjectPattern property".to_string()));
                    }
                    if representative.is_none() {
                        representative = Some(op);
                    }
                }
            }
        }
    }

    let rep = representative?;
    let (rule, unknown_reason) = if handles_array_pattern {
        if array_deletes_comma {
            (CommaDeletionRule::DeletesCommaUnconditionally, None)
        } else if let Some(reason) = array_unknown {
            (CommaDeletionRule::Unknown, Some(reason))
        } else if array_preserves_comma {
            (CommaDeletionRule::PreservesArrayComma, None)
        } else {
            return None;
        }
    } else if let Some(reason) = object_unknown {
        (CommaDeletionRule::Unknown, Some(reason))
    } else {
        (CommaDeletionRule::PreservesArrayComma, None)
    };

    let final_object_deletes_comma = if handles_object_pattern { object_deletes_comma || !object_preserves_comma } else { true };

    let loc = lines.span(rep.span.start, rep.span.end);
    let edit_snippet = compact_snippet(&text[rep.span.start as usize..rep.span.end as usize]);
    let id_key = format!("{path}::{function_name}");

    Some(BindingEditorSite {
        id_key,
        path: path.to_string(),
        line: loc.line,
        column: loc.column,
        function_name,
        helper_name,
        op_kind: rep.op_kind,
        rule,
        object_deletes_comma: final_object_deletes_comma,
        handles_array_pattern,
        handles_object_pattern,
        edit_snippet,
        guard_snippet,
        unknown_reason,
        source_digest: source_digest.to_string(),
    })
}

fn collect_function_summaries(semantic: &Semantic<'_>) -> BTreeMap<String, FnPatternSummary> {
    let mut map: BTreeMap<String, FnPatternSummary> = BTreeMap::new();
    for node in semantic.nodes().iter() {
        let Some((name, span)) = named_function_span(semantic, node.id()) else {
            continue;
        };
        let summary = summarize_span(semantic, span);
        map.entry(name).and_modify(|existing| merge_summary(existing, &summary)).or_insert(summary);
    }
    map
}

fn resolve_transitive_summary(
    fn_name: &str,
    fn_summaries: &BTreeMap<String, FnPatternSummary>,
    semantic: &Semantic<'_>,
    outer_id: NodeId,
    immediate_ids: &[NodeId],
) -> (FnPatternSummary, Option<String>) {
    let mut acc = summarize_span(semantic, semantic.nodes().kind(outer_id).span());
    // Follow only callees invoked from the immediate function(s) containing the edit op so an
    // outer plugin factory does not inherit ArrayPattern context from an unrelated sibling call.
    let mut local_callees = BTreeSet::new();
    for &imm_id in immediate_ids {
        let imm_summary = summarize_span(semantic, semantic.nodes().kind(imm_id).span());
        local_callees.extend(imm_summary.callees);
    }
    let mut visited = BTreeSet::new();
    visited.insert(fn_name.to_string());
    let mut helper_name: Option<String> = None;

    let mut frontier: Vec<String> = local_callees.into_iter().collect();
    for _depth in 0..3 {
        let mut next = Vec::new();
        for callee in frontier {
            if !visited.insert(callee.clone()) {
                continue;
            }
            if let Some(sub) = fn_summaries.get(&callee) {
                if helper_name.is_none() && (sub.handles_array_pattern || sub.handles_object_pattern) {
                    helper_name = Some(callee.clone());
                }
                merge_summary(&mut acc, sub);
                next.extend(sub.callees.iter().cloned());
            }
        }
        if next.is_empty() {
            break;
        }
        frontier = next;
    }
    (acc, helper_name)
}

fn merge_summary(dst: &mut FnPatternSummary, src: &FnPatternSummary) {
    dst.handles_array_pattern |= src.handles_array_pattern;
    dst.handles_object_pattern |= src.handles_object_pattern;
    dst.handles_var_decl |= src.handles_var_decl;
    dst.reads_elements_prop |= src.reads_elements_prop;
    dst.reads_properties_prop |= src.reads_properties_prop;
    dst.reads_id_prop |= src.reads_id_prop;
    if !src.id_identifier_only {
        dst.id_identifier_only = false;
    }
    dst.callees.extend(src.callees.iter().cloned());
}

fn summarize_span(semantic: &Semantic<'_>, scope_span: Span) -> FnPatternSummary {
    let mut s = FnPatternSummary::default();
    let mut checks_id_type_identifier = false;
    for node in semantic.nodes().iter() {
        let span = node.kind().span();
        if !scope_span.contains_inclusive(span) {
            continue;
        }
        match node.kind() {
            AstKind::StringLiteral(lit) => match lit.value.as_str() {
                Some("ArrayPattern") => s.handles_array_pattern = true,
                Some("ObjectPattern") => s.handles_object_pattern = true,
                Some("VariableDeclaration" | "VariableDeclarator") => s.handles_var_decl = true,
                _ => {}
            },
            AstKind::TSTypeReference(tr) => {
                if let oxc_ast::ast::TSTypeName::IdentifierReference(id) = &tr.type_name {
                    match id.name.as_str() {
                        "ArrayPattern" => s.handles_array_pattern = true,
                        "ObjectPattern" => s.handles_object_pattern = true,
                        "VariableDeclaration" | "VariableDeclarator" => s.handles_var_decl = true,
                        _ => {}
                    }
                } else if let oxc_ast::ast::TSTypeName::QualifiedName(qn) = &tr.type_name {
                    match qn.right.name.as_str() {
                        "ArrayPattern" => s.handles_array_pattern = true,
                        "ObjectPattern" => s.handles_object_pattern = true,
                        "VariableDeclaration" | "VariableDeclarator" => s.handles_var_decl = true,
                        _ => {}
                    }
                }
            }
            AstKind::StaticMemberExpression(m) => match m.property.name.as_str() {
                "elements" => s.reads_elements_prop = true,
                "properties" => s.reads_properties_prop = true,
                "id" => s.reads_id_prop = true,
                _ => {}
            },
            AstKind::BinaryExpression(bin) if matches!(bin.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) => {
                if is_declarator_id_type_check(&bin.left, &bin.right) || is_declarator_id_type_check(&bin.right, &bin.left) {
                    checks_id_type_identifier = true;
                }
            }
            AstKind::CallExpression(call) => {
                if let Expression::Identifier(id) = call.callee.get_inner_expression() {
                    s.callees.insert(id.name.as_str().to_string());
                }
            }
            _ => {}
        }
    }
    s.id_identifier_only = checks_id_type_identifier && !s.handles_array_pattern && !s.handles_object_pattern && !s.reads_elements_prop;
    s
}

fn is_declarator_id_type_check(lhs: &Expression<'_>, rhs: &Expression<'_>) -> bool {
    let Some("Identifier") = string_literal_value(rhs) else { return false };
    let Expression::StaticMemberExpression(outer) = lhs.get_inner_expression() else { return false };
    if outer.property.name != "type" {
        return false;
    }
    matches!(outer.object.get_inner_expression(), Expression::StaticMemberExpression(inner) if inner.property.name == "id")
}

fn inspect_call_op(semantic: &Semantic<'_>, text: &str, call_id: NodeId, call: &CallExpression<'_>) -> Option<DetectedOp> {
    let (_recv, method_name) = member_call_parts(&call.callee)?;
    let (op_kind, start_arg, end_arg, repl_arg) = match method_name {
        "remove" if call.arguments.len() == 2 => {
            (EditorOpKind::Remove, call.arguments[0].as_expression()?, call.arguments[1].as_expression()?, None)
        }
        "overwrite" | "update" if call.arguments.len() >= 3 => (
            EditorOpKind::Overwrite,
            call.arguments[0].as_expression()?,
            call.arguments[1].as_expression()?,
            Some(call.arguments[2].as_expression()?),
        ),
        "replace" if call.arguments.len() == 3 => (
            EditorOpKind::Overwrite,
            call.arguments[0].as_expression()?,
            call.arguments[1].as_expression()?,
            Some(call.arguments[2].as_expression()?),
        ),
        _ => return None,
    };

    let (outer_fn_id, immediate_fn_id, outer_fn_name) = enclosing_outer_function(semantic, call_id)?;
    let scope_span = semantic.nodes().kind(outer_fn_id).span();

    if !looks_like_span_start(start_arg, semantic, scope_span, 0) {
        return None;
    }

    let branch_target = enclosing_branch_target(semantic, call_id, outer_fn_id);
    let (mut end_formula, mut guard_snippet) = classify_end_expr(end_arg, semantic, text, scope_span, call.span.start, 0);
    let mut opaque_reason = None;

    if let Some(repl) = repl_arg {
        match string_literal_value(repl) {
            Some("") => {}
            Some(",") => {
                // Literally replacing a span with ',' preserves the array elision slot.
                end_formula = EndFormula::PreservesComma;
            }
            Some(other) => {
                end_formula = EndFormula::Opaque;
                opaque_reason = Some(format!(
                    "non-empty replacement literal {:?} in {method_name}() cannot be modeled as pure comma-preserving elision",
                    other
                ));
            }
            None => {
                end_formula = EndFormula::Opaque;
                opaque_reason = Some(format!(
                    "opaque custom replacement expression in {method_name}() cannot be statically verified to preserve array elision slots"
                ));
            }
        }
    }

    if end_formula == EndFormula::Opaque && opaque_reason.is_none() {
        opaque_reason =
            Some(format!("unmodeled end-offset expression in {method_name}() cannot be statically resolved to exact comma bounds"));
    }

    if guard_snippet.is_none() && branch_target != BranchTarget::Both {
        guard_snippet = enclosing_branch_guard_snippet(semantic, text, call_id, outer_fn_id);
    }

    Some(DetectedOp {
        outer_fn_id,
        immediate_fn_id,
        outer_fn_name,
        span: call.span,
        op_kind,
        end_formula,
        branch_target,
        opaque_reason,
        guard_snippet,
    })
}

fn inspect_slice_concat_op(
    semantic: &Semantic<'_>,
    text: &str,
    bin_id: NodeId,
    bin: &oxc_ast::ast::BinaryExpression<'_>,
) -> Option<DetectedOp> {
    // Match `code.slice(0, start) + code.slice(end)` OR `code.slice(0, start) + mid + code.slice(end)`.
    let right_slice_end = slice_tail_arg(&bin.right)?;
    let (left_slice_start, mid_expr) = if let Some(start) = slice_head_arg(&bin.left) {
        (start, None)
    } else if let Expression::BinaryExpression(inner) = bin.left.get_inner_expression()
        && inner.operator == BinaryOperator::Addition
    {
        (slice_head_arg(&inner.left)?, Some(&inner.right))
    } else {
        return None;
    };

    let (outer_fn_id, immediate_fn_id, outer_fn_name) = enclosing_outer_function(semantic, bin_id)?;
    let scope_span = semantic.nodes().kind(outer_fn_id).span();
    if !looks_like_span_start(left_slice_start, semantic, scope_span, 0) {
        return None;
    }

    let branch_target = enclosing_branch_target(semantic, bin_id, outer_fn_id);
    let (mut end_formula, mut guard_snippet) = classify_end_expr(right_slice_end, semantic, text, scope_span, bin.span.start, 0);
    let mut opaque_reason = None;

    if let Some(mid) = mid_expr {
        match string_literal_value(mid) {
            Some("") => {}
            Some(",") => {
                end_formula = EndFormula::PreservesComma;
            }
            Some(other) => {
                end_formula = EndFormula::Opaque;
                opaque_reason = Some(format!(
                    "non-empty replacement literal {:?} in slice concatenation cannot be modeled as pure comma-preserving elision",
                    other
                ));
            }
            None => {
                end_formula = EndFormula::Opaque;
                opaque_reason = Some(
                    "opaque custom replacement string in slice concatenation cannot be statically verified to preserve array elision slots"
                        .to_string(),
                );
            }
        }
    }

    if end_formula == EndFormula::Opaque && opaque_reason.is_none() {
        opaque_reason = Some("unmodeled slice end expression cannot be statically resolved to exact comma bounds".to_string());
    }

    if guard_snippet.is_none() && branch_target != BranchTarget::Both {
        guard_snippet = enclosing_branch_guard_snippet(semantic, text, bin_id, outer_fn_id);
    }

    Some(DetectedOp {
        outer_fn_id,
        immediate_fn_id,
        outer_fn_name,
        span: bin.span,
        op_kind: EditorOpKind::SliceConcat,
        end_formula,
        branch_target,
        opaque_reason,
        guard_snippet,
    })
}

fn slice_head_arg<'a>(expr: &'a Expression<'a>) -> Option<&'a Expression<'a>> {
    let Expression::CallExpression(call) = expr.get_inner_expression() else { return None };
    let (_, name) = member_call_parts(&call.callee)?;
    if !matches!(name, "slice" | "substring") || call.arguments.len() != 2 {
        return None;
    }
    let first = call.arguments[0].as_expression()?;
    if numeric_literal_value(first) != Some(0.0) {
        return None;
    }
    call.arguments[1].as_expression()
}

fn slice_tail_arg<'a>(expr: &'a Expression<'a>) -> Option<&'a Expression<'a>> {
    let Expression::CallExpression(call) = expr.get_inner_expression() else { return None };
    let (_, name) = member_call_parts(&call.callee)?;
    if !matches!(name, "slice" | "substring") || call.arguments.len() != 1 {
        return None;
    }
    call.arguments[0].as_expression()
}

fn looks_like_span_start(expr: &Expression<'_>, semantic: &Semantic<'_>, scope_span: Span, depth: usize) -> bool {
    if depth > 3 {
        return false;
    }
    match expr.get_inner_expression() {
        Expression::StaticMemberExpression(m) => matches!(m.property.name.as_str(), "start" | "pos"),
        Expression::ComputedMemberExpression(m) => {
            matches!(m.object.get_inner_expression(), Expression::StaticMemberExpression(obj) if obj.property.name == "range")
                && numeric_literal_value(&m.expression) == Some(0.0)
        }
        Expression::Identifier(id) => {
            let name = id.name.as_str().to_ascii_lowercase();
            if name == "start" || name.ends_with("start") || name == "from" {
                return true;
            }
            if let Some(init) = lookup_local_var_init(semantic, id, scope_span) {
                return looks_like_span_start(init, semantic, scope_span, depth + 1);
            }
            false
        }
        _ => false,
    }
}

fn looks_like_span_end(expr: &Expression<'_>, semantic: &Semantic<'_>, scope_span: Span, depth: usize) -> bool {
    if depth > 3 {
        return false;
    }
    match expr.get_inner_expression() {
        Expression::StaticMemberExpression(m) => m.property.name == "end",
        Expression::ComputedMemberExpression(m) => {
            matches!(m.object.get_inner_expression(), Expression::StaticMemberExpression(obj) if obj.property.name == "range")
                && numeric_literal_value(&m.expression) == Some(1.0)
        }
        Expression::Identifier(id) => {
            let lower = id.name.as_str().to_ascii_lowercase();
            if lower == "end" || lower.ends_with("end") {
                return true;
            }
            if let Some(init) = lookup_local_var_init(semantic, id, scope_span) {
                return looks_like_span_end(init, semantic, scope_span, depth + 1);
            }
            false
        }
        _ => false,
    }
}

fn looks_like_comma_index(expr: &Expression<'_>, semantic: &Semantic<'_>, scope_span: Span, depth: usize) -> bool {
    if depth > 3 {
        return false;
    }
    match expr.get_inner_expression() {
        Expression::CallExpression(call) => {
            if let Some((_, "indexOf")) = member_call_parts(&call.callee) {
                return call.arguments.first().and_then(Argument::as_expression).and_then(string_literal_value) == Some(",");
            }
            false
        }
        Expression::Identifier(id) => {
            if let Some(init) = lookup_local_var_init(semantic, id, scope_span)
                && looks_like_comma_index(init, semantic, scope_span, depth + 1)
            {
                return true;
            }
            id.name.as_str().to_ascii_lowercase().contains("comma")
        }
        _ => false,
    }
}

fn classify_end_expr(
    expr: &Expression<'_>,
    semantic: &Semantic<'_>,
    text: &str,
    scope_span: Span,
    call_start: u32,
    depth: usize,
) -> (EndFormula, Option<String>) {
    if depth > 4 {
        return (EndFormula::Opaque, None);
    }
    match expr.get_inner_expression() {
        Expression::BinaryExpression(bin) if bin.operator == BinaryOperator::Addition => {
            let base_is_end_or_comma =
                looks_like_span_end(&bin.left, semantic, scope_span, 0) || looks_like_comma_index(&bin.left, semantic, scope_span, 0);
            if base_is_end_or_comma {
                if numeric_literal_value(&bin.right).is_some_and(|v| v >= 1.0) {
                    return (EndFormula::DeletesComma, None);
                }
                if let Expression::ConditionalExpression(cond) = bin.right.get_inner_expression() {
                    let cons_adds = numeric_literal_value(&cond.consequent).is_some_and(|v| v >= 1.0);
                    let alt_adds = numeric_literal_value(&cond.alternate).is_some_and(|v| v >= 1.0);
                    let guard = classify_pattern_guard(&cond.test, semantic, scope_span, 0);
                    let snippet = Some(compact_snippet(&text[cond.span.start as usize..cond.span.end as usize]));
                    return (combine_guarded_branches(guard, cons_adds, alt_adds), snippet);
                }
            }
            (EndFormula::Opaque, None)
        }
        Expression::ConditionalExpression(cond) => {
            let (cons, _) = classify_end_expr(&cond.consequent, semantic, text, scope_span, call_start, depth + 1);
            let (alt, _) = classify_end_expr(&cond.alternate, semantic, text, scope_span, call_start, depth + 1);
            let guard = classify_pattern_guard(&cond.test, semantic, scope_span, 0);
            let snippet = Some(compact_snippet(&text[cond.span.start as usize..cond.span.end as usize]));
            let formula = match (guard, cons, alt) {
                (GuardKind::IsArrayPattern, EndFormula::PreservesComma, EndFormula::DeletesComma) => {
                    EndFormula::PreservesArrayDeletesObject
                }
                (g, EndFormula::DeletesComma, EndFormula::PreservesComma) if g.selects_non_array_for_comma() => {
                    EndFormula::PreservesArrayDeletesObject
                }
                (GuardKind::IsTrailingCommaCheck, EndFormula::DeletesComma, EndFormula::PreservesComma) => EndFormula::DeletesComma,
                (_, a, b) if a == b => a,
                _ => EndFormula::Opaque,
            };
            (formula, snippet)
        }
        Expression::StaticMemberExpression(m) if m.property.name == "end" => (EndFormula::PreservesComma, None),
        Expression::ComputedMemberExpression(m)
            if matches!(m.object.get_inner_expression(), Expression::StaticMemberExpression(obj) if obj.property.name == "range")
                && numeric_literal_value(&m.expression) == Some(1.0) =>
        {
            (EndFormula::PreservesComma, None)
        }
        Expression::Identifier(id) => classify_end_identifier(id, semantic, text, scope_span, call_start, depth),
        _ => (EndFormula::Opaque, None),
    }
}

fn combine_guarded_branches(guard: GuardKind, cons_adds: bool, alt_adds: bool) -> EndFormula {
    match (guard, cons_adds, alt_adds) {
        (GuardKind::IsArrayPattern, false, true) => EndFormula::PreservesArrayDeletesObject,
        (g, true, false) if g.selects_non_array_for_comma() => EndFormula::PreservesArrayDeletesObject,
        (GuardKind::IsTrailingCommaCheck, true, false) => EndFormula::DeletesComma,
        (_, true, true) => EndFormula::DeletesComma,
        (_, false, false) => EndFormula::PreservesComma,
        _ => EndFormula::Opaque,
    }
}

fn classify_end_identifier(
    id: &oxc_ast::ast::IdentifierReference<'_>,
    semantic: &Semantic<'_>,
    text: &str,
    scope_span: Span,
    call_start: u32,
    depth: usize,
) -> (EndFormula, Option<String>) {
    let Some(sym) = id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id()) else {
        return (EndFormula::Opaque, None);
    };
    let decl_id = semantic.scoping().symbol_declaration(sym);
    let AstKind::VariableDeclarator(decl) = semantic.nodes().kind(decl_id) else {
        return (EndFormula::Opaque, None);
    };
    let Some(init) = decl.init.as_ref() else {
        return (EndFormula::Opaque, None);
    };
    let (base_formula, base_snippet) = classify_end_expr(init, semantic, text, scope_span, call_start, depth + 1);

    // Check for subsequent mutations (`end = end + 1`, `end += 1`, `end++`) prior to the edit call.
    let mut mutated_guard: Option<(GuardKind, String)> = None;
    let mut mutated_unconditionally = false;
    for node in semantic.nodes().iter() {
        let span = node.kind().span();
        if !scope_span.contains_inclusive(span) || span.start <= decl.span.end || span.start >= call_start {
            continue;
        }
        let mutates_sym = match node.kind() {
            AstKind::AssignmentExpression(a) => {
                assign_target_symbol(semantic, &a.left) == Some(sym)
                    && (matches!(a.operator, oxc_ast::ast::AssignmentOperator::Addition)
                        || matches!(
                            classify_end_expr(&a.right, semantic, text, scope_span, call_start, depth + 1).0,
                            EndFormula::DeletesComma
                        ))
            }
            AstKind::UpdateExpression(u) => {
                u.operator == UpdateOperator::Increment
                    && matches!(&u.argument, oxc_ast::ast::SimpleAssignmentTarget::AssignmentTargetIdentifier(tid)
                        if tid.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id()) == Some(sym))
            }
            _ => false,
        };
        if !mutates_sym {
            continue;
        }
        if let Some((guard, snippet)) = enclosing_if_guard_for_mutation(semantic, text, node.id(), scope_span) {
            mutated_guard = Some((guard, snippet));
        } else {
            mutated_unconditionally = true;
        }
    }

    if let Some((guard, snippet)) = mutated_guard {
        let formula = match guard {
            g if g.selects_non_array_for_comma() => EndFormula::PreservesArrayDeletesObject,
            GuardKind::IsTrailingCommaCheck | GuardKind::IsArrayPattern => EndFormula::DeletesComma,
            _ => EndFormula::Opaque,
        };
        return (formula, Some(snippet));
    }
    if mutated_unconditionally {
        return (EndFormula::DeletesComma, base_snippet);
    }
    (base_formula, base_snippet)
}

fn enclosing_if_guard_for_mutation(semantic: &Semantic<'_>, text: &str, node_id: NodeId, scope_span: Span) -> Option<(GuardKind, String)> {
    let mut prev = node_id;
    for anc in semantic.nodes().ancestors(node_id) {
        let span = anc.kind().span();
        if !scope_span.contains_inclusive(span) {
            break;
        }
        if let AstKind::IfStatement(if_stmt) = anc.kind() {
            let in_else = if_stmt.alternate.as_ref().is_some_and(|alt| alt.span().contains_inclusive(semantic.nodes().kind(prev).span()));
            let raw_guard = classify_pattern_guard(&if_stmt.test, semantic, scope_span, 0);
            let guard = if in_else { invert_guard(raw_guard) } else { raw_guard };
            if guard != GuardKind::None {
                let snippet = compact_snippet(&text[if_stmt.test.span().start as usize..if_stmt.test.span().end as usize]);
                return Some((guard, snippet));
            }
        }
        if let AstKind::WhileStatement(w) = anc.kind() {
            let guard = classify_pattern_guard(&w.test, semantic, scope_span, 0);
            if guard != GuardKind::None {
                let snippet = compact_snippet(&text[w.test.span().start as usize..w.test.span().end as usize]);
                return Some((guard, snippet));
            }
        }
        prev = anc.id();
    }
    None
}

fn invert_guard(guard: GuardKind) -> GuardKind {
    match guard {
        GuardKind::IsArrayPattern => GuardKind::IsNotArrayPattern,
        GuardKind::IsNotArrayPattern | GuardKind::IsObjectOrProperty => GuardKind::IsArrayPattern,
        other => other,
    }
}

fn classify_pattern_guard(expr: &Expression<'_>, semantic: &Semantic<'_>, scope_span: Span, depth: usize) -> GuardKind {
    if depth > 4 {
        return GuardKind::None;
    }
    match expr.get_inner_expression() {
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
            invert_guard(classify_pattern_guard(&u.argument, semantic, scope_span, depth + 1))
        }
        Expression::LogicalExpression(log) => {
            let l = classify_pattern_guard(&log.left, semantic, scope_span, depth + 1);
            let r = classify_pattern_guard(&log.right, semantic, scope_span, depth + 1);
            match log.operator {
                LogicalOperator::Or | LogicalOperator::And => {
                    if l == GuardKind::IsObjectOrProperty || r == GuardKind::IsObjectOrProperty {
                        GuardKind::IsObjectOrProperty
                    } else if l == GuardKind::IsNotArrayPattern || r == GuardKind::IsNotArrayPattern {
                        GuardKind::IsNotArrayPattern
                    } else if l == GuardKind::IsVarDecl || r == GuardKind::IsVarDecl {
                        GuardKind::IsVarDecl
                    } else if l == GuardKind::IsArrayPattern || r == GuardKind::IsArrayPattern {
                        GuardKind::IsArrayPattern
                    } else if l == GuardKind::IsTrailingCommaCheck || r == GuardKind::IsTrailingCommaCheck {
                        GuardKind::IsTrailingCommaCheck
                    } else {
                        GuardKind::None
                    }
                }
                LogicalOperator::Coalesce => GuardKind::None,
            }
        }
        Expression::BinaryExpression(bin) => classify_binary_guard(bin, semantic, scope_span),
        Expression::Identifier(id) => {
            if let Some(init) = lookup_local_var_init(semantic, id, scope_span) {
                let resolved = classify_pattern_guard(init, semantic, scope_span, depth + 1);
                if resolved != GuardKind::None {
                    return resolved;
                }
            }
            let lower = id.name.as_str().to_ascii_lowercase();
            if lower.contains("array") {
                GuardKind::IsArrayPattern
            } else if lower.contains("object") || lower.contains("prop") {
                GuardKind::IsObjectOrProperty
            } else if lower.contains("comma") {
                GuardKind::IsTrailingCommaCheck
            } else {
                GuardKind::None
            }
        }
        _ => GuardKind::None,
    }
}

fn classify_binary_guard(bin: &oxc_ast::ast::BinaryExpression<'_>, semantic: &Semantic<'_>, scope_span: Span) -> GuardKind {
    let is_eq = matches!(bin.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality);
    let is_ne = matches!(bin.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality);

    if is_eq || is_ne {
        let lit = string_literal_value(&bin.right).or_else(|| string_literal_value(&bin.left));
        if let Some(s) = lit {
            return match s {
                "ArrayPattern" => {
                    if is_eq {
                        GuardKind::IsArrayPattern
                    } else {
                        GuardKind::IsNotArrayPattern
                    }
                }
                "ObjectPattern" | "Property" | "ObjectProperty" => {
                    if is_eq {
                        GuardKind::IsObjectOrProperty
                    } else {
                        GuardKind::IsArrayPattern
                    }
                }
                "VariableDeclaration" | "VariableDeclarator" => {
                    if is_eq {
                        GuardKind::IsVarDecl
                    } else {
                        GuardKind::None
                    }
                }
                "," => {
                    if is_eq {
                        GuardKind::IsTrailingCommaCheck
                    } else {
                        GuardKind::None
                    }
                }
                _ => GuardKind::None,
            };
        }
    }

    // Check `nextComma !== -1` / `nextComma >= 0` / `nextComma > 0`.
    if looks_like_comma_index(&bin.left, semantic, scope_span, 0) || looks_like_comma_index(&bin.right, semantic, scope_span, 0) {
        return GuardKind::IsTrailingCommaCheck;
    }

    GuardKind::None
}

fn enclosing_branch_target(semantic: &Semantic<'_>, op_id: NodeId, outer_fn_id: NodeId) -> BranchTarget {
    let mut prev = op_id;
    let outer_span = semantic.nodes().kind(outer_fn_id).span();
    for anc in semantic.nodes().ancestors(op_id) {
        if !outer_span.contains_inclusive(anc.kind().span()) {
            break;
        }
        if let AstKind::IfStatement(if_stmt) = anc.kind() {
            let prev_span = semantic.nodes().kind(prev).span();
            let in_else = if_stmt.alternate.as_ref().is_some_and(|alt| alt.span().contains_inclusive(prev_span));
            let raw = classify_pattern_guard(&if_stmt.test, semantic, outer_span, 0);
            let effective = if in_else { invert_guard(raw) } else { raw };
            match effective {
                GuardKind::IsArrayPattern => return BranchTarget::ArrayOnly,
                GuardKind::IsObjectOrProperty | GuardKind::IsNotArrayPattern => return BranchTarget::ObjectOnly,
                _ => {}
            }
        }
        prev = anc.id();
    }
    BranchTarget::Both
}

fn enclosing_branch_guard_snippet(semantic: &Semantic<'_>, text: &str, op_id: NodeId, outer_fn_id: NodeId) -> Option<String> {
    let outer_span = semantic.nodes().kind(outer_fn_id).span();
    for anc in semantic.nodes().ancestors(op_id) {
        if !outer_span.contains_inclusive(anc.kind().span()) {
            break;
        }
        if let AstKind::IfStatement(if_stmt) = anc.kind()
            && matches!(
                classify_pattern_guard(&if_stmt.test, semantic, outer_span, 0),
                GuardKind::IsArrayPattern | GuardKind::IsObjectOrProperty | GuardKind::IsNotArrayPattern
            )
        {
            return Some(compact_snippet(&text[if_stmt.test.span().start as usize..if_stmt.test.span().end as usize]));
        }
    }
    None
}

// ---------------------------------------------------------------------------
// AST / semantic utility helpers
// ---------------------------------------------------------------------------

fn lookup_local_var_init<'a>(
    semantic: &'a Semantic<'a>,
    id: &oxc_ast::ast::IdentifierReference<'a>,
    scope_span: Span,
) -> Option<&'a Expression<'a>> {
    let sym = id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id())?;
    let decl_id = semantic.scoping().symbol_declaration(sym);
    let AstKind::VariableDeclarator(decl) = semantic.nodes().kind(decl_id) else {
        return None;
    };
    if !scope_span.contains_inclusive(decl.span) {
        return None;
    }
    decl.init.as_ref()
}

fn assign_target_symbol(semantic: &Semantic<'_>, target: &AssignmentTarget<'_>) -> Option<SymbolId> {
    match target {
        AssignmentTarget::AssignmentTargetIdentifier(id) => {
            id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id())
        }
        _ => None,
    }
}

fn named_function_span(semantic: &Semantic<'_>, node_id: NodeId) -> Option<(String, Span)> {
    match semantic.nodes().kind(node_id) {
        AstKind::Function(f) => {
            if let Some(id) = &f.id {
                return Some((id.name.as_str().to_string(), f.span));
            }
            let parent = semantic.nodes().parent_kind(node_id);
            match parent {
                AstKind::VariableDeclarator(d) => match &d.id {
                    BindingPattern::BindingIdentifier(id) => Some((id.name.as_str().to_string(), f.span)),
                    _ => None,
                },
                AstKind::ObjectProperty(p) => local::key_name(&p.key).map(|k| (k.to_string(), f.span)),
                AstKind::MethodDefinition(m) => local::key_name(&m.key).map(|k| (k.to_string(), f.span)),
                _ => None,
            }
        }
        AstKind::ArrowFunctionExpression(a) => match semantic.nodes().parent_kind(node_id) {
            AstKind::VariableDeclarator(d) => match &d.id {
                BindingPattern::BindingIdentifier(id) => Some((id.name.as_str().to_string(), a.span)),
                _ => None,
            },
            AstKind::ObjectProperty(p) => local::key_name(&p.key).map(|k| (k.to_string(), a.span)),
            _ => None,
        },
        _ => None,
    }
}

fn enclosing_outer_function(semantic: &Semantic<'_>, node_id: NodeId) -> Option<(NodeId, NodeId, String)> {
    let mut immediate: Option<NodeId> = None;
    let mut best: Option<(NodeId, String)> = None;
    for anc in semantic.nodes().ancestors(node_id) {
        match anc.kind() {
            AstKind::Function(_) | AstKind::ArrowFunctionExpression(_) => {
                if immediate.is_none() {
                    immediate = Some(anc.id());
                }
                if let Some((name, _)) = named_function_span(semantic, anc.id()) {
                    // Prefer the outermost named transform function (e.g. `removeVariableDeclarator`
                    // over inner visitor callback `enter`).
                    let is_visitor_cb = matches!(name.as_str(), "enter" | "leave" | "exit" | "visit");
                    if best.is_none() || !is_visitor_cb {
                        best = Some((anc.id(), name));
                    }
                } else if best.is_none() {
                    best = Some((anc.id(), "<anonymous>".to_string()));
                }
            }
            _ => {}
        }
    }
    let (outer_id, name) = best?;
    Some((outer_id, immediate.unwrap_or(outer_id), name))
}

fn member_call_parts<'a>(callee: &'a Expression<'a>) -> Option<(&'a Expression<'a>, &'a str)> {
    match callee.get_inner_expression() {
        Expression::StaticMemberExpression(m) => Some((&m.object, m.property.name.as_str())),
        Expression::ComputedMemberExpression(m) => Some((&m.object, string_literal_value(&m.expression)?)),
        Expression::ChainExpression(c) => match &c.expression {
            oxc_ast::ast::ChainElement::StaticMemberExpression(m) => Some((&m.object, m.property.name.as_str())),
            oxc_ast::ast::ChainElement::ComputedMemberExpression(m) => Some((&m.object, string_literal_value(&m.expression)?)),
            _ => None,
        },
        _ => None,
    }
}

fn string_literal_value<'a>(expr: &'a Expression<'a>) -> Option<&'a str> {
    match expr.get_inner_expression() {
        Expression::StringLiteral(s) => s.value.as_str(),
        Expression::TemplateLiteral(t) if t.expressions.is_empty() => t.quasis.first().map(|q| q.value.raw.as_str()),
        _ => None,
    }
}

fn numeric_literal_value(expr: &Expression<'_>) -> Option<f64> {
    match expr.get_inner_expression() {
        Expression::NumericLiteral(n) => Some(n.value),
        _ => None,
    }
}

fn compact_snippet(raw: &str) -> String {
    let collapsed: String = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if collapsed.len() > 140 {
        let mut end = 137;
        while !collapsed.is_char_boundary(end) {
            end -= 1;
        }
        format!("{}...", &collapsed[..end])
    } else {
        collapsed
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn synthetic_replay_proves_nuxt_2_slot_shift_and_repair() {
        let broken = replay_destructuring_with_names(&["First", "Second"], "usePair", 0b01, true, false);
        assert!(broken.reparse_ok);
        assert_eq!(broken.original_source, "const [First, Second, ] = usePair()");
        assert_eq!(broken.edited_source, "const [ Second, ] = usePair()");
        assert_eq!(broken.misbound_count, 1);
        assert_eq!(broken.surviving[0].name, "Second");
        assert_eq!(broken.surviving[0].original, BindingCoord::Slot(1));
        assert_eq!(broken.surviving[0].after, Some(BindingCoord::Slot(0)));
        assert!(broken.surviving[0].misbound);

        let repaired = replay_destructuring_with_names(&["First", "Second"], "usePair", 0b01, false, false);
        assert!(repaired.reparse_ok);
        assert_eq!(repaired.edited_source, "const [, Second, ] = usePair()");
        assert_eq!(repaired.misbound_count, 0);
        assert_eq!(repaired.surviving[0].after, Some(BindingCoord::Slot(1)));

        let obj_ok = replay_destructuring_subset(2, 0b01, true, true);
        assert!(obj_ok.reparse_ok);
        assert_eq!(obj_ok.misbound_count, 0);
        assert_eq!(obj_ok.surviving[0].after, Some(BindingCoord::Key("k1".to_string())));

        let obj_bad_no_comma = replay_destructuring_subset(2, 0b01, false, true);
        assert!(!obj_bad_no_comma.reparse_ok);
        assert_eq!(obj_bad_no_comma.misbound_count, 1);
    }
}
