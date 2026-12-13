//! Semantic AST rewrite synthesis (bounded local e-graph) for S1:RewriteExpr + S2:PruneLocal (+ N02/N07/N10/N12/N13/N16/N18).

use super::{
    FileRewriteCx, RewriteCandidate, TextReplacement, contains_ident, fresh_ident, header_insert_offset, line_indent, line_start, newline,
    statement_deletion_bounds, valid_after_edits,
};
use crate::model::{FileId, Nullability, RepoPath, TyTag};
use oxc_allocator::Allocator;
use oxc_ast::AstKind;
use oxc_ast::ast::{
    Argument, ArrayExpressionElement, ArrowFunctionBody, AssignmentOperator, AssignmentTarget, BinaryOperator, BindingPattern,
    CallExpression, ChainElement, ClassElement, Expression, ImportDeclarationSpecifier, JSXAttributeItem, JSXAttributeName,
    LogicalOperator, ModuleExportName, ObjectPropertyKind, PropertyKey, Statement, TSType, UnaryOperator, VariableDeclarationKind,
};
use oxc_semantic::{NodeId, Semantic, SemanticBuilder, SymbolId};
use oxc_span::{GetSpan, Span as OxcSpan};
use std::collections::{BTreeMap, BTreeSet};

/// Hard node ceiling for the bounded local equality-saturation e-graph.
pub const MAX_EGRAPH_NODES: usize = 64;

/// Plain-data finding descriptor passed from `src/plan/` into front-end synthesis.
#[derive(Clone, Debug)]
pub struct ExprFinding<'a> {
    pub aim: usize,
    pub rule: &'a str,
    pub start: u32,
    pub end: u32,
    pub message: &'a str,
    pub witnesses: Vec<(u32, u32)>,
}

/// Whole-program summary for one function span in this file.
#[derive(Clone, Debug)]
pub struct FnSummaryInfo {
    pub start: u32,
    pub end: u32,
    pub closed: bool,
    pub caller_count: usize,
    pub is_pure: bool,
    pub can_throw: bool,
    pub has_awaits: bool,
}

/// Plain-data semantic context derived from `IntentMap` and `Program` for one file.
#[derive(Clone, Debug, Default)]
pub struct ExprFileContext {
    pub package_name: Option<String>,
    pub node_major: Option<u32>,
    pub is_browser: bool,
    pub is_edge: bool,
    pub is_test: bool,
    pub supports_es2023_immutable_array: bool,
    pub supports_promise_with_resolvers: bool,
    pub supports_structured_clone: bool,
    /// `(helper_name, relative_import_specifier)` discovered in repo conventions.
    pub assert_helper: Option<(String, String)>,
    /// `(helper_name, relative_import_specifier)` discovered in repo conventions.
    pub posix_path_helper: Option<(String, String)>,
    /// Function summaries keyed by span.
    pub functions: Vec<FnSummaryInfo>,
    /// Call spans proved pure & non-throwing by `Program.summaries`.
    pub pure_call_spans: Vec<(u32, u32)>,
    /// Call spans proved `Throws::Never` by `Program.summaries`.
    pub non_throwing_call_spans: Vec<(u32, u32)>,
}

/// Target `MoveKind` classification returned to `src/plan/expr_prune_fix.rs`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RewriteCategory {
    ReplaceExpr,
    PruneLocal,
}

/// One validated candidate move synthesized for one or more findings.
#[derive(Clone, Debug)]
pub struct SynthesizedMove {
    pub category: RewriteCategory,
    pub aims: Vec<usize>,
    pub candidate: RewriteCandidate,
}

/// Rules handled by S1 (`MoveKind::ReplaceChunk`).
pub const S1_RULES: &[&str] = &[
    // High-frequency Vike + Telefunc hits
    "single-use-alias",
    "hoist-regex",
    "hoistable-inner-function",
    "optional-chain-opportunity",
    "confusing-void-expression",
    "nullish-default-opportunity",
    "redundant-boolean-comparison",
    "boolean-naming",
    "loose-equality",
    "nested-ternary",
    "early-let-mutation",
    "else-after-exit",
    "repeated-literal",
    "unnecessary-template-expression",
    "throw-non-error",
    "for-in-array",
    "map-without-return",
    "manual-starts-ends-with",
    "duplicate-object-or-class-member",
    "index-membership",
    "meaningless-void",
    // P1 correctness rewrites
    "ai-artifact-leak",
    "array-callback-extra-args",
    "array-delete",
    "array-fill-shared-reference",
    "bad-bitwise-or-xor-power",
    "broken-date-or-buffer-api",
    "broken-sort-comparator",
    "concurrent-snapshot-without-local-context",
    "constant-binary-expression",
    "debugger-statement",
    "duplicate-case",
    "duplicate-jsx-prop",
    "focused-test",
    "identical-operands",
    "ignored-pure-return",
    "impossible-length-check",
    "invalid-dom-event-usage",
    "invalid-nan-or-neg-zero-check",
    "leaked-jsx-render-value",
    "misrefactored-assign-op",
    "non-global-regex-in-all-method",
    "self-assignment",
    "trojan-bidi-or-invisible-char",
    "unexpected-multiline-call",
    "unsafe-negation",
    "var-closure-in-loop",
    "void-dom-element-with-children",
    // P2 correctness & performance rewrites
    "accumulating-spread-in-loop",
    "array-index-as-jsx-key",
    "boxed-primitive-wrapper",
    "broken-markdown-table",
    "coercing-global-isnan-isfinite",
    "const-enum-hazard",
    "deprecated-js-construct",
    "error-enumeration-loss",
    "falsy-caught-value",
    "generator-without-yield",
    "json-roundtrip-clone",
    "lossy-json-stringify",
    "missing-jsx-key",
    "object-to-string",
    "sparse-array-hole",
    "stateful-regex-lastindex",
    "template-curly-in-string",
    "unsorted-array-sort",
    // P3 / P4 rewrites
    "dead-overwrite-before-read",
    "explicit-undefined-override",
    "hot-path-allocation",
    "local-symbol-key",
    "lossy-split-index",
    "meaningful-falsy-conflation",
    "prefix-containment-without-boundary",
    "side-effect-ternary",
    "unnecessary-type-conversion",
    "identity-mapper",
    "rethrow-only-catch",
    "roundtrip-conversion",
    "unnecessary-qualifier",
    "unthrowing-try",
];

/// Rules handled by S2 (`MoveKind::PruneLocal`).
pub const S2_RULES: &[&str] = &[
    "unnecessary-condition",
    "unused-binding",
    "import-alias",
    "zombie-branch",
    "identical-branches",
    "unused-expression-statement",
    "unused-parameter",
    "stale-parameter-doc",
    "unreachable-code",
    "repeated-condition",
    "single-iteration-loop",
    "stale-comment-reference",
    "defensive-fallback-chain",
    "empty-control-block",
    "unused-private-class-member",
    "unused-suppression",
];

/// Mined semantic candidates (N02 / N07 / N10 / N12 / N13 / N16 / N18).
pub const MINED_CANDIDATES: &[&str] = &[
    "node-engine-unsupported-api",
    "spread-concat-then-filter",
    "windows-posix-path-normalization",
    "repeated-subexpression-branch-cse",
    "date-utc-two-digit-year-guard",
    "defensive-optional-chain-after-assert",
    "dev-only-guard-tree-shaking",
];

/// Classify a rule id into S1 or S2 if handled by this module.
pub fn category_of(rule: &str) -> Option<RewriteCategory> {
    if S1_RULES.contains(&rule)
        || matches!(
            rule,
            "node-engine-unsupported-api" | "date-utc-two-digit-year" | "spread-concat-then-iterate" | "repeated-branch-subexpression"
        )
    {
        Some(RewriteCategory::ReplaceExpr)
    } else if S2_RULES.contains(&rule) || rule == "defensive-optional-chain-after-assert" {
        Some(RewriteCategory::PruneLocal)
    } else {
        None
    }
}

fn filter_overlapping(candidates: Vec<RewriteCandidate>, start: u32, end: u32) -> Vec<RewriteCandidate> {
    candidates.into_iter().filter(|c| c.edits.iter().any(|e| e.start <= end && start <= e.end)).collect()
}

/// Parse one source file with `with_build_nodes(true)` so `semantic.nodes()` is populated.
fn with_semantic_nodes<R>(
    path: &RepoPath,
    text: &str,
    f: impl for<'a> FnOnce(&oxc_ast::ast::Program<'a>, &Semantic<'a>) -> R,
) -> Option<R> {
    let allocator = Allocator::default();
    let parsed = crate::front::parse(&allocator, path, text);
    if !parsed.diagnostics.is_empty() {
        return None;
    }
    let semantic = SemanticBuilder::new().with_build_nodes(true).build(&parsed.program).semantic;
    Some(f(&parsed.program, &semantic))
}

/// Synthesize validated semantic candidates for every supported finding in one source file.
pub fn synthesize_file(file: &FileRewriteCx<'_>, ctx: &ExprFileContext, findings: &[ExprFinding<'_>]) -> Vec<SynthesizedMove> {
    if findings.is_empty() {
        return Vec::new();
    }
    with_semantic_nodes(file.path, file.text, |program, semantic| {
        let scx = SynthCx { file, ctx, program, semantic };
        let mut out = Vec::new();
        for f in findings {
            let Some(category) = category_of(f.rule) else { continue };
            let cands = scx.synthesize_one(f);
            for candidate in cands {
                out.push(SynthesizedMove { category, aims: vec![f.aim], candidate });
            }
        }
        out
    })
    .unwrap_or_default()
}

/// Synthesize proactive mined candidates (`N02`, `N07`, `N10`, `N12`, `N13`, `N16`, `N18`) for a file.
pub fn synthesize_mined_for_file(file: &FileRewriteCx<'_>, ctx: &ExprFileContext) -> Vec<RewriteCandidate> {
    with_semantic_nodes(file.path, file.text, |program, semantic| {
        let scx = SynthCx { file, ctx, program, semantic };
        let mut out = Vec::new();
        out.extend(scx.mined_n02_node_engine_api());
        out.extend(scx.mined_n07_spread_concat_filter());
        out.extend(scx.mined_n10_windows_posix_path());
        out.extend(scx.mined_n12_branch_cse());
        out.extend(scx.mined_n13_date_utc_year_guard());
        out.extend(scx.mined_n16_opt_chain_after_assert());
        out.extend(scx.mined_n18_dev_only_guard());
        out
    })
    .unwrap_or_default()
}

/// Fix a broken Markdown table row by escaping unescaped `|` inside code spans and aligning column count.
pub fn fix_markdown_table_row(header: &str, row: &str) -> Option<String> {
    let header_cols = count_md_cells(header);
    if header_cols == 0 {
        return None;
    }
    let mut escaped = String::with_capacity(row.len() + 8);
    let mut in_code = false;
    let mut prev_bs = false;
    for ch in row.chars() {
        if ch == '`' && !prev_bs {
            in_code = !in_code;
            escaped.push(ch);
            prev_bs = false;
        } else if ch == '|' && in_code && !prev_bs {
            escaped.push_str("\\|");
            prev_bs = false;
        } else {
            prev_bs = ch == '\\' && !prev_bs;
            escaped.push(ch);
        }
    }
    let mut cells = split_md_cells(&escaped);
    let trimmed = escaped.trim();
    let has_leading = trimmed.starts_with('|');
    let has_trailing = trimmed.ends_with('|') && !trimmed.ends_with("\\|");
    if cells.len() < header_cols {
        while cells.len() < header_cols {
            cells.push(String::new());
        }
    } else if cells.len() > header_cols && cells.last().is_some_and(|c| c.trim().is_empty()) {
        while cells.len() > header_cols && cells.last().is_some_and(|c| c.trim().is_empty()) {
            cells.pop();
        }
    }
    let rebuilt = if has_leading || has_trailing {
        format!("| {} |", cells.iter().map(|c| c.trim()).collect::<Vec<_>>().join(" | "))
    } else {
        cells.iter().map(|c| c.trim()).collect::<Vec<_>>().join(" | ")
    };
    (rebuilt != row).then_some(rebuilt)
}

fn split_md_cells(line: &str) -> Vec<String> {
    let trimmed = line.trim();
    let inner = trimmed.strip_prefix('|').unwrap_or(trimmed);
    let inner = if inner.ends_with('|') && !inner.ends_with("\\|") { &inner[..inner.len() - 1] } else { inner };
    let mut cells = Vec::new();
    let mut cur = String::new();
    let mut prev_bs = false;
    for ch in inner.chars() {
        if ch == '|' && !prev_bs {
            cells.push(std::mem::take(&mut cur));
        } else {
            prev_bs = ch == '\\' && !prev_bs;
            cur.push(ch);
        }
    }
    cells.push(cur);
    cells
}

fn count_md_cells(line: &str) -> usize {
    if !line.contains('|') { 0 } else { split_md_cells(line).len() }
}

/// Strip AI chat citation/tool markers (`oaicite`, `:contentReference[...]`, `grok_card`, `utm_source=chatgpt.com`, `turn0search3`).
pub fn strip_ai_artifact_marker(line: &str) -> Option<String> {
    let mut out = line.to_string();
    // Strip full `:contentReference[...]{...}` or `:contentReference[...]`
    while let Some(pos) = out.find(":contentReference[") {
        let rest = &out[pos..];
        let mut end = rest.find(']').map_or(pos + ":contentReference[".len(), |i| pos + i + 1);
        if out[end..].starts_with('{')
            && let Some(brace) = out[end..].find('}')
        {
            end += brace + 1;
        }
        out.replace_range(pos..end, "");
    }
    for token in ["?utm_source=chatgpt.com", "&utm_source=chatgpt.com", "utm_source=chatgpt.com", "oaicite", "grok_card"] {
        while let Some(pos) = out.find(token) {
            out.replace_range(pos..pos + token.len(), "");
        }
    }
    // Strip `turn<digits>(search|fetch|news|view|image)<digits>`
    let tool_kinds = ["search", "fetch", "news", "view", "image"];
    loop {
        let mut found = None;
        for (at, _) in out.match_indices("turn") {
            let rest = &out[at + 4..];
            let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
            if digits == 0 {
                continue;
            }
            if let Some(kind) = tool_kinds.iter().find(|k| rest[digits..].starts_with(*k)) {
                let end = at + 4 + digits + kind.len();
                let tail = out[end..].bytes().take_while(u8::is_ascii_digit).count();
                found = Some((at, end + tail));
                break;
            }
        }
        match found {
            Some((s, e)) => out.replace_range(s..e, ""),
            None => break,
        }
    }
    // Clean empty citation brackets left behind, e.g. `[]` or `()`
    let cleaned = out.replace("  ", " ");
    (cleaned != line).then_some(cleaned)
}

// ============================================================================
// Part 1: Bounded Local E-Graph (`egraph_simplify`, capped at 64 e-nodes)
// ============================================================================

type EClassId = usize;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum ENode {
    Opaque { text: String, tag: Option<u8>, non_null: bool, is_bool: bool, prec: u8 },
    Bool(bool),
    Null,
    Undef,
    Num(String),
    Str(String),
    Not(EClassId),
    UnaryPlus(EClassId),
    Void(EClassId),
    StrictEq(EClassId, EClassId),
    StrictNeq(EClassId, EClassId),
    LooseEq(EClassId, EClassId),
    LooseNeq(EClassId, EClassId),
    Lt(EClassId, EClassId),
    Gt(EClassId, EClassId),
    Ge(EClassId, EClassId),
    Le(EClassId, EClassId),
    And(EClassId, EClassId),
    Or(EClassId, EClassId),
    Coalesce(EClassId, EClassId),
    Cond(EClassId, EClassId, EClassId),
    Member { obj: EClassId, prop: String, optional: bool },
    Index { obj: EClassId, idx: EClassId, optional: bool },
    Call { callee: String, args: Vec<EClassId> },
    Method { recv: EClassId, method: String, optional: bool, args: Vec<EClassId> },
    SpreadArray(EClassId),
    TemplateSingle(EClassId),
}

struct EGraph {
    parents: Vec<EClassId>,
    classes: Vec<Vec<ENode>>,
    memo: BTreeMap<ENode, EClassId>,
    node_count: usize,
    cap: usize,
}

impl EGraph {
    fn new(cap: usize) -> Self {
        Self { parents: Vec::new(), classes: Vec::new(), memo: BTreeMap::new(), node_count: 0, cap }
    }

    fn find(&self, mut id: EClassId) -> EClassId {
        while self.parents[id] != id {
            id = self.parents[id];
        }
        id
    }

    fn canonicalize(&self, node: ENode) -> ENode {
        match node {
            ENode::Not(a) => ENode::Not(self.find(a)),
            ENode::UnaryPlus(a) => ENode::UnaryPlus(self.find(a)),
            ENode::Void(a) => ENode::Void(self.find(a)),
            ENode::StrictEq(a, b) => ENode::StrictEq(self.find(a), self.find(b)),
            ENode::StrictNeq(a, b) => ENode::StrictNeq(self.find(a), self.find(b)),
            ENode::LooseEq(a, b) => ENode::LooseEq(self.find(a), self.find(b)),
            ENode::LooseNeq(a, b) => ENode::LooseNeq(self.find(a), self.find(b)),
            ENode::Lt(a, b) => ENode::Lt(self.find(a), self.find(b)),
            ENode::Gt(a, b) => ENode::Gt(self.find(a), self.find(b)),
            ENode::Ge(a, b) => ENode::Ge(self.find(a), self.find(b)),
            ENode::Le(a, b) => ENode::Le(self.find(a), self.find(b)),
            ENode::And(a, b) => ENode::And(self.find(a), self.find(b)),
            ENode::Or(a, b) => ENode::Or(self.find(a), self.find(b)),
            ENode::Coalesce(a, b) => ENode::Coalesce(self.find(a), self.find(b)),
            ENode::Cond(c, t, e) => ENode::Cond(self.find(c), self.find(t), self.find(e)),
            ENode::Member { obj, prop, optional } => ENode::Member { obj: self.find(obj), prop, optional },
            ENode::Index { obj, idx, optional } => ENode::Index { obj: self.find(obj), idx: self.find(idx), optional },
            ENode::Call { callee, args } => ENode::Call { callee, args: args.into_iter().map(|a| self.find(a)).collect() },
            ENode::Method { recv, method, optional, args } => {
                ENode::Method { recv: self.find(recv), method, optional, args: args.into_iter().map(|a| self.find(a)).collect() }
            }
            ENode::SpreadArray(a) => ENode::SpreadArray(self.find(a)),
            ENode::TemplateSingle(a) => ENode::TemplateSingle(self.find(a)),
            leaf => leaf,
        }
    }

    fn add(&mut self, node: ENode) -> Option<EClassId> {
        let node = self.canonicalize(node);
        if let Some(&id) = self.memo.get(&node) {
            return Some(self.find(id));
        }
        if self.node_count >= self.cap {
            return None;
        }
        let id = self.parents.len();
        self.parents.push(id);
        self.classes.push(vec![node.clone()]);
        self.memo.insert(node, id);
        self.node_count += 1;
        Some(id)
    }

    fn union(&mut self, a: EClassId, b: EClassId) -> bool {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return false;
        }
        let (keep, drop) = if ra < rb { (ra, rb) } else { (rb, ra) };
        self.parents[drop] = keep;
        let moved = std::mem::take(&mut self.classes[drop]);
        for n in moved {
            if !self.classes[keep].contains(&n) {
                self.classes[keep].push(n);
            }
        }
        true
    }

    fn is_bool_class(&self, id: EClassId) -> bool {
        let r = self.find(id);
        self.classes[r].iter().any(|n| match n {
            ENode::Bool(_)
            | ENode::Not(_)
            | ENode::StrictEq(..)
            | ENode::StrictNeq(..)
            | ENode::LooseEq(..)
            | ENode::LooseNeq(..)
            | ENode::Lt(..)
            | ENode::Gt(..)
            | ENode::Ge(..)
            | ENode::Le(..) => true,
            ENode::Opaque { is_bool, .. } => *is_bool,
            ENode::Call { callee, .. } => matches!(callee.as_str(), "Boolean" | "Number.isNaN" | "Number.isFinite" | "Object.is"),
            ENode::Method { method, .. } => matches!(method.as_str(), "includes" | "startsWith" | "endsWith" | "has" | "test"),
            _ => false,
        })
    }

    fn is_string_class(&self, id: EClassId) -> bool {
        let r = self.find(id);
        self.classes[r].iter().any(|n| match n {
            ENode::Str(_) | ENode::TemplateSingle(_) => true,
            ENode::Opaque { tag: Some(t), .. } if *t == TAG_STRING => true,
            ENode::Call { callee, .. } if callee == "String" => true,
            _ => false,
        })
    }

    fn is_number_class(&self, id: EClassId) -> bool {
        let r = self.find(id);
        self.classes[r].iter().any(|n| match n {
            ENode::Num(_) | ENode::UnaryPlus(_) => true,
            ENode::Opaque { tag: Some(t), .. } if *t == TAG_NUMBER => true,
            ENode::Call { callee, .. } if callee == "Number" => true,
            _ => false,
        })
    }

    fn is_non_null_class(&self, id: EClassId) -> bool {
        let r = self.find(id);
        self.classes[r].iter().any(|n| match n {
            ENode::Bool(_) | ENode::Num(_) | ENode::Str(_) | ENode::Not(_) | ENode::SpreadArray(_) | ENode::TemplateSingle(_) => true,
            ENode::Opaque { non_null, .. } => *non_null,
            _ => false,
        })
    }

    fn is_nullish_class(&self, id: EClassId) -> bool {
        let r = self.find(id);
        self.classes[r].iter().any(|n| matches!(n, ENode::Null | ENode::Undef))
    }

    fn is_neg_one(&self, id: EClassId) -> bool {
        let r = self.find(id);
        self.classes[r].iter().any(|n| matches!(n, ENode::Num(s) if s == "-1"))
    }

    fn is_zero(&self, id: EClassId) -> bool {
        let r = self.find(id);
        self.classes[r].iter().any(|n| matches!(n, ENode::Num(s) if s == "0"))
    }

    fn is_neg_zero(&self, id: EClassId) -> bool {
        let r = self.find(id);
        self.classes[r].iter().any(|n| matches!(n, ENode::Num(s) if s == "-0"))
    }

    fn is_nan(&self, id: EClassId) -> bool {
        let r = self.find(id);
        self.classes[r].iter().any(|n| matches!(n, ENode::Opaque { text, .. } if text == "NaN" || text == "Number.NaN"))
    }

    fn is_bool_lit(&self, id: EClassId, val: bool) -> bool {
        let r = self.find(id);
        self.classes[r].iter().any(|n| matches!(n, ENode::Bool(b) if *b == val))
    }

    fn saturate(&mut self) {
        for _ in 0..8 {
            if self.node_count >= self.cap {
                break;
            }
            let mut merges: Vec<(EClassId, ENode)> = Vec::new();
            let mut direct: Vec<(EClassId, EClassId)> = Vec::new();
            for class_id in 0..self.classes.len() {
                if self.parents[class_id] != class_id {
                    continue;
                }
                let nodes = self.classes[class_id].clone();
                for node in nodes {
                    match &node {
                        // Boolean algebra & redundant boolean comparisons
                        ENode::StrictEq(a, b) | ENode::LooseEq(a, b) => {
                            let (a, b) = (self.find(*a), self.find(*b));
                            if self.is_bool_lit(b, true) && self.is_bool_class(a) {
                                direct.push((class_id, a));
                            } else if self.is_bool_lit(a, true) && self.is_bool_class(b) {
                                direct.push((class_id, b));
                            } else if self.is_bool_lit(b, false) && self.is_bool_class(a) {
                                merges.push((class_id, ENode::Not(a)));
                            } else if self.is_bool_lit(a, false) && self.is_bool_class(b) {
                                merges.push((class_id, ENode::Not(b)));
                            }
                            if self.is_nan(b) {
                                merges.push((class_id, ENode::Call { callee: "Number.isNaN".into(), args: vec![a] }));
                            } else if self.is_nan(a) {
                                merges.push((class_id, ENode::Call { callee: "Number.isNaN".into(), args: vec![b] }));
                            }
                            if matches!(node, ENode::StrictEq(..)) {
                                if self.is_neg_zero(b) {
                                    merges.push((class_id, ENode::Call { callee: "Object.is".into(), args: vec![a, b] }));
                                } else if self.is_neg_zero(a) {
                                    merges.push((class_id, ENode::Call { callee: "Object.is".into(), args: vec![b, a] }));
                                }
                            }
                            // `xs.indexOf(x) === -1` -> `!xs.includes(x)`
                            if self.is_neg_one(b) {
                                for m in self.classes[a].clone() {
                                    if let ENode::Method { recv, method, optional: false, args } = m
                                        && method == "indexOf"
                                        && args.len() == 1
                                        && let Some(inc) =
                                            self.add(ENode::Method { recv, method: "includes".into(), optional: false, args })
                                    {
                                        merges.push((class_id, ENode::Not(inc)));
                                    }
                                }
                            }
                            // `s.indexOf(p) === 0` -> `s.startsWith(p)`
                            if self.is_zero(b) {
                                for m in &self.classes[a] {
                                    if let ENode::Method { recv, method, optional: false, args } = m
                                        && method == "indexOf"
                                        && args.len() == 1
                                    {
                                        merges.push((
                                            class_id,
                                            ENode::Method { recv: *recv, method: "startsWith".into(), optional: false, args: args.clone() },
                                        ));
                                    }
                                }
                            }
                        }
                        ENode::StrictNeq(a, b) | ENode::LooseNeq(a, b) => {
                            let (a, b) = (self.find(*a), self.find(*b));
                            if self.is_bool_lit(b, true) && self.is_bool_class(a) {
                                merges.push((class_id, ENode::Not(a)));
                            } else if self.is_bool_lit(a, true) && self.is_bool_class(b) {
                                merges.push((class_id, ENode::Not(b)));
                            } else if self.is_bool_lit(b, false) && self.is_bool_class(a) {
                                direct.push((class_id, a));
                            } else if self.is_bool_lit(a, false) && self.is_bool_class(b) {
                                direct.push((class_id, b));
                            }
                            if a == b {
                                merges.push((class_id, ENode::Call { callee: "Number.isNaN".into(), args: vec![a] }));
                            }
                            if self.is_nan(b) {
                                if let Some(chk) = self.add(ENode::Call { callee: "Number.isNaN".into(), args: vec![a] }) {
                                    merges.push((class_id, ENode::Not(chk)));
                                }
                            } else if self.is_nan(a)
                                && let Some(chk) = self.add(ENode::Call { callee: "Number.isNaN".into(), args: vec![b] })
                            {
                                merges.push((class_id, ENode::Not(chk)));
                            }
                            if self.is_neg_one(b) {
                                for m in &self.classes[a] {
                                    if let ENode::Method { recv, method, optional: false, args } = m
                                        && method == "indexOf"
                                        && args.len() == 1
                                    {
                                        merges.push((
                                            class_id,
                                            ENode::Method { recv: *recv, method: "includes".into(), optional: false, args: args.clone() },
                                        ));
                                    }
                                }
                            }
                        }
                        ENode::Ge(a, b) => {
                            let (a, b) = (self.find(*a), self.find(*b));
                            if self.is_zero(b) {
                                for m in &self.classes[a] {
                                    if let ENode::Method { recv, method, optional: false, args } = m
                                        && method == "indexOf"
                                        && args.len() == 1
                                    {
                                        merges.push((
                                            class_id,
                                            ENode::Method { recv: *recv, method: "includes".into(), optional: false, args: args.clone() },
                                        ));
                                    }
                                    if let ENode::Member { prop, .. } = m
                                        && prop == "length"
                                    {
                                        merges.push((class_id, ENode::Bool(true)));
                                    }
                                }
                            }
                        }
                        ENode::Gt(a, b) => {
                            let (a, b) = (self.find(*a), self.find(*b));
                            if self.is_neg_one(b) {
                                for m in &self.classes[a] {
                                    if let ENode::Method { recv, method, optional: false, args } = m
                                        && method == "indexOf"
                                        && args.len() == 1
                                    {
                                        merges.push((
                                            class_id,
                                            ENode::Method { recv: *recv, method: "includes".into(), optional: false, args: args.clone() },
                                        ));
                                    }
                                }
                            }
                        }
                        ENode::Lt(a, b) => {
                            let (a, b) = (self.find(*a), self.find(*b));
                            if self.is_zero(b) {
                                for m in self.classes[a].clone() {
                                    match m {
                                        ENode::Method { recv, method, optional: false, args } if method == "indexOf" && args.len() == 1 => {
                                            if let Some(inc) =
                                                self.add(ENode::Method { recv, method: "includes".into(), optional: false, args })
                                            {
                                                merges.push((class_id, ENode::Not(inc)));
                                            }
                                        }
                                        ENode::Member { prop, .. } if prop == "length" => {
                                            merges.push((class_id, ENode::Bool(false)));
                                        }
                                        _ => {}
                                    }
                                }
                            }
                        }
                        // Double negation `!!x` -> `x` (when `x` is bool)
                        ENode::Not(inner) => {
                            let inner = self.find(*inner);
                            for sub in &self.classes[inner] {
                                if let ENode::Not(x) = sub {
                                    let x = self.find(*x);
                                    if self.is_bool_class(x) {
                                        direct.push((class_id, x));
                                    }
                                }
                                if let ENode::Bool(v) = sub {
                                    merges.push((class_id, ENode::Bool(!v)));
                                }
                            }
                        }
                        // Redundant unary `+num` -> `num`
                        ENode::UnaryPlus(x) => {
                            let x = self.find(*x);
                            if self.is_number_class(x) {
                                direct.push((class_id, x));
                            }
                        }
                        // Template `` `${str}` `` -> `str`
                        ENode::TemplateSingle(x) => {
                            let x = self.find(*x);
                            if self.is_string_class(x) {
                                direct.push((class_id, x));
                            }
                        }
                        // Roundtrip & unnecessary type conversions
                        ENode::Call { callee, args } if args.len() == 1 => {
                            let arg = self.find(args[0]);
                            match callee.as_str() {
                                "String" if self.is_string_class(arg) => direct.push((class_id, arg)),
                                "Boolean" if self.is_bool_class(arg) => direct.push((class_id, arg)),
                                "Number" if self.is_number_class(arg) => direct.push((class_id, arg)),
                                "Boolean" => {
                                    for sub in &self.classes[arg] {
                                        if let ENode::Not(inner) = sub {
                                            for sub2 in &self.classes[self.find(*inner)] {
                                                if let ENode::Not(x) = sub2 {
                                                    merges.push((
                                                        class_id,
                                                        ENode::Call { callee: "Boolean".into(), args: vec![self.find(*x)] },
                                                    ));
                                                }
                                            }
                                        }
                                    }
                                }
                                "Array.from" => {
                                    for sub in &self.classes[arg] {
                                        if let ENode::SpreadArray(_) = sub {
                                            direct.push((class_id, arg));
                                        }
                                        if let ENode::Call { callee: c2, .. } = sub
                                            && c2 == "Array.from"
                                        {
                                            direct.push((class_id, arg));
                                        }
                                    }
                                }
                                "Object.entries" => {
                                    for sub in &self.classes[arg] {
                                        if let ENode::Call { callee: c2, args: a2 } = sub
                                            && c2 == "Object.fromEntries"
                                            && a2.len() == 1
                                        {
                                            direct.push((class_id, self.find(a2[0])));
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                        ENode::SpreadArray(arg) => {
                            let arg = self.find(*arg);
                            for sub in &self.classes[arg] {
                                if let ENode::Call { callee, args } = sub
                                    && callee == "Array.from"
                                    && args.len() == 1
                                {
                                    merges.push((class_id, ENode::SpreadArray(self.find(args[0]))));
                                }
                            }
                        }
                        // Coalesce rules: `null ?? b` -> `b`, `nonNull ?? b` -> `nonNull`
                        ENode::Coalesce(a, b) => {
                            let (a, b) = (self.find(*a), self.find(*b));
                            if self.is_nullish_class(a) {
                                direct.push((class_id, b));
                            } else if self.is_non_null_class(a) {
                                direct.push((class_id, a));
                            }
                        }
                        // Optional member on proved non-null -> direct member
                        ENode::Member { obj, prop, optional: true } => {
                            let obj = self.find(*obj);
                            if self.is_non_null_class(obj) {
                                merges.push((class_id, ENode::Member { obj, prop: prop.clone(), optional: false }));
                            }
                        }
                        // `a && a.b` -> `a?.b`, `a && a` -> `a`
                        ENode::And(a, b) => {
                            let (a, b) = (self.find(*a), self.find(*b));
                            if a == b {
                                direct.push((class_id, a));
                            } else {
                                for sub in &self.classes[b] {
                                    if let ENode::Member { obj, prop, optional: false } = sub
                                        && self.find(*obj) == a
                                    {
                                        merges.push((class_id, ENode::Member { obj: a, prop: prop.clone(), optional: true }));
                                    }
                                    if let ENode::Method { recv, method, optional: false, args } = sub
                                        && self.find(*recv) == a
                                    {
                                        merges.push((
                                            class_id,
                                            ENode::Method { recv: a, method: method.clone(), optional: true, args: args.clone() },
                                        ));
                                    }
                                }
                            }
                        }
                        // `a || a` -> `a`
                        ENode::Or(a, b) => {
                            let (a, b) = (self.find(*a), self.find(*b));
                            if a == b {
                                direct.push((class_id, a));
                            }
                        }
                        // Ternary nullish coalescing: `a !== undefined ? a : b` -> `a ?? b`
                        ENode::Cond(c, t, e) => {
                            let (c, t, e) = (self.find(*c), self.find(*t), self.find(*e));
                            if t == e {
                                direct.push((class_id, t));
                            }
                            for cn in &self.classes[c] {
                                match cn {
                                    ENode::StrictNeq(x, y) | ENode::LooseNeq(x, y) => {
                                        let (x, y) = (self.find(*x), self.find(*y));
                                        if (x == t && self.is_nullish_class(y)) || (y == t && self.is_nullish_class(x)) {
                                            merges.push((class_id, ENode::Coalesce(t, e)));
                                        }
                                    }
                                    ENode::StrictEq(x, y) | ENode::LooseEq(x, y) => {
                                        let (x, y) = (self.find(*x), self.find(*y));
                                        if (x == e && self.is_nullish_class(y)) || (y == e && self.is_nullish_class(x)) {
                                            merges.push((class_id, ENode::Coalesce(e, t)));
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            let mut changed = false;
            for (c1, c2) in direct {
                changed |= self.union(c1, c2);
            }
            for (c, node) in merges {
                if let Some(id) = self.add(node) {
                    changed |= self.union(c, id);
                }
            }
            if !changed {
                break;
            }
        }
    }

    /// Extract the lowest-cost representation for `root` with safe parenthesization.
    fn extract(&self, root: EClassId) -> (String, u8) {
        let mut best: BTreeMap<EClassId, (usize, String, u8)> = BTreeMap::new();
        for _ in 0..self.classes.len().min(32) {
            let mut updated = false;
            for class_id in 0..self.classes.len() {
                if self.parents[class_id] != class_id {
                    continue;
                }
                for node in &self.classes[class_id] {
                    if let Some((cost, text, prec)) = self.render_node(node, &best) {
                        let better = best.get(&class_id).is_none_or(|(c, t, _)| (cost, text.len()) < (*c, t.len()));
                        if better {
                            best.insert(class_id, (cost, text, prec));
                            updated = true;
                        }
                    }
                }
            }
            if !updated {
                break;
            }
        }
        best.get(&self.find(root)).map(|(_, s, p)| (s.clone(), *p)).unwrap_or_default()
    }

    fn render_node(&self, node: &ENode, best: &BTreeMap<EClassId, (usize, String, u8)>) -> Option<(usize, String, u8)> {
        let get = |id: EClassId| best.get(&self.find(id));
        let wrap = |text: &str, prec: u8, min_prec: u8| -> String { if prec < min_prec { format!("({text})") } else { text.to_string() } };
        match node {
            ENode::Opaque { text, prec, .. } => Some((10 + text.len(), text.clone(), *prec)),
            ENode::Bool(b) => Some((2, if *b { "true" } else { "false" }.to_string(), 18)),
            ENode::Null => Some((4, "null".to_string(), 18)),
            ENode::Undef => Some((9, "undefined".to_string(), 18)),
            ENode::Num(s) | ENode::Str(s) => Some((s.len() + 1, s.clone(), 18)),
            ENode::Not(a) => {
                let (c, s, p) = get(*a)?;
                Some((c + 2, format!("!{}", wrap(s, *p, 14)), 14))
            }
            ENode::UnaryPlus(a) => {
                let (c, s, p) = get(*a)?;
                Some((c + 5, format!("+{}", wrap(s, *p, 14)), 14))
            }
            ENode::Void(a) => {
                let (c, s, p) = get(*a)?;
                Some((c + 12, format!("void {}", wrap(s, *p, 14)), 14))
            }
            ENode::StrictEq(a, b) => {
                let ((ca, sa, pa), (cb, sb, pb)) = (get(*a)?, get(*b)?);
                Some((ca + cb + 16, format!("{} === {}", wrap(sa, *pa, 10), wrap(sb, *pb, 11)), 10))
            }
            ENode::StrictNeq(a, b) => {
                let ((ca, sa, pa), (cb, sb, pb)) = (get(*a)?, get(*b)?);
                Some((ca + cb + 16, format!("{} !== {}", wrap(sa, *pa, 10), wrap(sb, *pb, 11)), 10))
            }
            ENode::LooseEq(a, b) => {
                let ((ca, sa, pa), (cb, sb, pb)) = (get(*a)?, get(*b)?);
                Some((ca + cb + 17, format!("{} == {}", wrap(sa, *pa, 10), wrap(sb, *pb, 11)), 10))
            }
            ENode::LooseNeq(a, b) => {
                let ((ca, sa, pa), (cb, sb, pb)) = (get(*a)?, get(*b)?);
                Some((ca + cb + 17, format!("{} != {}", wrap(sa, *pa, 10), wrap(sb, *pb, 11)), 10))
            }
            ENode::Lt(a, b) => {
                let ((ca, sa, pa), (cb, sb, pb)) = (get(*a)?, get(*b)?);
                Some((ca + cb + 8, format!("{} < {}", wrap(sa, *pa, 11), wrap(sb, *pb, 12)), 11))
            }
            ENode::Gt(a, b) => {
                let ((ca, sa, pa), (cb, sb, pb)) = (get(*a)?, get(*b)?);
                Some((ca + cb + 8, format!("{} > {}", wrap(sa, *pa, 11), wrap(sb, *pb, 12)), 11))
            }
            ENode::Ge(a, b) => {
                let ((ca, sa, pa), (cb, sb, pb)) = (get(*a)?, get(*b)?);
                Some((ca + cb + 8, format!("{} >= {}", wrap(sa, *pa, 11), wrap(sb, *pb, 12)), 11))
            }
            ENode::Le(a, b) => {
                let ((ca, sa, pa), (cb, sb, pb)) = (get(*a)?, get(*b)?);
                Some((ca + cb + 8, format!("{} <= {}", wrap(sa, *pa, 11), wrap(sb, *pb, 12)), 11))
            }
            ENode::And(a, b) => {
                let ((ca, sa, pa), (cb, sb, pb)) = (get(*a)?, get(*b)?);
                Some((ca + cb + 8, format!("{} && {}", wrap(sa, *pa, 6), wrap(sb, *pb, 7)), 6))
            }
            ENode::Or(a, b) => {
                let ((ca, sa, pa), (cb, sb, pb)) = (get(*a)?, get(*b)?);
                Some((ca + cb + 8, format!("{} || {}", wrap(sa, *pa, 5), wrap(sb, *pb, 6)), 5))
            }
            ENode::Coalesce(a, b) => {
                let ((ca, sa, pa), (cb, sb, pb)) = (get(*a)?, get(*b)?);
                // `??` cannot mix unparenthesized with `&&` or `||`.
                let min_p = 7;
                Some((ca + cb + 4, format!("{} ?? {}", wrap(sa, *pa, min_p), wrap(sb, *pb, min_p)), 5))
            }
            ENode::Cond(c, t, e) => {
                let ((cc, sc, pc), (ct, st, pt), (ce, se, pe)) = (get(*c)?, get(*t)?, get(*e)?);
                Some((cc + ct + ce + 14, format!("{} ? {} : {}", wrap(sc, *pc, 5), wrap(st, *pt, 4), wrap(se, *pe, 4)), 4))
            }
            ENode::Member { obj, prop, optional } => {
                let (c, s, p) = get(*obj)?;
                let op = if *optional { "?." } else { "." };
                let bonus = if *optional { 3 } else { 2 };
                Some((c + prop.len() + bonus, format!("{}{op}{prop}", wrap(s, *p, 16)), 16))
            }
            ENode::Index { obj, idx, optional } => {
                let ((co, so, po), (ci, si, _)) = (get(*obj)?, get(*idx)?);
                let op = if *optional { "?.[" } else { "[" };
                Some((co + ci + 4, format!("{}{op}{si}]", wrap(so, *po, 16)), 16))
            }
            ENode::Call { callee, args } => {
                let base_cost =
                    if matches!(callee.as_str(), "Number.isNaN" | "Number.isFinite" | "Object.is") { 2 } else { callee.len() + 3 };
                let mut total = base_cost;
                let mut rendered = Vec::with_capacity(args.len());
                for &a in args {
                    let (c, s, _) = get(a)?;
                    total += c;
                    rendered.push(s.as_str());
                }
                Some((total, format!("{callee}({})", rendered.join(", ")), 16))
            }
            ENode::Method { recv, method, optional, args } => {
                let (cr, sr, pr) = get(*recv)?;
                let mut total = cr + method.len() + if *optional { 4 } else { 3 };
                let mut rendered = Vec::with_capacity(args.len());
                for &a in args {
                    let (c, s, _) = get(a)?;
                    total += c;
                    rendered.push(s.as_str());
                }
                let op = if *optional { "?." } else { "." };
                Some((total, format!("{}{op}{method}({})", wrap(sr, *pr, 16), rendered.join(", ")), 16))
            }
            ENode::SpreadArray(a) => {
                let (c, s, _) = get(*a)?;
                Some((c + 5, format!("[...{s}]"), 18))
            }
            ENode::TemplateSingle(a) => {
                let (c, s, _) = get(*a)?;
                Some((c + 9, format!("`${{{s}}}`"), 18))
            }
        }
    }
}

const TAG_BOOL: u8 = 1;
const TAG_NUMBER: u8 = 2;
const TAG_STRING: u8 = 3;

fn ty_tag_code(tag: TyTag) -> Option<u8> {
    match tag {
        TyTag::Bool => Some(TAG_BOOL),
        TyTag::Number => Some(TAG_NUMBER),
        TyTag::String => Some(TAG_STRING),
        _ => None,
    }
}

/// Bounded local e-graph expression simplifier (capped at `MAX_EGRAPH_NODES = 64`).
/// Returns `Some(simplified)` only when the simplified expression differs from the original source.
pub fn egraph_simplify(file: &FileRewriteCx<'_>, start: u32, end: u32) -> Option<String> {
    with_semantic_nodes(file.path, file.text, |_prog, semantic| {
        let node = semantic.nodes().iter().find(|n| {
            let sp = n.kind().span();
            sp.start == start && sp.end == end && is_expr_kind(&n.kind())
        })?;
        egraph_simplify_kind(file, semantic, node.kind())
    })
    .flatten()
}

fn is_expr_kind(kind: &AstKind<'_>) -> bool {
    matches!(
        kind,
        AstKind::BooleanLiteral(_)
            | AstKind::NullLiteral(_)
            | AstKind::NumericLiteral(_)
            | AstKind::StringLiteral(_)
            | AstKind::IdentifierReference(_)
            | AstKind::UnaryExpression(_)
            | AstKind::BinaryExpression(_)
            | AstKind::LogicalExpression(_)
            | AstKind::ConditionalExpression(_)
            | AstKind::StaticMemberExpression(_)
            | AstKind::ComputedMemberExpression(_)
            | AstKind::ChainExpression(_)
            | AstKind::CallExpression(_)
            | AstKind::NewExpression(_)
            | AstKind::ArrayExpression(_)
            | AstKind::ObjectExpression(_)
            | AstKind::TemplateLiteral(_)
            | AstKind::ParenthesizedExpression(_)
            | AstKind::AssignmentExpression(_)
            | AstKind::ArrowFunctionExpression(_)
    )
}

fn egraph_simplify_kind(file: &FileRewriteCx<'_>, semantic: &Semantic<'_>, kind: AstKind<'_>) -> Option<String> {
    let mut eg = EGraph::new(MAX_EGRAPH_NODES);
    let root = lower_kind_to_egraph(&mut eg, file, semantic, kind)?;
    eg.saturate();
    let (simplified, _) = eg.extract(root);
    let original = kind.span().source_text(file.text).trim();
    (!simplified.is_empty() && simplified != original).then_some(simplified)
}

fn lower_kind_to_egraph(eg: &mut EGraph, file: &FileRewriteCx<'_>, semantic: &Semantic<'_>, kind: AstKind<'_>) -> Option<EClassId> {
    let span = kind.span();
    let oracle = file.facts.oracle_types.get(&(span.start, span.end));
    match kind {
        AstKind::BooleanLiteral(b) => eg.add(ENode::Bool(b.value)),
        AstKind::NullLiteral(_) => eg.add(ENode::Null),
        AstKind::IdentifierReference(id) if id.name == "undefined" => eg.add(ENode::Undef),
        AstKind::NumericLiteral(n) => eg.add(ENode::Num(n.span.source_text(file.text).to_string())),
        AstKind::StringLiteral(s) => eg.add(ENode::Str(s.span.source_text(file.text).to_string())),
        AstKind::UnaryExpression(u) => match u.operator {
            UnaryOperator::LogicalNot => {
                let a = lower_to_egraph(eg, file, semantic, &u.argument)?;
                eg.add(ENode::Not(a))
            }
            UnaryOperator::UnaryPlus => {
                let a = lower_to_egraph(eg, file, semantic, &u.argument)?;
                eg.add(ENode::UnaryPlus(a))
            }
            UnaryOperator::UnaryNegation => {
                let raw = u.span.source_text(file.text).trim();
                if raw == "-1" || raw == "-0" { eg.add(ENode::Num(raw.to_string())) } else { lower_opaque_span(eg, file, span, oracle, 14) }
            }
            UnaryOperator::Void => {
                let a = lower_to_egraph(eg, file, semantic, &u.argument)?;
                eg.add(ENode::Void(a))
            }
            _ => lower_opaque_span(eg, file, span, oracle, 14),
        },
        AstKind::BinaryExpression(b) => {
            let l = lower_to_egraph(eg, file, semantic, &b.left)?;
            let r = lower_to_egraph(eg, file, semantic, &b.right)?;
            let node = match b.operator {
                BinaryOperator::StrictEquality => ENode::StrictEq(l, r),
                BinaryOperator::StrictInequality => ENode::StrictNeq(l, r),
                BinaryOperator::Equality => ENode::LooseEq(l, r),
                BinaryOperator::Inequality => ENode::LooseNeq(l, r),
                BinaryOperator::LessThan => ENode::Lt(l, r),
                BinaryOperator::GreaterThan => ENode::Gt(l, r),
                BinaryOperator::GreaterEqualThan => ENode::Ge(l, r),
                BinaryOperator::LessEqualThan => ENode::Le(l, r),
                _ => return lower_opaque_span(eg, file, span, oracle, 12),
            };
            eg.add(node)
        }
        AstKind::LogicalExpression(l) => {
            let a = lower_to_egraph(eg, file, semantic, &l.left)?;
            let b = lower_to_egraph(eg, file, semantic, &l.right)?;
            let node = match l.operator {
                LogicalOperator::And => ENode::And(a, b),
                LogicalOperator::Or => ENode::Or(a, b),
                LogicalOperator::Coalesce => ENode::Coalesce(a, b),
            };
            eg.add(node)
        }
        AstKind::ConditionalExpression(c) => {
            let cond = lower_to_egraph(eg, file, semantic, &c.test)?;
            let t = lower_to_egraph(eg, file, semantic, &c.consequent)?;
            let e = lower_to_egraph(eg, file, semantic, &c.alternate)?;
            eg.add(ENode::Cond(cond, t, e))
        }
        AstKind::StaticMemberExpression(m) => {
            let obj = lower_to_egraph(eg, file, semantic, &m.object)?;
            eg.add(ENode::Member { obj, prop: m.property.name.to_string(), optional: m.optional })
        }
        AstKind::ComputedMemberExpression(m) => {
            let obj = lower_to_egraph(eg, file, semantic, &m.object)?;
            let idx = lower_to_egraph(eg, file, semantic, &m.expression)?;
            eg.add(ENode::Index { obj, idx, optional: m.optional })
        }
        AstKind::ChainExpression(c) => match &c.expression {
            ChainElement::StaticMemberExpression(m) => {
                let obj = lower_to_egraph(eg, file, semantic, &m.object)?;
                eg.add(ENode::Member { obj, prop: m.property.name.to_string(), optional: m.optional })
            }
            ChainElement::ComputedMemberExpression(m) => {
                let obj = lower_to_egraph(eg, file, semantic, &m.object)?;
                let idx = lower_to_egraph(eg, file, semantic, &m.expression)?;
                eg.add(ENode::Index { obj, idx, optional: m.optional })
            }
            ChainElement::CallExpression(call) => lower_call_to_egraph(eg, file, semantic, call, oracle),
            _ => lower_opaque_span(eg, file, span, oracle, 16),
        },
        AstKind::CallExpression(call) => lower_call_to_egraph(eg, file, semantic, call, oracle),
        AstKind::ArrayExpression(arr) if arr.elements.len() == 1 => {
            if let ArrayExpressionElement::SpreadElement(s) = &arr.elements[0] {
                let a = lower_to_egraph(eg, file, semantic, &s.argument)?;
                eg.add(ENode::SpreadArray(a))
            } else {
                lower_opaque_span(eg, file, span, oracle, 18)
            }
        }
        AstKind::TemplateLiteral(t) if t.expressions.len() == 1 && t.quasis.iter().all(|q| q.value.raw.is_empty()) => {
            let a = lower_to_egraph(eg, file, semantic, &t.expressions[0])?;
            eg.add(ENode::TemplateSingle(a))
        }
        AstKind::ParenthesizedExpression(p) => lower_to_egraph(eg, file, semantic, &p.expression),
        _ => lower_opaque_span(eg, file, span, oracle, 10),
    }
}

fn lower_opaque_span(
    eg: &mut EGraph,
    file: &FileRewriteCx<'_>,
    span: OxcSpan,
    oracle: Option<&crate::model::OracleType>,
    prec: u8,
) -> Option<EClassId> {
    let text = span.source_text(file.text).trim().to_string();
    let (tag, non_null, is_bool) = oracle_props(oracle);
    eg.add(ENode::Opaque { text, tag, non_null, is_bool, prec })
}

fn lower_to_egraph(eg: &mut EGraph, file: &FileRewriteCx<'_>, semantic: &Semantic<'_>, expr: &Expression<'_>) -> Option<EClassId> {
    let inner = expr.get_inner_expression();
    let span = inner.span();
    let oracle = file.facts.oracle_types.get(&(span.start, span.end));
    match inner {
        Expression::BooleanLiteral(b) => eg.add(ENode::Bool(b.value)),
        Expression::NullLiteral(_) => eg.add(ENode::Null),
        Expression::Identifier(id) if id.name == "undefined" => eg.add(ENode::Undef),
        Expression::NumericLiteral(n) => eg.add(ENode::Num(n.span.source_text(file.text).to_string())),
        Expression::StringLiteral(s) => eg.add(ENode::Str(s.span.source_text(file.text).to_string())),
        Expression::UnaryExpression(u) => match u.operator {
            UnaryOperator::LogicalNot => {
                let a = lower_to_egraph(eg, file, semantic, &u.argument)?;
                eg.add(ENode::Not(a))
            }
            UnaryOperator::UnaryPlus => {
                let a = lower_to_egraph(eg, file, semantic, &u.argument)?;
                eg.add(ENode::UnaryPlus(a))
            }
            UnaryOperator::UnaryNegation => {
                let raw = u.span.source_text(file.text).trim();
                if raw == "-1" || raw == "-0" {
                    eg.add(ENode::Num(raw.to_string()))
                } else {
                    lower_opaque(eg, file, semantic, inner, oracle, 14)
                }
            }
            UnaryOperator::Void => {
                let a = lower_to_egraph(eg, file, semantic, &u.argument)?;
                eg.add(ENode::Void(a))
            }
            _ => lower_opaque(eg, file, semantic, inner, oracle, 14),
        },
        Expression::BinaryExpression(b) => {
            let l = lower_to_egraph(eg, file, semantic, &b.left)?;
            let r = lower_to_egraph(eg, file, semantic, &b.right)?;
            let node = match b.operator {
                BinaryOperator::StrictEquality => ENode::StrictEq(l, r),
                BinaryOperator::StrictInequality => ENode::StrictNeq(l, r),
                BinaryOperator::Equality => ENode::LooseEq(l, r),
                BinaryOperator::Inequality => ENode::LooseNeq(l, r),
                BinaryOperator::LessThan => ENode::Lt(l, r),
                BinaryOperator::GreaterThan => ENode::Gt(l, r),
                BinaryOperator::GreaterEqualThan => ENode::Ge(l, r),
                BinaryOperator::LessEqualThan => ENode::Le(l, r),
                _ => return lower_opaque(eg, file, semantic, inner, oracle, 12),
            };
            eg.add(node)
        }
        Expression::LogicalExpression(l) => {
            let a = lower_to_egraph(eg, file, semantic, &l.left)?;
            let b = lower_to_egraph(eg, file, semantic, &l.right)?;
            let node = match l.operator {
                LogicalOperator::And => ENode::And(a, b),
                LogicalOperator::Or => ENode::Or(a, b),
                LogicalOperator::Coalesce => ENode::Coalesce(a, b),
            };
            eg.add(node)
        }
        Expression::ConditionalExpression(c) => {
            let cond = lower_to_egraph(eg, file, semantic, &c.test)?;
            let t = lower_to_egraph(eg, file, semantic, &c.consequent)?;
            let e = lower_to_egraph(eg, file, semantic, &c.alternate)?;
            eg.add(ENode::Cond(cond, t, e))
        }
        Expression::StaticMemberExpression(m) => {
            let obj = lower_to_egraph(eg, file, semantic, &m.object)?;
            eg.add(ENode::Member { obj, prop: m.property.name.to_string(), optional: m.optional })
        }
        Expression::ComputedMemberExpression(m) => {
            let obj = lower_to_egraph(eg, file, semantic, &m.object)?;
            let idx = lower_to_egraph(eg, file, semantic, &m.expression)?;
            eg.add(ENode::Index { obj, idx, optional: m.optional })
        }
        Expression::ChainExpression(c) => match &c.expression {
            ChainElement::StaticMemberExpression(m) => {
                let obj = lower_to_egraph(eg, file, semantic, &m.object)?;
                eg.add(ENode::Member { obj, prop: m.property.name.to_string(), optional: m.optional })
            }
            ChainElement::ComputedMemberExpression(m) => {
                let obj = lower_to_egraph(eg, file, semantic, &m.object)?;
                let idx = lower_to_egraph(eg, file, semantic, &m.expression)?;
                eg.add(ENode::Index { obj, idx, optional: m.optional })
            }
            ChainElement::CallExpression(call) => lower_call_to_egraph(eg, file, semantic, call, oracle),
            _ => lower_opaque(eg, file, semantic, inner, oracle, 16),
        },
        Expression::CallExpression(call) => lower_call_to_egraph(eg, file, semantic, call, oracle),
        Expression::ArrayExpression(arr) if arr.elements.len() == 1 => {
            if let ArrayExpressionElement::SpreadElement(s) = &arr.elements[0] {
                let a = lower_to_egraph(eg, file, semantic, &s.argument)?;
                eg.add(ENode::SpreadArray(a))
            } else {
                lower_opaque(eg, file, semantic, inner, oracle, 18)
            }
        }
        Expression::TemplateLiteral(t) if t.expressions.len() == 1 && t.quasis.iter().all(|q| q.value.raw.is_empty()) => {
            let a = lower_to_egraph(eg, file, semantic, &t.expressions[0])?;
            eg.add(ENode::TemplateSingle(a))
        }
        _ => lower_opaque(eg, file, semantic, inner, oracle, expr_precedence(inner)),
    }
}

fn lower_call_to_egraph(
    eg: &mut EGraph,
    file: &FileRewriteCx<'_>,
    semantic: &Semantic<'_>,
    call: &CallExpression<'_>,
    oracle: Option<&crate::model::OracleType>,
) -> Option<EClassId> {
    let mut args = Vec::with_capacity(call.arguments.len());
    for a in &call.arguments {
        let Some(e) = a.as_expression() else {
            let text = call.span.source_text(file.text).trim().to_string();
            let (tag, non_null, is_bool) = oracle_props(oracle);
            return eg.add(ENode::Opaque { text, tag, non_null, is_bool, prec: 16 });
        };
        args.push(lower_to_egraph(eg, file, semantic, e)?);
    }
    match call.callee.get_inner_expression() {
        Expression::Identifier(id) => eg.add(ENode::Call { callee: id.name.to_string(), args }),
        Expression::StaticMemberExpression(m) => {
            let callee_text = m.span.source_text(file.text);
            if matches!(
                callee_text,
                "Array.from" | "Object.entries" | "Object.fromEntries" | "Number.isNaN" | "Number.isFinite" | "Object.is"
            ) {
                eg.add(ENode::Call { callee: callee_text.to_string(), args })
            } else {
                let recv = lower_to_egraph(eg, file, semantic, &m.object)?;
                eg.add(ENode::Method { recv, method: m.property.name.to_string(), optional: m.optional || call.optional, args })
            }
        }
        _ => {
            let text = call.span.source_text(file.text).trim().to_string();
            let (tag, non_null, is_bool) = oracle_props(oracle);
            eg.add(ENode::Opaque { text, tag, non_null, is_bool, prec: 16 })
        }
    }
}

fn lower_opaque(
    eg: &mut EGraph,
    file: &FileRewriteCx<'_>,
    semantic: &Semantic<'_>,
    expr: &Expression<'_>,
    oracle: Option<&crate::model::OracleType>,
    prec: u8,
) -> Option<EClassId> {
    let text = expr.span().source_text(file.text).trim().to_string();
    let (mut tag, mut non_null, mut is_bool) = oracle_props(oracle);
    if tag.is_none()
        && let Expression::Identifier(id) = expr.get_inner_expression()
        && let Some((dt, dnn, db)) = declared_ident_primitive(semantic, id)
    {
        tag = Some(dt);
        non_null |= dnn;
        is_bool |= db;
    }
    eg.add(ENode::Opaque { text, tag, non_null, is_bool, prec })
}

/// Inspect Oxc semantic binding annotation (`a: boolean`, `s: string`, `n: number`) when `oracle_types` has no entry.
fn declared_ident_primitive(semantic: &Semantic<'_>, id: &oxc_ast::ast::IdentifierReference<'_>) -> Option<(u8, bool, bool)> {
    let sym = id.reference_id.get().and_then(|r| semantic.scoping().get_reference(r).symbol_id())?;
    let decl = semantic.scoping().symbol_declaration(sym);
    let ts_ty = match semantic.nodes().kind(decl) {
        AstKind::FormalParameter(p) => p.type_annotation.as_ref().map(|a| &a.type_annotation),
        AstKind::VariableDeclarator(d) => d.type_annotation.as_ref().map(|a| &a.type_annotation),
        _ => None,
    }?;
    match ts_ty {
        TSType::TSBooleanKeyword(_) => Some((TAG_BOOL, true, true)),
        TSType::TSStringKeyword(_) => Some((TAG_STRING, true, false)),
        TSType::TSNumberKeyword(_) => Some((TAG_NUMBER, true, false)),
        _ => None,
    }
}

fn oracle_props(oracle: Option<&crate::model::OracleType>) -> (Option<u8>, bool, bool) {
    let Some(ev) = oracle else { return (None, false, false) };
    let tag = ty_tag_code(ev.tag);
    let non_null =
        !ev.is_any && !ev.is_unknown && ev.nullability == Nullability::NonNull && !matches!(ev.tag, TyTag::Null | TyTag::Undefined);
    let is_bool = !ev.is_any && !ev.is_unknown && ev.tag == TyTag::Bool && ev.nullability == Nullability::NonNull;
    (tag, non_null, is_bool)
}

fn expr_precedence(e: &Expression<'_>) -> u8 {
    match e {
        Expression::Identifier(_)
        | Expression::BooleanLiteral(_)
        | Expression::NumericLiteral(_)
        | Expression::StringLiteral(_)
        | Expression::NullLiteral(_)
        | Expression::BigIntLiteral(_)
        | Expression::RegExpLiteral(_)
        | Expression::TemplateLiteral(_)
        | Expression::ArrayExpression(_)
        | Expression::ObjectExpression(_)
        | Expression::ThisExpression(_)
        | Expression::ParenthesizedExpression(_) => 18,
        Expression::StaticMemberExpression(_)
        | Expression::ComputedMemberExpression(_)
        | Expression::CallExpression(_)
        | Expression::ChainExpression(_)
        | Expression::NewExpression(_) => 16,
        Expression::UpdateExpression(_) => 15,
        Expression::UnaryExpression(_) | Expression::AwaitExpression(_) => 14,
        Expression::BinaryExpression(b) => match b.operator {
            BinaryOperator::Exponential => 13,
            BinaryOperator::Multiplication | BinaryOperator::Division | BinaryOperator::Remainder => 12,
            BinaryOperator::Addition | BinaryOperator::Subtraction => 11,
            BinaryOperator::LessThan
            | BinaryOperator::LessEqualThan
            | BinaryOperator::GreaterThan
            | BinaryOperator::GreaterEqualThan
            | BinaryOperator::In
            | BinaryOperator::Instanceof => 10,
            BinaryOperator::Equality | BinaryOperator::Inequality | BinaryOperator::StrictEquality | BinaryOperator::StrictInequality => 9,
            BinaryOperator::BitwiseAnd => 8,
            BinaryOperator::BitwiseXOR => 7,
            BinaryOperator::BitwiseOR => 6,
            _ => 10,
        },
        Expression::LogicalExpression(l) => match l.operator {
            LogicalOperator::And => 6,
            LogicalOperator::Or | LogicalOperator::Coalesce => 5,
        },
        Expression::ConditionalExpression(_) => 4,
        Expression::AssignmentExpression(_) | Expression::ArrowFunctionExpression(_) => 3,
        Expression::SequenceExpression(_) => 1,
        _ => 10,
    }
}

// ============================================================================
// Part 2: Synthesis Context & Shared AST/Semantic Utilities
// ============================================================================

struct SynthCx<'f, 'a> {
    file: &'f FileRewriteCx<'f>,
    ctx: &'f ExprFileContext,
    program: &'a oxc_ast::ast::Program<'a>,
    semantic: &'a Semantic<'a>,
}

impl<'f, 'a> SynthCx<'f, 'a> {
    fn text(&self) -> &'f str {
        self.file.text
    }

    fn file_id(&self) -> FileId {
        self.file.file
    }

    fn nl(&self) -> &'static str {
        newline(self.text())
    }

    fn slice(&self, span: OxcSpan) -> &'f str {
        self.text().get(span.start as usize..span.end as usize).unwrap_or("")
    }

    fn oracle_at(&self, start: u32, end: u32) -> Option<&crate::model::OracleType> {
        self.file.facts.oracle_types.get(&(start, end))
    }

    fn node_at(&self, start: u32, end: u32) -> Option<NodeId> {
        // Prefer exact match, else tightest containing node.
        let mut exact = None;
        let mut best: Option<(u32, NodeId)> = None;
        for n in self.semantic.nodes().iter() {
            let sp = n.kind().span();
            if sp.start == start && sp.end == end {
                exact = Some(n.id());
                break;
            }
            if sp.start <= start && end <= sp.end {
                let len = sp.end - sp.start;
                if best.is_none_or(|(bl, _)| len <= bl) {
                    best = Some((len, n.id()));
                }
            }
        }
        exact.or_else(|| best.map(|(_, id)| id))
    }

    fn find_kind(&self, start: u32, end: u32, pred: impl Fn(&AstKind<'a>) -> bool) -> Option<NodeId> {
        let mut exact = None;
        let mut best: Option<(u32, NodeId)> = None;
        for n in self.semantic.nodes().iter() {
            if !pred(&n.kind()) {
                continue;
            }
            let sp = n.kind().span();
            if sp.start == start && sp.end == end {
                exact = Some(n.id());
                break;
            }
            if sp.start <= start && end <= sp.end {
                let len = sp.end - sp.start;
                if best.is_none_or(|(bl, _)| len <= bl) {
                    best = Some((len, n.id()));
                }
            }
        }
        exact.or_else(|| best.map(|(_, id)| id))
    }

    fn parent(&self, id: NodeId) -> Option<(NodeId, AstKind<'a>)> {
        let p = self.semantic.nodes().parent_node(id);
        (p.id() != id).then(|| (p.id(), p.kind()))
    }

    fn enclosing_statement(&self, id: NodeId) -> Option<(NodeId, OxcSpan)> {
        let mut cur = id;
        loop {
            let kind = self.semantic.nodes().kind(cur);
            if kind.is_statement() {
                return Some((cur, kind.span()));
            }
            let p = self.semantic.nodes().parent_node(cur);
            if p.id() == cur {
                return None;
            }
            cur = p.id();
        }
    }

    fn enclosing_function_node(&self, id: NodeId) -> Option<NodeId> {
        self.semantic
            .nodes()
            .ancestors(id)
            .skip(1)
            .find_map(|n| matches!(n.kind(), AstKind::Function(_) | AstKind::ArrowFunctionExpression(_)).then_some(n.id()))
    }

    fn enclosing_loop(&self, id: NodeId) -> Option<(NodeId, OxcSpan)> {
        for n in self.semantic.nodes().ancestors(id).skip(1) {
            match n.kind() {
                AstKind::Function(_) | AstKind::ArrowFunctionExpression(_) => return None,
                AstKind::ForStatement(s) => return Some((n.id(), s.span)),
                AstKind::ForInStatement(s) => return Some((n.id(), s.span)),
                AstKind::ForOfStatement(s) => return Some((n.id(), s.span)),
                AstKind::WhileStatement(s) => return Some((n.id(), s.span)),
                AstKind::DoWhileStatement(s) => return Some((n.id(), s.span)),
                _ => {}
            }
        }
        None
    }

    fn fn_summary_at(&self, span: OxcSpan) -> Option<&FnSummaryInfo> {
        self.ctx.functions.iter().find(|f| f.start == span.start && f.end == span.end)
    }

    /// True when `span` contains no side effects (combining Oxc AST with `Program.summaries` pure calls).
    fn is_pure_span(&self, span: OxcSpan) -> bool {
        for n in self.semantic.nodes().iter() {
            let sp = n.kind().span();
            if sp.start < span.start || sp.end > span.end {
                continue;
            }
            match n.kind() {
                AstKind::AssignmentExpression(_)
                | AstKind::UpdateExpression(_)
                | AstKind::AwaitExpression(_)
                | AstKind::YieldExpression(_)
                | AstKind::ImportExpression(_)
                | AstKind::TaggedTemplateExpression(_) => return false,
                AstKind::UnaryExpression(u) if u.operator == UnaryOperator::Delete => return false,
                AstKind::NewExpression(ne) => {
                    let ok = matches!(
                        ne.callee.get_inner_expression(),
                        Expression::Identifier(id) if matches!(id.name.as_str(), "RegExp" | "Set" | "Map" | "Date" | "URL")
                    );
                    if !ok {
                        return false;
                    }
                }
                AstKind::CallExpression(_)
                    if !self.ctx.pure_call_spans.contains(&(sp.start, sp.end)) && !self.is_known_pure_builtin_call(n.kind()) =>
                {
                    return false;
                }
                _ => {}
            }
        }
        true
    }

    fn is_known_pure_builtin_call(&self, kind: AstKind<'a>) -> bool {
        let AstKind::CallExpression(call) = kind else { return false };
        match call.callee.get_inner_expression() {
            Expression::Identifier(id) => matches!(id.name.as_str(), "String" | "Number" | "Boolean" | "Symbol"),
            Expression::StaticMemberExpression(m) => {
                matches!(
                    m.property.name.as_str(),
                    "trim"
                        | "toLowerCase"
                        | "toUpperCase"
                        | "slice"
                        | "substring"
                        | "startsWith"
                        | "endsWith"
                        | "includes"
                        | "indexOf"
                        | "lastIndexOf"
                        | "split"
                        | "join"
                        | "concat"
                        | "isNaN"
                        | "isFinite"
                        | "isArray"
                        | "keys"
                        | "values"
                        | "entries"
                        | "from"
                        | "is"
                )
            }
            _ => false,
        }
    }

    /// True when `span` contains nothing that can throw (Oxc AST + `Program.summaries` `Throws::Never`).
    fn cannot_throw_span(&self, span: OxcSpan) -> bool {
        for n in self.semantic.nodes().iter() {
            let sp = n.kind().span();
            if sp.start < span.start || sp.end > span.end {
                continue;
            }
            match n.kind() {
                AstKind::ThrowStatement(_)
                | AstKind::AwaitExpression(_)
                | AstKind::ImportExpression(_)
                | AstKind::YieldExpression(_)
                | AstKind::ForOfStatement(_)
                | AstKind::ForInStatement(_)
                | AstKind::NewExpression(_)
                | AstKind::TaggedTemplateExpression(_) => return false,
                AstKind::CallExpression(_) if !self.ctx.non_throwing_call_spans.contains(&(sp.start, sp.end)) => {
                    return false;
                }
                _ => {}
            }
        }
        true
    }

    fn used_idents(&self) -> BTreeSet<String> {
        self.semantic.scoping().symbol_ids().map(|s| self.semantic.scoping().symbol_name(s).to_string()).collect()
    }

    /// Build a validated `RewriteCandidate` checking non-overlap and 0 Oxc parse diagnostics.
    fn make_candidate(
        &self,
        strategy: &'static str,
        step: String,
        mut edits: Vec<(u32, u32, String)>,
        text: Option<String>,
        cascading: bool,
    ) -> Option<RewriteCandidate> {
        if edits.is_empty() {
            return None;
        }
        edits.sort_by_key(|(s, e, _)| (*s, *e));
        for pair in edits.windows(2) {
            if pair[0].1 > pair[1].0 {
                return None;
            }
        }
        let borrowed: Vec<(u32, u32, &str)> = edits.iter().map(|(s, e, t)| (*s, *e, t.as_str())).collect();
        if !valid_after_edits(self.file.path, self.text(), &borrowed) {
            return None;
        }
        let file = self.file_id();
        Some(RewriteCandidate {
            strategy,
            step,
            edits: edits.into_iter().map(|(start, end, text)| TextReplacement { file, start, end, text }).collect(),
            text,
            cascading,
        })
    }

    fn single_edit(&self, strategy: &'static str, step: String, start: u32, end: u32, replacement: String) -> Option<RewriteCandidate> {
        let preview = (replacement.len() <= 160).then(|| replacement.clone());
        self.make_candidate(strategy, step, vec![(start, end, replacement)], preview, false)
    }

    fn delete_stmt(&self, strategy: &'static str, step: String, start: u32, end: u32) -> Option<RewriteCandidate> {
        let (ds, de) = statement_deletion_bounds(self.text(), start as usize, end as usize);
        self.make_candidate(strategy, step, vec![(ds as u32, de as u32, String::new())], None, false)
    }

    /// Dispatch one finding to its semantic synthesizer.
    fn synthesize_one(&self, f: &ExprFinding<'_>) -> Vec<RewriteCandidate> {
        match f.rule {
            // --- Part A.1: High-frequency Vike + Telefunc hits ---
            "single-use-alias" => self.fix_single_use_alias(f).into_iter().collect(),
            "hoist-regex" => self.fix_hoist_regex(f).into_iter().collect(),
            "hoistable-inner-function" => self.fix_hoistable_inner_function(f).into_iter().collect(),
            "optional-chain-opportunity" => self.fix_optional_chain_opportunity(f).into_iter().collect(),
            "confusing-void-expression" => self.fix_confusing_void_expression(f),
            "nullish-default-opportunity" => self.fix_nullish_default_opportunity(f).into_iter().collect(),
            "redundant-boolean-comparison" => self.fix_redundant_boolean_comparison(f).into_iter().collect(),
            "boolean-naming" => self.fix_boolean_naming(f).into_iter().collect(),
            "loose-equality" => self.fix_loose_equality(f).into_iter().collect(),
            "nested-ternary" => self.fix_nested_ternary(f).into_iter().collect(),
            "early-let-mutation" => self.fix_early_let_mutation(f).into_iter().collect(),
            "else-after-exit" => self.fix_else_after_exit(f).into_iter().collect(),
            "repeated-literal" => self.fix_repeated_literal(f).into_iter().collect(),
            "unnecessary-template-expression" => self.fix_unnecessary_template_expr(f).into_iter().collect(),
            "throw-non-error" => self.fix_throw_non_error(f).into_iter().collect(),
            "for-in-array" => self.fix_for_in_array(f).into_iter().collect(),
            "map-without-return" => self.fix_map_without_return(f).into_iter().collect(),
            "manual-starts-ends-with" => self.fix_manual_starts_ends_with(f).into_iter().collect(),
            "duplicate-object-or-class-member" => self.fix_duplicate_member(f).into_iter().collect(),
            "index-membership" => self.fix_index_membership(f).into_iter().collect(),
            "meaningless-void" => self.fix_meaningless_void(f).into_iter().collect(),
            // --- Part A.2: P1/P2/P3/P4 S1 correctness & performance ---
            "ai-artifact-leak" => self.fix_ai_artifact_leak(f).into_iter().collect(),
            "array-callback-extra-args" => self.fix_array_callback_extra_args(f).into_iter().collect(),
            "array-delete" => self.fix_array_delete(f).into_iter().collect(),
            "array-fill-shared-reference" => self.fix_array_fill_shared_reference(f).into_iter().collect(),
            "bad-bitwise-or-xor-power" => self.fix_bad_bitwise_or_xor_power(f).into_iter().collect(),
            "broken-date-or-buffer-api" => self.fix_broken_date_or_buffer_api(f),
            "broken-sort-comparator" => self.fix_broken_sort_comparator(f).into_iter().collect(),
            "concurrent-snapshot-without-local-context" => self.fix_concurrent_snapshot(f).into_iter().collect(),
            "constant-binary-expression" => self.fix_constant_binary_expression(f),
            "debugger-statement" => self.fix_debugger_statement(f).into_iter().collect(),
            "duplicate-case" => self.fix_duplicate_case(f).into_iter().collect(),
            "duplicate-jsx-prop" => self.fix_duplicate_jsx_prop(f).into_iter().collect(),
            "focused-test" => self.fix_focused_test(f).into_iter().collect(),
            "identical-operands" => self.fix_identical_operands(f).into_iter().collect(),
            "ignored-pure-return" => self.fix_ignored_pure_return(f),
            "impossible-length-check" => self.fix_impossible_length_check(f),
            "invalid-dom-event-usage" => self.fix_invalid_dom_event_usage(f).into_iter().collect(),
            "invalid-nan-or-neg-zero-check" => self.fix_invalid_nan_or_neg_zero(f).into_iter().collect(),
            "leaked-jsx-render-value" => self.fix_leaked_jsx_render_value(f),
            "misrefactored-assign-op" => self.fix_misrefactored_assign_op(f),
            "non-global-regex-in-all-method" => self.fix_non_global_regex_in_all_method(f).into_iter().collect(),
            "self-assignment" => self.fix_self_assignment(f).into_iter().collect(),
            "trojan-bidi-or-invisible-char" => self.fix_trojan_bidi(f).into_iter().collect(),
            "unexpected-multiline-call" => self.fix_unexpected_multiline_call(f).into_iter().collect(),
            "unsafe-negation" => self.fix_unsafe_negation(f).into_iter().collect(),
            "var-closure-in-loop" => self.fix_var_closure_in_loop(f).into_iter().collect(),
            "void-dom-element-with-children" => self.fix_void_dom_element_with_children(f).into_iter().collect(),
            "accumulating-spread-in-loop" => self.fix_accumulating_spread_in_loop(f).into_iter().collect(),
            "array-index-as-jsx-key" => self.fix_array_index_as_jsx_key(f).into_iter().collect(),
            "boxed-primitive-wrapper" => self.fix_boxed_primitive_wrapper(f).into_iter().collect(),
            "coercing-global-isnan-isfinite" => self.fix_coercing_global_isnan_isfinite(f).into_iter().collect(),
            "const-enum-hazard" => self.fix_const_enum_hazard(f).into_iter().collect(),
            "deprecated-js-construct" => self.fix_deprecated_js_construct(f).into_iter().collect(),
            "error-enumeration-loss" => self.fix_error_enumeration_loss(f).into_iter().collect(),
            "falsy-caught-value" => self.fix_falsy_caught_value(f).into_iter().collect(),
            "generator-without-yield" => self.fix_generator_without_yield(f).into_iter().collect(),
            "json-roundtrip-clone" => self.fix_json_roundtrip_clone(f).into_iter().collect(),
            "lossy-json-stringify" => self.fix_lossy_json_stringify(f).into_iter().collect(),
            "missing-jsx-key" => self.fix_missing_jsx_key(f).into_iter().collect(),
            "object-to-string" => self.fix_object_to_string(f).into_iter().collect(),
            "sparse-array-hole" => self.fix_sparse_array_hole(f).into_iter().collect(),
            "stateful-regex-lastindex" => self.fix_stateful_regex_lastindex(f),
            "template-curly-in-string" => self.fix_template_curly_in_string(f).into_iter().collect(),
            "unsorted-array-sort" => self.fix_unsorted_array_sort(f).into_iter().collect(),
            "dead-overwrite-before-read" => self.fix_dead_overwrite_before_read(f).into_iter().collect(),
            "explicit-undefined-override" => self.fix_explicit_undefined_override(f).into_iter().collect(),
            "hot-path-allocation" => self.fix_hot_path_allocation(f).into_iter().collect(),
            "local-symbol-key" => self.fix_local_symbol_key(f).into_iter().collect(),
            "lossy-split-index" => self.fix_lossy_split_index(f).into_iter().collect(),
            "meaningful-falsy-conflation" => self.fix_meaningful_falsy_conflation(f).into_iter().collect(),
            "prefix-containment-without-boundary" => self.fix_prefix_containment_without_boundary(f).into_iter().collect(),
            "side-effect-ternary" => self.fix_side_effect_ternary(f).into_iter().collect(),
            "unnecessary-type-conversion" => self.fix_unnecessary_type_conversion(f).into_iter().collect(),
            "identity-mapper" => self.fix_identity_mapper(f),
            "rethrow-only-catch" => self.fix_rethrow_only_catch(f).into_iter().collect(),
            "roundtrip-conversion" => {
                self.fix_egraph_expr(f, "egraph-roundtrip-conversion", "collapse roundtrip conversion").into_iter().collect()
            }
            "unnecessary-qualifier" => self.fix_unnecessary_qualifier(f).into_iter().collect(),
            "unthrowing-try" => self.fix_unthrowing_try(f).into_iter().collect(),
            // --- Part B: S2:PruneLocal (16 rules) ---
            "unnecessary-condition" => self.fix_unnecessary_condition(f),
            "unused-binding" => self.fix_unused_binding(f).into_iter().collect(),
            "import-alias" => self.fix_import_alias(f).into_iter().collect(),
            "zombie-branch" => self.fix_zombie_branch(f).into_iter().collect(),
            "identical-branches" => self.fix_identical_branches(f).into_iter().collect(),
            "unused-expression-statement" => self.fix_unused_expression_statement(f).into_iter().collect(),
            "unused-parameter" => self.fix_unused_parameter(f),
            "stale-parameter-doc" => self.fix_stale_parameter_doc(f).into_iter().collect(),
            "unreachable-code" => self.fix_unreachable_code(f).into_iter().collect(),
            "repeated-condition" => self.fix_repeated_condition(f).into_iter().collect(),
            "single-iteration-loop" => self.fix_single_iteration_loop(f).into_iter().collect(),
            "stale-comment-reference" => self.fix_stale_comment_reference(f).into_iter().collect(),
            "defensive-fallback-chain" => self.fix_defensive_fallback_chain(f),
            "empty-control-block" => self.fix_empty_control_block(f).into_iter().collect(),
            "unused-private-class-member" => self.fix_unused_private_class_member(f).into_iter().collect(),
            "unused-suppression" => self.fix_unused_suppression(f).into_iter().collect(),
            // --- Part C: Newly registered mined rules ---
            "node-engine-unsupported-api" => filter_overlapping(self.mined_n02_node_engine_api(), f.start, f.end),
            "spread-concat-then-iterate" => filter_overlapping(self.mined_n07_spread_concat_filter(), f.start, f.end),
            "repeated-branch-subexpression" => filter_overlapping(self.mined_n12_branch_cse(), f.start, f.end),
            "date-utc-two-digit-year" => filter_overlapping(self.mined_n13_date_utc_year_guard(), f.start, f.end),
            "defensive-optional-chain-after-assert" => filter_overlapping(self.mined_n16_opt_chain_after_assert(), f.start, f.end),
            _ => Vec::new(),
        }
    }

    // ========================================================================
    // Part A.1: High-Frequency Vike + Telefunc S1 Rules
    // ========================================================================

    /// `single-use-alias`: inline `const x = expr; return x;` (or general pure/adjacent single-use `const`).
    fn fix_single_use_alias(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let decl_id = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::VariableDeclaration(_)))?;
        let AstKind::VariableDeclaration(decl) = self.semantic.nodes().kind(decl_id) else { return None };
        if decl.kind != VariableDeclarationKind::Const || decl.declarations.len() != 1 {
            return None;
        }
        let declarator = &decl.declarations[0];
        if declarator.type_annotation.is_some() {
            return None;
        }
        let BindingPattern::BindingIdentifier(id) = &declarator.id else { return None };
        let init = declarator.init.as_ref()?;
        let sym = id.symbol_id.get()?;
        let refs: Vec<_> = self.semantic.scoping().get_resolved_references(sym).collect();
        if refs.len() != 1 || !refs[0].is_read() || refs[0].is_write() {
            return None;
        }
        let use_node = refs[0].node_id();
        let use_span = self.semantic.nodes().kind(use_node).span();
        if use_span.start <= decl.span.end {
            return None;
        }
        // Check either immediately adjacent (`const x = expr; return x;`) or pure with zero intervening writes/awaits/calls.
        let adjacent = self.text()[decl.span.end as usize..use_span.start as usize]
            .trim()
            .trim_start_matches(';')
            .trim()
            .strip_prefix("return")
            .is_some_and(|rest| rest.trim().is_empty());
        if !adjacent {
            if !self.is_pure_span(init.span()) {
                return None;
            }
            let between = OxcSpan::new(decl.span.end, use_span.start);
            if !self.is_pure_span(between) {
                return None;
            }
        }
        let init_text = self.slice(init.span()).trim();
        // Safe parenthesization based on parent context of the reference.
        let need_parens = self.parent(use_node).is_some_and(|(_, pk)| match pk {
            AstKind::ReturnStatement(_) => false,
            AstKind::StaticMemberExpression(_) | AstKind::ComputedMemberExpression(_) | AstKind::CallExpression(_) => {
                expr_precedence(init.get_inner_expression()) < 16
            }
            AstKind::UnaryExpression(_) => expr_precedence(init.get_inner_expression()) < 14,
            AstKind::BinaryExpression(_) | AstKind::LogicalExpression(_) => expr_precedence(init.get_inner_expression()) < 12,
            AstKind::ObjectProperty(p) if p.shorthand => false,
            _ => matches!(init.get_inner_expression(), Expression::SequenceExpression(_) | Expression::ObjectExpression(_)),
        });
        let replacement = if self.parent(use_node).is_some_and(|(_, pk)| matches!(pk, AstKind::ObjectProperty(p) if p.shorthand)) {
            format!("{}: {}", id.name, init_text)
        } else if need_parens {
            format!("({init_text})")
        } else {
            init_text.to_string()
        };
        let (ds, de) = statement_deletion_bounds(self.text(), decl.span.start as usize, decl.span.end as usize);
        let step = format!("inline single-use `{}` into its only read", id.name);
        self.make_candidate(
            "inline-single-use-alias",
            step,
            vec![(ds as u32, de as u32, String::new()), (use_span.start, use_span.end, replacement)],
            None,
            false,
        )
    }

    /// `hoist-regex`: hoist stateless regex literal or `new RegExp(...)` to module-scope `const`.
    fn fix_hoist_regex(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::RegExpLiteral(_) | AstKind::NewExpression(_)))?;
        let span = self.semantic.nodes().kind(node).span();
        if let AstKind::RegExpLiteral(re) = self.semantic.nodes().kind(node) {
            let flags = re.regex.flags.to_string();
            if flags.contains('g') || flags.contains('y') {
                return None;
            }
        }
        let raw = self.slice(span).trim();
        let base = derive_regex_const_name(raw);
        let name = fresh_ident(&self.used_idents(), self.text(), &base);
        let insert = header_insert_offset(self.text()) as u32;
        let nl = self.nl();
        let semi = if self.text().contains(";\n") { ";" } else { "" };
        let hoisted = format!("const {name} = {raw}{semi}{nl}");
        let step = format!("hoist constant regex `{raw}` to module-level `{name}`");
        self.make_candidate("hoist-regex", step, vec![(insert, insert, hoisted), (span.start, span.end, name)], None, false)
    }

    /// `hoistable-inner-function`: hoist zero-capture inner function declaration to module scope.
    fn fix_hoistable_inner_function(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let fn_node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::Function(_)))?;
        let AstKind::Function(func) = self.semantic.nodes().kind(fn_node) else { return None };
        let id = func.id.as_ref()?;
        let sym = id.symbol_id.get()?;
        let old_name = id.name.as_str();
        // Verify zero captures (never hoist if it touches `this`, `arguments`, or outer non-root local).
        let scope = func.scope_id.get()?;
        let scoping = self.semantic.scoping();
        for n in self.semantic.nodes().iter() {
            if !func.span.contains_inclusive(n.kind().span()) {
                continue;
            }
            match n.kind() {
                AstKind::ThisExpression(_) => return None,
                AstKind::IdentifierReference(r) => {
                    if r.name == "arguments" {
                        return None;
                    }
                    if let Some(s) = r.reference_id.get().and_then(|rid| scoping.get_reference(rid).symbol_id()) {
                        let decl_scope = scoping.symbol_scope_id(s);
                        if decl_scope != scoping.root_scope_id() && !scoping.scope_ancestors(decl_scope).any(|sc| sc == scope) {
                            return None;
                        }
                    }
                }
                _ => {}
            }
        }
        // Check if `old_name` collides at module scope.
        let top_collision = scoping
            .symbol_ids()
            .any(|s| s != sym && scoping.symbol_scope_id(s) == scoping.root_scope_id() && scoping.symbol_name(s) == old_name);
        let new_name = if top_collision { fresh_ident(&self.used_idents(), self.text(), old_name) } else { old_name.to_string() };
        let fn_raw = dedent_block(self.slice(func.span), line_indent(self.text(), func.span.start as usize));
        let hoisted_body = if new_name != old_name {
            let rel_start = (id.span.start - func.span.start) as usize;
            let rel_end = (id.span.end - func.span.start) as usize;
            let orig = self.slice(func.span);
            let renamed = format!("{}{new_name}{}", &orig[..rel_start], &orig[rel_end..]);
            dedent_block(&renamed, line_indent(self.text(), func.span.start as usize))
        } else {
            fn_raw
        };
        let insert = header_insert_offset(self.text()) as u32;
        let nl = self.nl();
        let (ds, de) = statement_deletion_bounds(self.text(), func.span.start as usize, func.span.end as usize);
        let mut edits = vec![(insert, insert, format!("{hoisted_body}{nl}{nl}")), (ds as u32, de as u32, String::new())];
        if new_name != old_name {
            for r in scoping.get_resolved_references(sym) {
                let sp = self.semantic.nodes().kind(r.node_id()).span();
                if sp.end <= ds as u32 || sp.start >= de as u32 {
                    edits.push((sp.start, sp.end, new_name.clone()));
                }
            }
        }
        let step = format!("hoist zero-capture inner function `{old_name}` to module scope");
        self.make_candidate("hoist-inner-function", step, edits, None, false)
    }

    /// `optional-chain-opportunity`: `a && a.b && a.b.c` -> `a?.b?.c`, `a != null && a.b` -> `a?.b`.
    fn fix_optional_chain_opportunity(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::LogicalExpression(_) | AstKind::ConditionalExpression(_)))?;
        let kind = self.semantic.nodes().kind(node);
        let span = kind.span();
        if let Some(simplified) = self.rewrite_optional_chain_kind(kind).or_else(|| egraph_simplify_kind(self.file, self.semantic, kind)) {
            return self.single_edit("optional-chain", format!("use optional chaining `{simplified}`"), span.start, span.end, simplified);
        }
        None
    }

    fn rewrite_optional_chain_kind(&self, kind: AstKind<'a>) -> Option<String> {
        match kind {
            AstKind::LogicalExpression(l) if l.operator == LogicalOperator::And => {
                let mut parts = Vec::new();
                collect_and_chain(&l.left, &mut parts);
                collect_and_chain(&l.right, &mut parts);
                if parts.len() < 2 {
                    return None;
                }
                let mut current = strip_non_null_guard(self.text(), parts[0])?.to_string();
                let mut chain = current.clone();
                for &part in &parts[1..] {
                    let raw = self.slice(part.span()).trim();
                    let next_raw = strip_non_null_guard(self.text(), part).unwrap_or(raw);
                    if let Some(tail) = next_raw.strip_prefix(&current) {
                        if tail.starts_with('.') {
                            chain.push('?');
                            chain.push_str(tail);
                            current = next_raw.to_string();
                            continue;
                        } else if tail.starts_with('[') || tail.starts_with('(') {
                            chain.push_str("?.");
                            chain.push_str(tail);
                            current = next_raw.to_string();
                            continue;
                        }
                    }
                    return None;
                }
                (chain != self.slice(l.span).trim()).then_some(chain)
            }
            AstKind::ConditionalExpression(c) => {
                let guard = strip_non_null_guard(self.text(), &c.test)?;
                let alt_undef = matches!(c.alternate.get_inner_expression(), Expression::Identifier(id) if id.name == "undefined");
                if !alt_undef {
                    return None;
                }
                let cons = self.slice(c.consequent.span()).trim();
                let tail = cons.strip_prefix(guard)?;
                if tail.starts_with('.') {
                    Some(format!("{guard}?{tail}"))
                } else if tail.starts_with('[') || tail.starts_with('(') {
                    Some(format!("{guard}?.{tail}"))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// `confusing-void-expression`: `return voidFn()` -> tournament (`voidFn();\nreturn` and `return void voidFn()`), or `() => voidFn()` -> `() => { voidFn() }`.
    fn fix_confusing_void_expression(&self, f: &ExprFinding<'_>) -> Vec<RewriteCandidate> {
        let mut out = Vec::new();
        let Some(node) = self.node_at(f.start, f.end) else { return out };
        let span = self.semantic.nodes().kind(node).span();
        let expr_text = self.slice(span).trim();
        let nl = self.nl();
        if let Some((parent_id, parent_kind)) = self.parent(node) {
            match parent_kind {
                AstKind::ReturnStatement(ret) => {
                    let indent = line_indent(self.text(), ret.span.start as usize);
                    let semi = if self.slice(ret.span).trim_end().ends_with(';') { ";" } else { "" };
                    let replacement = format!("{expr_text}{semi}{nl}{indent}return{semi}");
                    if let Some(c) = self.single_edit(
                        "split-void-return",
                        "call void expression as its own statement before `return`".to_string(),
                        ret.span.start,
                        ret.span.end,
                        replacement,
                    ) {
                        out.push(c);
                    }
                }
                AstKind::ArrowFunctionExpression(arrow) if arrow.body.as_expression().is_some() => {
                    let replacement = format!("{{ {expr_text} }}");
                    if let Some(c) =
                        self.single_edit("wrap-void-arrow", "wrap void arrow body in braces".to_string(), span.start, span.end, replacement)
                    {
                        out.push(c);
                    }
                }
                AstKind::ExpressionStatement(_) => {
                    if let Some((fb_id, AstKind::FunctionBody(fb))) = self.parent(parent_id)
                        && let Some((_, AstKind::ArrowFunctionExpression(arrow))) = self.parent(fb_id)
                        && arrow.body.as_expression().is_some()
                    {
                        let replacement = format!("{{ {expr_text} }}");
                        if let Some(c) = self.single_edit(
                            "wrap-void-arrow",
                            "wrap void arrow body in braces".to_string(),
                            fb.span.start,
                            fb.span.end,
                            replacement,
                        ) {
                            out.push(c);
                        }
                    }
                }
                AstKind::VariableDeclarator(d) => {
                    if let Some((_, AstKind::VariableDeclaration(vd))) = self.parent(parent_id)
                        && vd.declarations.len() == 1
                        && let Some(id) = d.id.get_binding_identifier()
                        && id.symbol_id.get().is_some_and(|s| self.semantic.scoping().get_resolved_references(s).count() == 0)
                    {
                        let semi = if self.slice(vd.span).trim_end().ends_with(';') { ";" } else { "" };
                        if let Some(c) = self.single_edit(
                            "drop-void-binding",
                            format!("call `{expr_text}` without binding its `void` return"),
                            vd.span.start,
                            vd.span.end,
                            format!("{expr_text}{semi}"),
                        ) {
                            out.push(c);
                        }
                    }
                }
                _ => {}
            }
        }
        out
    }

    /// `nullish-default-opportunity`: `a !== undefined ? a : b` / `a || b` -> `a ?? b`.
    fn fix_nullish_default_opportunity(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::LogicalExpression(_) | AstKind::ConditionalExpression(_)))?;
        let kind = self.semantic.nodes().kind(node);
        let span = kind.span();
        if let Some(simplified) = egraph_simplify_kind(self.file, self.semantic, kind) {
            return self.single_edit(
                "nullish-coalesce",
                format!("use nullish coalescing `{simplified}`"),
                span.start,
                span.end,
                simplified,
            );
        }
        match kind {
            AstKind::LogicalExpression(l) if l.operator == LogicalOperator::Or => {
                let left = self.slice(l.left.span()).trim();
                let right = self.slice(l.right.span()).trim();
                let left_s = if matches!(l.left.get_inner_expression(), Expression::LogicalExpression(il) if il.operator != LogicalOperator::Coalesce)
                {
                    format!("({left})")
                } else {
                    left.to_string()
                };
                let right_s = if matches!(l.right.get_inner_expression(), Expression::LogicalExpression(ir) if ir.operator != LogicalOperator::Coalesce)
                {
                    format!("({right})")
                } else {
                    right.to_string()
                };
                let repl = format!("{left_s} ?? {right_s}");
                self.single_edit("nullish-coalesce", format!("replace `||` with `??` (`{repl}`)"), span.start, span.end, repl)
            }
            AstKind::ConditionalExpression(c) => {
                let cons = self.slice(c.consequent.span()).trim();
                let alt = self.slice(c.alternate.span()).trim();
                if let Some(guarded) = strip_non_null_guard(self.text(), &c.test)
                    && guarded == cons
                {
                    let repl = format!("{cons} ?? {alt}");
                    return self.single_edit("nullish-coalesce", format!("use `{repl}`"), span.start, span.end, repl);
                }
                None
            }
            _ => None,
        }
    }

    fn fix_egraph_expr(&self, f: &ExprFinding<'_>, strategy: &'static str, step: &str) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, is_expr_kind)?;
        let kind = self.semantic.nodes().kind(node);
        let span = kind.span();
        let simplified = egraph_simplify_kind(self.file, self.semantic, kind)?;
        self.single_edit(strategy, format!("{step}: `{simplified}`"), span.start, span.end, simplified)
    }

    /// `redundant-boolean-comparison`: `x === true` -> `x`, `x === false` -> `!x`, `x !== true` -> `!x`, `x !== false` -> `x`.
    fn fix_redundant_boolean_comparison(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        if let Some(c) = self.fix_egraph_expr(f, "egraph-redundant-bool", "simplify redundant boolean comparison") {
            return Some(c);
        }
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::BinaryExpression(_)))?;
        let AstKind::BinaryExpression(b) = self.semantic.nodes().kind(node) else { return None };
        let is_eq = matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality);
        let is_neq = matches!(b.operator, BinaryOperator::StrictInequality | BinaryOperator::Inequality);
        if !is_eq && !is_neq {
            return None;
        }
        let (other, lit_val) = match (b.left.get_inner_expression(), b.right.get_inner_expression()) {
            (e, Expression::BooleanLiteral(bl)) => (e, bl.value),
            (Expression::BooleanLiteral(bl), e) => (e, bl.value),
            _ => return None,
        };
        let keep_positive = (is_eq && lit_val) || (is_neq && !lit_val);
        let repl = if keep_positive { self.slice(other.span()).trim().to_string() } else { negate_expr_text(self.text(), other) };
        self.single_edit(
            "egraph-redundant-bool",
            format!("simplify redundant boolean comparison to `{repl}`"),
            b.span.start,
            b.span.end,
            repl,
        )
    }

    /// `boolean-naming`: invert double-negative local/private boolean across declaration & all references in scope.
    fn fix_boolean_naming(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::VariableDeclarator(_) | AstKind::UnaryExpression(_)))?;
        let scoping = self.semantic.scoping();
        match self.semantic.nodes().kind(node) {
            AstKind::VariableDeclarator(d) => {
                let id = d.id.get_binding_identifier()?;
                let sym = id.symbol_id.get()?;
                if self.is_exported_symbol(sym) {
                    return None;
                }
                let positive = invert_negative_name(id.name.as_str())?;
                if scoping.symbol_ids().any(|s| s != sym && scoping.symbol_name(s) == positive) || contains_ident(self.text(), &positive) {
                    return None;
                }
                let init = d.init.as_ref()?;
                let inv_init = negate_expr_text(self.text(), init);
                let mut edits = vec![(id.span.start, id.span.end, positive.clone()), (init.span().start, init.span().end, inv_init)];
                for r in scoping.get_resolved_references(sym) {
                    if r.is_write() {
                        return None;
                    }
                    let r_id = r.node_id();
                    if let Some((_, AstKind::UnaryExpression(u))) = self.parent(r_id)
                        && u.operator == UnaryOperator::LogicalNot
                    {
                        edits.push((u.span.start, u.span.end, positive.clone()));
                    } else if let Some((_, AstKind::ObjectProperty(p))) = self.parent(r_id)
                        && p.shorthand
                    {
                        edits.push((p.span.start, p.span.end, format!("{}: !{positive}", id.name)));
                    } else {
                        let sp = self.semantic.nodes().kind(r_id).span();
                        edits.push((sp.start, sp.end, format!("!{positive}")));
                    }
                }
                let step = format!("rename `{}` to positive `{positive}` and flip references", id.name);
                self.make_candidate("invert-boolean-naming", step, edits, None, false)
            }
            AstKind::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
                let Expression::Identifier(id) = u.argument.get_inner_expression() else { return None };
                let sym = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id())?;
                if self.is_exported_symbol(sym) {
                    return None;
                }
                let decl_node = scoping.symbol_declaration(sym);
                let AstKind::VariableDeclarator(d) = self.semantic.nodes().kind(decl_node) else { return None };
                let init = d.init.as_ref()?;
                let positive = invert_negative_name(id.name.as_str())?;
                if scoping.symbol_ids().any(|s| s != sym && scoping.symbol_name(s) == positive) || contains_ident(self.text(), &positive) {
                    return None;
                }
                let decl_id = d.id.get_binding_identifier()?;
                let inv_init = negate_expr_text(self.text(), init);
                let mut edits =
                    vec![(decl_id.span.start, decl_id.span.end, positive.clone()), (init.span().start, init.span().end, inv_init)];
                for r in scoping.get_resolved_references(sym) {
                    if r.is_write() {
                        return None;
                    }
                    let r_id = r.node_id();
                    if let Some((_, AstKind::UnaryExpression(pu))) = self.parent(r_id)
                        && pu.operator == UnaryOperator::LogicalNot
                    {
                        edits.push((pu.span.start, pu.span.end, positive.clone()));
                    } else if let Some((_, AstKind::ObjectProperty(p))) = self.parent(r_id)
                        && p.shorthand
                    {
                        edits.push((p.span.start, p.span.end, format!("{}: !{positive}", id.name)));
                    } else {
                        let sp = self.semantic.nodes().kind(r_id).span();
                        edits.push((sp.start, sp.end, format!("!{positive}")));
                    }
                }
                let step = format!("rename `{}` to positive `{positive}` and simplify `!{}`", id.name, id.name);
                self.make_candidate("invert-boolean-naming", step, edits, None, false)
            }
            _ => None,
        }
    }

    fn is_exported_symbol(&self, sym: SymbolId) -> bool {
        let scoping = self.semantic.scoping();
        if scoping.symbol_scope_id(sym) != scoping.root_scope_id() {
            return false;
        }
        let decl = scoping.symbol_declaration(sym);
        for k in self.semantic.nodes().ancestor_kinds(decl) {
            match k {
                AstKind::ExportNamedDeclaration(_) | AstKind::ExportDefaultDeclaration(_) | AstKind::ExportDeclaration(_) => return true,
                AstKind::Function(_) | AstKind::ArrowFunctionExpression(_) | AstKind::Class(_) | AstKind::BlockStatement(_) => {
                    return false;
                }
                _ => {}
            }
        }
        false
    }

    /// `loose-equality`: `==` / `!=` -> `===` / `!==` (skipping `== null`/`!= null` unless `tsrs` proves non-nullable).
    fn fix_loose_equality(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::BinaryExpression(_)))?;
        let AstKind::BinaryExpression(b) = self.semantic.nodes().kind(node) else { return None };
        let strict = match b.operator {
            BinaryOperator::Equality => "===",
            BinaryOperator::Inequality => "!==",
            _ => return None,
        };
        let is_nullish = |e: &Expression| {
            matches!(e.get_inner_expression(), Expression::NullLiteral(_))
                || matches!(e.get_inner_expression(), Expression::Identifier(id) if id.name == "undefined")
        };
        if is_nullish(&b.left) || is_nullish(&b.right) {
            let other = if is_nullish(&b.left) { &b.right } else { &b.left };
            let ev = self.oracle_at(other.span().start, other.span().end)?;
            if ev.nullability != Nullability::NonNull {
                return None;
            }
        }
        let between = &self.text()[b.left.span().end as usize..b.right.span().start as usize];
        let op = b.operator.as_str();
        let rel = between.find(op)?;
        let op_start = b.left.span().end + rel as u32;
        let op_end = op_start + op.len() as u32;
        self.single_edit("strict-equality", format!("use strict `{strict}` instead of `{op}`"), op_start, op_end, strict.to_string())
    }

    /// `nested-ternary`: expand nested ternary into `if/else` return statements or extracted `const` binding.
    fn fix_nested_ternary(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let inner_id = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::ConditionalExpression(_)))?;
        let AstKind::ConditionalExpression(inner) = self.semantic.nodes().kind(inner_id) else { return None };
        let (stmt_id, stmt_span) = self.enclosing_statement(inner_id)?;
        let indent = line_indent(self.text(), stmt_span.start as usize);
        let nl = self.nl();
        let semi = if self.slice(stmt_span).trim_end().ends_with(';') { ";" } else { "" };
        // Case 1: `return c1 ? (c2 ? a : b) : d` -> `if (c1) { return c2 ? a : b; } return d;`
        if let AstKind::ReturnStatement(ret) = self.semantic.nodes().kind(stmt_id)
            && let Some(Expression::ConditionalExpression(outer)) = ret.argument.as_ref().map(Expression::get_inner_expression)
            && outer.span != inner.span
        {
            let test = self.slice(outer.test.span()).trim();
            let cons = self.slice(outer.consequent.span()).trim();
            let alt = self.slice(outer.alternate.span()).trim();
            let repl = format!("if ({test}) {{{nl}{indent}  return {cons}{semi}{nl}{indent}}}{nl}{indent}return {alt}{semi}");
            return self.single_edit(
                "expand-nested-ternary",
                "expand nested ternary into `if`/`return`".to_string(),
                ret.span.start,
                ret.span.end,
                repl,
            );
        }
        // Case 2: Expression-bodied arrow function `(a, b) => (c1 ? (c2 ? x : y) : z)` -> block body with `if`/`return`.
        for kind in self.semantic.nodes().ancestor_kinds(inner_id) {
            if let AstKind::ArrowFunctionExpression(arrow) = kind {
                if let Some(expr) = arrow.body.as_expression()
                    && let Expression::ConditionalExpression(outer) = expr.get_inner_expression()
                    && outer.span != inner.span
                {
                    let test = self.slice(outer.test.span()).trim();
                    let cons = self.slice(outer.consequent.span()).trim();
                    let alt = self.slice(outer.alternate.span()).trim();
                    let repl = format!(
                        "{{{nl}{indent}  if ({test}) {{{nl}{indent}    return {cons}{semi}{nl}{indent}  }}{nl}{indent}  return {alt}{semi}{nl}{indent}}}"
                    );
                    return self.single_edit(
                        "expand-nested-ternary",
                        "expand nested ternary arrow body into `if`/`return`".to_string(),
                        arrow.body.span().start,
                        arrow.body.span().end,
                        repl,
                    );
                }
                break;
            }
            if matches!(kind, AstKind::Function(_)) {
                break;
            }
        }
        // Case 3: Extract inner ternary into a `const` before the enclosing statement, ONLY if every
        // referenced binding is already in scope before `stmt_span.start` (never hoist inner params/locals!).
        let scoping = self.semantic.scoping();
        for node in self.semantic.nodes().iter() {
            let AstKind::IdentifierReference(id) = node.kind() else { continue };
            if !(inner.span.start <= id.span.start && id.span.end <= inner.span.end) {
                continue;
            }
            if let Some(sym) = id.reference_id.get().and_then(|r| scoping.get_reference(r).symbol_id()) {
                let decl_span = self.semantic.nodes().kind(scoping.symbol_declaration(sym)).span();
                if decl_span.start >= stmt_span.start {
                    return None;
                }
            }
        }
        let inner_text = self.slice(inner.span).trim();
        let var = fresh_ident(&self.used_idents(), self.text(), "branchValue");
        let insert_at = line_start(self.text(), stmt_span.start as usize) as u32;
        let decl = format!("{indent}const {var} = {inner_text}{semi}{nl}");
        // Also strip redundant surrounding parens around inner if present.
        let (rep_start, rep_end) = match self.parent(inner_id) {
            Some((_, AstKind::ParenthesizedExpression(p))) => (p.span.start, p.span.end),
            _ => (inner.span.start, inner.span.end),
        };
        self.make_candidate(
            "extract-nested-ternary",
            format!("extract nested ternary into `const {var}`"),
            vec![(insert_at, insert_at, decl), (rep_start, rep_end, var)],
            None,
            false,
        )
    }

    /// `early-let-mutation`: fold `let x; if (c) { x = a; } else { x = b; }` -> `const x = c ? a : b`.
    fn fix_early_let_mutation(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let decl_id = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::VariableDeclaration(_)))?;
        let AstKind::VariableDeclaration(decl) = self.semantic.nodes().kind(decl_id) else { return None };
        let [declarator] = decl.declarations.as_slice() else { return None };
        let id = declarator.id.get_binding_identifier()?;
        let name = id.name.as_str();
        // Find the immediately following `if` statement in the same block.
        let (_, parent_kind) = self.parent(decl_id)?;
        let stmts: &[Statement<'a>] = match parent_kind {
            AstKind::BlockStatement(b) => &b.body,
            AstKind::FunctionBody(b) => &b.statements,
            AstKind::Program(p) => &p.body,
            _ => return None,
        };
        let pos = stmts.iter().position(|s| s.span() == decl.span)?;
        let Statement::IfStatement(branch) = stmts.get(pos + 1)? else { return None };
        let otherwise = branch.alternate.as_ref()?;
        let then_expr = assigned_expr(&branch.consequent, name)?;
        let else_expr = assigned_expr(otherwise, name)?;
        let test = self.slice(branch.test.span()).trim();
        let then_s = self.slice(then_expr.span()).trim();
        let else_s = self.slice(else_expr.span()).trim();
        let ty_ann = declarator.type_annotation.as_ref().map(|t| self.slice(t.span)).unwrap_or("");
        let semi = if self.slice(decl.span).trim_end().ends_with(';') { ";" } else { "" };
        let repl = format!("const {name}{ty_ann} = {test} ? {then_s} : {else_s}{semi}");
        self.single_edit(
            "fold-early-let",
            format!("fold `let {name}` + `if/else` into `const {name} = ... ? ... : ...`"),
            decl.span.start,
            branch.span.end,
            repl,
        )
    }

    /// `else-after-exit`: unwrap redundant `else { ... }` after terminating `if`.
    fn fix_else_after_exit(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let if_id = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::IfStatement(_)))?;
        let AstKind::IfStatement(if_stmt) = self.semantic.nodes().kind(if_id) else { return None };
        let Some(Statement::BlockStatement(alt)) = &if_stmt.alternate else { return None };
        let indent = line_indent(self.text(), if_stmt.span.start as usize);
        let nl = self.nl();
        let inner = self.text().get(alt.span.start as usize + 1..alt.span.end as usize - 1)?;
        let dedented = reindent_block(inner, indent, nl);
        let cons_end = if_stmt.consequent.span().end;
        let repl = format!("{nl}{indent}{dedented}");
        self.single_edit(
            "unwrap-else-after-exit",
            "drop redundant `else` after exiting `if` branch".to_string(),
            cons_end,
            alt.span.end,
            repl,
        )
    }

    /// `repeated-literal`: hoist string literal repeated 5+ times to module `const`.
    fn fix_repeated_literal(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let lit_id = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::StringLiteral(_)))?;
        let AstKind::StringLiteral(lit) = self.semantic.nodes().kind(lit_id) else { return None };
        let raw = self.slice(lit.span);
        let value = lit.value.as_str()?;
        let base = screaming_snake(value, "LITERAL");
        let name = fresh_ident(&self.used_idents(), self.text(), &base);
        let insert = header_insert_offset(self.text()) as u32;
        let nl = self.nl();
        let semi = if self.text().contains(";\n") { ";" } else { "" };
        let mut edits = vec![(insert, insert, format!("const {name} = {raw}{semi}{nl}")), (lit.span.start, lit.span.end, name.clone())];
        for &(ws, we) in &f.witnesses {
            if ws != lit.span.start || we != lit.span.end {
                edits.push((ws, we, name.clone()));
            }
        }
        let step = format!("hoist repeated literal {raw} into module `const {name}`");
        self.make_candidate("hoist-repeated-literal", step, edits, None, false)
    }

    /// `unnecessary-template-expression`: `` `${str}` `` -> `str` or fold constant interpolation.
    fn fix_unnecessary_template_expr(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        if let Some(cand) = self.fix_egraph_expr(f, "unwrap-template-expr", "unwrap unnecessary template expression") {
            return Some(cand);
        }
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::TemplateLiteral(_)))?;
        let AstKind::TemplateLiteral(t) = self.semantic.nodes().kind(node) else { return None };
        if t.expressions.len() == 1 && t.quasis.iter().all(|q| q.value.raw.is_empty()) {
            let inner = self.slice(t.expressions[0].span()).trim().to_string();
            return self.single_edit("unwrap-template-expr", format!("replace template with `{inner}`"), t.span.start, t.span.end, inner);
        }
        // Fold string/number/boolean literal expression inside template `${'foo'}` -> `foo`
        let mut out = String::from("`");
        let mut changed = false;
        for (i, q) in t.quasis.iter().enumerate() {
            out.push_str(q.value.raw.as_str());
            if let Some(expr) = t.expressions.get(i) {
                match expr.get_inner_expression() {
                    Expression::StringLiteral(s) => {
                        if let Some(v) = s.value.as_str() {
                            out.push_str(&v.replace('`', "\\`").replace("${", "\\${"));
                            changed = true;
                        } else {
                            out.push_str(&format!("${{{}}}", self.slice(expr.span())));
                        }
                    }
                    Expression::NumericLiteral(n) => {
                        out.push_str(self.slice(n.span));
                        changed = true;
                    }
                    Expression::BooleanLiteral(b) => {
                        out.push_str(if b.value { "true" } else { "false" });
                        changed = true;
                    }
                    _ => out.push_str(&format!("${{{}}}", self.slice(expr.span()))),
                }
            }
        }
        out.push('`');
        changed
            .then(|| self.single_edit("fold-template-literal", format!("simplify template to {out}"), t.span.start, t.span.end, out))
            .flatten()
    }

    /// `throw-non-error`: `throw 'msg'` -> `throw new Error('msg')`.
    fn fix_throw_non_error(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::ThrowStatement(_)))?;
        let AstKind::ThrowStatement(t) = self.semantic.nodes().kind(node) else { return None };
        let arg = &t.argument;
        let raw = self.slice(arg.span()).trim();
        let is_str = matches!(arg.get_inner_expression(), Expression::StringLiteral(_) | Expression::TemplateLiteral(_))
            || self
                .oracle_at(arg.span().start, arg.span().end)
                .is_some_and(|ev| ev.tag == TyTag::String && ev.nullability == Nullability::NonNull);
        let wrapped = if is_str { format!("new Error({raw})") } else { format!("new Error(String({raw}))") };
        self.single_edit("wrap-throw-error", format!("throw `{wrapped}`"), arg.span().start, arg.span().end, wrapped)
    }

    /// `for-in-array`: rewrite `for (const i in arr)` -> `for (const item of arr)` or `for (let i = 0; i < arr.length; i++)`.
    fn fix_for_in_array(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::ForInStatement(_)))?;
        let AstKind::ForInStatement(fi) = self.semantic.nodes().kind(node) else { return None };
        let arr_text = self.slice(fi.right.span()).trim();
        let body_text = self.slice(fi.body.span());
        let var_name = match &fi.left {
            oxc_ast::ast::ForStatementLeft::VariableDeclaration(vd) => {
                vd.declarations.first().and_then(|d| d.id.get_binding_identifier()).map(|id| id.name.as_str())
            }
            oxc_ast::ast::ForStatementLeft::AssignmentTargetIdentifier(id) => Some(id.name.as_str()),
            _ => None,
        }?;
        let idx_expr = format!("{arr_text}[{var_name}]");
        // Check if body only references `var_name` inside `arr[var_name]`.
        let total_mentions = count_ident_occurrences(body_text, var_name);
        let indexed_mentions = body_text.matches(&idx_expr).count();
        if total_mentions > 0 && total_mentions == indexed_mentions {
            let item_name = fresh_ident(&self.used_idents(), self.text(), "item");
            let new_body = body_text.replace(&idx_expr, &item_name);
            let repl = format!("for (const {item_name} of {arr_text}) {new_body}");
            return self.single_edit(
                "for-in-to-for-of",
                format!("replace `for..in` with `for (const {item_name} of {arr_text})`"),
                fi.span.start,
                fi.span.end,
                repl,
            );
        }
        let repl = format!("for (let {var_name} = 0; {var_name} < {arr_text}.length; {var_name}++) {body_text}");
        self.single_edit(
            "for-in-to-index-loop",
            "replace `for..in` on array with indexed `for` loop".to_string(),
            fi.span.start,
            fi.span.end,
            repl,
        )
    }

    /// `map-without-return`: discarded `xs.map(fn)` -> `xs.forEach(fn)`.
    fn fix_map_without_return(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::CallExpression(_)))?;
        let AstKind::CallExpression(call) = self.semantic.nodes().kind(node) else { return None };
        let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return None };
        if m.property.name != "map" || !matches!(self.parent(node), Some((_, AstKind::ExpressionStatement(_)))) {
            return None;
        }
        self.single_edit(
            "map-to-foreach",
            "replace discarded `.map(...)` with `.forEach(...)`".to_string(),
            m.property.span.start,
            m.property.span.end,
            "forEach".to_string(),
        )
    }

    /// `manual-starts-ends-with`: `s.slice(0, k) === p`, `s.indexOf(p) === 0`, `/^p/.test(s)` -> `s.startsWith(p)` / `.endsWith(p)`.
    fn fix_manual_starts_ends_with(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        if let Some(cand) = self.fix_egraph_expr(f, "manual-starts-ends-with", "use `.startsWith()`/`.endsWith()`") {
            return Some(cand);
        }
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::BinaryExpression(_) | AstKind::CallExpression(_)))?;
        match self.semantic.nodes().kind(node) {
            AstKind::CallExpression(call) => {
                // `/^foo/.test(s)` or `/foo$/.test(s)`
                let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return None };
                if m.property.name != "test" || call.arguments.len() != 1 {
                    return None;
                }
                let Expression::RegExpLiteral(re) = m.object.get_inner_expression() else { return None };
                if !re.regex.flags.is_empty() {
                    return None;
                }
                let pat = re.regex.pattern.text.as_str();
                let arg = self.slice(call.arguments[0].span()).trim();
                if let Some(lit) = pat.strip_prefix('^')
                    && is_plain_regex_literal(lit)
                {
                    let repl = format!("{arg}.startsWith({})", quote_js_string(lit));
                    return self.single_edit("regex-to-starts-with", format!("use `{repl}`"), call.span.start, call.span.end, repl);
                }
                if let Some(lit) = pat.strip_suffix('$')
                    && is_plain_regex_literal(lit)
                {
                    let repl = format!("{arg}.endsWith({})", quote_js_string(lit));
                    return self.single_edit("regex-to-ends-with", format!("use `{repl}`"), call.span.start, call.span.end, repl);
                }
                None
            }
            AstKind::BinaryExpression(b) if b.operator.is_equality() => {
                let negated = matches!(b.operator, BinaryOperator::Inequality | BinaryOperator::StrictInequality);
                let prefix = if negated { "!" } else { "" };
                let (call_side, lit_side) = match (b.left.get_inner_expression(), b.right.get_inner_expression()) {
                    (Expression::CallExpression(c), other) => (c, other),
                    (other, Expression::CallExpression(c)) => (c, other),
                    _ => return None,
                };
                let Expression::StaticMemberExpression(m) = call_side.callee.get_inner_expression() else { return None };
                let recv = self.slice(m.object.span()).trim();
                let lit = self.slice(lit_side.span()).trim();
                if matches!(m.property.name.as_str(), "slice" | "substring") && !call_side.arguments.is_empty() {
                    let a0 = self.slice(call_side.arguments[0].span()).trim();
                    if a0 == "0" && call_side.arguments.len() == 2 {
                        let repl = format!("{prefix}{recv}.startsWith({lit})");
                        return self.single_edit("slice-to-starts-with", format!("use `{repl}`"), b.span.start, b.span.end, repl);
                    }
                    if a0.starts_with('-') && call_side.arguments.len() == 1 {
                        let repl = format!("{prefix}{recv}.endsWith({lit})");
                        return self.single_edit("slice-to-ends-with", format!("use `{repl}`"), b.span.start, b.span.end, repl);
                    }
                }
                None
            }
            _ => None,
        }
    }

    /// `duplicate-object-or-class-member`: delete shadowed earlier duplicate property (when pure) or class member.
    fn fix_duplicate_member(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        // Finding span is on the duplicate member; remove the shadowed earlier one if pure.
        let obj_or_cls = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::ObjectExpression(_) | AstKind::ClassBody(_)))?;
        match self.semantic.nodes().kind(obj_or_cls) {
            AstKind::ObjectExpression(obj) => {
                let dup = obj.properties.iter().find(|p| p.span().start <= f.start && f.end <= p.span().end)?;
                let dup_key = prop_key_of(dup)?;
                let earlier = obj.properties.iter().find(|p| p.span().end < dup.span().start && prop_key_of(p) == Some(dup_key))?;
                if let ObjectPropertyKind::ObjectProperty(op) = earlier
                    && !self.is_pure_span(op.value.span())
                {
                    return None;
                }
                let (ds, de) = comma_item_deletion_bounds(self.text(), earlier.span().start as usize, earlier.span().end as usize);
                self.single_edit(
                    "remove-duplicate-prop",
                    format!("remove shadowed earlier `{dup_key}` property"),
                    ds as u32,
                    de as u32,
                    String::new(),
                )
            }
            AstKind::ClassBody(body) => {
                let dup = body.body.iter().find(|m| m.span().start <= f.start && f.end <= m.span().end)?;
                let dup_key = class_el_key(dup)?;
                let earlier = body.body.iter().find(|m| m.span().end < dup.span().start && class_el_key(m) == Some(dup_key))?;
                self.delete_stmt(
                    "remove-duplicate-class-member",
                    format!("remove shadowed earlier `{dup_key}` member"),
                    earlier.span().start,
                    earlier.span().end,
                )
            }
            _ => None,
        }
    }

    /// `index-membership`: `xs.indexOf(x) !== -1` -> `xs.includes(x)`.
    fn fix_index_membership(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        self.fix_egraph_expr(f, "index-to-includes", "replace `indexOf` membership check with `.includes()`")
    }

    /// `meaningless-void`: strip `void` prefix on void-typed expression.
    fn fix_meaningless_void(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::UnaryExpression(u) if u.operator == UnaryOperator::Void))?;
        let AstKind::UnaryExpression(u) = self.semantic.nodes().kind(node) else { return None };
        let inner = self.slice(u.argument.span()).trim().to_string();
        self.single_edit("strip-meaningless-void", format!("remove redundant `void` on `{inner}`"), u.span.start, u.span.end, inner)
    }

    // ========================================================================
    // Part A.2: Remaining P1 / P2 / P3 / P4 S1 Rules
    // ========================================================================

    /// `ai-artifact-leak`: strip AI citation/tool markers in source file.
    fn fix_ai_artifact_leak(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let ls = line_start(self.text(), f.start as usize);
        let le = self.text()[ls..].find('\n').map_or(self.text().len(), |i| ls + i);
        let line = &self.text()[ls..le];
        let cleaned = strip_ai_artifact_marker(line)?;
        self.single_edit("strip-ai-artifact", "strip leaked AI citation marker".to_string(), ls as u32, le as u32, cleaned)
    }

    /// `array-callback-extra-args`: `xs.map(parseInt)` -> `xs.map((x) => parseInt(x, 10))`.
    fn fix_array_callback_extra_args(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::CallExpression(_)))?;
        let AstKind::CallExpression(call) = self.semantic.nodes().kind(node) else { return None };
        let cb = call.arguments.first()?;
        let cb_text = self.slice(cb.span()).trim();
        let param = fresh_ident(&self.used_idents(), self.text(), "x");
        let repl = if cb_text == "parseInt" || cb_text == "Number.parseInt" {
            format!("({param}) => {cb_text}({param}, 10)")
        } else {
            format!("({param}) => {cb_text}({param})")
        };
        self.single_edit(
            "wrap-array-callback",
            format!("wrap `{cb_text}` to avoid passing array index as extra arg"),
            cb.span().start,
            cb.span().end,
            repl,
        )
    }

    /// `array-delete`: `delete arr[i]` -> `arr.splice(i, 1)`.
    fn fix_array_delete(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::UnaryExpression(u) if u.operator == UnaryOperator::Delete))?;
        let AstKind::UnaryExpression(u) = self.semantic.nodes().kind(node) else { return None };
        let Expression::ComputedMemberExpression(m) = u.argument.get_inner_expression() else { return None };
        let arr = self.slice(m.object.span()).trim();
        let idx = self.slice(m.expression.span()).trim();
        let repl = format!("{arr}.splice({idx}, 1)");
        self.single_edit("array-delete-to-splice", format!("replace `delete {arr}[{idx}]` with `{repl}`"), u.span.start, u.span.end, repl)
    }

    /// `array-fill-shared-reference`: `new Array(n).fill([])` -> `Array.from({ length: n }, () => [])`.
    fn fix_array_fill_shared_reference(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::CallExpression(_)))?;
        let AstKind::CallExpression(call) = self.semantic.nodes().kind(node) else { return None };
        let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return None };
        if m.property.name != "fill" || call.arguments.len() != 1 {
            return None;
        }
        let arg = call.arguments[0].as_expression()?;
        let arg_raw = self.slice(arg.span()).trim();
        let body = if matches!(arg.get_inner_expression(), Expression::ObjectExpression(_)) {
            format!("({arg_raw})")
        } else {
            arg_raw.to_string()
        };
        let len_arg = match m.object.get_inner_expression() {
            Expression::NewExpression(ne) if ne.arguments.len() == 1 => self.slice(ne.arguments[0].span()).trim(),
            Expression::CallExpression(ce) if ce.arguments.len() == 1 => self.slice(ce.arguments[0].span()).trim(),
            _ => return None,
        };
        let repl = format!("Array.from({{ length: {len_arg} }}, () => {body})");
        self.single_edit("array-fill-to-from", format!("create fresh instances with `{repl}`"), call.span.start, call.span.end, repl)
    }

    /// `bad-bitwise-or-xor-power`: `2 ^ 8` -> `2 ** 8`, boolean `a | b` -> `a || b`, `a & b` -> `a && b`.
    fn fix_bad_bitwise_or_xor_power(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::BinaryExpression(_)))?;
        let AstKind::BinaryExpression(b) = self.semantic.nodes().kind(node) else { return None };
        let new_op = match b.operator {
            BinaryOperator::BitwiseXOR => "**",
            BinaryOperator::BitwiseOR => "||",
            BinaryOperator::BitwiseAnd => "&&",
            _ => return None,
        };
        let left = self.slice(b.left.span()).trim();
        let right = self.slice(b.right.span()).trim();
        let repl = format!("{left} {new_op} {right}");
        self.single_edit("fix-bitwise-op", format!("replace `{}` with `{new_op}`", b.operator.as_str()), b.span.start, b.span.end, repl)
    }

    /// `broken-date-or-buffer-api` (+ `N13` `Date.UTC` 2-digit year guard).
    fn fix_broken_date_or_buffer_api(&self, f: &ExprFinding<'_>) -> Vec<RewriteCandidate> {
        let mut out = Vec::new();
        let Some(node) = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::NewExpression(_) | AstKind::CallExpression(_))) else {
            return out;
        };
        if let AstKind::NewExpression(ne) = self.semantic.nodes().kind(node)
            && let Expression::Identifier(id) = ne.callee.get_inner_expression()
        {
            if id.name == "Buffer" && !ne.arguments.is_empty() {
                let args_text = ne.arguments.iter().map(|a| self.slice(a.span()).trim()).collect::<Vec<_>>().join(", ");
                let first = ne.arguments[0].as_expression().map(Expression::get_inner_expression);
                let is_num = matches!(first, Some(Expression::NumericLiteral(_)))
                    || self.oracle_at(ne.arguments[0].span().start, ne.arguments[0].span().end).is_some_and(|e| e.tag == TyTag::Number);
                let method = if is_num { "alloc" } else { "from" };
                let repl = format!("Buffer.{method}({args_text})");
                if let Some(c) = self.single_edit(
                    "buffer-api-modernize",
                    format!("replace `new Buffer` with `{repl}`"),
                    ne.span.start,
                    ne.span.end,
                    repl,
                ) {
                    out.push(c);
                }
            } else if id.name == "Date" && ne.arguments.len() >= 2 {
                // Check `new Date(year, 12, ...)` month 12 -> 11
                if let Some(Expression::NumericLiteral(m)) = ne.arguments[1].as_expression().map(Expression::get_inner_expression)
                    && (m.value - 12.0).abs() < f64::EPSILON
                    && let Some(c) = self.single_edit(
                        "date-zero-based-month",
                        "fix 0-based month `12` -> `11`".to_string(),
                        m.span.start,
                        m.span.end,
                        "11".to_string(),
                    )
                {
                    out.push(c);
                }
            } else if id.name == "Date"
                && ne.arguments.len() == 1
                && let Some(c) = self.guard_date_utc_call(ne)
            {
                out.push(c);
            }
        }
        out
    }

    /// `N13`: guard `new Date(Date.UTC(y, m, d, ...))` with `setUTCFullYear(y)` so years 0..99 are preserved.
    fn guard_date_utc_call(&self, ne: &oxc_ast::ast::NewExpression<'a>) -> Option<RewriteCandidate> {
        let arg = ne.arguments.first()?.as_expression()?.get_inner_expression();
        let Expression::CallExpression(utc) = arg else { return None };
        let Expression::StaticMemberExpression(m) = utc.callee.get_inner_expression() else { return None };
        if !matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name == "Date") || m.property.name != "UTC" {
            return None;
        }
        let year_arg = utc.arguments.first()?;
        if let Some(Expression::NumericLiteral(n)) = year_arg.as_expression().map(Expression::get_inner_expression)
            && n.value >= 100.0
        {
            return None;
        }
        let y = self.slice(year_arg.span()).trim();
        let raw = self.slice(ne.span).trim();
        let repl = format!("(() => {{ const d = {raw}; d.setUTCFullYear({y}); return d; }})()");
        self.single_edit(
            "n13-date-utc-two-digit-year-guard",
            "guard `Date.UTC` 2-digit years via `setUTCFullYear`".to_string(),
            ne.span.start,
            ne.span.end,
            repl,
        )
    }

    /// `broken-sort-comparator`: `xs.sort((a, b) => a > b)` -> `xs.sort((a, b) => (a > b ? 1 : a < b ? -1 : 0))`.
    fn fix_broken_sort_comparator(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let call_id = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::CallExpression(_)))?;
        let AstKind::CallExpression(call) = self.semantic.nodes().kind(call_id) else { return None };
        let arg = call.arguments.first()?.as_expression()?.get_inner_expression();
        let Expression::ArrowFunctionExpression(arrow) = arg else { return None };
        let body_expr = match &arrow.body {
            ArrowFunctionBody::FunctionBody(b) => match b.statements.as_slice() {
                [Statement::ReturnStatement(r)] => r.argument.as_ref()?,
                _ => return None,
            },
            other => other.as_expression()?,
        };
        let Expression::BinaryExpression(bin) = body_expr.get_inner_expression() else { return None };
        let l = self.slice(bin.left.span()).trim();
        let r = self.slice(bin.right.span()).trim();
        let repl = match bin.operator {
            BinaryOperator::GreaterThan | BinaryOperator::GreaterEqualThan => format!("({l} > {r} ? 1 : {l} < {r} ? -1 : 0)"),
            BinaryOperator::LessThan | BinaryOperator::LessEqualThan => format!("({l} < {r} ? 1 : {l} > {r} ? -1 : 0)"),
            _ => return None,
        };
        self.single_edit(
            "fix-sort-comparator",
            format!("return numeric ordering `{repl}` from sort comparator"),
            bin.span.start,
            bin.span.end,
            repl,
        )
    }

    /// `concurrent-snapshot-without-local-context`: destructure `{ expect }` in `test.concurrent` callback.
    fn fix_concurrent_snapshot(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.node_at(f.start, f.end)?;
        let fn_node = self.enclosing_function_node(node)?;
        let params_span = match self.semantic.nodes().kind(fn_node) {
            AstKind::ArrowFunctionExpression(a) if a.params.items.is_empty() => a.params.span,
            AstKind::Function(fn_) if fn_.params.items.is_empty() => fn_.params.span,
            _ => return None,
        };
        self.single_edit(
            "concurrent-local-expect",
            "destructure `{ expect }` from concurrent test context".to_string(),
            params_span.start,
            params_span.end,
            "({ expect })".to_string(),
        )
    }

    /// `constant-binary-expression`: tournament for `!a === null` (`!(a === null)` vs `false`) + `null ?? x` -> `x`.
    fn fix_constant_binary_expression(&self, f: &ExprFinding<'_>) -> Vec<RewriteCandidate> {
        let mut out = Vec::new();
        let Some(node) = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::BinaryExpression(_) | AstKind::LogicalExpression(_)))
        else {
            return out;
        };
        match self.semantic.nodes().kind(node) {
            AstKind::LogicalExpression(l) => {
                if let Some(s) = egraph_simplify_kind(self.file, self.semantic, AstKind::LogicalExpression(l))
                    && let Some(c) = self.single_edit(
                        "simplify-constant-logical",
                        format!("simplify constant expression to `{s}`"),
                        l.span.start,
                        l.span.end,
                        s,
                    )
                {
                    out.push(c);
                } else if l.operator == LogicalOperator::Coalesce {
                    let left = l.left.get_inner_expression();
                    let is_nullish =
                        matches!(left, Expression::NullLiteral(_)) || matches!(left, Expression::Identifier(id) if id.name == "undefined");
                    let keep = if is_nullish { self.slice(l.right.span()).trim() } else { self.slice(l.left.span()).trim() };
                    if let Some(c) = self.single_edit(
                        "simplify-constant-coalesce",
                        format!("simplify `??` to `{keep}`"),
                        l.span.start,
                        l.span.end,
                        keep.to_string(),
                    ) {
                        out.push(c);
                    }
                } else if l.operator == LogicalOperator::Or
                    && matches!(l.right.get_inner_expression(), Expression::BooleanLiteral(b) if b.value)
                {
                    if let Some(c) = self.single_edit(
                        "simplify-or-true",
                        "simplify `|| true` to `true`".to_string(),
                        l.span.start,
                        l.span.end,
                        "true".to_string(),
                    ) {
                        out.push(c);
                    }
                } else if l.operator == LogicalOperator::And
                    && matches!(l.right.get_inner_expression(), Expression::BooleanLiteral(b) if !b.value)
                    && let Some(c) = self.single_edit(
                        "simplify-and-false",
                        "simplify `&& false` to `false`".to_string(),
                        l.span.start,
                        l.span.end,
                        "false".to_string(),
                    )
                {
                    out.push(c);
                }
            }
            AstKind::BinaryExpression(b) => {
                // Tournament for `!a === null`: (1) fix precedence `!(a === null)`, (2) literal `false`/`true`.
                if let Expression::UnaryExpression(u) = b.left.get_inner_expression()
                    && u.operator == UnaryOperator::LogicalNot
                {
                    let inner = self.slice(u.argument.span()).trim();
                    let right = self.slice(b.right.span()).trim();
                    let fixed = format!("!({inner} {} {right})", b.operator.as_str());
                    if let Some(c) = self.single_edit(
                        "fix-negation-precedence",
                        format!("parenthesize negation as `{fixed}`"),
                        b.span.start,
                        b.span.end,
                        fixed,
                    ) {
                        out.push(c);
                    }
                }
                let lit = if matches!(b.operator, BinaryOperator::StrictEquality | BinaryOperator::Equality) { "false" } else { "true" };
                if let Some(c) = self.single_edit(
                    "fold-constant-equality",
                    format!("fold constant comparison to `{lit}`"),
                    b.span.start,
                    b.span.end,
                    lit.to_string(),
                ) {
                    out.push(c);
                }
            }
            _ => {}
        }
        out
    }

    /// `debugger-statement`: delete `debugger;` or `page.pause();`.
    fn fix_debugger_statement(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let (_, span) = self.enclosing_statement(self.node_at(f.start, f.end)?)?;
        self.delete_stmt("remove-debugger", "remove stray `debugger` / `page.pause()` statement".to_string(), span.start, span.end)
    }

    /// `duplicate-case`: remove unreachable duplicate `case` clause from `switch`.
    fn fix_duplicate_case(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::SwitchCase(_)))?;
        let span = self.semantic.nodes().kind(node).span();
        self.delete_stmt("remove-duplicate-case", "remove unreachable duplicate `switch` case".to_string(), span.start, span.end)
    }

    /// `duplicate-jsx-prop`: remove shadowed earlier duplicate JSX attribute.
    fn fix_duplicate_jsx_prop(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let el = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::JSXOpeningElement(_)))?;
        let AstKind::JSXOpeningElement(open) = self.semantic.nodes().kind(el) else { return None };
        let dup = open.attributes.iter().find(|a| a.span().start <= f.start && f.end <= a.span().end)?;
        let JSXAttributeItem::Attribute(dup_attr) = dup else { return None };
        let dup_name = jsx_attr_name(&dup_attr.name)?;
        let earlier = open.attributes.iter().find(|a| {
            a.span().end < dup.span().start && matches!(a, JSXAttributeItem::Attribute(at) if jsx_attr_name(&at.name) == Some(dup_name))
        })?;
        let mut ds = earlier.span().start as usize;
        while ds > 0 && self.text().as_bytes()[ds - 1] == b' ' {
            ds -= 1;
        }
        self.single_edit(
            "remove-duplicate-jsx-prop",
            format!("remove shadowed earlier `{dup_name}` prop"),
            ds as u32,
            earlier.span().end,
            String::new(),
        )
    }

    /// `focused-test`: strip `.only` from `it.only` / `test.only` / `describe.only`.
    fn fix_focused_test(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::StaticMemberExpression(_)))?;
        let AstKind::StaticMemberExpression(m) = self.semantic.nodes().kind(node) else { return None };
        if m.property.name != "only" {
            return None;
        }
        self.single_edit("strip-test-only", "remove `.only` from focused test".to_string(), m.object.span().end, m.span.end, String::new())
    }

    /// `identical-operands`: `x !== x` -> `Number.isNaN(x)`, `x - x` -> `0`, `x & x` -> `x`.
    fn fix_identical_operands(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::BinaryExpression(_)))?;
        let AstKind::BinaryExpression(b) = self.semantic.nodes().kind(node) else { return None };
        let left = self.slice(b.left.span()).trim();
        let repl = match b.operator {
            BinaryOperator::StrictInequality | BinaryOperator::Inequality => format!("Number.isNaN({left})"),
            BinaryOperator::StrictEquality | BinaryOperator::Equality => "true".to_string(),
            BinaryOperator::Subtraction | BinaryOperator::BitwiseXOR => "0".to_string(),
            BinaryOperator::BitwiseAnd | BinaryOperator::BitwiseOR => left.to_string(),
            _ => return None,
        };
        self.single_edit(
            "simplify-identical-operands",
            format!("replace identical-operand expression with `{repl}`"),
            b.span.start,
            b.span.end,
            repl,
        )
    }

    /// `ignored-pure-return`: tournament: (1) assign `s = s.trim()` when mutable `let`, (2) delete dead pure call.
    fn fix_ignored_pure_return(&self, f: &ExprFinding<'_>) -> Vec<RewriteCandidate> {
        let mut out = Vec::new();
        let Some(call_id) = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::CallExpression(_))) else {
            return out;
        };
        let Some((_, stmt_span)) = self.enclosing_statement(call_id) else { return out };
        if let AstKind::CallExpression(call) = self.semantic.nodes().kind(call_id)
            && let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
            && let Expression::Identifier(id) = m.object.get_inner_expression()
            && let Some(sym) = id.reference_id.get().and_then(|r| self.semantic.scoping().get_reference(r).symbol_id())
        {
            let decl = self.semantic.scoping().symbol_declaration(sym);
            let is_mutable_local = self
                .semantic
                .nodes()
                .ancestor_kinds(decl)
                .any(|k| matches!(k, AstKind::VariableDeclaration(vd) if vd.kind != VariableDeclarationKind::Const));
            if is_mutable_local {
                let call_text = self.slice(call.span).trim();
                let repl = format!("{} = {call_text}", id.name);
                if let Some(c) = self.single_edit(
                    "assign-pure-return",
                    format!("assign result back to `{}`", id.name),
                    call.span.start,
                    call.span.end,
                    repl,
                ) {
                    out.push(c);
                    return out;
                }
            }
        }
        if let Some(c) =
            self.delete_stmt("delete-ignored-pure-call", "delete ignored pure call statement".to_string(), stmt_span.start, stmt_span.end)
        {
            out.push(c);
        }
        out
    }

    /// `impossible-length-check`: `xs.length < 0` -> `false` (or `xs.length === 0`), `xs.length >= 0` -> `true` (or `xs.length > 0`).
    fn fix_impossible_length_check(&self, f: &ExprFinding<'_>) -> Vec<RewriteCandidate> {
        let mut out = Vec::new();
        let Some(node) = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::BinaryExpression(_))) else {
            return out;
        };
        let AstKind::BinaryExpression(b) = self.semantic.nodes().kind(node) else { return out };
        let always_false = f.message.contains("always false");
        let lit = if always_false { "false" } else { "true" };
        if let Some(c) = self.single_edit(
            "fold-impossible-length",
            format!("simplify impossible length check to `{lit}`"),
            b.span.start,
            b.span.end,
            lit.to_string(),
        ) {
            out.push(c);
        }
        out
    }

    /// `invalid-dom-event-usage`: capture `const currentTarget = event.currentTarget` before first `await`.
    fn fix_invalid_dom_event_usage(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::StaticMemberExpression(_)))?;
        let AstKind::StaticMemberExpression(m) = self.semantic.nodes().kind(node) else { return None };
        if m.property.name != "currentTarget" {
            return None;
        }
        let fn_node = self.enclosing_function_node(node)?;
        let body_stmts: &[Statement<'a>] = match self.semantic.nodes().kind(fn_node) {
            AstKind::Function(fn_) => &fn_.body.as_ref()?.statements,
            AstKind::ArrowFunctionExpression(a) => match &a.body {
                ArrowFunctionBody::FunctionBody(b) => &b.statements,
                _ => return None,
            },
            _ => return None,
        };
        let first_stmt = body_stmts.first()?;
        let ev_text = self.slice(m.object.span()).trim();
        let var = fresh_ident(&self.used_idents(), self.text(), "currentTarget");
        let indent = line_indent(self.text(), first_stmt.span().start as usize);
        let nl = self.nl();
        let semi = if self.text().contains(";\n") { ";" } else { "" };
        let insert_at = line_start(self.text(), first_stmt.span().start as usize) as u32;
        let decl = format!("{indent}const {var} = {ev_text}.currentTarget{semi}{nl}");
        self.make_candidate(
            "capture-current-target",
            format!("capture `{ev_text}.currentTarget` into `{var}` before `await`"),
            vec![(insert_at, insert_at, decl), (m.span.start, m.span.end, var)],
            None,
            false,
        )
    }

    /// `invalid-nan-or-neg-zero-check`: `x === NaN` -> `Number.isNaN(x)`, `x === -0` -> `Object.is(x, -0)`.
    fn fix_invalid_nan_or_neg_zero(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        if let Some(cand) = self.fix_egraph_expr(f, "fix-nan-or-neg-zero", "use `Number.isNaN`/`Object.is`") {
            return Some(cand);
        }
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::CallExpression(_) | AstKind::BinaryExpression(_)))?;
        if let AstKind::CallExpression(call) = self.semantic.nodes().kind(node)
            && let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
            && m.property.name == "indexOf"
        {
            let recv = self.slice(m.object.span()).trim();
            let repl = format!("{recv}.includes(NaN)");
            return self.single_edit(
                "indexof-nan-to-includes",
                format!("replace `indexOf(NaN)` with `{repl}`"),
                call.span.start,
                call.span.end,
                repl,
            );
        }
        None
    }

    /// `leaked-jsx-render-value`: tournament `{count > 0 && <X/>}` and `{Boolean(count) && <X/>}`.
    fn fix_leaked_jsx_render_value(&self, f: &ExprFinding<'_>) -> Vec<RewriteCandidate> {
        let mut out = Vec::new();
        let Some(node) = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::LogicalExpression(_))) else {
            return out;
        };
        let AstKind::LogicalExpression(l) = self.semantic.nodes().kind(node) else { return out };
        if l.operator != LogicalOperator::And {
            return out;
        }
        let left = self.slice(l.left.span()).trim();
        let is_num = self.oracle_at(l.left.span().start, l.left.span().end).is_some_and(|e| e.tag == TyTag::Number)
            || left.ends_with(".length")
            || left.ends_with(".size")
            || left.contains("count")
            || left.contains("Count");
        if is_num
            && let Some(c) = self.single_edit(
                "jsx-numeric-guard",
                format!("guard `{left} > 0` to prevent rendering `0`"),
                l.left.span().start,
                l.left.span().end,
                format!("{left} > 0"),
            )
        {
            out.push(c);
        }
        if let Some(c) = self.single_edit(
            "jsx-boolean-guard",
            format!("wrap `{left}` in `Boolean(...)`"),
            l.left.span().start,
            l.left.span().end,
            format!("Boolean({left})"),
        ) {
            out.push(c);
        }
        out
    }

    /// `misrefactored-assign-op`: `a += a + b` -> tournament `a += b` and `a = a + b`.
    fn fix_misrefactored_assign_op(&self, f: &ExprFinding<'_>) -> Vec<RewriteCandidate> {
        let mut out = Vec::new();
        let Some(node) = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::AssignmentExpression(_))) else {
            return out;
        };
        let AstKind::AssignmentExpression(a) = self.semantic.nodes().kind(node) else { return out };
        let Expression::BinaryExpression(b) = a.right.get_inner_expression() else { return out };
        let target = self.slice(a.left.span()).trim();
        let lhs = self.slice(b.left.span()).trim();
        let rhs = self.slice(b.right.span()).trim();
        if lhs == target {
            let op_str = a.operator.as_str();
            let c1 = format!("{target} {op_str} {rhs}");
            if let Some(c) = self.single_edit("fix-compound-assign-rhs", format!("simplify to `{c1}`"), a.span.start, a.span.end, c1) {
                out.push(c);
            }
            let c2 = format!("{target} = {lhs} {} {rhs}", b.operator.as_str());
            if let Some(c) = self.single_edit("fix-compound-assign-plain", format!("rewrite as `{c2}`"), a.span.start, a.span.end, c2) {
                out.push(c);
            }
        }
        out
    }

    /// `non-global-regex-in-all-method`: add `g` flag to regex in `.matchAll`/`.replaceAll`.
    fn fix_non_global_regex_in_all_method(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::CallExpression(_) | AstKind::RegExpLiteral(_)))?;
        let re_span = match self.semantic.nodes().kind(node) {
            AstKind::RegExpLiteral(re) => re.span,
            AstKind::CallExpression(call) => {
                let first = call.arguments.first()?.as_expression()?.get_inner_expression();
                match first {
                    Expression::RegExpLiteral(re) => re.span,
                    Expression::NewExpression(ne) if ne.callee.is_specific_id("RegExp") => {
                        if let Some(flags_arg) = ne.arguments.get(1) {
                            let raw = self.slice(flags_arg.span());
                            if raw.len() >= 2 && (raw.starts_with('\'') || raw.starts_with('"')) {
                                let q = raw.chars().next()?;
                                let inner = &raw[1..raw.len() - 1];
                                if !inner.contains('g') {
                                    return self.single_edit(
                                        "add-regex-g-flag",
                                        "add `g` flag to `RegExp`".to_string(),
                                        flags_arg.span().start,
                                        flags_arg.span().end,
                                        format!("{q}{inner}g{q}"),
                                    );
                                }
                            }
                        } else if let Some(pat_arg) = ne.arguments.first() {
                            return self.single_edit(
                                "add-regex-g-flag",
                                "add `'g'` flag to `new RegExp`".to_string(),
                                pat_arg.span().end,
                                pat_arg.span().end,
                                ", 'g'".to_string(),
                            );
                        }
                        return None;
                    }
                    _ => return None,
                }
            }
            _ => return None,
        };
        let raw = self.slice(re_span);
        if raw.rsplit_once('/').is_some_and(|(_, flags)| !flags.contains('g')) {
            return self.single_edit(
                "add-regex-g-flag",
                "add `g` flag to regex literal".to_string(),
                re_span.end,
                re_span.end,
                "g".to_string(),
            );
        }
        None
    }

    /// `self-assignment`: delete no-op `x = x;` statement.
    fn fix_self_assignment(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::AssignmentExpression(_)))?;
        let (stmt_id, stmt_span) = self.enclosing_statement(node)?;
        if matches!(self.semantic.nodes().kind(stmt_id), AstKind::ExpressionStatement(_)) {
            self.delete_stmt("remove-self-assignment", "remove no-op self-assignment".to_string(), stmt_span.start, stmt_span.end)
        } else {
            None
        }
    }

    /// `trojan-bidi-or-invisible-char`: strip BiDi control and invisible characters on the flagged line.
    fn fix_trojan_bidi(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let ls = line_start(self.text(), f.start as usize);
        let le = self.text()[ls..].find('\n').map_or(self.text().len(), |i| ls + i);
        let line = &self.text()[ls..le];
        let cleaned: String = line.chars().filter(|&c| !is_bidi_or_invisible(c)).collect();
        if cleaned == line {
            return None;
        }
        self.single_edit("strip-invisible-chars", "strip invisible/BiDi control characters".to_string(), ls as u32, le as u32, cleaned)
    }

    /// `unexpected-multiline-call`: insert `;` at end of previous line before leading `(` or `` ` ``.
    fn fix_unexpected_multiline_call(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let before = &self.text()[..f.start as usize];
        let nl_pos = before.rfind('\n')?;
        let mut semi_at = nl_pos;
        if semi_at > 0 && self.text().as_bytes()[semi_at - 1] == b'\r' {
            semi_at -= 1;
        }
        while semi_at > 0 && matches!(self.text().as_bytes()[semi_at - 1], b' ' | b'\t') {
            semi_at -= 1;
        }
        self.single_edit(
            "insert-multiline-semicolon",
            "insert `;` to terminate previous statement".to_string(),
            semi_at as u32,
            semi_at as u32,
            ";".to_string(),
        )
    }

    /// `unsafe-negation`: `!k in o` -> `!(k in o)`, `!x instanceof C` -> `!(x instanceof C)`.
    fn fix_unsafe_negation(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::BinaryExpression(_)))?;
        let AstKind::BinaryExpression(b) = self.semantic.nodes().kind(node) else { return None };
        let Expression::UnaryExpression(u) = &b.left else { return None };
        if u.operator != UnaryOperator::LogicalNot {
            return None;
        }
        let arg = self.slice(u.argument.span()).trim();
        let right = self.slice(b.right.span()).trim();
        let repl = format!("!({arg} {} {right})", b.operator.as_str());
        self.single_edit("fix-unsafe-negation", format!("parenthesize negation as `{repl}`"), b.span.start, b.span.end, repl)
    }

    /// `var-closure-in-loop`: rewrite loop `var` -> `let`.
    fn fix_var_closure_in_loop(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::VariableDeclaration(_)))?;
        let AstKind::VariableDeclaration(vd) = self.semantic.nodes().kind(node) else { return None };
        if vd.kind != VariableDeclarationKind::Var {
            return None;
        }
        if self.slice(vd.span).starts_with("var") {
            return self.single_edit(
                "var-to-let-in-loop",
                "replace loop `var` with block-scoped `let`".to_string(),
                vd.span.start,
                vd.span.start + 3,
                "let".to_string(),
            );
        }
        None
    }

    /// `void-dom-element-with-children`: `<img ...>...</img>` -> `<img ... />`.
    fn fix_void_dom_element_with_children(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::JSXElement(_)))?;
        let AstKind::JSXElement(el) = self.semantic.nodes().kind(node) else { return None };
        if el.closing_element.is_some() {
            let open_raw = self.slice(el.opening_element.span);
            let trimmed = open_raw.strip_suffix('>')?.trim_end();
            let repl = format!("{trimmed} />");
            return self.single_edit(
                "self-close-void-jsx",
                "remove children from void DOM element".to_string(),
                el.span.start,
                el.span.end,
                repl,
            );
        }
        // Check `dangerouslySetInnerHTML` attribute on self-closing void element.
        if let Some(attr) = el
            .opening_element
            .attributes
            .iter()
            .find(|a| matches!(a, JSXAttributeItem::Attribute(at) if jsx_attr_name(&at.name) == Some("dangerouslySetInnerHTML")))
        {
            let mut ds = attr.span().start as usize;
            while ds > 0 && self.text().as_bytes()[ds - 1] == b' ' {
                ds -= 1;
            }
            return self.single_edit(
                "strip-void-inner-html",
                "remove `dangerouslySetInnerHTML` on void element".to_string(),
                ds as u32,
                attr.span().end,
                String::new(),
            );
        }
        None
    }

    /// `accumulating-spread-in-loop`: quadratic `reduce((acc, x) => ({ ...acc, [k]: v }), {})` -> in-place mutation.
    fn fix_accumulating_spread_in_loop(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::CallExpression(_) | AstKind::AssignmentExpression(_)))?;
        match self.semantic.nodes().kind(node) {
            AstKind::CallExpression(call) => {
                let arrow = match call.arguments.first()?.as_expression()?.get_inner_expression() {
                    Expression::ArrowFunctionExpression(a) => a,
                    _ => return None,
                };
                let acc_name = arrow.params.items.first()?.pattern.get_binding_identifier()?.name.as_str();
                let body_expr = arrow.body.as_expression()?.get_inner_expression();
                match body_expr {
                    Expression::ObjectExpression(obj) if obj.properties.len() >= 2 => {
                        let first_spread = matches!(&obj.properties[0], ObjectPropertyKind::SpreadProperty(s) if matches!(s.argument.get_inner_expression(), Expression::Identifier(id) if id.name == acc_name));
                        if !first_spread {
                            return None;
                        }
                        let mut stmts = Vec::new();
                        for prop in &obj.properties[1..] {
                            let ObjectPropertyKind::ObjectProperty(p) = prop else { return None };
                            let v = self.slice(p.value.span()).trim();
                            if is_computed_key(&p.key) {
                                let k = self.slice(p.key.span()).trim();
                                stmts.push(format!("{acc_name}[{k}] = {v};"));
                            } else {
                                let k = property_key_ident(&p.key)?;
                                stmts.push(format!("{acc_name}.{k} = {v};"));
                            }
                        }
                        let repl = format!("{{ {} return {acc_name}; }}", stmts.join(" "));
                        let body_span = arrow.body.span();
                        self.single_edit(
                            "reduce-mutate-object",
                            "mutate fresh reduce accumulator in place instead of spreading".to_string(),
                            body_span.start,
                            body_span.end,
                            repl,
                        )
                    }
                    Expression::ArrayExpression(arr) if arr.elements.len() >= 2 => {
                        let first_spread = matches!(&arr.elements[0], ArrayExpressionElement::SpreadElement(s) if matches!(s.argument.get_inner_expression(), Expression::Identifier(id) if id.name == acc_name));
                        if !first_spread {
                            return None;
                        }
                        let pushed: Vec<&str> = arr.elements[1..].iter().map(|e| self.slice(e.span()).trim()).collect();
                        let repl = format!("{{ {acc_name}.push({}); return {acc_name}; }}", pushed.join(", "));
                        let body_span = arrow.body.span();
                        self.single_edit(
                            "reduce-push-array",
                            "push into fresh reduce accumulator instead of spreading".to_string(),
                            body_span.start,
                            body_span.end,
                            repl,
                        )
                    }
                    _ => None,
                }
            }
            AstKind::AssignmentExpression(a) if a.operator == AssignmentOperator::Assign => {
                let AssignmentTarget::AssignmentTargetIdentifier(target) = &a.left else { return None };
                let name = target.name.as_str();
                match a.right.get_inner_expression() {
                    Expression::ArrayExpression(arr) if arr.elements.len() >= 2 => {
                        let first_spread = matches!(&arr.elements[0], ArrayExpressionElement::SpreadElement(s) if matches!(s.argument.get_inner_expression(), Expression::Identifier(id) if id.name == name));
                        if !first_spread {
                            return None;
                        }
                        let pushed: Vec<&str> = arr.elements[1..].iter().map(|e| self.slice(e.span()).trim()).collect();
                        let repl = format!("{name}.push({})", pushed.join(", "));
                        self.single_edit(
                            "loop-push-array",
                            format!("replace `[...{name}, ...]` with `{repl}`"),
                            a.span.start,
                            a.span.end,
                            repl,
                        )
                    }
                    Expression::ObjectExpression(obj) if obj.properties.len() == 2 => {
                        let first_spread = matches!(&obj.properties[0], ObjectPropertyKind::SpreadProperty(s) if matches!(s.argument.get_inner_expression(), Expression::Identifier(id) if id.name == name));
                        if !first_spread {
                            return None;
                        }
                        let ObjectPropertyKind::ObjectProperty(p) = &obj.properties[1] else { return None };
                        let v = self.slice(p.value.span()).trim();
                        let repl = if is_computed_key(&p.key) {
                            format!("{name}[{}] = {v}", self.slice(p.key.span()).trim())
                        } else {
                            let k = property_key_ident(&p.key)?;
                            format!("{name}.{k} = {v}")
                        };
                        self.single_edit(
                            "loop-assign-object",
                            format!("replace `{{ ...{name}, ... }}` with `{repl}`"),
                            a.span.start,
                            a.span.end,
                            repl,
                        )
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// `array-index-as-jsx-key`: replace `key={index}` with `key={item.id}` / `key={item.key}`.
    fn fix_array_index_as_jsx_key(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let attr_id = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::JSXAttribute(_)))?;
        let AstKind::JSXAttribute(attr) = self.semantic.nodes().kind(attr_id) else { return None };
        let val = attr.value.as_ref()?;
        let fn_node = self.enclosing_function_node(attr_id)?;
        let item_name = match self.semantic.nodes().kind(fn_node) {
            AstKind::ArrowFunctionExpression(a) => a.params.items.first()?.pattern.get_binding_identifier()?.name.as_str(),
            AstKind::Function(fn_) => fn_.params.items.first()?.pattern.get_binding_identifier()?.name.as_str(),
            _ => return None,
        };
        let key_expr = self.infer_item_key_expr(item_name, fn_node)?;
        self.single_edit(
            "stable-jsx-key",
            format!("replace index key with `key={{{key_expr}}}`"),
            val.span().start,
            val.span().end,
            format!("{{{key_expr}}}"),
        )
    }

    fn infer_item_key_expr(&self, item_name: &str, fn_node: NodeId) -> Option<String> {
        let fn_span = self.semantic.nodes().kind(fn_node).span();
        let body = self.slice(fn_span);
        for field in ["id", "key", "slug", "name"] {
            if body.contains(&format!("{item_name}.{field}")) {
                return Some(format!("{item_name}.{field}"));
            }
        }
        // Check `FileFacts.types` for an interface/type defining `.id` or `.key` on this parameter's type.
        for ty in &self.file.facts.types {
            for candidate in ["id", "key"] {
                if ty.fields.iter().any(|f| f.name == candidate) {
                    return Some(format!("{item_name}.{candidate}"));
                }
            }
        }
        None
    }

    /// `boxed-primitive-wrapper`: `new String(x)` / `new Number(x)` / `new Boolean(x)` -> without `new`.
    fn fix_boxed_primitive_wrapper(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::NewExpression(_)))?;
        let AstKind::NewExpression(ne) = self.semantic.nodes().kind(node) else { return None };
        let raw = self.slice(ne.span);
        let stripped = raw.strip_prefix("new")?.trim_start().to_string();
        self.single_edit("drop-primitive-new", format!("replace `new` wrapper with `{stripped}`"), ne.span.start, ne.span.end, stripped)
    }

    /// `coercing-global-isnan-isfinite`: `isNaN(x)` -> `Number.isNaN(x)`, `isFinite(x)` -> `Number.isFinite(x)`.
    fn fix_coercing_global_isnan_isfinite(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::CallExpression(_)))?;
        let AstKind::CallExpression(call) = self.semantic.nodes().kind(node) else { return None };
        let Expression::Identifier(id) = call.callee.get_inner_expression() else { return None };
        if matches!(id.name.as_str(), "isNaN" | "isFinite") {
            let repl = format!("Number.{}", id.name);
            return self.single_edit("number-isnan-isfinite", format!("use `{repl}`"), id.span.start, id.span.end, repl);
        }
        None
    }

    /// `const-enum-hazard`: `export const enum Foo` -> `export enum Foo`.
    fn fix_const_enum_hazard(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::TSEnumDeclaration(_)))?;
        let AstKind::TSEnumDeclaration(e) = self.semantic.nodes().kind(node) else { return None };
        if !e.r#const {
            return None;
        }
        let raw = self.slice(e.span);
        let pos = raw.find("const")?;
        let after = &raw[pos + 5..];
        let ws = after.bytes().take_while(|b| b.is_ascii_whitespace()).count();
        self.single_edit(
            "drop-const-enum",
            format!("replace `const enum {}` with `enum {}`", e.id.name, e.id.name),
            e.span.start + pos as u32,
            e.span.start + (pos + 5 + ws) as u32,
            String::new(),
        )
    }

    /// `deprecated-js-construct`: `__proto__` -> `Object.getPrototypeOf`/`Object.setPrototypeOf`, legacy octal `0755` -> `0o755`.
    fn fix_deprecated_js_construct(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::StaticMemberExpression(_) | AstKind::NumericLiteral(_)))?;
        match self.semantic.nodes().kind(node) {
            AstKind::StaticMemberExpression(m) if m.property.name == "__proto__" => {
                let obj = self.slice(m.object.span()).trim();
                if let Some((_, AstKind::AssignmentExpression(a))) = self.parent(node)
                    && a.operator == AssignmentOperator::Assign
                    && a.left.span() == m.span
                {
                    let val = self.slice(a.right.span()).trim();
                    let repl = format!("Object.setPrototypeOf({obj}, {val})");
                    return self.single_edit("replace-proto-set", format!("use `{repl}`"), a.span.start, a.span.end, repl);
                }
                let repl = format!("Object.getPrototypeOf({obj})");
                self.single_edit("replace-proto-get", format!("use `{repl}`"), m.span.start, m.span.end, repl)
            }
            AstKind::NumericLiteral(n) => {
                let raw = self.slice(n.span);
                let digits = raw.strip_prefix('0')?;
                if !digits.is_empty() && digits.bytes().all(|b| (b'0'..=b'7').contains(&b)) {
                    let repl = format!("0o{digits}");
                    return self.single_edit("legacy-octal-to-0o", format!("use ES6 octal `{repl}`"), n.span.start, n.span.end, repl);
                }
                None
            }
            _ => None,
        }
    }

    /// `error-enumeration-loss`: `{ ...err }` / `JSON.stringify(err)` -> explicit `{ name, message, stack, cause }`.
    fn fix_error_enumeration_loss(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::ObjectExpression(_) | AstKind::CallExpression(_)))?;
        match self.semantic.nodes().kind(node) {
            AstKind::ObjectExpression(obj) if obj.properties.len() == 1 => {
                let ObjectPropertyKind::SpreadProperty(s) = &obj.properties[0] else { return None };
                let e = self.slice(s.argument.span()).trim();
                let repl = format!("{{ name: {e}.name, message: {e}.message, stack: {e}.stack, cause: {e}.cause }}");
                self.single_edit(
                    "serialize-error-fields",
                    "copy explicit `Error` fields instead of spreading".to_string(),
                    obj.span.start,
                    obj.span.end,
                    repl,
                )
            }
            AstKind::CallExpression(call) if !call.arguments.is_empty() => {
                let e = self.slice(call.arguments[0].span()).trim();
                let repl = format!("{{ name: {e}.name, message: {e}.message, stack: {e}.stack, cause: {e}.cause }}");
                self.single_edit(
                    "serialize-error-fields",
                    "serialize explicit `Error` fields".to_string(),
                    call.arguments[0].span().start,
                    call.arguments[0].span().end,
                    repl,
                )
            }
            _ => None,
        }
    }

    /// `falsy-caught-value`: `let err; try{} catch(e){err=e}; if(err)` -> explicit `hasError` boolean flag.
    fn fix_falsy_caught_value(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let test_node = self.node_at(f.start, f.end)?;
        let err_ident = match self.semantic.nodes().kind(test_node) {
            AstKind::IdentifierReference(id) => id,
            AstKind::IfStatement(s) => match s.test.get_inner_expression() {
                Expression::Identifier(id) => id,
                _ => return None,
            },
            _ => return None,
        };
        let sym = err_ident.reference_id.get().and_then(|r| self.semantic.scoping().get_reference(r).symbol_id())?;
        let decl_node = self.semantic.scoping().symbol_declaration(sym);
        let (_, decl_stmt_span) = self.enclosing_statement(decl_node)?;
        // Locate write to `err` inside a catch block.
        let mut catch_write_end = None;
        for r in self.semantic.scoping().get_resolved_references(sym) {
            if r.is_write()
                && self.semantic.nodes().ancestor_kinds(r.node_id()).any(|k| matches!(k, AstKind::CatchClause(_)))
                && let Some((_, ws)) = self.enclosing_statement(r.node_id())
            {
                catch_write_end = Some(ws.end);
            }
        }
        let catch_write_end = catch_write_end?;
        let flag = fresh_ident(&self.used_idents(), self.text(), "hasError");
        let decl_indent = line_indent(self.text(), decl_stmt_span.start as usize);
        let nl = self.nl();
        let semi = if self.text().contains(";\n") { ";" } else { "" };
        let ins_decl = line_start(self.text(), decl_stmt_span.start as usize) as u32;
        let catch_indent = line_indent(self.text(), catch_write_end as usize);
        let edits = vec![
            (ins_decl, ins_decl, format!("{decl_indent}let {flag} = false{semi}{nl}")),
            (catch_write_end, catch_write_end, format!("{nl}{catch_indent}{flag} = true{semi}")),
            (err_ident.span.start, err_ident.span.end, flag.clone()),
        ];
        self.make_candidate("explicit-has-error-flag", format!("track caught error explicitly with `{flag}`"), edits, None, false)
    }

    /// `generator-without-yield`: remove `*` from non-yielding generator.
    fn fix_generator_without_yield(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::Function(_) | AstKind::MethodDefinition(_)))?;
        let span = self.semantic.nodes().kind(node).span();
        let raw = self.slice(span);
        let star = raw.find('*')?;
        let mut del_end = star + 1;
        if raw.as_bytes().get(del_end) == Some(&b' ') && star > 0 && raw.as_bytes()[star - 1] == b' ' {
            del_end += 1;
        }
        self.single_edit(
            "drop-unused-generator-star",
            "remove unused `*` on non-yielding generator".to_string(),
            span.start + star as u32,
            span.start + del_end as u32,
            String::new(),
        )
    }

    /// `json-roundtrip-clone`: `JSON.parse(JSON.stringify(x))` -> `structuredClone(x)` when runtime supports it.
    fn fix_json_roundtrip_clone(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        if !self.ctx.supports_structured_clone {
            return None;
        }
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::CallExpression(_)))?;
        let AstKind::CallExpression(outer) = self.semantic.nodes().kind(node) else { return None };
        let Expression::CallExpression(inner) = outer.arguments.first()?.as_expression()?.get_inner_expression() else {
            return None;
        };
        let target = self.slice(inner.arguments.first()?.span()).trim();
        let repl = format!("structuredClone({target})");
        self.single_edit("structured-clone", format!("replace JSON roundtrip with `{repl}`"), outer.span.start, outer.span.end, repl)
    }

    /// `lossy-json-stringify`: add `Map`/`Set`/`bigint`-safe replacer to `JSON.stringify(x)`.
    fn fix_lossy_json_stringify(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::CallExpression(_)))?;
        let AstKind::CallExpression(call) = self.semantic.nodes().kind(node) else { return None };
        if call.arguments.len() != 1 {
            return None;
        }
        let arg = self.slice(call.arguments[0].span()).trim();
        let repl = format!(
            "JSON.stringify({arg}, (_k, v) => (v instanceof Map ? Object.fromEntries(v) : v instanceof Set ? [...v] : typeof v === 'bigint' ? v.toString() : v))"
        );
        self.single_edit(
            "safe-json-replacer",
            "add `Map`/`Set`/`bigint`-safe replacer to `JSON.stringify`".to_string(),
            call.span.start,
            call.span.end,
            repl,
        )
    }

    /// `missing-jsx-key`: convert `<>...</>` to `<Fragment key={...}>` or add `key={...}` to `<Row />`.
    fn fix_missing_jsx_key(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::JSXElement(_) | AstKind::JSXFragment(_)))?;
        let fn_node = self.enclosing_function_node(node)?;
        let item_name = match self.semantic.nodes().kind(fn_node) {
            AstKind::ArrowFunctionExpression(a) => a.params.items.first()?.pattern.get_binding_identifier()?.name.as_str(),
            AstKind::Function(fn_) => fn_.params.items.first()?.pattern.get_binding_identifier()?.name.as_str(),
            _ => return None,
        };
        let key_expr = self.infer_item_key_expr(item_name, fn_node).unwrap_or_else(|| item_name.to_string());
        match self.semantic.nodes().kind(node) {
            AstKind::JSXElement(el) => {
                let name_end = el.opening_element.name.span().end;
                self.single_edit(
                    "add-jsx-key",
                    format!("add `key={{{key_expr}}}` to mapped JSX element"),
                    name_end,
                    name_end,
                    format!(" key={{{key_expr}}}"),
                )
            }
            AstKind::JSXFragment(frag) => {
                let has_fragment = self.text().contains("Fragment");
                let tag = if has_fragment { "Fragment" } else { "React.Fragment" };
                let mut edits = vec![
                    (frag.opening_fragment.span.start, frag.opening_fragment.span.end, format!("<{tag} key={{{key_expr}}}>")),
                    (frag.closing_fragment.span.start, frag.closing_fragment.span.end, format!("</{tag}>")),
                ];
                if !has_fragment && !self.text().contains("React") {
                    let ins = header_insert_offset(self.text()) as u32;
                    let nl = self.nl();
                    edits.push((ins, ins, format!("import {{ Fragment }} from 'react';{nl}")));
                    edits[0].2 = format!("<Fragment key={{{key_expr}}}>");
                    edits[1].2 = "</Fragment>".to_string();
                }
                self.make_candidate("fragment-jsx-key", format!("use `<Fragment key={{{key_expr}}}>` instead of `<>`"), edits, None, false)
            }
            _ => None,
        }
    }

    /// `object-to-string`: replace implicit `[object Object]` coercion with `JSON.stringify(x)`.
    fn fix_object_to_string(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, is_expr_kind)?;
        let span = self.semantic.nodes().kind(node).span();
        let raw = self.slice(span).trim();
        let repl = format!("JSON.stringify({raw})");
        self.single_edit("object-to-json-stringify", format!("serialize object explicitly with `{repl}`"), span.start, span.end, repl)
    }

    /// `sparse-array-hole`: `Array(n).map(f)` -> `Array.from({ length: n }, f)`, `[a, , b]` -> `[a, undefined, b]`.
    fn fix_sparse_array_hole(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::CallExpression(_) | AstKind::ArrayExpression(_)))?;
        match self.semantic.nodes().kind(node) {
            AstKind::CallExpression(call) => {
                let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return None };
                let len_arg = match m.object.get_inner_expression() {
                    Expression::CallExpression(c) if c.arguments.len() == 1 => self.slice(c.arguments[0].span()).trim(),
                    Expression::NewExpression(n) if n.arguments.len() == 1 => self.slice(n.arguments[0].span()).trim(),
                    _ => return None,
                };
                let cb = self.slice(call.arguments.first()?.span()).trim();
                let repl = format!("Array.from({{ length: {len_arg} }}, {cb})");
                self.single_edit(
                    "sparse-array-from",
                    format!("replace sparse `Array({len_arg}).map` with `{repl}`"),
                    call.span.start,
                    call.span.end,
                    repl,
                )
            }
            AstKind::ArrayExpression(arr) => {
                let elems: Vec<String> = arr
                    .elements
                    .iter()
                    .map(|e| match e {
                        ArrayExpressionElement::Elision(_) => "undefined".to_string(),
                        other => self.slice(other.span()).trim().to_string(),
                    })
                    .collect();
                let repl = format!("[{}]", elems.join(", "));
                self.single_edit(
                    "fill-sparse-elision",
                    "replace sparse array hole with explicit `undefined`".to_string(),
                    arr.span.start,
                    arr.span.end,
                    repl,
                )
            }
            _ => None,
        }
    }

    /// `stateful-regex-lastindex`: drop `g`/`y` flag or reset `re.lastIndex = 0` before `.test`/`.exec`.
    fn fix_stateful_regex_lastindex(&self, f: &ExprFinding<'_>) -> Vec<RewriteCandidate> {
        let mut out = Vec::new();
        let Some(node) = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::CallExpression(_) | AstKind::RegExpLiteral(_))) else {
            return out;
        };
        if let AstKind::CallExpression(call) = self.semantic.nodes().kind(node)
            && let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression()
        {
            // Variant 1: if receiver is an identifier initialized to a regex literal, drop `g`/`y` flag.
            if let Expression::Identifier(id) = m.object.get_inner_expression()
                && let Some(sym) = id.reference_id.get().and_then(|r| self.semantic.scoping().get_reference(r).symbol_id())
                && let AstKind::VariableDeclarator(d) = self.semantic.nodes().kind(self.semantic.scoping().symbol_declaration(sym))
                && let Some(Expression::RegExpLiteral(re)) = d.init.as_ref().map(Expression::get_inner_expression)
            {
                let raw = self.slice(re.span);
                if let Some((body, flags)) = raw.rsplit_once('/') {
                    let clean_flags: String = flags.chars().filter(|c| *c != 'g' && *c != 'y').collect();
                    if clean_flags != flags
                        && let Some(c) = self.single_edit(
                            "drop-stateful-regex-flag",
                            format!("drop stateful flag on `{}`", id.name),
                            re.span.start,
                            re.span.end,
                            format!("{body}/{clean_flags}"),
                        )
                    {
                        out.push(c);
                    }
                }
            }
            // Variant 2: reset `re.lastIndex = 0;` right before the enclosing statement.
            if let Some((_, stmt_span)) = self.enclosing_statement(node) {
                let recv = self.slice(m.object.span()).trim();
                let indent = line_indent(self.text(), stmt_span.start as usize);
                let nl = self.nl();
                let semi = if self.text().contains(";\n") { ";" } else { "" };
                let ins = line_start(self.text(), stmt_span.start as usize) as u32;
                if let Some(c) = self.single_edit(
                    "reset-regex-lastindex",
                    format!("reset `{recv}.lastIndex = 0` before calling `.{}`", m.property.name),
                    ins,
                    ins,
                    format!("{indent}{recv}.lastIndex = 0{semi}{nl}"),
                ) {
                    out.push(c);
                }
            }
        }
        out
    }

    /// `template-curly-in-string`: `'Hello ${name}'` -> `` `Hello ${name}` ``.
    fn fix_template_curly_in_string(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::StringLiteral(_)))?;
        let AstKind::StringLiteral(lit) = self.semantic.nodes().kind(node) else { return None };
        let raw = self.slice(lit.span);
        if raw.len() < 2 {
            return None;
        }
        let quote = raw.chars().next()?;
        if quote != '\'' && quote != '"' {
            return None;
        }
        let inner = &raw[1..raw.len() - 1];
        let unescaped = if quote == '\'' { inner.replace("\\'", "'") } else { inner.replace("\\\"", "\"") };
        let repl = format!("`{}`", unescaped.replace('`', "\\`"));
        self.single_edit("string-to-template", format!("use template literal {repl}"), lit.span.start, lit.span.end, repl)
    }

    /// `unsorted-array-sort`: `xs.sort()` -> `xs.sort((a, b) => a - b)`.
    fn fix_unsorted_array_sort(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::CallExpression(_)))?;
        let AstKind::CallExpression(call) = self.semantic.nodes().kind(node) else { return None };
        if !call.arguments.is_empty() {
            return None;
        }
        let insert = call.span.end - 1;
        self.single_edit(
            "add-numeric-sort-comparator",
            "pass numeric comparator `(a, b) => a - b` to `.sort()`".to_string(),
            insert,
            insert,
            "(a, b) => a - b".to_string(),
        )
    }

    /// `dead-overwrite-before-read`: remove dead pure initializer `let x = init;` -> `let x;` or delete dead assignment.
    fn fix_dead_overwrite_before_read(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.node_at(f.start, f.end)?;
        for anc in self.semantic.nodes().ancestors(node) {
            match anc.kind() {
                AstKind::VariableDeclarator(d) => {
                    let init = d.init.as_ref()?;
                    if !self.is_pure_span(init.span()) {
                        return None;
                    }
                    let id_end = d.type_annotation.as_ref().map_or(d.id.span().end, |t| t.span.end);
                    return self.single_edit(
                        "drop-dead-init",
                        "drop dead initializer overwritten before read".to_string(),
                        id_end,
                        d.span.end,
                        String::new(),
                    );
                }
                AstKind::ExpressionStatement(s) => {
                    if let Expression::AssignmentExpression(a) = &s.expression
                        && self.is_pure_span(a.right.span())
                    {
                        return self.delete_stmt(
                            "delete-dead-write",
                            "delete dead assignment overwritten before read".to_string(),
                            s.span.start,
                            s.span.end,
                        );
                    }
                    return None;
                }
                _ => {}
            }
        }
        None
    }

    /// `explicit-undefined-override`: `{ ...base, x: maybeUndef }` -> `{ ...base, ...(maybeUndef !== undefined ? { x: maybeUndef } : {}) }`.
    fn fix_explicit_undefined_override(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::ObjectProperty(_)))?;
        let AstKind::ObjectProperty(prop) = self.semantic.nodes().kind(node) else { return None };
        let key = self.slice(prop.key.span()).trim();
        let val = self.slice(prop.value.span()).trim();
        let entry = if prop.shorthand { key.to_string() } else { format!("{key}: {val}") };
        let repl = format!("...({val} !== undefined ? {{ {entry} }} : {{}})");
        self.single_edit("guard-undefined-override", format!("omit `{key}` when `undefined`"), prop.span.start, prop.span.end, repl)
    }

    /// `hot-path-allocation`: hoist loop-invariant `new TextDecoder()` / `Intl.*` / literal `Set`/`Map` before enclosing loop.
    fn fix_hot_path_allocation(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::NewExpression(_)))?;
        let AstKind::NewExpression(ne) = self.semantic.nodes().kind(node) else { return None };
        let (_, loop_span) = self.enclosing_loop(node)?;
        let raw = self.slice(ne.span).trim();
        let base = match ne.callee.get_inner_expression() {
            Expression::Identifier(id) => format!("cached{}", id.name),
            Expression::StaticMemberExpression(m) => format!("cached{}", m.property.name),
            _ => "cachedAlloc".to_string(),
        };
        let name = fresh_ident(&self.used_idents(), self.text(), &base);
        let indent = line_indent(self.text(), loop_span.start as usize);
        let nl = self.nl();
        let semi = if self.text().contains(";\n") { ";" } else { "" };
        let ins = line_start(self.text(), loop_span.start as usize) as u32;
        let decl = format!("{indent}const {name} = {raw}{semi}{nl}");
        self.make_candidate(
            "hoist-hot-path-alloc",
            format!("hoist `{raw}` into `const {name}` before the loop"),
            vec![(ins, ins, decl), (ne.span.start, ne.span.end, name)],
            None,
            false,
        )
    }

    /// `local-symbol-key`: `Symbol('k')` -> `Symbol.for('<pkg>:k')`.
    fn fix_local_symbol_key(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::ComputedMemberExpression(_)))?;
        let AstKind::ComputedMemberExpression(m) = self.semantic.nodes().kind(node) else { return None };
        let Expression::Identifier(key) = m.expression.get_inner_expression() else { return None };
        let sym = key.reference_id.get().and_then(|r| self.semantic.scoping().get_reference(r).symbol_id())?;
        let AstKind::VariableDeclarator(d) = self.semantic.nodes().kind(self.semantic.scoping().symbol_declaration(sym)) else {
            return None;
        };
        let Expression::CallExpression(call) = d.init.as_ref()?.get_inner_expression() else { return None };
        let desc = match call.arguments.first().and_then(Argument::as_expression).map(Expression::get_inner_expression) {
            Some(Expression::StringLiteral(s)) => s.value.as_str().unwrap_or(key.name.as_str()).to_string(),
            _ => key.name.to_string(),
        };
        let pkg = self.ctx.package_name.as_deref().unwrap_or("app");
        let full_key = if desc.contains(':') { desc } else { format!("{pkg}:{desc}") };
        let repl = format!("Symbol.for({})", quote_js_string(&full_key));
        self.single_edit(
            "symbol-for-global-key",
            format!("share symbol across module copies via `{repl}`"),
            call.span.start,
            call.span.end,
            repl,
        )
    }

    /// `lossy-split-index`: `s.split('#')[1]` -> `indexOf` + `slice` preserving trailing separators.
    fn fix_lossy_split_index(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::ComputedMemberExpression(_)))?;
        let AstKind::ComputedMemberExpression(m) = self.semantic.nodes().kind(node) else { return None };
        let Expression::CallExpression(split_call) = m.object.get_inner_expression() else { return None };
        let Expression::StaticMemberExpression(sm) = split_call.callee.get_inner_expression() else { return None };
        if sm.property.name != "split" || split_call.arguments.len() != 1 {
            return None;
        }
        let Expression::NumericLiteral(idx) = m.expression.get_inner_expression() else { return None };
        if (idx.value - 1.0).abs() > f64::EPSILON {
            return None;
        }
        let target = self.slice(sm.object.span()).trim();
        let sep = self.slice(split_call.arguments[0].span()).trim();
        let repl = format!("((i) => (i === -1 ? undefined : {target}.slice(i + {sep}.length)))({target}.indexOf({sep}))");
        self.single_edit(
            "split-index-to-slice",
            "preserve trailing separators with `indexOf` + `slice`".to_string(),
            m.span.start,
            m.span.end,
            repl,
        )
    }

    /// `meaningful-falsy-conflation`: `!v` -> `v == null` (preserving `''`/`0`/`false`).
    fn fix_meaningful_falsy_conflation(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::UnaryExpression(_) | AstKind::IdentifierReference(_)))?;
        match self.semantic.nodes().kind(node) {
            AstKind::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
                let arg = self.slice(u.argument.span()).trim();
                let repl = format!("{arg} == null");
                self.single_edit(
                    "falsy-to-nullish-check",
                    format!("check `{repl}` so `0`/`''`/`false` stay valid"),
                    u.span.start,
                    u.span.end,
                    repl,
                )
            }
            AstKind::IdentifierReference(id) => {
                let repl = format!("{} != null", id.name);
                self.single_edit(
                    "truthy-to-non-null-check",
                    format!("check `{repl}` so `0`/`''`/`false` stay valid"),
                    id.span.start,
                    id.span.end,
                    repl,
                )
            }
            _ => None,
        }
    }

    /// `prefix-containment-without-boundary` (+ `N10` POSIX helper when available): append separator boundary in `file.startsWith(dir)`.
    fn fix_prefix_containment_without_boundary(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::CallExpression(_)))?;
        let AstKind::CallExpression(call) = self.semantic.nodes().kind(node) else { return None };
        let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return None };
        if m.property.name != "startsWith" || call.arguments.len() != 1 {
            return None;
        }
        let dir = self.slice(call.arguments[0].span()).trim();
        let repl = format!("{dir}.endsWith('/') ? {dir} : `${{{dir}}}/`");
        self.single_edit(
            "starts-with-path-boundary",
            format!("enforce trailing `/` boundary on `{dir}`"),
            call.arguments[0].span().start,
            call.arguments[0].span().end,
            repl,
        )
    }

    /// `side-effect-ternary`: statement-position `cond ? a() : b();` -> `if (cond) { a(); } else { b(); }`.
    fn fix_side_effect_ternary(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::ConditionalExpression(_)))?;
        let AstKind::ConditionalExpression(c) = self.semantic.nodes().kind(node) else { return None };
        let (_, stmt_span) = self.enclosing_statement(node)?;
        let indent = line_indent(self.text(), stmt_span.start as usize);
        let nl = self.nl();
        let semi = if self.slice(stmt_span).trim_end().ends_with(';') { ";" } else { "" };
        let test = self.slice(c.test.span()).trim();
        let cons = self.slice(c.consequent.span()).trim();
        let alt = self.slice(c.alternate.span()).trim();
        let repl = format!("if ({test}) {{{nl}{indent}  {cons}{semi}{nl}{indent}}} else {{{nl}{indent}  {alt}{semi}{nl}{indent}}}");
        self.single_edit(
            "ternary-to-if-else",
            "rewrite statement-position ternary as `if`/`else`".to_string(),
            stmt_span.start,
            stmt_span.end,
            repl,
        )
    }

    /// `unnecessary-type-conversion`: `String(s)` -> `s`, `!!b` -> `b`, `+n` -> `n`, `s.toString()` -> `s`.
    fn fix_unnecessary_type_conversion(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        if let Some(cand) = self.fix_egraph_expr(f, "strip-type-conversion", "remove unnecessary type conversion") {
            return Some(cand);
        }
        let node = self.find_kind(f.start, f.end, is_expr_kind)?;
        let kind = self.semantic.nodes().kind(node);
        let span = kind.span();
        let inner = match kind {
            AstKind::CallExpression(c) => {
                if let Some(a) = c.arguments.first() {
                    self.slice(a.span()).trim()
                } else if let Expression::StaticMemberExpression(m) = c.callee.get_inner_expression()
                    && m.property.name == "toString"
                {
                    self.slice(m.object.span()).trim()
                } else {
                    return None;
                }
            }
            AstKind::UnaryExpression(u) if u.operator == UnaryOperator::UnaryPlus => self.slice(u.argument.span()).trim(),
            AstKind::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => {
                if let Expression::UnaryExpression(u2) = u.argument.get_inner_expression()
                    && u2.operator == UnaryOperator::LogicalNot
                {
                    self.slice(u2.argument.span()).trim()
                } else {
                    return None;
                }
            }
            _ => return None,
        };
        self.single_edit(
            "strip-type-conversion",
            format!("remove redundant conversion -> `{inner}`"),
            span.start,
            span.end,
            inner.to_string(),
        )
    }

    /// `identity-mapper`: drop `.map(x => x)` / `.filter(() => true)` / `.then(x => x)` (with `[...xs]` tournament for `.map`).
    fn fix_identity_mapper(&self, f: &ExprFinding<'_>) -> Vec<RewriteCandidate> {
        let mut out = Vec::new();
        let Some(node) = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::CallExpression(_))) else {
            return out;
        };
        let AstKind::CallExpression(call) = self.semantic.nodes().kind(node) else { return out };
        let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { return out };
        let recv = self.slice(m.object.span()).trim();
        if let Some(c) = self.single_edit(
            "drop-identity-mapper",
            format!("drop no-op `.{}` -> `{recv}`", m.property.name),
            call.span.start,
            call.span.end,
            recv.to_string(),
        ) {
            out.push(c);
        }
        if matches!(m.property.name.as_str(), "map" | "filter")
            && let Some(c) = self.single_edit(
                "shallow-copy-identity-mapper",
                format!("replace `.{}` with shallow copy `[...{recv}]`", m.property.name),
                call.span.start,
                call.span.end,
                format!("[...{recv}]"),
            )
        {
            out.push(c);
        }
        out
    }

    /// `rethrow-only-catch`: unwrap `try { B } catch (e) { throw e }` -> `B` (keeping `finally` if present).
    fn fix_rethrow_only_catch(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let try_id = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::TryStatement(_)))?;
        let AstKind::TryStatement(t) = self.semantic.nodes().kind(try_id) else { return None };
        let handler = t.handler.as_ref()?;
        if let Some(fin) = &t.finalizer {
            return self.single_edit(
                "drop-rethrow-catch",
                "drop rethrow-only `catch`, keeping `try`/`finally`".to_string(),
                handler.span.start,
                fin.span.start,
                "finally ".to_string(),
            );
        }
        let indent = line_indent(self.text(), t.span.start as usize);
        let nl = self.nl();
        let inner = self.text().get(t.block.span.start as usize + 1..t.block.span.end as usize - 1)?;
        let unwrapped = reindent_block(inner, indent, nl);
        self.single_edit("unwrap-rethrow-try", "unwrap `try` with rethrow-only `catch`".to_string(), t.span.start, t.span.end, unwrapped)
    }

    /// `unnecessary-qualifier`: drop redundant `Ns.` / `Enum.` qualifier prefix.
    fn fix_unnecessary_qualifier(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let raw = self.text().get(f.start as usize..f.end as usize)?;
        if let Some(dot) = raw.find('.') {
            return self.single_edit(
                "drop-qualifier",
                format!("remove unnecessary qualifier `{}`", &raw[..dot]),
                f.start,
                f.start + dot as u32 + 1,
                String::new(),
            );
        }
        // Span may cover just the qualifier identifier before `.`
        let after = self.text().get(f.end as usize..)?;
        if after.starts_with('.') {
            return self.single_edit("drop-qualifier", format!("remove unnecessary qualifier `{raw}`"), f.start, f.end + 1, String::new());
        }
        None
    }

    /// `unthrowing-try`: unwrap `try { B } catch { ... }` when AST + `Program.summaries` (`Throws::Never`) prove `B` cannot throw.
    fn fix_unthrowing_try(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let try_id = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::TryStatement(_)))?;
        let AstKind::TryStatement(t) = self.semantic.nodes().kind(try_id) else { return None };
        if !self.cannot_throw_span(t.block.span) {
            return None;
        }
        let indent = line_indent(self.text(), t.span.start as usize);
        let nl = self.nl();
        if let Some(fin) = &t.finalizer {
            let b_inner = self.text().get(t.block.span.start as usize + 1..t.block.span.end as usize - 1)?;
            let f_inner = self.text().get(fin.span.start as usize + 1..fin.span.end as usize - 1)?;
            let repl = format!("{}{nl}{}", reindent_block(b_inner, indent, nl), reindent_block(f_inner, indent, nl));
            return self.single_edit(
                "unwrap-unthrowing-try",
                "unwrap non-throwing `try`/`catch`".to_string(),
                t.span.start,
                t.span.end,
                repl,
            );
        }
        let inner = self.text().get(t.block.span.start as usize + 1..t.block.span.end as usize - 1)?;
        let unwrapped = reindent_block(inner, indent, nl);
        self.single_edit("unwrap-unthrowing-try", "unwrap `try` whose body cannot throw".to_string(), t.span.start, t.span.end, unwrapped)
    }

    // ========================================================================
    // Part A.3: 7 Mined Semantic Candidates (N02/N07/N10/N12/N13/N16/N18)
    // ========================================================================

    /// `N02: node-engine-unsupported-api`: rewrite `Promise.withResolvers()` (Node < 22) and `.toSorted`/`.toReversed` (Node < 20).
    fn mined_n02_node_engine_api(&self) -> Vec<RewriteCandidate> {
        let mut out = Vec::new();
        for n in self.semantic.nodes().iter() {
            let AstKind::CallExpression(call) = n.kind() else { continue };
            let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { continue };
            if !self.ctx.supports_promise_with_resolvers
                && m.property.name == "withResolvers"
                && matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name == "Promise")
                && call.arguments.is_empty()
            {
                let ty_param = call.type_arguments.as_ref().and_then(|ta| ta.params.first()).map(|t| self.slice(t.span()).trim());
                let repl = match ty_param {
                    Some(t) => format!(
                        "(() => {{ let resolve!: (value: {t} | PromiseLike<{t}>) => void; let reject!: (reason?: unknown) => void; const promise = new Promise<{t}>((res, rej) => {{ resolve = res; reject = rej; }}); return {{ promise, resolve, reject }}; }})()"
                    ),
                    None => "(() => { let resolve!: (value: unknown) => void; let reject!: (reason?: unknown) => void; const promise = new Promise((res, rej) => { resolve = res; reject = rej; }); return { promise, resolve, reject }; })()".to_string(),
                };
                if let Some(c) = self.single_edit(
                    "n02-node-engine-unsupported-api",
                    "inline `Promise.withResolvers()` for `engines.node < 22`".to_string(),
                    call.span.start,
                    call.span.end,
                    repl,
                ) {
                    out.push(c);
                }
            }
            if !self.ctx.supports_es2023_immutable_array && matches!(m.property.name.as_str(), "toSorted" | "toReversed") {
                let recv = self.slice(m.object.span()).trim();
                let args = call.arguments.iter().map(|a| self.slice(a.span()).trim()).collect::<Vec<_>>().join(", ");
                let alt = if m.property.name == "toSorted" { "sort" } else { "reverse" };
                let repl = format!("[...{recv}].{alt}({args})");
                if let Some(c) = self.single_edit(
                    "n02-node-engine-unsupported-api",
                    format!("replace `.{}` with `{repl}` for `engines.node < 20`", m.property.name),
                    call.span.start,
                    call.span.end,
                    repl,
                ) {
                    out.push(c);
                }
            }
        }
        out
    }

    /// `N07: spread-concat-then-filter`: rewrite `[...a, ...b].filter/some/find(f)` to avoid intermediate array copy.
    fn mined_n07_spread_concat_filter(&self) -> Vec<RewriteCandidate> {
        let mut out = Vec::new();
        for n in self.semantic.nodes().iter() {
            let AstKind::CallExpression(call) = n.kind() else { continue };
            let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { continue };
            let method = m.property.name.as_str();
            if !matches!(method, "filter" | "some" | "find") || call.arguments.len() != 1 {
                continue;
            }
            let Expression::ArrayExpression(arr) = m.object.get_inner_expression() else { continue };
            if arr.elements.len() < 2 || !arr.elements.iter().all(|e| matches!(e, ArrayExpressionElement::SpreadElement(_))) {
                continue;
            }
            let spreads: Vec<&str> = arr
                .elements
                .iter()
                .filter_map(|e| match e {
                    ArrayExpressionElement::SpreadElement(s) => Some(self.slice(s.argument.span()).trim()),
                    _ => None,
                })
                .collect();
            let pred = self.slice(call.arguments[0].span()).trim();
            let repl = match method {
                "some" => format!("({})", spreads.iter().map(|s| format!("{s}.some({pred})")).collect::<Vec<_>>().join(" || ")),
                "find" => format!("({})", spreads.iter().map(|s| format!("{s}.find({pred})")).collect::<Vec<_>>().join(" ?? ")),
                "filter" => {
                    let first = format!("{}.filter({pred})", spreads[0]);
                    let rest = spreads[1..].iter().map(|s| format!(".concat({s}.filter({pred}))")).collect::<String>();
                    format!("{first}{rest}")
                }
                _ => continue,
            };
            if let Some(c) = self.single_edit(
                "n07-spread-concat-then-filter",
                format!("avoid intermediate spread copy before `.{method}()`"),
                call.span.start,
                call.span.end,
                repl,
            ) {
                out.push(c);
            }
        }
        out
    }

    /// `N10: windows-posix-path-normalization`: use repo's `toPosixPath` or `path.posix` on hardcoded `'/'` path splits.
    fn mined_n10_windows_posix_path(&self) -> Vec<RewriteCandidate> {
        let mut out = Vec::new();
        let Some((helper, rel_import)) = &self.ctx.posix_path_helper else { return out };
        for n in self.semantic.nodes().iter() {
            let AstKind::CallExpression(call) = n.kind() else { continue };
            let Expression::StaticMemberExpression(m) = call.callee.get_inner_expression() else { continue };
            if m.property.name != "split" || call.arguments.len() != 1 {
                continue;
            }
            let Some(Expression::StringLiteral(s)) = call.arguments[0].as_expression().map(Expression::get_inner_expression) else {
                continue;
            };
            if s.value.as_str() != Some("/") {
                continue;
            }
            let recv = self.slice(m.object.span()).trim();
            if !recv.to_ascii_lowercase().contains("path")
                && !recv.to_ascii_lowercase().contains("file")
                && !recv.to_ascii_lowercase().contains("dir")
            {
                continue;
            }
            if recv.starts_with(helper.as_str()) {
                continue;
            }
            let mut edits = vec![(m.object.span().start, m.object.span().end, format!("{helper}({recv})"))];
            if !contains_ident(self.text(), helper) {
                let ins = header_insert_offset(self.text()) as u32;
                let nl = self.nl();
                edits.push((ins, ins, format!("import {{ {helper} }} from '{rel_import}';{nl}")));
            }
            if let Some(c) = self.make_candidate(
                "n10-windows-posix-path",
                format!("normalize path with `{helper}({recv})` before splitting on `'/'`"),
                edits,
                None,
                false,
            ) {
                out.push(c);
            }
        }
        out
    }

    /// `N12: repeated-subexpression-branch-cse`: hoist pure expression identical across all branches of `if/else`.
    fn mined_n12_branch_cse(&self) -> Vec<RewriteCandidate> {
        let mut out = Vec::new();
        for n in self.semantic.nodes().iter() {
            let AstKind::IfStatement(if_stmt) = n.kind() else { continue };
            let Some(alt) = &if_stmt.alternate else { continue };
            if matches!(alt, Statement::IfStatement(_)) {
                continue;
            }
            let cons_span = if_stmt.consequent.span();
            let alt_span = alt.span();
            let mut cons_exprs: BTreeMap<String, Vec<OxcSpan>> = BTreeMap::new();
            let mut alt_exprs: BTreeMap<String, Vec<OxcSpan>> = BTreeMap::new();
            for sub in self.semantic.nodes().iter() {
                if !matches!(sub.kind(), AstKind::CallExpression(_) | AstKind::BinaryExpression(_)) {
                    continue;
                }
                let sp = sub.kind().span();
                if sp.end - sp.start < 12 || !self.is_pure_span(sp) {
                    continue;
                }
                let text = self.slice(sp).trim().to_string();
                if cons_span.contains_inclusive(sp) {
                    cons_exprs.entry(text).or_default().push(sp);
                } else if alt_span.contains_inclusive(sp) {
                    alt_exprs.entry(text).or_default().push(sp);
                }
            }
            if let Some((expr_text, c_spans)) =
                cons_exprs.into_iter().filter(|(k, _)| alt_exprs.contains_key(k)).max_by_key(|(k, _)| k.len())
            {
                let a_spans = &alt_exprs[&expr_text];
                let var = fresh_ident(&self.used_idents(), self.text(), "sharedValue");
                let indent = line_indent(self.text(), if_stmt.span.start as usize);
                let nl = self.nl();
                let semi = if self.text().contains(";\n") { ";" } else { "" };
                let ins = line_start(self.text(), if_stmt.span.start as usize) as u32;
                let mut edits = vec![(ins, ins, format!("{indent}const {var} = {expr_text}{semi}{nl}"))];
                for sp in c_spans.iter().chain(a_spans.iter()) {
                    edits.push((sp.start, sp.end, var.clone()));
                }
                if let Some(c) = self.make_candidate(
                    "n12-branch-cse",
                    format!("hoist shared pure expression `{expr_text}` into `const {var}`"),
                    edits,
                    None,
                    false,
                ) {
                    out.push(c);
                }
            }
        }
        out
    }

    /// `N13: date-utc-two-digit-year-guard`: proactive scan for unguarded `new Date(Date.UTC(y, ...))`.
    fn mined_n13_date_utc_year_guard(&self) -> Vec<RewriteCandidate> {
        let mut out = Vec::new();
        for n in self.semantic.nodes().iter() {
            if let AstKind::NewExpression(ne) = n.kind()
                && matches!(ne.callee.get_inner_expression(), Expression::Identifier(id) if id.name == "Date")
                && let Some(c) = self.guard_date_utc_call(ne)
            {
                out.push(c);
            }
        }
        out
    }

    /// `N16: defensive-optional-chain-after-assert`: simplify `x?.y` -> `x.y` after dominating `assert(x)` in same block.
    fn mined_n16_opt_chain_after_assert(&self) -> Vec<RewriteCandidate> {
        let mut out = Vec::new();
        for n in self.semantic.nodes().iter() {
            let stmts: &[Statement<'a>] = match n.kind() {
                AstKind::BlockStatement(b) => &b.body,
                AstKind::FunctionBody(b) => &b.statements,
                _ => continue,
            };
            let mut asserted: BTreeSet<String> = BTreeSet::new();
            for stmt in stmts {
                if let Statement::ExpressionStatement(es) = stmt
                    && let Expression::CallExpression(call) = es.expression.get_inner_expression()
                    && let Expression::Identifier(callee) = call.callee.get_inner_expression()
                    && matches!(callee.name.as_str(), "assert" | "assertUsage" | "invariant")
                    && let Some(arg) = call.arguments.first().and_then(Argument::as_expression)
                    && let Expression::Identifier(target) = arg.get_inner_expression()
                {
                    asserted.insert(target.name.to_string());
                    continue;
                }
                if asserted.is_empty() {
                    continue;
                }
                let sp = stmt.span();
                for sub in self.semantic.nodes().iter() {
                    if !sp.contains_inclusive(sub.kind().span()) {
                        continue;
                    }
                    if let AstKind::StaticMemberExpression(m) = sub.kind()
                        && m.optional
                        && let Expression::Identifier(id) = m.object.get_inner_expression()
                        && asserted.contains(id.name.as_str())
                        && let Some(q) = self.text()[m.object.span().end as usize..m.property.span.start as usize].find("?.")
                    {
                        let q_pos = m.object.span().end + q as u32;
                        if let Some(c) = self.single_edit(
                            "n16-opt-chain-after-assert",
                            format!("replace `{}` optional chain with `.` after `assert({})`", id.name, id.name),
                            q_pos,
                            q_pos + 1,
                            String::new(),
                        ) {
                            out.push(c);
                        }
                    }
                }
            }
        }
        out
    }

    /// `N18: dev-only-guard-tree-shaking`: wrap dev diagnostics (`console.assert`/`assertUsage`) in `if (import.meta.env.DEV)` in browser modules.
    fn mined_n18_dev_only_guard(&self) -> Vec<RewriteCandidate> {
        let mut out = Vec::new();
        if !self.ctx.is_browser || self.ctx.is_test {
            return out;
        }
        for n in self.semantic.nodes().iter() {
            let AstKind::ExpressionStatement(es) = n.kind() else { continue };
            let Expression::CallExpression(call) = es.expression.get_inner_expression() else { continue };
            let is_dev_diag = match call.callee.get_inner_expression() {
                Expression::StaticMemberExpression(m) => {
                    matches!(m.object.get_inner_expression(), Expression::Identifier(id) if id.name == "console")
                        && matches!(m.property.name.as_str(), "assert" | "debug")
                }
                Expression::Identifier(id) => matches!(id.name.as_str(), "assertWarning" | "assertUsage"),
                _ => false,
            };
            if !is_dev_diag {
                continue;
            }
            // Skip if already guarded by `DEV` / `NODE_ENV`.
            let guarded = self.semantic.nodes().ancestor_kinds(n.id()).any(|k| {
                matches!(k, AstKind::IfStatement(ifs) if self.slice(ifs.test.span()).contains("DEV") || self.slice(ifs.test.span()).contains("NODE_ENV"))
            });
            if guarded {
                continue;
            }
            let indent = line_indent(self.text(), es.span.start as usize);
            let nl = self.nl();
            let raw = self.slice(es.span).trim();
            let repl = format!("if (import.meta.env.DEV) {{{nl}{indent}  {raw}{nl}{indent}}}");
            if let Some(c) = self.single_edit(
                "n18-dev-only-guard",
                "guard dev diagnostic behind `if (import.meta.env.DEV)`".to_string(),
                es.span.start,
                es.span.end,
                repl,
            ) {
                out.push(c);
            }
        }
        out
    }

    // ========================================================================
    // Part B: S2:PruneLocal (ALL 16 Rules!)
    // ========================================================================

    /// `unnecessary-condition`: `nonNull?.prop` -> `nonNull.prop`, `nonNull ?? d` -> `nonNull`, constant `if`/`?:`/`&&`/`||`.
    fn fix_unnecessary_condition(&self, f: &ExprFinding<'_>) -> Vec<RewriteCandidate> {
        let mut out = Vec::new();
        let raw_span = self.text().get(f.start as usize..f.end as usize).unwrap_or("");
        // Case 1: Optional chaining token `?.` directly flagged (`nonNull?.prop` -> `nonNull.prop`, `nonNull?.[k]` -> `nonNull[k]`, `nonNull?.()` -> `nonNull()`).
        if raw_span == "?." {
            let next_char = self.text().get(f.end as usize..).and_then(|s| s.chars().next());
            let repl = if matches!(next_char, Some('[' | '(')) { "" } else { "." };
            if let Some(c) = self.single_edit(
                "prune-optional-chain",
                "remove unnecessary `?.` on non-nullish value".to_string(),
                f.start,
                f.end,
                repl.to_string(),
            ) {
                out.push(c);
                return out;
            }
        }
        if let Some(node) = self.node_at(f.start, f.end) {
            match self.semantic.nodes().kind(node) {
                AstKind::ChainExpression(chain) => match &chain.expression {
                    ChainElement::StaticMemberExpression(m) if m.optional => {
                        if let Some(q) = self.text()[m.object.span().end as usize..m.property.span.start as usize].find("?.") {
                            let q_pos = m.object.span().end + q as u32;
                            if let Some(c) = self.single_edit(
                                "prune-optional-chain",
                                format!("replace unnecessary `?.{}` with `.{}`", m.property.name, m.property.name),
                                q_pos,
                                q_pos + 1,
                                String::new(),
                            ) {
                                out.push(c);
                            }
                        }
                    }
                    ChainElement::ComputedMemberExpression(m) if m.optional => {
                        if let Some(q) = self.text()[m.object.span().end as usize..m.expression.span().start as usize].find("?.") {
                            let q_pos = m.object.span().end + q as u32;
                            if let Some(c) = self.single_edit(
                                "prune-optional-chain",
                                "remove unnecessary `?.` on non-nullish index".to_string(),
                                q_pos,
                                q_pos + 2,
                                String::new(),
                            ) {
                                out.push(c);
                            }
                        }
                    }
                    ChainElement::CallExpression(call) if call.optional => {
                        if let Some(q) = self.text()[call.callee.span().end as usize..call.span.end as usize].find("?.") {
                            let q_pos = call.callee.span().end + q as u32;
                            if let Some(c) = self.single_edit(
                                "prune-optional-chain",
                                "remove unnecessary `?.` on non-nullish call".to_string(),
                                q_pos,
                                q_pos + 2,
                                String::new(),
                            ) {
                                out.push(c);
                            }
                        }
                    }
                    _ => {}
                },
                AstKind::StaticMemberExpression(m) if m.optional => {
                    if let Some(q) = self.text()[m.object.span().end as usize..m.property.span.start as usize].find("?.") {
                        let q_pos = m.object.span().end + q as u32;
                        if let Some(c) = self.single_edit(
                            "prune-optional-chain",
                            format!("replace unnecessary `?.{}` with `.{}`", m.property.name, m.property.name),
                            q_pos,
                            q_pos + 1,
                            String::new(),
                        ) {
                            out.push(c);
                        }
                    }
                }
                AstKind::ComputedMemberExpression(m) if m.optional => {
                    if let Some(q) = self.text()[m.object.span().end as usize..m.expression.span().start as usize].find("?.") {
                        let q_pos = m.object.span().end + q as u32;
                        if let Some(c) = self.single_edit(
                            "prune-optional-chain",
                            "remove unnecessary `?.` on non-nullish index".to_string(),
                            q_pos,
                            q_pos + 2,
                            String::new(),
                        ) {
                            out.push(c);
                        }
                    }
                }
                AstKind::CallExpression(call) if call.optional => {
                    if let Some(q) = self.text()[call.callee.span().end as usize..call.span.end as usize].find("?.") {
                        let q_pos = call.callee.span().end + q as u32;
                        if let Some(c) = self.single_edit(
                            "prune-optional-chain",
                            "remove unnecessary `?.` on non-nullish call".to_string(),
                            q_pos,
                            q_pos + 2,
                            String::new(),
                        ) {
                            out.push(c);
                        }
                    }
                }
                AstKind::LogicalExpression(l) if l.operator == LogicalOperator::Coalesce => {
                    let keep = if f.message.contains("always nullish") {
                        self.slice(l.right.span()).trim()
                    } else {
                        self.slice(l.left.span()).trim()
                    };
                    if let Some(c) = self.single_edit(
                        "prune-unnecessary-coalesce",
                        format!("replace unnecessary `??` with `{keep}`"),
                        l.span.start,
                        l.span.end,
                        keep.to_string(),
                    ) {
                        out.push(c);
                    }
                }
                _ => {
                    // Check parent context: `if (cond)`, `cond ? a : b`, `cond ?? fallback`, `cond && b`, `cond || b`.
                    let truthy = f.message.contains("always truthy") || f.message.contains("never nullish");
                    let falsy = f.message.contains("always falsy") || f.message.contains("always nullish");
                    if let Some((_, pkind)) = self.parent(node) {
                        match pkind {
                            AstKind::IfStatement(ifs) if ifs.test.span().contains_inclusive(OxcSpan::new(f.start, f.end)) => {
                                if truthy {
                                    if let Some(c) = self.unwrap_if_branch(ifs, true, "prune-always-truthy-if") {
                                        out.push(c);
                                    }
                                } else if falsy && let Some(c) = self.unwrap_if_branch(ifs, false, "prune-always-falsy-if") {
                                    out.push(c);
                                }
                            }
                            AstKind::ConditionalExpression(cond) if cond.test.span().contains_inclusive(OxcSpan::new(f.start, f.end)) => {
                                if truthy || falsy {
                                    let kept = if truthy {
                                        self.slice(cond.consequent.span()).trim()
                                    } else {
                                        self.slice(cond.alternate.span()).trim()
                                    };
                                    if let Some(c) = self.single_edit(
                                        "prune-constant-ternary",
                                        format!("replace constant ternary with `{kept}`"),
                                        cond.span.start,
                                        cond.span.end,
                                        kept.to_string(),
                                    ) {
                                        out.push(c);
                                    }
                                }
                            }
                            AstKind::LogicalExpression(l) if l.left.span().contains_inclusive(OxcSpan::new(f.start, f.end)) => {
                                let kept = match (l.operator, truthy, falsy) {
                                    (LogicalOperator::Coalesce, true, _) => Some(self.slice(l.left.span()).trim()),
                                    (LogicalOperator::Coalesce, _, true) => Some(self.slice(l.right.span()).trim()),
                                    (LogicalOperator::And, true, _) => Some(self.slice(l.right.span()).trim()),
                                    (LogicalOperator::And, _, true) => Some(self.slice(l.left.span()).trim()),
                                    (LogicalOperator::Or, true, _) => Some(self.slice(l.left.span()).trim()),
                                    (LogicalOperator::Or, _, true) => Some(self.slice(l.right.span()).trim()),
                                    _ => None,
                                };
                                if let Some(k) = kept
                                    && let Some(c) = self.single_edit(
                                        "prune-constant-logical",
                                        format!("simplify constant logical expression to `{k}`"),
                                        l.span.start,
                                        l.span.end,
                                        k.to_string(),
                                    )
                                {
                                    out.push(c);
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
        out
    }

    fn unwrap_if_branch(&self, ifs: &oxc_ast::ast::IfStatement<'a>, take_then: bool, strategy: &'static str) -> Option<RewriteCandidate> {
        let indent = line_indent(self.text(), ifs.span.start as usize);
        let nl = self.nl();
        let chosen = if take_then { Some(&ifs.consequent) } else { ifs.alternate.as_ref() };
        match chosen {
            Some(Statement::BlockStatement(b)) => {
                let inner = self.text().get(b.span.start as usize + 1..b.span.end as usize - 1)?;
                let unwrapped = reindent_block(inner, indent, nl);
                self.single_edit(strategy, "prune dead branch and unwrap live branch".to_string(), ifs.span.start, ifs.span.end, unwrapped)
            }
            Some(stmt) => {
                let s = self.slice(stmt.span()).trim().to_string();
                self.single_edit(strategy, "prune dead branch".to_string(), ifs.span.start, ifs.span.end, s)
            }
            None if self.is_pure_span(ifs.test.span()) => {
                self.delete_stmt(strategy, "delete dead `if` branch".to_string(), ifs.span.start, ifs.span.end)
            }
            None => None,
        }
    }

    /// `unused-binding`: delete unused pure variable, destructured prop, import specifier/declaration, or local decl.
    fn fix_unused_binding(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.node_at(f.start, f.end)?;
        for anc in self.semantic.nodes().ancestors(node) {
            match anc.kind() {
                AstKind::ImportSpecifier(spec) => {
                    let (_, AstKind::ImportDeclaration(decl)) = self.parent(anc.id())? else { return None };
                    let specs = decl.specifiers.as_ref()?;
                    let named: Vec<_> = specs.iter().filter(|s| matches!(s, ImportDeclarationSpecifier::ImportSpecifier(_))).collect();
                    if specs.len() == 1 {
                        return self.delete_stmt(
                            "prune-unused-import",
                            format!("delete unused import `{}`", spec.local.name),
                            decl.span.start,
                            decl.span.end,
                        );
                    }
                    if named.len() == 1 {
                        // Has default specifier alongside this single named specifier: `import Def, { x } from '...'` -> `import Def from '...'`
                        let default_spec = specs.iter().find(|s| matches!(s, ImportDeclarationSpecifier::ImportDefaultSpecifier(_)))?;
                        let after_brace = self.text()[spec.span.end as usize..decl.source.span.start as usize].find('}')?;
                        let close_end = spec.span.end as usize + after_brace + 1;
                        return self.single_edit(
                            "prune-unused-import-spec",
                            format!("remove unused named import `{}`", spec.local.name),
                            default_spec.span().end,
                            close_end as u32,
                            String::new(),
                        );
                    }
                    let (ds, de) = comma_item_deletion_bounds(self.text(), spec.span.start as usize, spec.span.end as usize);
                    return self.single_edit(
                        "prune-unused-import-spec",
                        format!("remove unused import specifier `{}`", spec.local.name),
                        ds as u32,
                        de as u32,
                        String::new(),
                    );
                }
                AstKind::ImportDefaultSpecifier(spec) => {
                    let (_, AstKind::ImportDeclaration(decl)) = self.parent(anc.id())? else { return None };
                    let specs = decl.specifiers.as_ref()?;
                    if specs.len() == 1 {
                        return self.delete_stmt(
                            "prune-unused-import",
                            format!("delete unused default import `{}`", spec.local.name),
                            decl.span.start,
                            decl.span.end,
                        );
                    }
                    let (ds, de) = comma_item_deletion_bounds(self.text(), spec.span.start as usize, spec.span.end as usize);
                    return self.single_edit(
                        "prune-unused-import-spec",
                        format!("remove unused default import `{}`", spec.local.name),
                        ds as u32,
                        de as u32,
                        String::new(),
                    );
                }
                AstKind::ImportNamespaceSpecifier(spec) => {
                    let (_, AstKind::ImportDeclaration(decl)) = self.parent(anc.id())? else { return None };
                    return self.delete_stmt(
                        "prune-unused-import",
                        format!("delete unused namespace import `{}`", spec.local.name),
                        decl.span.start,
                        decl.span.end,
                    );
                }
                AstKind::BindingProperty(bp) => {
                    // Unused property in object destructuring `const { a, b } = obj`
                    let (_, AstKind::ObjectPattern(pat)) = self.parent(anc.id())? else { return None };
                    if pat.properties.len() > 1 || pat.rest.is_some() {
                        let (ds, de) = comma_item_deletion_bounds(self.text(), bp.span.start as usize, bp.span.end as usize);
                        return self.single_edit(
                            "prune-unused-destructure",
                            "remove unused destructured property".to_string(),
                            ds as u32,
                            de as u32,
                            String::new(),
                        );
                    }
                    // Fall through to VariableDeclarator if it's the sole destructured binding.
                }
                AstKind::VariableDeclarator(d) => {
                    let (_, AstKind::VariableDeclaration(vd)) = self.parent(anc.id())? else { return None };
                    if let Some(init) = &d.init
                        && !self.is_pure_span(init.span())
                    {
                        return None;
                    }
                    if vd.declarations.len() == 1 {
                        return self.delete_stmt(
                            "prune-unused-var",
                            "delete unused local variable".to_string(),
                            vd.span.start,
                            vd.span.end,
                        );
                    }
                    let (ds, de) = comma_item_deletion_bounds(self.text(), d.span.start as usize, d.span.end as usize);
                    return self.single_edit(
                        "prune-unused-var",
                        "remove unused declarator".to_string(),
                        ds as u32,
                        de as u32,
                        String::new(),
                    );
                }
                AstKind::Function(fn_) if fn_.is_declaration() => {
                    return self.delete_stmt("prune-unused-fn", "delete unused local function".to_string(), fn_.span.start, fn_.span.end);
                }
                AstKind::Class(cls) if cls.is_declaration() => {
                    return self.delete_stmt("prune-unused-class", "delete unused local class".to_string(), cls.span.start, cls.span.end);
                }
                AstKind::TSTypeAliasDeclaration(t) => {
                    return self.delete_stmt("prune-unused-type", format!("delete unused type `{}`", t.id.name), t.span.start, t.span.end);
                }
                AstKind::TSInterfaceDeclaration(i) => {
                    return self.delete_stmt(
                        "prune-unused-interface",
                        format!("delete unused interface `{}`", i.id.name),
                        i.span.start,
                        i.span.end,
                    );
                }
                _ => {}
            }
        }
        None
    }

    /// `import-alias`: `import { a as b }` -> `import { a }` and rename every local reference (preserving `{ b }` -> `{ b: a }` shorthand!).
    fn fix_import_alias(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::ImportSpecifier(_)))?;
        let AstKind::ImportSpecifier(spec) = self.semantic.nodes().kind(node) else { return None };
        let ModuleExportName::IdentifierName(imported) = &spec.imported else { return None };
        let orig = imported.name.as_str();
        let alias = spec.local.name.as_str();
        if orig == alias {
            return None;
        }
        let sym = spec.local.symbol_id.get()?;
        let scoping = self.semantic.scoping();
        // Verify `orig` is not shadowed at any reference site.
        for r in scoping.get_resolved_references(sym) {
            let scope = self.semantic.nodes().get_node(r.node_id()).scope_id();
            if scoping.find_binding(scope, orig.into()).is_some() {
                return None;
            }
        }
        let mut edits = vec![(spec.span.start, spec.span.end, orig.to_string())];
        for r in scoping.get_resolved_references(sym) {
            let r_id = r.node_id();
            let sp = self.semantic.nodes().kind(r_id).span();
            if let Some((_, AstKind::ObjectProperty(p))) = self.parent(r_id)
                && p.shorthand
            {
                edits.push((p.span.start, p.span.end, format!("{alias}: {orig}")));
            } else {
                edits.push((sp.start, sp.end, orig.to_string()));
            }
        }
        self.make_candidate("drop-import-alias", format!("drop alias `as {alias}` and use `{orig}` directly"), edits, None, false)
    }

    /// `zombie-branch`: prune statically unreachable branch of `if`.
    fn fix_zombie_branch(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let if_id = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::IfStatement(_)))?;
        let AstKind::IfStatement(ifs) = self.semantic.nodes().kind(if_id) else { return None };
        let dead_if = f.message.contains("the `if` branch never runs");
        let dead_else = f.message.contains("the `else` branch never runs");
        if dead_else {
            self.unwrap_if_branch(ifs, true, "prune-zombie-else")
        } else if dead_if {
            self.unwrap_if_branch(ifs, false, "prune-zombie-if")
        } else {
            None
        }
    }

    /// `identical-branches`: collapse `if (c) { A } else { A }` -> `A` (preserving impure `c`), `c ? A : A` -> `A`, duplicate `switch` case.
    fn fix_identical_branches(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| {
            matches!(k, AstKind::IfStatement(_) | AstKind::ConditionalExpression(_) | AstKind::SwitchCase(_))
        })?;
        match self.semantic.nodes().kind(node) {
            AstKind::IfStatement(ifs) => {
                let indent = line_indent(self.text(), ifs.span.start as usize);
                let nl = self.nl();
                let body = match &ifs.consequent {
                    Statement::BlockStatement(b) => {
                        let inner = self.text().get(b.span.start as usize + 1..b.span.end as usize - 1)?;
                        reindent_block(inner, indent, nl)
                    }
                    other => self.slice(other.span()).trim().to_string(),
                };
                let repl = if self.is_pure_span(ifs.test.span()) {
                    body
                } else {
                    let test = self.slice(ifs.test.span()).trim();
                    let semi = if self.text().contains(";\n") { ";" } else { "" };
                    format!("{test}{semi}{nl}{indent}{body}")
                };
                self.single_edit(
                    "collapse-identical-branches",
                    "collapse identical `if`/`else` branches".to_string(),
                    ifs.span.start,
                    ifs.span.end,
                    repl,
                )
            }
            AstKind::ConditionalExpression(c) => {
                if !self.is_pure_span(c.test.span()) {
                    return None;
                }
                let cons = self.slice(c.consequent.span()).trim().to_string();
                self.single_edit(
                    "collapse-identical-ternary",
                    format!("collapse identical ternary to `{cons}`"),
                    c.span.start,
                    c.span.end,
                    cons,
                )
            }
            AstKind::SwitchCase(case) => self.delete_stmt(
                "remove-identical-switch-case",
                "remove switch case repeating identical statements".to_string(),
                case.span.start,
                case.span.end,
            ),
            _ => None,
        }
    }

    /// `unused-expression-statement`: delete pure no-op expression statement (`a === b;`, `x.y;`).
    fn fix_unused_expression_statement(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::ExpressionStatement(_)))?;
        let AstKind::ExpressionStatement(es) = self.semantic.nodes().kind(node) else { return None };
        if !self.is_pure_span(es.expression.span()) {
            return None;
        }
        self.delete_stmt("delete-unused-expr-stmt", "delete pure no-op expression statement".to_string(), es.span.start, es.span.end)
    }

    /// `unused-parameter`: remove trailing unused param on closed 0-caller fn, or prefix `_`.
    fn fix_unused_parameter(&self, f: &ExprFinding<'_>) -> Vec<RewriteCandidate> {
        let mut out = Vec::new();
        let Some(node) = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::FormalParameter(_))) else {
            return out;
        };
        let AstKind::FormalParameter(param) = self.semantic.nodes().kind(node) else { return out };
        let Some(id) = param.pattern.get_binding_identifier() else { return out };
        let fn_node = self.enclosing_function_node(node);
        let fn_info = fn_node.and_then(|fn_id| self.fn_summary_at(self.semantic.nodes().kind(fn_id).span()));
        // Candidate 1: remove trailing parameter when function is closed and has 0 callers (or no extra args).
        if let Some((_, AstKind::FormalParameters(params))) = self.parent(node)
            && params.items.last().is_some_and(|last| last.span == param.span)
            && fn_info.is_some_and(|info| info.closed && info.caller_count == 0)
        {
            let (ds, de) = comma_item_deletion_bounds(self.text(), param.span.start as usize, param.span.end as usize);
            if let Some(c) = self.single_edit(
                "remove-unused-param",
                format!("remove unused trailing parameter `{}`", id.name),
                ds as u32,
                de as u32,
                String::new(),
            ) {
                out.push(c);
            }
        }
        // Candidate 2: prefix `_` (always preserves signature compatibility).
        if let Some(c) = self.single_edit(
            "prefix-unused-param",
            format!("prefix unused parameter `{}` with `_`", id.name),
            id.span.start,
            id.span.end,
            format!("_{}", id.name),
        ) {
            out.push(c);
        }
        out
    }

    /// `stale-parameter-doc`: delete stale JSDoc `@param` line naming a removed parameter.
    fn fix_stale_parameter_doc(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        // Message format: `` `@param foo` documents a parameter this function does not have ``
        let stale_name = f.message.strip_prefix("`@param ")?.split('`').next()?;
        let comment = self.program.comments.iter().find(|c| c.span.start <= f.start && f.end <= c.span.end)?;
        let raw = self.slice(comment.span);
        let nl = self.nl();
        let mut kept = Vec::new();
        let mut removed = false;
        for line in raw.lines() {
            if let Some(pos) = line.find("@param") {
                let tag = &line[pos + "@param".len()..];
                let mut words = tag.split_whitespace();
                let mut name = words.next().unwrap_or("");
                if name.starts_with('{') {
                    name = tag[tag.find('}').map_or(0, |i| i + 1)..].split_whitespace().next().unwrap_or("");
                }
                let clean =
                    name.trim_start_matches('[').trim_end_matches(']').split(['=', '.']).next().unwrap_or("").trim_start_matches("...");
                if clean == stale_name {
                    removed = true;
                    continue;
                }
            }
            kept.push(line);
        }
        if !removed {
            return None;
        }
        let body_empty =
            kept.iter().all(|l| l.trim().trim_start_matches("/**").trim_end_matches("*/").trim_start_matches('*').trim().is_empty());
        if body_empty {
            return self.delete_stmt(
                "delete-stale-jsdoc",
                format!("remove empty JSDoc after dropping `@param {stale_name}`"),
                comment.span.start,
                comment.span.end,
            );
        }
        let repl = kept.join(nl);
        self.single_edit(
            "remove-stale-param-doc",
            format!("remove stale `@param {stale_name}` tag"),
            comment.span.start,
            comment.span.end,
            repl,
        )
    }

    /// `unreachable-code`: delete unreachable statements after unconditional `return`/`throw`/`break`/`continue`.
    fn fix_unreachable_code(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.node_at(f.start, f.end)?;
        let (stmt_id, stmt_span) = self.enclosing_statement(node)?;
        // Delete from this unreachable statement through all subsequent consecutive statements in the same block.
        if let Some((_, pkind)) = self.parent(stmt_id) {
            let stmts: Option<&[Statement<'a>]> = match pkind {
                AstKind::BlockStatement(b) => Some(&b.body),
                AstKind::FunctionBody(b) => Some(&b.statements),
                AstKind::SwitchCase(c) => Some(&c.consequent),
                _ => None,
            };
            if let Some(stmts) = stmts
                && let Some(idx) = stmts.iter().position(|s| s.span() == stmt_span)
            {
                let mut end = stmt_span.end;
                for later in &stmts[idx + 1..] {
                    if matches!(later, Statement::FunctionDeclaration(_)) {
                        break;
                    }
                    end = later.span().end;
                }
                return self.delete_stmt("prune-unreachable-code", "delete unreachable code after exit".to_string(), stmt_span.start, end);
            }
        }
        self.delete_stmt("prune-unreachable-code", "delete unreachable statement".to_string(), stmt_span.start, stmt_span.end)
    }

    /// `repeated-condition`: remove duplicate clause in `if/else if` or `&&`/`||` chain.
    fn fix_repeated_condition(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, is_expr_kind)?;
        let span = self.semantic.nodes().kind(node).span();
        if let Some((parent_id, pkind)) = self.parent(node) {
            match pkind {
                AstKind::LogicalExpression(l) => {
                    let keep = if l.right.span().contains_inclusive(span) {
                        self.slice(l.left.span()).trim().to_string()
                    } else if l.left.span().contains_inclusive(span) {
                        self.slice(l.right.span()).trim().to_string()
                    } else {
                        return None;
                    };
                    return self.single_edit(
                        "prune-repeated-logical",
                        format!("remove duplicate operand in `{}` chain", l.operator.as_str()),
                        l.span.start,
                        l.span.end,
                        keep,
                    );
                }
                AstKind::IfStatement(ifs) if ifs.test.span().contains_inclusive(span) => {
                    // Duplicate `else if (cond) { ... }` inside parent `IfStatement`.
                    if let Some((_, AstKind::IfStatement(parent_if))) = self.parent(parent_id)
                        && parent_if.alternate.as_ref().is_some_and(|a| a.span() == ifs.span)
                    {
                        let cons_end = parent_if.consequent.span().end;
                        let repl = match &ifs.alternate {
                            Some(tail) => format!(" else {}", self.slice(tail.span())),
                            None => String::new(),
                        };
                        return self.single_edit(
                            "prune-repeated-elseif",
                            "remove duplicate `else if` branch".to_string(),
                            cons_end,
                            ifs.span.end,
                            repl,
                        );
                    }
                }
                _ => {}
            }
        }
        None
    }

    /// `single-iteration-loop`: unwrap loop that unconditionally exits on first pass.
    fn fix_single_iteration_loop(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| {
            matches!(k, AstKind::WhileStatement(_) | AstKind::DoWhileStatement(_) | AstKind::ForStatement(_) | AstKind::ForOfStatement(_))
        })?;
        let nl = self.nl();
        match self.semantic.nodes().kind(node) {
            AstKind::WhileStatement(w) => {
                let test = self.slice(w.test.span()).trim();
                let body = strip_trailing_break(self.text(), &w.body)?;
                let repl = format!("if ({test}) {body}");
                self.single_edit(
                    "unwrap-single-iter-while",
                    "replace single-iteration `while` with `if`".to_string(),
                    w.span.start,
                    w.span.end,
                    repl,
                )
            }
            AstKind::DoWhileStatement(dw) => {
                let indent = line_indent(self.text(), dw.span.start as usize);
                let body = strip_trailing_break(self.text(), &dw.body)?;
                let inner = body.strip_prefix('{').and_then(|s| s.strip_suffix('}')).unwrap_or(&body);
                let repl = reindent_block(inner, indent, nl);
                self.single_edit(
                    "unwrap-single-iter-dowhile",
                    "unwrap single-iteration `do..while` loop".to_string(),
                    dw.span.start,
                    dw.span.end,
                    repl,
                )
            }
            _ => None,
        }
    }

    /// `stale-comment-reference`: delete single-line comment whose sole subject was removed, or strip stale reference.
    fn fix_stale_comment_reference(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let comment = self.program.comments.iter().find(|c| c.span.start <= f.start && f.end <= c.span.end)?;
        if comment.is_line() {
            return self.delete_stmt(
                "delete-stale-comment",
                "remove comment referencing deleted declaration".to_string(),
                comment.span.start,
                comment.span.end,
            );
        }
        None
    }

    /// `defensive-fallback-chain` (+ `N16`): replace `a?.b?.c ?? ''` with direct `a.b.c` (plus optional `assert(a)` variant).
    fn fix_defensive_fallback_chain(&self, f: &ExprFinding<'_>) -> Vec<RewriteCandidate> {
        let mut out = Vec::new();
        let Some(node) = self.find_kind(f.start, f.end, |k| matches!(k, AstKind::LogicalExpression(_))) else {
            return out;
        };
        let AstKind::LogicalExpression(l) = self.semantic.nodes().kind(node) else { return out };
        let left_raw = self.slice(l.left.span()).trim();
        let direct = left_raw.replace("?.", ".");
        if direct == left_raw {
            return out;
        }
        if let Some(c) = self.single_edit(
            "n16-direct-chain",
            format!("replace defensive `{left_raw} {} ...` with `{direct}`", l.operator.as_str()),
            l.span.start,
            l.span.end,
            direct.clone(),
        ) {
            out.push(c);
        }
        // Variant 2 (N16): synthesize `assert(root)` + direct chain when repo has an assert helper.
        if let Some((assert_name, rel_import)) = &self.ctx.assert_helper
            && let Some(root) = direct.split('.').next().map(str::to_string)
            && let Some((_, stmt_span)) = self.enclosing_statement(node)
        {
            let indent = line_indent(self.text(), stmt_span.start as usize);
            let nl = self.nl();
            let semi = if self.text().contains(";\n") { ";" } else { "" };
            let ins_stmt = line_start(self.text(), stmt_span.start as usize) as u32;
            let mut edits =
                vec![(ins_stmt, ins_stmt, format!("{indent}{assert_name}({root}){semi}{nl}")), (l.span.start, l.span.end, direct)];
            if !contains_ident(self.text(), assert_name) {
                let ins_hdr = header_insert_offset(self.text()) as u32;
                edits.push((ins_hdr, ins_hdr, format!("import {{ {assert_name} }} from '{rel_import}'{semi}{nl}")));
            }
            if let Some(c) = self.make_candidate(
                "n16-assert-and-direct-chain",
                format!("assert `{root}` once and read without `?.`"),
                edits,
                None,
                false,
            ) {
                out.push(c);
            }
        }
        out
    }

    /// `empty-control-block`: delete empty `if (pure) {}`, drop empty `else {}`, or invert `if (c) {} else { B }` -> `if (!c) { B }`.
    fn fix_empty_control_block(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| {
            matches!(
                k,
                AstKind::BlockStatement(_)
                    | AstKind::IfStatement(_)
                    | AstKind::WhileStatement(_)
                    | AstKind::ForStatement(_)
                    | AstKind::ForOfStatement(_)
                    | AstKind::ForInStatement(_)
            )
        })?;
        match self.semantic.nodes().kind(node) {
            AstKind::BlockStatement(b) => {
                if let Some((_, AstKind::IfStatement(ifs))) = self.parent(node)
                    && ifs.alternate.as_ref().is_some_and(|a| a.span() == b.span)
                {
                    return self.single_edit(
                        "drop-empty-else",
                        "drop empty `else {}` block".to_string(),
                        ifs.consequent.span().end,
                        b.span.end,
                        String::new(),
                    );
                }
                None
            }
            AstKind::IfStatement(ifs) => {
                if let Some(alt) = &ifs.alternate {
                    let inv = negate_expr_text(self.text(), &ifs.test);
                    let alt_text = self.slice(alt.span()).trim();
                    let repl = format!("if ({inv}) {alt_text}");
                    return self.single_edit(
                        "invert-empty-if",
                        format!("invert empty `if` to `if ({inv})`"),
                        ifs.span.start,
                        ifs.span.end,
                        repl,
                    );
                }
                if self.is_pure_span(ifs.test.span()) {
                    return self.delete_stmt("delete-empty-if", "delete empty `if` statement".to_string(), ifs.span.start, ifs.span.end);
                }
                None
            }
            AstKind::WhileStatement(w) if self.is_pure_span(w.test.span()) => {
                self.delete_stmt("delete-empty-loop", "delete empty `while` loop".to_string(), w.span.start, w.span.end)
            }
            _ => None,
        }
    }

    /// `unused-private-class-member`: delete unread `#private` / `private` field, method, or accessor.
    fn fix_unused_private_class_member(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let node = self.find_kind(f.start, f.end, |k| {
            matches!(k, AstKind::PropertyDefinition(_) | AstKind::MethodDefinition(_) | AstKind::AccessorProperty(_))
        })?;
        let span = self.semantic.nodes().kind(node).span();
        self.delete_stmt("delete-unused-private-member", "delete unused private class member".to_string(), span.start, span.end)
    }

    /// `unused-suppression`: delete stale `slopzero-ignore` comment directive.
    fn fix_unused_suppression(&self, f: &ExprFinding<'_>) -> Option<RewriteCandidate> {
        let ls = line_start(self.text(), f.start as usize);
        let le = self.text()[ls..].find('\n').map_or(self.text().len(), |i| ls + i);
        let before = &self.text()[ls..f.start as usize];
        if before.trim().is_empty() {
            let del_end = if le < self.text().len() { le + 1 } else { le };
            self.single_edit(
                "delete-unused-suppression",
                "delete unused `slopzero-ignore` directive".to_string(),
                ls as u32,
                del_end as u32,
                String::new(),
            )
        } else {
            // Trailing inline comment on a code line.
            let mut trim_start = f.start as usize;
            while trim_start > ls && matches!(self.text().as_bytes()[trim_start - 1], b' ' | b'\t') {
                trim_start -= 1;
            }
            self.single_edit(
                "delete-unused-suppression",
                "delete unused trailing `slopzero-ignore` directive".to_string(),
                trim_start as u32,
                f.end,
                String::new(),
            )
        }
    }
}

// ============================================================================
// Part 3: Pure Helper Functions
// ============================================================================

fn collect_and_chain<'a>(expr: &'a Expression<'a>, out: &mut Vec<&'a Expression<'a>>) {
    if let Expression::LogicalExpression(l) = expr.get_inner_expression()
        && l.operator == LogicalOperator::And
    {
        collect_and_chain(&l.left, out);
        collect_and_chain(&l.right, out);
    } else {
        out.push(expr);
    }
}

/// Extract `x` from `x`, `x != null`, `x !== undefined`, `x !== null`, `x !== null && x !== undefined`.
fn strip_non_null_guard<'t>(text: &'t str, expr: &Expression<'_>) -> Option<&'t str> {
    match expr.get_inner_expression() {
        Expression::BinaryExpression(b) if matches!(b.operator, BinaryOperator::Inequality | BinaryOperator::StrictInequality) => {
            let is_n = |e: &Expression| {
                matches!(e.get_inner_expression(), Expression::NullLiteral(_))
                    || matches!(e.get_inner_expression(), Expression::Identifier(id) if id.name == "undefined")
            };
            if is_n(&b.right) {
                Some(b.left.span().source_text(text).trim())
            } else if is_n(&b.left) {
                Some(b.right.span().source_text(text).trim())
            } else {
                None
            }
        }
        Expression::LogicalExpression(l) if l.operator == LogicalOperator::And => {
            let a = strip_non_null_guard(text, &l.left)?;
            let b = strip_non_null_guard(text, &l.right)?;
            (a == b).then_some(a)
        }
        other => Some(other.span().source_text(text).trim()),
    }
}

fn assigned_expr<'b, 'a>(branch: &'b Statement<'a>, name: &str) -> Option<&'b Expression<'a>> {
    let stmt = match branch {
        Statement::BlockStatement(b) if b.body.len() == 1 => &b.body[0],
        Statement::BlockStatement(_) => return None,
        other => other,
    };
    let Statement::ExpressionStatement(es) = stmt else { return None };
    let Expression::AssignmentExpression(a) = &es.expression else { return None };
    let AssignmentTarget::AssignmentTargetIdentifier(t) = &a.left else { return None };
    (a.operator == AssignmentOperator::Assign && t.name == name).then_some(&a.right)
}

fn negate_expr_text(text: &str, expr: &Expression<'_>) -> String {
    match expr.get_inner_expression() {
        Expression::BooleanLiteral(b) => if b.value { "false" } else { "true" }.to_string(),
        Expression::UnaryExpression(u) if u.operator == UnaryOperator::LogicalNot => u.argument.span().source_text(text).trim().to_string(),
        Expression::BinaryExpression(b) => {
            let flipped = match b.operator {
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
            if let Some(op) = flipped {
                format!("{} {op} {}", b.left.span().source_text(text).trim(), b.right.span().source_text(text).trim())
            } else {
                format!("!({})", expr.span().source_text(text).trim())
            }
        }
        other => {
            let raw = other.span().source_text(text).trim();
            if expr_precedence(other) >= 14 { format!("!{raw}") } else { format!("!({raw})") }
        }
    }
}

/// Invert a double-negative or negative boolean identifier into a clean positive name.
fn invert_negative_name(name: &str) -> Option<String> {
    if let Some(rest) = name.strip_prefix("isNot")
        && rest.starts_with(|c: char| c.is_ascii_uppercase())
    {
        return Some(format!("is{rest}"));
    }
    if let Some(rest) = name.strip_prefix("hasNo")
        && rest.starts_with(|c: char| c.is_ascii_uppercase())
    {
        return Some(format!("has{rest}"));
    }
    if let Some(rest) = name.strip_prefix("disableNo")
        && rest.starts_with(|c: char| c.is_ascii_uppercase())
    {
        return Some(format!("enable{rest}"));
    }
    let replacements = [
        ("notDisabled", "enabled"),
        ("notEmpty", "nonEmpty"),
        ("notHidden", "visible"),
        ("notInactive", "active"),
        ("notInvalid", "valid"),
        ("notMissing", "present"),
        ("notUnavailable", "available"),
        ("dontSkip", "shouldKeep"),
        ("noSkip", "shouldKeep"),
        ("noCache", "useCache"),
    ];
    for (neg, pos) in replacements {
        if name == neg {
            return Some(pos.to_string());
        }
    }
    if let Some(rest) = name.strip_prefix("no")
        && let Some(first) = rest.chars().next()
        && first.is_ascii_uppercase()
    {
        return Some(format!("{}{}", first.to_ascii_lowercase(), &rest[first.len_utf8()..]));
    }
    if let Some(rest) = name.strip_prefix("not")
        && let Some(first) = rest.chars().next()
        && first.is_ascii_uppercase()
    {
        return Some(format!("{}{}", first.to_ascii_lowercase(), &rest[first.len_utf8()..]));
    }
    None
}

fn derive_regex_const_name(raw: &str) -> String {
    let words: String = raw.chars().map(|c| if c.is_ascii_alphanumeric() { c.to_ascii_uppercase() } else { '_' }).collect();
    let trimmed: Vec<&str> = words.split('_').filter(|w| w.len() >= 2).take(3).collect();
    if trimmed.is_empty() { "REGEX_PATTERN".to_string() } else { format!("{}_RE", trimmed.join("_")) }
}

fn screaming_snake(value: &str, fallback: &str) -> String {
    let mut parts: Vec<String> = Vec::new();
    let mut cur = String::new();
    for ch in value.chars() {
        if ch.is_ascii_alphanumeric() {
            cur.push(ch.to_ascii_uppercase());
        } else if !cur.is_empty() {
            parts.push(std::mem::take(&mut cur));
            if parts.len() >= 4 {
                break;
            }
        }
    }
    if !cur.is_empty() && parts.len() < 4 {
        parts.push(cur);
    }
    let joined = parts.join("_");
    if joined.is_empty() || joined.as_bytes()[0].is_ascii_digit() {
        format!("{fallback}_{joined}").trim_end_matches('_').to_string()
    } else {
        joined
    }
}

fn dedent_block(text: &str, indent: &str) -> String {
    if indent.is_empty() {
        return text.to_string();
    }
    let nl = newline(text);
    text.lines().map(|l| l.strip_prefix(indent).unwrap_or(l)).collect::<Vec<_>>().join(nl)
}

fn reindent_block(inner: &str, target_indent: &str, nl: &str) -> String {
    let lines: Vec<&str> = inner.lines().collect();
    let start = lines.iter().position(|l| !l.trim().is_empty()).unwrap_or(lines.len());
    let end = lines.iter().rposition(|l| !l.trim().is_empty()).map_or(start, |i| i + 1);
    let body = &lines[start..end];
    let min_indent = body
        .iter()
        .filter(|l| !l.trim().is_empty())
        .map(|l| l.bytes().take_while(|b| *b == b' ' || *b == b'\t').count())
        .min()
        .unwrap_or(0);
    body.iter()
        .enumerate()
        .map(|(idx, l)| {
            if l.trim().is_empty() {
                String::new()
            } else {
                let stripped = &l[min_indent.min(l.len())..];
                if idx == 0 { stripped.to_string() } else { format!("{target_indent}{stripped}") }
            }
        })
        .collect::<Vec<_>>()
        .join(nl)
}

fn comma_item_deletion_bounds(text: &str, start: usize, end: usize) -> (usize, usize) {
    let bytes = text.as_bytes();
    // Prefer eating trailing `,` + horizontal whitespace/newline.
    let mut after = end;
    while after < bytes.len() && matches!(bytes[after], b' ' | b'\t') {
        after += 1;
    }
    if after < bytes.len() && bytes[after] == b',' {
        after += 1;
        while after < bytes.len() && matches!(bytes[after], b' ' | b'\t') {
            after += 1;
        }
        let ls = line_start(text, start);
        if text[ls..start].bytes().all(|b| b == b' ' || b == b'\t') && after < bytes.len() && bytes[after] == b'\n' {
            return (ls, after + 1);
        }
        return (start, after);
    }
    // Otherwise eat leading `,` + whitespace.
    let mut before = start;
    while before > 0 && matches!(bytes[before - 1], b' ' | b'\t' | b'\r' | b'\n') {
        before -= 1;
    }
    if before > 0 && bytes[before - 1] == b',' {
        return (before - 1, end);
    }
    (start, end)
}

fn is_plain_regex_literal(pat: &str) -> bool {
    !pat.is_empty() && !pat.chars().any(|c| matches!(c, '.' | '*' | '+' | '?' | '(' | ')' | '[' | ']' | '{' | '}' | '|' | '^' | '$' | '\\'))
}

fn quote_js_string(s: &str) -> String {
    format!("'{}'", s.replace('\\', "\\\\").replace('\'', "\\'"))
}

fn count_ident_occurrences(text: &str, ident: &str) -> usize {
    let bytes = text.as_bytes();
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'$';
    text.match_indices(ident)
        .filter(|&(idx, _)| {
            let left_ok = idx == 0 || !is_id(bytes[idx - 1]);
            let right = idx + ident.len();
            let right_ok = right == bytes.len() || !is_id(bytes[right]);
            left_ok && right_ok
        })
        .count()
}

fn is_computed_key(key: &PropertyKey<'_>) -> bool {
    !matches!(
        key,
        PropertyKey::StaticIdentifier(_)
            | PropertyKey::StaticStringLiteral(_)
            | PropertyKey::StaticNumericLiteral(_)
            | PropertyKey::PrivateIdentifier(_)
    )
}

fn prop_key_of<'a>(prop: &'a ObjectPropertyKind<'a>) -> Option<&'a str> {
    let ObjectPropertyKind::ObjectProperty(p) = prop else { return None };
    if is_computed_key(&p.key) { None } else { property_key_ident(&p.key) }
}

fn property_key_ident<'a>(key: &'a PropertyKey<'a>) -> Option<&'a str> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str()),
        PropertyKey::StaticStringLiteral(s) => s.value.as_str(),
        PropertyKey::StringLiteral(s) => s.value.as_str(),
        _ => None,
    }
}

fn class_el_key<'a>(el: &'a ClassElement<'a>) -> Option<&'a str> {
    match el {
        ClassElement::MethodDefinition(m) => property_key_ident(&m.key),
        ClassElement::PropertyDefinition(p) => property_key_ident(&p.key),
        ClassElement::AccessorProperty(p) => property_key_ident(&p.key),
        _ => None,
    }
}

fn jsx_attr_name<'a>(name: &'a JSXAttributeName<'a>) -> Option<&'a str> {
    match name {
        JSXAttributeName::Identifier(id) => Some(id.name.as_str()),
        _ => None,
    }
}

fn is_bidi_or_invisible(c: char) -> bool {
    matches!(
        c,
        '\u{202A}'..='\u{202E}'
            | '\u{2066}'..='\u{2069}'
            | '\u{200B}'..='\u{200F}'
            | '\u{2060}'..='\u{2064}'
            | '\u{FEFF}'
            | '\u{180E}'
            | '\u{3164}'
            | '\u{115F}'
            | '\u{1160}'
            | '\u{FFA0}'
            | '\u{061C}'
            | '\u{00AD}'
    )
}

fn strip_trailing_break(text: &str, body: &Statement<'_>) -> Option<String> {
    let Statement::BlockStatement(b) = body else { return None };
    let last = b.body.last()?;
    if !matches!(last, Statement::BreakStatement(br) if br.label.is_none()) {
        return None;
    }
    let (ds, de) = statement_deletion_bounds(text, last.span().start as usize, last.span().end as usize);
    let block_start = b.span.start as usize;
    let block_end = b.span.end as usize;
    if ds < block_start || de > block_end {
        return None;
    }
    Some(format!("{}{}", &text[block_start..ds], &text[de..block_end]))
}
